// The fast path of TFLM's int8 ConvPerChannel (reference/integer_ops/conv.h) for pointwise
// convolutions, from A's pair-dot candidate (pair-pointwise.inc): two output channels per
// 64-bit multiply, weights packed `w0 + 2^24 w1`, lanes split after the dot product.
// Compiled to conv_fast.s (build.sh); the hot patch is conv_patch.s.
#include <stdint.h>
#include <stddef.h>

// tflite::ConvParams and tflite::RuntimeShape, as laid out in the original binary.
struct Params {
  uint8_t padding_type; /* TFLM: enum class PaddingType : uint8_t */
  int16_t pad_width, pad_height, pad_width_offset, pad_height_offset;
  int16_t stride_width, stride_height, dilation_width, dilation_height;
  int32_t input_offset, weights_offset, output_offset, output_multiplier;
  int32_t output_shift, act_min, act_max;
};
/* TFLM micro RuntimeShape: int32_t size_; int32_t dims_[6] (dims_ at offset 4). */
struct Shape {
  int32_t size;
  int32_t dims[6];
};

int32_t _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii(int32_t x, int32_t m, int32_t s);
int64_t nc_pair_dot(const int8_t* src, const int64_t* packed, int n);

// 1 when [p, p + len) misses [out, out + out_len), as a 0/1 value (no branch).
static uint64_t disjoint(uintptr_t out, uint64_t out_len, const void* p, uint64_t len) {
  uintptr_t a = (uintptr_t)p;
  return ((uint64_t)(a < out) & (uint64_t)(out - a >= len)) |
         ((uint64_t)(a >= out) & (uint64_t)(a - out >= out_len));
}

// 1 when the original's loop nest computes exactly what nc_conv_body computes. Loads only.
// The original's values: batches = min(in0, out0), output_depth = min(f0, out3) (MatchingDim),
// and it stores output cell (y, x, oc) at ((y * out2) + x) * out3 + oc.
// Nearly branchless (one path to the checker): after the alignment check every condition is a
// 0/1 value and they are combined with & and | (no short-circuit), sizes in 64-bit unsigned
// arithmetic (no overflow whatever the dimensions; they only matter when the result is 1).
int nc_conv_guard(const struct Params* p, const int32_t* mult, const int32_t* shift,
                  const struct Shape* is, const int8_t* in, const struct Shape* fs,
                  const int8_t* f, const struct Shape* bs, const int32_t* bias,
                  const struct Shape* os, int8_t* out) {
  (void)bs;
  // Every pointer read with lw (here or in nc_conv_body) is 4-aligned; checked before any load
  // (the barrier keeps the loads below it), so a misaligned argument takes the fallback.
  if (((uintptr_t)p | (uintptr_t)mult | (uintptr_t)shift | (uintptr_t)is | (uintptr_t)fs |
       (uintptr_t)os | (uintptr_t)bias) & 3)
    return 0;
  __asm__ volatile("" ::: "memory");
  int32_t depth = is->dims[3], out_depth = fs->dims[0];
  int32_t h = is->dims[1], w = is->dims[2];
  uint64_t ok = (uint64_t)(fs->dims[1] == 1) & (uint64_t)(fs->dims[2] == 1) &
                (uint64_t)(fs->dims[3] == depth) & (uint64_t)(p->stride_width == 1) &
                (uint64_t)(p->stride_height == 1) & (uint64_t)(p->pad_width == 0) &
                (uint64_t)(p->pad_height == 0) & (uint64_t)(is->dims[0] == 1) &
                (uint64_t)(os->dims[0] == 1) & (uint64_t)(os->dims[1] == h) &
                (uint64_t)(os->dims[2] == w) & (uint64_t)(os->dims[3] == out_depth) &
                (uint64_t)(h > 0) & (uint64_t)(h <= 128) & (uint64_t)(w > 0) &
                (uint64_t)(w <= 128) & (uint64_t)(depth > 0) & (uint64_t)(depth <= 256) &
                (uint64_t)(depth % 8 == 0) & (uint64_t)(out_depth > 0) &
                (uint64_t)(out_depth <= 256) & (uint64_t)(out_depth % 2 == 0) &
                (uint64_t)(p->input_offset == 128);
  uint64_t pixels = (uint64_t)(uint32_t)h * (uint32_t)w;
  uint64_t out_len = pixels * (uint32_t)out_depth;
  uintptr_t o = (uintptr_t)out;
  ok &= disjoint(o, out_len, in, pixels * (uint32_t)depth) &
        disjoint(o, out_len, f, (uint64_t)(uint32_t)depth * (uint32_t)out_depth) &
        ((uint64_t)(bias == 0) | disjoint(o, out_len, bias, (uint64_t)(uint32_t)out_depth * 4)) &
        disjoint(o, out_len, mult, (uint64_t)(uint32_t)out_depth * 4) &
        disjoint(o, out_len, shift, (uint64_t)(uint32_t)out_depth * 4);
  return (int)ok;
}

// The fast path, when nc_conv_guard holds.
void nc_conv_body(const struct Params* p, const int32_t* mult, const int32_t* shift,
                  const struct Shape* is, const int8_t* in, const struct Shape* fs,
                  const int8_t* f, const struct Shape* bs, const int32_t* bias,
                  const struct Shape* os, int8_t* out) {
  (void)bs; (void)os;
  const int depth = is->dims[3], out_depth = fs->dims[0];
  const size_t pixels = (size_t)(is->dims[1] * is->dims[2]);
  const int32_t off = p->output_offset, lo_act = p->act_min, hi_act = p->act_max;
  for (int ch = 0; ch < out_depth; ch += 2) {
    const int8_t* w0 = f + ch * depth;
    const int8_t* w1 = w0 + depth;
    int64_t weights[256];
    for (int c = 0; c < depth; ++c) weights[c] = (int64_t)w0[c] + ((int64_t)w1[c] << 24);
    for (size_t px = 0; px < pixels; ++px) {
      const int64_t packed = nc_pair_dot(in + px * depth, weights, depth / 8);
      const int32_t lo = (int32_t)(((int64_t)((uint64_t)packed << 40)) >> 40);
      const int32_t hi = (int32_t)((uint64_t)(packed - lo) >> 24);
      int8_t* o = out + px * out_depth + ch;
      for (int lane = 0; lane < 2; ++lane) {
        const int oc = ch + lane;
        int32_t acc = lane ? hi : lo;
        if (bias) acc += bias[oc];
        acc = _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii(acc, mult[oc], shift[oc]);
        acc += off;
        acc = acc < lo_act ? lo_act : acc;
        acc = acc > hi_act ? hi_act : acc;
        o[lane] = (int8_t)acc;
      }
    }
  }
}

/* The layout the original (person-orig.elf, ConvPerChannel at 0x8d3e8) reads. */
_Static_assert(__builtin_offsetof(struct Params, pad_width) == 2, "pad_width");
_Static_assert(__builtin_offsetof(struct Params, pad_height) == 4, "pad_height");
_Static_assert(__builtin_offsetof(struct Params, stride_width) == 10, "stride_width");
_Static_assert(__builtin_offsetof(struct Params, stride_height) == 12, "stride_height");
_Static_assert(__builtin_offsetof(struct Params, input_offset) == 20, "input_offset");
_Static_assert(__builtin_offsetof(struct Params, output_offset) == 28, "output_offset");
_Static_assert(__builtin_offsetof(struct Params, act_min) == 40, "act_min");
_Static_assert(__builtin_offsetof(struct Params, act_max) == 44, "act_max");
_Static_assert(__builtin_offsetof(struct Shape, dims) == 4, "dims");
