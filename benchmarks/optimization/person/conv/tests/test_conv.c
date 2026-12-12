// Freestanding RV64 test under qemu-riscv64 (test.sh): the original's reference loop nest
// (reference/integer_ops/conv.h, with MatchingDim = min and Offset over the output shape)
// against nc_conv_guard / nc_conv_body on random pointwise shapes, and shapes the guard rejects.
#include <stdint.h>
#include <stddef.h>
struct Params {
  uint8_t padding_type; /* TFLM: enum class PaddingType : uint8_t */
  int16_t pad_width, pad_height, pad_width_offset, pad_height_offset;
  int16_t stride_width, stride_height, dilation_width, dilation_height;
  int32_t input_offset, weights_offset, output_offset, output_multiplier;
  int32_t output_shift, act_min, act_max;
};
struct Shape { int32_t size; int32_t dims[6]; };
int nc_conv_guard(const struct Params*, const int32_t*, const int32_t*, const struct Shape*,
                  const int8_t*, const struct Shape*, const int8_t*, const struct Shape*,
                  const int32_t*, const struct Shape*, int8_t*);
void nc_conv_body(const struct Params*, const int32_t*, const int32_t*, const struct Shape*,
                  const int8_t*, const struct Shape*, const int8_t*, const struct Shape*,
                  const int32_t*, const struct Shape*, int8_t*);

static long sys3(long n, long a, long b, long c) {
  register long a7 __asm__("a7") = n, a0 __asm__("a0") = a, a1 __asm__("a1") = b, a2 __asm__("a2") = c;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory");
  return a0;
}
static void put(const char* s) { size_t n = 0; while (s[n]) n++; sys3(64, 1, (long)s, n); }
static void putn(long v) {
  char b[24]; int i = 23; b[i] = 0; int neg = v < 0; unsigned long u = neg ? -v : v;
  do { b[--i] = '0' + u % 10; u /= 10; } while (u);
  if (neg) b[--i] = '-';
  put(b + i);
}

// TFLM's MultiplyByQuantizedMultiplier (int32), reference rounding.
static int32_t srdhm(int32_t a, int32_t b) {
  int overflow = a == b && a == INT32_MIN;
  int64_t ab = (int64_t)a * b;
  int32_t nudge = ab >= 0 ? (1 << 30) : (1 - (1 << 30));
  int32_t r = (int32_t)((ab + nudge) / (1LL << 31));
  return overflow ? INT32_MAX : r;
}
static int32_t rdivp(int32_t x, int e) {
  int32_t mask = (int32_t)((1LL << e) - 1), rem = x & mask, th = (mask >> 1) + (x < 0);
  return (x >> e) + (rem > th);
}
int32_t _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii(int32_t x, int32_t m, int32_t s) {
  int l = s > 0 ? s : 0, r = s > 0 ? 0 : -s;
  return rdivp(srdhm((int32_t)((uint32_t)x << l), m), r);
}

static int mind(int a, int b) { return a < b ? a : b; }
static int off4(const struct Shape* s, int a, int b, int c, int d) {
  return ((a * s->dims[1] + b) * s->dims[2] + c) * s->dims[3] + d;
}
// The original (int8 ConvPerChannel), DCHECKs compiled out.
static void reference(const struct Params* p, const int32_t* mult, const int32_t* shift,
                      const struct Shape* is, const int8_t* in, const struct Shape* fs,
                      const int8_t* f, const int32_t* bias, const struct Shape* os, int8_t* out) {
  int batches = mind(is->dims[0], os->dims[0]), in_depth = is->dims[3];
  int out_depth = mind(fs->dims[0], os->dims[3]);
  int ih = is->dims[1], iw = is->dims[2], fh = fs->dims[1], fw = fs->dims[2], fd = fs->dims[3];
  int groups = in_depth / fd, fpg = out_depth / groups;
  for (int b = 0; b < batches; ++b)
    for (int oy = 0; oy < os->dims[1]; ++oy)
      for (int ox = 0; ox < os->dims[2]; ++ox)
        for (int oc = 0; oc < out_depth; ++oc) {
          int g = oc / fpg; int32_t acc = 0;
          for (int ky = 0; ky < fh; ++ky)
            for (int kx = 0; kx < fw; ++kx) {
              int y = oy * p->stride_height - p->pad_height + p->dilation_height * ky;
              int x = ox * p->stride_width - p->pad_width + p->dilation_width * kx;
              if (!(x >= 0 && x < iw && y >= 0 && y < ih)) continue;
              for (int c = 0; c < fd; ++c)
                acc += f[off4(fs, oc, ky, kx, c)] *
                       (in[off4(is, b, y, x, c + g * fd)] + p->input_offset);
            }
          if (bias) acc += bias[oc];
          acc = _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii(acc, mult[oc], shift[oc]);
          acc += p->output_offset;
          acc = acc < p->act_min ? p->act_min : acc;
          acc = acc > p->act_max ? p->act_max : acc;
          out[off4(os, b, oy, ox, oc)] = (int8_t)acc;
        }
}

static uint64_t seed = 0x9e3779b97f4a7c15ull;
static uint32_t rnd(void) { seed = seed * 6364136223846793005ull + 1442695040888963407ull; return seed >> 33; }
static int rin(int lo, int hi) { return lo + (int)(rnd() % (uint32_t)(hi - lo + 1)); }

static int8_t IN[16 * 16 * 256], F[256 * 256], O1[16 * 16 * 256 + 64], O2[16 * 16 * 256 + 64];
static int32_t B[256], M[256], SH[256];

static struct Shape sh(int a, int b, int c, int d) { struct Shape s = {4, {a, b, c, d, 0, 0}}; return s; }

int main(void) {
  int ok = 0, rejected = 0, bad = 0;
  for (int t = 0; t < 400; ++t) {
    int h = rin(1, 16), w = rin(1, 16), d = 8 * rin(1, 32), od = 2 * rin(1, 64);
    struct Params p = {0};
    p.stride_width = p.stride_height = p.dilation_width = p.dilation_height = 1;
    p.input_offset = 128; p.output_offset = rin(-128, 127);
    p.act_min = rin(-128, 0); p.act_max = rin(0, 127);
    struct Shape is = sh(1, h, w, d), fs = sh(od, 1, 1, d), bs = sh(1, 1, 1, od), os = sh(1, h, w, od);
    int variant = t % 8;  // 0..3 accepted, 4..7 must be rejected
    if (variant == 4) os.dims[3] = od + 2;      // output stride differs from the channel count
    if (variant == 5) p.input_offset = 127;
    if (variant == 6) fs.dims[1] = 2;            // not pointwise
    if (variant == 7) d = 12, is.dims[3] = fs.dims[3] = 12;  // depth not a multiple of 8
    for (int i = 0; i < h * w * d; ++i) IN[i] = (int8_t)rnd();
    for (int i = 0; i < od * d * fs.dims[1]; ++i) F[i] = (int8_t)rnd();
    for (int i = 0; i < od; ++i) {
      B[i] = rin(-40000, 40000); M[i] = (int32_t)(0x40000000u + (rnd() & 0x3fffffff));
      SH[i] = rin(-12, 2);
    }
    const int32_t* bias = (t & 16) ? 0 : B;
    int n = h * w * os.dims[3] + 64;
    for (int i = 0; i < n; ++i) O1[i] = O2[i] = (int8_t)(i * 7);
    int g = nc_conv_guard(&p, M, SH, &is, IN, &fs, F, &bs, bias, &os, O2);
    if (variant >= 4) {
      if (g) { put("guard accepted case "); putn(t); put("\n"); bad++; } else rejected++;
      continue;
    }
    if (!g) { put("guard rejected case "); putn(t); put("\n"); bad++; continue; }
    reference(&p, M, SH, &is, IN, &fs, F, bias, &os, O1);
    nc_conv_body(&p, M, SH, &is, IN, &fs, F, &bs, bias, &os, O2);
    int diff = 0;
    for (int i = 0; i < n; ++i) diff += O1[i] != O2[i];
    if (diff) { put("mismatch case "); putn(t); put(" bytes "); putn(diff); put("\n"); bad++; } else ok++;
  }
  put("equal "); putn(ok); put(" rejected "); putn(rejected); put(" bad "); putn(bad); put("\n");
  return bad != 0;
}

__attribute__((naked)) void _start(void) {
  __asm__ volatile("call main\n li a7, 93\n ecall");
}
