// Link test for conv_cand.o (build-obj.sh, test-link.sh): the original ConvPerChannel
// (`conv_orig`, conv_orig_rq.typed.s, with its requant `mbqm`) against the candidate object
// (`nc_conv_patch`, linked with nc_fallback := conv_orig and requant := mbqm), both called through
// nc_abi_call (abi_call.s), which checks the LP64 contract of Person.ConvFn: s0..s11, sp, gp, tp
// preserved, and measures the stack written below the entry sp. Pointwise shapes take the fast
// path; the others (rejected by nc_conv_guard) take the fallback. The two outputs, plus 64 bytes
// after them, must be byte-equal; the candidate must stay within 2400 bytes of stack.
#include <stdint.h>
#include <stddef.h>
struct Params {
  uint8_t padding_type;
  int16_t pad_width, pad_height, pad_width_offset, pad_height_offset;
  int16_t stride_width, stride_height, dilation_width, dilation_height;
  int32_t input_offset, weights_offset, output_offset, output_multiplier;
  int32_t output_shift, act_min, act_max;
};
struct Shape { int32_t size; int32_t dims[6]; };
void conv_orig(void);
void nc_conv_patch(void);
int nc_conv_guard(const struct Params*, const int32_t*, const int32_t*, const struct Shape*,
                  const int8_t*, const struct Shape*, const int8_t*, const struct Shape*,
                  const int32_t*, const struct Shape*, int8_t*);
long nc_abi_call(void (*fn)(void), const long* a, const long* stk, long* depth);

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

static uint64_t seed = 0x9e3779b97f4a7c15ull;
static uint32_t rnd(void) { seed = seed * 6364136223846793005ull + 1442695040888963407ull; return seed >> 33; }
static int rin(int lo, int hi) { return lo + (int)(rnd() % (uint32_t)(hi - lo + 1)); }

#define NIN (16 * 16 * 256)
static int8_t IN[NIN], F[256 * 256], O1[NIN + 64], O2[NIN + 64];
static int32_t B[256], M[256], SH[256];
static struct Shape sh(int a, int b, int c, int d) { struct Shape s = {4, {a, b, c, d, 0, 0}}; return s; }

int main(void) {
  int fast = 0, fallback = 0, bad = 0;
  long maxL = 0, maxR = 0;
  for (int t = 0; t < 600; ++t) {
    struct Params p = {0};
    p.stride_width = p.stride_height = p.dilation_width = p.dilation_height = 1;
    p.input_offset = 128; p.output_offset = rin(-128, 127);
    p.act_min = rin(-128, 0); p.act_max = rin(0, 127);
    int h, w, d, od, fh = 1, fw = 1, oh, ow, ood;
    int variant = t % 10;
    if (variant < 8) {  // test_conv.c's shapes: 0..3 pointwise, 4..7 rejected by the guard
      h = rin(1, 16), w = rin(1, 16), d = 8 * rin(1, 32), od = 2 * rin(1, 64);
      oh = h, ow = w, ood = od;
      if (variant == 4) ood = od + 2;
      if (variant == 5) p.input_offset = 127;
      if (variant == 6) fh = 2;
      if (variant == 7) d = 12;
    } else {            // general convolutions: 3x3 or 1x3, strides, padding (fallback)
      h = rin(3, 12), w = rin(3, 12), d = rin(1, 24), od = rin(1, 24);
      fh = variant == 8 ? 3 : 1; fw = 3;
      p.stride_height = rin(1, 2); p.stride_width = rin(1, 2);
      p.pad_height = rin(0, fh / 2); p.pad_width = rin(0, 1);
      oh = (h + 2 * p.pad_height - fh) / p.stride_height + 1;
      ow = (w + 2 * p.pad_width - fw) / p.stride_width + 1;
      ood = od;
    }
    struct Shape is = sh(1, h, w, d), fs = sh(od, fh, fw, d), bs = sh(1, 1, 1, od), os = sh(1, oh, ow, ood);
    for (int i = 0; i < h * w * d; ++i) IN[i] = (int8_t)rnd();
    for (int i = 0; i < od * fh * fw * d; ++i) F[i] = (int8_t)rnd();
    for (int i = 0; i < od; ++i) {
      B[i] = rin(-40000, 40000); M[i] = (int32_t)(0x40000000u + (rnd() & 0x3fffffff));
      SH[i] = rin(-12, 2);
    }
    const int32_t* bias = (t & 16) ? 0 : B;
    int n = oh * ow * ood + 64;
    for (int i = 0; i < n; ++i) O1[i] = O2[i] = (int8_t)(i * 7);
    if (nc_conv_guard(&p, M, SH, &is, IN, &fs, F, &bs, bias, &os, O2)) fast++; else fallback++;
    long a[8] = {(long)&p, (long)M, (long)SH, (long)&is, (long)IN, (long)&fs, (long)F, (long)&bs};
    long s1[3] = {(long)bias, (long)&os, (long)O1}, s2[3] = {(long)bias, (long)&os, (long)O2};
    long dL = 0, dR = 0;
    long eL = nc_abi_call(conv_orig, a, s1, &dL);
    long eR = nc_abi_call(nc_conv_patch, a, s2, &dR);
    if (dL > maxL) maxL = dL;
    if (dR > maxR) maxR = dR;
    int diff = 0;
    for (int i = 0; i < n; ++i) diff += O1[i] != O2[i];
    if (diff || eL || eR || dR > 2400) {
      put("case "); putn(t); put(": diff "); putn(diff); put(" abiL "); putn(eL); put(" abiR "); putn(eR);
      put(" stackR "); putn(dR); put("\n");
      bad++;
    }
  }
  put("fast "); putn(fast); put(" fallback "); putn(fallback); put(" bad "); putn(bad);
  put(" stack orig "); putn(maxL); put(" cand "); putn(maxR); put("\n");
  return bad != 0;
}

__attribute__((naked)) void _start(void) {
  __asm__ volatile(".option push\n.option norelax\nlla gp, __global_pointer$\n.option pop\n"
                   "call main\n li a7, 93\n ecall");
}
