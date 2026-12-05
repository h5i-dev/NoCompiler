/* Differential test: the compiled Info-ZIP crc32 (renamed crc32_c) against a replacement
   crc32 (assembly), on all lengths 0..4100 at buffer offsets 0..15, with 64-bit crc
   arguments whose upper half is set, plus buf == NULL. Built and run by crc_test.sh. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long ulg;
ulg crc32_c(ulg crc, const unsigned char *buf, size_t len);
ulg crc32(ulg crc, const unsigned char *buf, size_t len);

static unsigned long long rng = 88172645463325252ull;
static ulg next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(void) {
  static unsigned char buf[4100 + 16];
  long n = 0, bad = 0;
  for (size_t i = 0; i < sizeof buf; i++) buf[i] = (unsigned char)next();
  if (crc32(next(), NULL, 5) != crc32_c(next(), NULL, 5)) bad++;
  for (size_t len = 0; len <= 4100; len++)
    for (size_t off = 0; off < 16; off++) {
      ulg c = (len & 1) ? next() : (next() & 0xffffffffu);
      ulg a = crc32_c(c, buf + off, len), b = crc32(c, buf + off, len);
      n++;
      if (a != b) { if (bad++ < 5) printf("len %zu off %zu crc %lx: %lx vs %lx\n", len, off, c, a, b); }
    }
  printf("%ld cases, %ld mismatches\n", n, bad);
  return bad != 0;
}
