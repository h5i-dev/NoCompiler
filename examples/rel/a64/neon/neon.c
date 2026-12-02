// Small integer kernels for the AArch64 vector equivalence tests (crates/nocompiler-rel/tests/a64.sh):
// clang vectorizes them at -O2; the scalar side is the same C with general registers only.
#include <stdint.h>

void add4(int32_t *restrict a, const int32_t *restrict b, const int32_t *restrict c) {
  for (int i = 0; i < 4; i++) a[i] = b[i] + c[i];
}

void add16(uint8_t *restrict a, const uint8_t *restrict b, const uint8_t *restrict c) {
  for (int i = 0; i < 16; i++) a[i] = b[i] + c[i];
}

void mla4(int32_t *restrict a, const int32_t *restrict b, const int32_t *restrict c) {
  for (int i = 0; i < 4; i++) a[i] += b[i] * c[i];
}

void sub8h(int16_t *restrict a, const int16_t *restrict b, const int16_t *restrict c) {
  for (int i = 0; i < 8; i++) a[i] = b[i] - c[i];
}
