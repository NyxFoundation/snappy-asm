/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Reference measurement only: 256-bit VPCLMULQDQ needs AVX2 and VPCLMULQDQ. */
#include <stddef.h>
#include <stdint.h>
#include <immintrin.h>
#include "crc-clmul-constants.h"

extern uint32_t prototype_clmul_tail(uint8_t *, const uint8_t *, size_t, const void *);

#define WIDE __attribute__((target("vpclmulqdq,avx2,pclmul")))
#define LOAD(at) _mm256_loadu_si256((const __m256i *)(at))

WIDE static inline __m256i fold(__m256i x, __m256i k) {
    return _mm256_xor_si256(_mm256_clmulepi64_epi128(x, k, 0x00), _mm256_clmulepi64_epi128(x, k, 0x11));
}

WIDE uint32_t prototype_vpclmul(uint8_t *out, const uint8_t *p, size_t size) {
    __m128i start = _mm_cvtsi32_si128(-1);
    if (size < 256) return prototype_clmul_tail(0, p, size, &start);
    (void)out;
    const __m256i wide = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)FOLD_16_LANES));
    const __m256i two = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)FOLD_2));
    __m256i x[8];
#pragma GCC unroll 8
    for (unsigned i = 0; i < 8; ++i) x[i] = LOAD(p + 32 * i);
    x[0] = _mm256_xor_si256(x[0], _mm256_zextsi128_si256(start));
    p += 256; size -= 256;
    while (size >= 256) {
#pragma GCC unroll 8
        for (unsigned i = 0; i < 8; ++i) x[i] = _mm256_xor_si256(fold(x[i], wide), LOAD(p + 32 * i));
        p += 256; size -= 256;
    }
#pragma GCC unroll 8
    for (unsigned i = 1; i < 8; ++i) x[0] = _mm256_xor_si256(fold(x[0], two), x[i]);
    const __m128i one = _mm_loadu_si128((const __m128i *)FOLD_16);
    const __m128i lo = _mm256_castsi256_si128(x[0]), hi = _mm256_extracti128_si256(x[0], 1);
    __m128i y = _mm_xor_si128(_mm_xor_si128(_mm_clmulepi64_si128(lo, one, 0x00),
                                            _mm_clmulepi64_si128(lo, one, 0x11)), hi);
    _mm256_zeroupper();
    return prototype_clmul_tail((uint8_t *)1, p, size, &y);
}
