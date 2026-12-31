/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved CRC-32C by carry-less folding. Only SSE2 and PCLMULQDQ instructions that
 * Kraken 0ed346cb defines; clmul_scope.py checks that. Every memory operand is a
 * `movdqu` load, so no input alignment is assumed: a legacy `pclmulqdq` or `pxor`
 * memory operand would fault on an unaligned address.
 *
 * A 128-bit lane holds a polynomial with bit 0 as x^127. FOLD_n moves a lane n bytes
 * forward: its two quadwords are multiplied by x^(8n+63) and x^(8n-1) mod P. */
#include <stddef.h>
#include <stdint.h>
#include <emmintrin.h>
#include <wmmintrin.h>
#include "crc-tables.h"
#include "crc-clmul-constants.h"

#define CLMUL __attribute__((target("pclmul")))
#define LOAD(at) _mm_loadu_si128((const __m128i *)(at))

static inline uint64_t word64(const uint8_t *p) {
    uint64_t value;
    __builtin_memcpy(&value, p, 8);
    return value;
}

static inline uint32_t slice8(uint64_t v) {
    return tables[7][v & 255] ^ tables[6][(v >> 8) & 255] ^ tables[5][(v >> 16) & 255] ^
           tables[4][(v >> 24) & 255] ^ tables[3][(v >> 32) & 255] ^ tables[2][(v >> 40) & 255] ^
           tables[1][(v >> 48) & 255] ^ tables[0][v >> 56];
}

static inline uint32_t finish(uint32_t crc, const uint8_t *p, size_t size) {
    if (size >= 8) {
        crc = slice8(crc ^ word64(p));
        p += 8;
        size -= 8;
    }
    while (size--) crc = tables[0][(crc ^ *p++) & 255] ^ (crc >> 8);
    crc = ~crc;
    return ((crc >> 15) | (crc << 17)) + UINT32_C(0xa282ead8);
}

CLMUL static inline __m128i pair(const uint64_t k[2]) {
    return _mm_loadu_si128((const __m128i *)k);
}

CLMUL static inline __m128i fold(__m128i x, __m128i k) {
    return _mm_xor_si128(_mm_clmulepi64_si128(x, k, 0x00), _mm_clmulepi64_si128(x, k, 0x11));
}

/* Written out because GCC would pick `movhlps`, which Kraken does not have. */
CLMUL static inline uint64_t high(__m128i x) {
    __asm__("punpckhqdq %0, %0" : "+x"(x));
    return (uint64_t)_mm_cvtsi128_si64(x);
}

/* The register after the 16 bytes of `x` from a zero register, by the proved tables. */
CLMUL static inline uint32_t reduce_table(__m128i x) {
    const uint64_t lo = (uint64_t)_mm_cvtsi128_si64(x);
    const uint64_t hi = high(x);
    uint32_t crc = slice8(hi);
    for (unsigned i = 0; i != 8; ++i) crc ^= tables[15 - i][(lo >> (8 * i)) & 255];
    return crc;
}

/* The same register with four more multiplications and no table. */
CLMUL static inline uint32_t reduce_barrett(__m128i x) {
    const __m128i a = fold(x, pair(REDUCE_128));
    const __m128i b = _mm_xor_si128(_mm_clmulepi64_si128(a, pair(REDUCE_96), 0x00), a);
    const uint64_t c = high(b);
    const __m128i m = pair(BARRETT);
    __m128i t = _mm_clmulepi64_si128(_mm_cvtsi32_si128((int)(uint32_t)c), m, 0x00);
    t = _mm_clmulepi64_si128(_mm_cvtsi32_si128(_mm_cvtsi128_si32(t)), m, 0x10);
    return (uint32_t)((c ^ (uint64_t)_mm_cvtsi128_si64(t)) >> 32);
}

#define NAME(a) prototype_clmul_##a
#define BODY(name, LANES, REDUCE, COPY)                                                   \
    CLMUL uint32_t NAME(name)(uint8_t *restrict out, const uint8_t *p, size_t size) {      \
        uint32_t crc = UINT32_MAX;                                                         \
        if (size >= 16) {                                                                  \
            __m128i x[LANES];                                                              \
            const __m128i init = _mm_cvtsi32_si128(-1);                                    \
            const __m128i one = pair(FOLD_16);                                             \
            x[0] = LOAD(p);                                                                \
            if (COPY) _mm_storeu_si128((__m128i *)out, x[0]);                              \
            x[0] = _mm_xor_si128(x[0], init);                                              \
            if (LANES > 1 && size >= 16 * LANES) {                                         \
                const __m128i wide = pair(FOLD_##LANES);                                   \
                _Pragma("GCC unroll 8") for (unsigned i = 1; i < LANES; ++i) {             \
                    x[i] = LOAD(p + 16 * i);                                               \
                    if (COPY) _mm_storeu_si128((__m128i *)(out + 16 * i), x[i]);           \
                }                                                                          \
                p += 16 * LANES; out += COPY ? 16 * LANES : 0; size -= 16 * LANES;         \
                while (size >= 16 * LANES) {                                               \
                    _Pragma("GCC unroll 8") for (unsigned i = 0; i < LANES; ++i) {         \
                        const __m128i d = LOAD(p + 16 * i);                                \
                        if (COPY) _mm_storeu_si128((__m128i *)(out + 16 * i), d);          \
                        x[i] = _mm_xor_si128(fold(x[i], wide), d);                         \
                    }                                                                      \
                    p += 16 * LANES; out += COPY ? 16 * LANES : 0; size -= 16 * LANES;     \
                }                                                                          \
                _Pragma("GCC unroll 8") for (unsigned i = 1; i < LANES; ++i)               \
                    x[0] = _mm_xor_si128(fold(x[0], one), x[i]);                           \
            } else { p += 16; out += COPY ? 16 : 0; size -= 16; }                          \
            while (size >= 16) {                                                           \
                const __m128i d = LOAD(p);                                                 \
                if (COPY) _mm_storeu_si128((__m128i *)out, d);                             \
                x[0] = _mm_xor_si128(fold(x[0], one), d);                                  \
                p += 16; out += COPY ? 16 : 0; size -= 16;                                 \
            }                                                                              \
            crc = REDUCE(x[0]);                                                            \
        }                                                                                  \
        if (COPY) for (size_t i = 0; i != size; ++i) out[i] = p[i];                        \
        return finish(crc, p, size);                                                       \
    }

BODY(4_table, 4, reduce_table, 0)
BODY(4_barrett, 4, reduce_barrett, 0)
BODY(6_table, 6, reduce_table, 0)
BODY(8_table, 8, reduce_table, 0)
BODY(8_barrett, 8, reduce_barrett, 0)
BODY(copy, 8, reduce_table, 1)

/* For the wide reference: continue from a lane, or start when `out` is null. */
CLMUL uint32_t prototype_clmul_tail(uint8_t *out, const uint8_t *p, size_t size, const void *lane) {
    if (!out) return NAME(8_table)(0, p, size);
    __m128i x = _mm_loadu_si128(lane);
    const __m128i one = pair(FOLD_16);
    while (size >= 16) {
        x = _mm_xor_si128(fold(x, one), LOAD(p));
        p += 16;
        size -= 16;
    }
    return finish(reduce_table(x), p, size);
}
