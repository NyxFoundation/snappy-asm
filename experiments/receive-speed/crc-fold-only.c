/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved CRC-32C by carry-less folding with no table at all. The last 0-15 bytes are one
 * quadword and one shorter piece, each reduced like the lane before them. */
#include <stddef.h>
#include <stdint.h>
#include <emmintrin.h>
#include <wmmintrin.h>
#include "crc-clmul-constants.h"

#define CLMUL __attribute__((target("pclmul")))
#define LOAD(at) _mm_loadu_si128((const __m128i *)(at))
#define STORE(at, x) _mm_storeu_si128((__m128i *)(at), x)

static inline uint64_t word64(const uint8_t *p) {
    uint64_t value;
    __builtin_memcpy(&value, p, 8);
    return value;
}

CLMUL static inline __m128i pair(const uint64_t k[2]) { return LOAD(k); }

CLMUL static inline __m128i fold(__m128i x, __m128i k) {
    return _mm_xor_si128(_mm_clmulepi64_si128(x, k, 0x00), _mm_clmulepi64_si128(x, k, 0x11));
}

CLMUL static inline uint64_t high(__m128i x) {
    __asm__("punpckhqdq %0, %0" : "+x"(x));
    return (uint64_t)_mm_cvtsi128_si64(x);
}

/* The register after the 16 bytes of `x` from a zero register. */
CLMUL static inline uint64_t reduce(__m128i x) {
    const __m128i a = fold(x, pair(REDUCE_128));
    const __m128i b = _mm_xor_si128(_mm_clmulepi64_si128(a, pair(REDUCE_96), 0x00), a);
    const uint64_t c = high(b);
    const __m128i m = pair(BARRETT);
    __m128i t = _mm_clmulepi64_si128(_mm_cvtsi32_si128((int)(uint32_t)c), m, 0x00);
    t = _mm_clmulepi64_si128(_mm_cvtsi32_si128(_mm_cvtsi128_si32(t)), m, 0x10);
    return (uint32_t)((c ^ (uint64_t)_mm_cvtsi128_si64(t)) >> 32);
}

/* Eight zero bytes change nothing, so a quadword is a lane whose first half is zero. */
CLMUL static inline uint64_t quadword(uint64_t y) {
    return reduce(_mm_slli_si128(_mm_cvtsi64_si128((long long)y), 8));
}

/* Continues the register `crc` over the bytes; `mask` is separate. */
CLMUL static inline uint32_t run(uint8_t *restrict out, const uint8_t *p, size_t size, int copy, uint64_t crc) {
    const size_t total = size;
    if (size >= 16) {
        __m128i x[8];
        const __m128i one = pair(FOLD_16);
        x[0] = LOAD(p);
        if (copy) STORE(out, x[0]);
        x[0] = _mm_xor_si128(x[0], _mm_cvtsi32_si128((int)(uint32_t)crc));
        if (size >= 128) {
            const __m128i wide = pair(FOLD_8);
#pragma GCC unroll 8
            for (unsigned i = 1; i < 8; ++i) {
                x[i] = LOAD(p + 16 * i);
                if (copy) STORE(out + 16 * i, x[i]);
            }
            p += 128; out += copy ? 128 : 0; size -= 128;
            while (size >= 128) {
#pragma GCC unroll 8
                for (unsigned i = 0; i < 8; ++i) {
                    const __m128i d = LOAD(p + 16 * i);
                    if (copy) STORE(out + 16 * i, d);
                    x[i] = _mm_xor_si128(fold(x[i], wide), d);
                }
                p += 128; out += copy ? 128 : 0; size -= 128;
            }
#pragma GCC unroll 8
            for (unsigned i = 1; i < 8; ++i) x[0] = _mm_xor_si128(fold(x[0], one), x[i]);
        } else { p += 16; out += copy ? 16 : 0; size -= 16; }
        while (size >= 16) {
            const __m128i d = LOAD(p);
            if (copy) STORE(out, d);
            x[0] = _mm_xor_si128(fold(x[0], one), d);
            p += 16; out += copy ? 16 : 0; size -= 16;
        }
        crc = reduce(x[0]);
        /* The end once more, over bytes that are already there. */
        if (copy && size) STORE(out + size - 16, LOAD(p + size - 16));
    } else if (copy) for (size_t i = 0; i != size; ++i) out[i] = p[i];
    if (size >= 8) {
        crc = quadword(crc ^ word64(p));
        p += 8;
        size -= 8;
    }
    if (size) {
        const unsigned drop = 64 - 8 * (unsigned)size;
        uint64_t last = 0;
        if (total >= 8) last = word64(p + size - 8) >> drop;
        else for (size_t i = 0; i != size; ++i) last |= (uint64_t)p[i] << (8 * i);
        crc = quadword((crc ^ last) << drop) ^ (crc >> (8 * size));
    }
    return (uint32_t)crc;
}

static inline uint32_t mask(uint32_t crc) {
    crc = ~crc;
    return ((crc >> 15) | (crc << 17)) + UINT32_C(0xa282ead8);
}

CLMUL uint32_t prototype_fold_only(uint8_t *out, const uint8_t *p, size_t size) { (void)out; return mask(run(0, p, size, 0, UINT32_MAX)); }
CLMUL uint32_t prototype_fold_only_copy(uint8_t *restrict out, const uint8_t *p, size_t size) { return mask(run(out, p, size, 1, UINT32_MAX)); }
CLMUL uint32_t prototype_fold_only_piece(uint8_t *restrict out, const uint8_t *p, size_t size, uint32_t crc) { return run(out, p, size, 1, crc); }
