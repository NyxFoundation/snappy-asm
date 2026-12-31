/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved performance probes; no Kraken instruction implementation. */
#include <stddef.h>
#include <stdint.h>
#include <nmmintrin.h>
#include "crc-tables.h"

static inline uint64_t word64(const uint8_t *p) {
    uint64_t value;
    __builtin_memcpy(&value, p, 8);
    return value;
}

static inline uint32_t word32(const uint8_t *p) {
    uint32_t value;
    __builtin_memcpy(&value, p, 4);
    return value;
}

static inline uint32_t masked(uint32_t state) {
    const uint32_t crc = ~state;
    return ((crc >> 15) | (crc << 17)) + UINT32_C(0xa282ead8);
}

static inline uint32_t tail(uint32_t crc, const uint8_t *p, size_t size) {
    while (size--) crc = tables[0][(crc ^ *p++) & 255] ^ (crc >> 8);
    return masked(crc);
}

#include "crc-software.h"

__attribute__((target("sse4.2")))
uint32_t prototype_crc_hardware(const uint8_t *p, size_t size) {
    uint64_t crc = UINT32_MAX;
    while (size >= 8) {
        crc = _mm_crc32_u64(crc, word64(p));
        p += 8;
        size -= 8;
    }
    while (size--) crc = _mm_crc32_u8((uint32_t)crc, *p++);
    return masked((uint32_t)crc);
}

static inline uint32_t shift256(uint32_t crc) {
    return advance[0][crc & 255] ^ advance[1][(crc >> 8) & 255] ^
           advance[2][(crc >> 16) & 255] ^ advance[3][crc >> 24];
}

__attribute__((target("sse4.2")))
uint32_t prototype_crc_parallel(const uint8_t *p, size_t size) {
    uint64_t crc = UINT32_MAX;
    while (size >= 768) {
        uint64_t a = crc, b = 0, c = 0;
        for (size_t i = 0; i < 256; i += 8) {
            a = _mm_crc32_u64(a, word64(p + i));
            b = _mm_crc32_u64(b, word64(p + 256 + i));
            c = _mm_crc32_u64(c, word64(p + 512 + i));
        }
        crc = shift256(shift256((uint32_t)a) ^ (uint32_t)b) ^ (uint32_t)c;
        p += 768;
        size -= 768;
    }
    while (size >= 8) {
        crc = _mm_crc32_u64(crc, word64(p));
        p += 8;
        size -= 8;
    }
    while (size--) crc = _mm_crc32_u8((uint32_t)crc, *p++);
    return masked((uint32_t)crc);
}
