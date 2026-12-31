/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved measurement prototype. Not linked into the Cargo package.
 * The wild variant may overwrite after the completed prefix, but never beyond
 * the declared output length. It returns no usable output on failure. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifndef ENTRY
#define ENTRY prototype_strict
#endif
#ifndef WILD
#define WILD 0
#endif
#ifndef TABLE
#define TABLE 0
#endif
#ifndef FAST
#define FAST 0
#endif
#ifndef REP
#define REP 0
#endif
#ifndef PERIOD
#define PERIOD 0
#endif
#ifndef VECTOR
#define VECTOR 0
#endif

typedef struct {
    const uint8_t *input;
    size_t size, position;
    uint8_t *output;
    size_t declared, produced;
} State;

static inline uint64_t read64(const uint8_t *p) {
    uint64_t x;
    __builtin_memcpy(&x, p, 8);
    return x;
}

static inline uint32_t read32(const uint8_t *p) {
    uint32_t x;
    __builtin_memcpy(&x, p, 4);
    return x;
}

static inline void word(uint8_t *dst, const uint8_t *src) {
    const uint64_t x = read64(src);
    __builtin_memcpy(dst, &x, 8);
}

static inline void vector(uint8_t *dst, const uint8_t *src) {
    __asm__ volatile("movdqu (%1), %%xmm0\n\tmovdqu %%xmm0, (%0)"
                     : : "r"(dst), "r"(src) : "xmm0", "memory");
}

static inline void tail(uint8_t *dst, const uint8_t *src, size_t n) {
    if (n >= 8) {
        word(dst, src);
        word(dst + n - 8, src + n - 8);
    } else if (n >= 4) {
        __builtin_memcpy(dst, src, 4);
        __builtin_memcpy(dst + n - 4, src + n - 4, 4);
    } else if (n >= 2) {
        __builtin_memcpy(dst, src, 2);
        __builtin_memcpy(dst + n - 2, src + n - 2, 2);
    } else if (n) {
        *dst = *src;
    }
}

static inline void literal(uint8_t *dst, const uint8_t *src, size_t n,
                           size_t input_left, size_t output_left) {
    if (REP && n >= 64) {
        __asm__ volatile("rep movsb" : "+D"(dst), "+S"(src), "+c"(n) : : "memory");
        return;
    }
    if (WILD && n <= 16 && input_left >= 16 && output_left >= 16) {
        vector(dst, src);
        return;
    }
    while (n >= 64) {
        vector(dst, src);
        vector(dst + 16, src + 16);
        vector(dst + 32, src + 32);
        vector(dst + 48, src + 48);
        dst += 64;
        src += 64;
        n -= 64;
    }
    while (n >= 16) {
        vector(dst, src);
        dst += 16;
        src += 16;
        n -= 16;
    }
    tail(dst, src, n);
}

static inline void backref(uint8_t *dst, size_t offset, size_t n, size_t left) {
    if (offset < 8 && n >= 8) {
        uint64_t seed = 0;
        for (size_t i = 0; i < offset; ++i)
            seed |= (uint64_t)(dst - offset)[i] << (8 * i);
        for (size_t span = offset; span < 8; span *= 2)
            seed |= seed << (8 * span);
        __builtin_memcpy(dst, &seed, 8);
        dst += 8;
        n -= 8;
        left -= 8;
        static const uint8_t spans[8] = {0, 8, 8, 9, 8, 10, 12, 14};
        offset = spans[offset];
    }
    if (offset < 8) {
        for (size_t i = 0; i < n; ++i) dst[i] = (dst - offset)[i];
        return;
    }
    if (WILD && n && left >= ((n + 7) & ~(size_t)7)) {
        const uint8_t *end = dst + n;
        do {
            word(dst, dst - offset);
            dst += 8;
        } while (dst < end);
        return;
    }
    while (n >= 16) {
        word(dst, dst - offset);
        dst += 8;
        n -= 8;
    }
    tail(dst, dst - offset, n);
}

static inline int header(State *s) {
    uint32_t value = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        if (s->position == s->size) return 0;
        const uint8_t b = s->input[s->position++];
        if (shift == 28 && b > 15) return 0;
        value |= (uint32_t)(b & 127) << shift;
        if (b < 128) {
            s->declared = value;
            return 1;
        }
    }
    return 0;
}

static inline uint32_t small_le(const uint8_t *p, size_t width) {
    if (width == 4) return read32(p);
    if (width == 2) {
        uint16_t value;
        __builtin_memcpy(&value, p, 2);
        return value;
    }
    if (width == 1) return *p;
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16);
}

static inline int expand_literal(State *s, unsigned tag) {
    size_t length = tag >> 2;
    if (length >= 60) {
        const size_t width = length - 59;
        if (s->size - s->position < width) return 0;
        length = small_le(s->input + s->position, width);
        s->position += width;
    }
    ++length;
    if (length > s->declared - s->produced || length > s->size - s->position) return 0;
    literal(s->output + s->produced, s->input + s->position, length,
            s->size - s->position, s->declared - s->produced);
    s->produced += length;
    s->position += length;
    return 1;
}

#if TABLE
#include "tags.h"
#endif

static inline int expand_copy(State *s, unsigned tag) {
    size_t length, width, offset;
#if TABLE
    const uint32_t fields = tags[tag];
    length = fields & 255;
    width = (fields >> 8) & 7;
    offset = fields >> 16;
#else
    const unsigned kind = tag & 3;
    length = kind == 1 ? 4 + ((tag >> 2) & 7) : 1 + (tag >> 2);
    width = kind == 1 ? 1 : (kind == 2 ? 2 : 4);
    offset = kind == 1 ? (tag & 224) << 3 : 0;
#endif
    if (s->size - s->position < width) return 0;
    offset |= small_le(s->input + s->position, width);
    s->position += width;
    if (!offset || offset > s->produced || length > s->declared - s->produced) return 0;
    backref(s->output + s->produced, offset, length, s->declared - s->produced);
    s->produced += length;
    return 1;
}

static inline void fast_vector(uint8_t *dst, size_t offset, size_t n, size_t produced) {
    const size_t original = offset;
    if (offset < 8) {
        uint64_t seed = 0;
        if (produced >= 8) seed = read64(dst - 8) >> ((8 - offset) * 8);
        else for (size_t i = 0; i < offset; ++i) seed |= (uint64_t)(dst - offset)[i] << (8 * i);
        for (size_t span = offset; span < 8; span *= 2) seed |= seed << (span * 8);
        __builtin_memcpy(dst, &seed, 8);
        if (n <= 8) return;
        static const uint8_t spans[8] = {0, 8, 8, 9, 8, 10, 12, 14};
        word(dst + 8, dst + 8 - spans[offset]);
        if (n <= 16) return;
        static const uint8_t wide[8] = {0, 16, 16, 18, 16, 20, 18, 21};
        offset = wide[original];
        dst += 16;
        n -= 16;
    } else if (offset < 16) {
        word(dst, dst - offset);
        word(dst + 8, dst + 8 - offset);
        if (n <= 16) return;
        dst += 16;
        n -= 16;
        offset *= 2;
    }
    vector(dst, dst - offset);
    if (n <= 16) return;
    vector(dst + 16, dst + 16 - offset);
    if (n <= 32) return;
    vector(dst + 32, dst + 32 - offset);
    if (n > 48) vector(dst + 48, dst + 48 - offset);
}

static inline void fast_copy(uint8_t *dst, size_t offset, size_t n, size_t produced) {
    if (VECTOR) { fast_vector(dst, offset, n, produced); return; }
    if (offset < 8) {
        uint64_t seed = 0;
        if (produced >= 8) seed = read64(dst - 8) >> ((8 - offset) * 8);
        else for (size_t i = 0; i < offset; ++i) seed |= (uint64_t)(dst - offset)[i] << (8 * i);
        for (size_t span = offset; span < 8; span *= 2) seed |= seed << (span * 8);
        __builtin_memcpy(dst, &seed, 8);
        if (n <= 8) return;
        dst += 8;
        n -= 8;
        static const uint8_t spans[8] = {0, 8, 8, 9, 8, 10, 12, 14};
        offset = spans[offset];
    }
    word(dst, dst - offset);
    if (n <= 8) return;
    word(dst + 8, dst + 8 - offset);
    if (n <= 16) return;
    word(dst + 16, dst + 16 - offset);
    word(dst + 24, dst + 24 - offset);
    if (n <= 32) return;
    word(dst + 32, dst + 32 - offset);
    word(dst + 40, dst + 40 - offset);
    word(dst + 48, dst + 48 - offset);
    word(dst + 56, dst + 56 - offset);
}

static inline int fast_tags(State *s) {
    size_t previous_short = 0;
    while (s->size - s->position >= 5 && s->declared - s->produced >= 72) {
        const uint8_t *p = s->input + s->position;
        uint8_t *dst = s->output + s->produced;
        const unsigned tag = *p, kind = tag & 3;
        size_t length = 1 + (tag >> 2), width, offset;
        if (kind == 0) {
            if (length > 60 || s->size - s->position - 1 < ((length + 15) & ~(size_t)15)) break;
            vector(dst, p + 1);
            if (length > 16) vector(dst + 16, p + 17);
            if (length > 32) { vector(dst + 32, p + 33); if (length > 48) vector(dst + 48, p + 49); }
            s->position += length + 1;
            s->produced += length;
            previous_short = 0;
            continue;
        }
#if TABLE
        static const uint32_t masks[5] = {0, 255, 65535, 0, UINT32_MAX};
        const uint32_t fields = tags[tag];
        length = fields & 255;
        width = (fields >> 8) & 7;
        offset = (fields >> 16) | (read32(p + 1) & masks[width]);
#else
        if (kind == 2) { offset = small_le(p + 1, 2); width = 2; }
        else if (kind == 1) { offset = ((tag & 224) << 3) | p[1]; width = 1; length = 4 + ((tag >> 2) & 7); }
        else { offset = read32(p + 1); width = 4; }
#endif
        if (!offset || offset > s->produced) return 0;
        const size_t original = offset;
        if (PERIOD && offset < 8 && offset == previous_short) {
            static const uint8_t spans[8] = {0, 8, 8, 9, 8, 10, 12, 14};
            offset = spans[offset];
        }
        fast_copy(dst, offset, length, s->produced);
        previous_short = original < 8 && length >= 16 ? original : 0;
        s->position += 1 + width;
        s->produced += length;
    }
    return 1;
}

uint64_t ENTRY(uint64_t *context) {
    State s = {(const uint8_t *)(uintptr_t)context[10], context[11], 0,
               (uint8_t *)(uintptr_t)context[12], 0, 0};
    uint64_t status = 1;
    if (!header(&s)) goto finish;
    if (s.declared > context[13]) {
        status = 2;
        goto finish;
    }
    if (PERIOD && s.position < s.size) {
        const unsigned first = s.input[s.position++];
        if ((first & 3) || !expand_literal(&s, first)) goto finish;
    }
    while (s.position < s.size) {
        if (FAST) {
            if (!fast_tags(&s)) goto finish;
            if (s.position == s.size) break;
        }
        const unsigned tag = s.input[s.position++];
        const int valid = (tag & 3) ? expand_copy(&s, tag) : expand_literal(&s, tag);
        if (!valid) goto finish;
    }
    status = s.produced == s.declared ? 0 : 1;
finish:
    context[10] = status;
    context[11] = s.produced;
    context[12] = status == 0 ? s.size : 0;
    return status;
}
