/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved receive experiment. One Rust-to-native entry, with Rust callbacks for
 * ready input and allocation. Not a resumable asynchronous implementation. */
#include <emmintrin.h>
#include <stddef.h>
#include <stdint.h>

typedef const uint8_t *(*Read)(void *, size_t);
typedef uint8_t *(*Extend)(void *, size_t, size_t);
typedef struct {
    void *opaque;
    Read read;
    Extend extend;
    size_t cap, produced;
    uint32_t digest;
    uint32_t context_bytes, hardware;
    uint64_t decoder[32];
} Message;
_Static_assert(sizeof(Message) == 312, "Rust Message layout");
_Static_assert(offsetof(Message, decoder) == 56, "Rust decoder context offset");

extern uint64_t prototype_vector(uint64_t *);
extern uint32_t prototype_crc_32(const uint8_t *, size_t);
extern uint32_t prototype_crc_parallel(const uint8_t *, size_t);

static uint32_t le32(const uint8_t *p) {
    uint32_t n;
    __builtin_memcpy(&n, p, 4);
    return n;
}

static int length(Message *m, uint64_t *result) {
    *result = 0;
    for (unsigned i = 0; i != 10; ++i) {
        const uint8_t *p = m->read(m->opaque, 1);
        if (!p || (i == 9 && *p > 1)) return 0;
        *result |= (uint64_t)(*p & 127) << (7 * i);
        if (*p < 128) return 1;
    }
    return 0;
}

static int block_length(const uint8_t *p, size_t n, size_t *out) {
    uint32_t result = 0;
    for (unsigned i = 0; i != 5; ++i) {
        if (i == n || (i == 4 && p[i] > 15)) return 0;
        result |= (uint32_t)(p[i] & 127) << (7 * i);
        if (p[i] < 128) { *out = result; return 1; }
    }
    return 0;
}

/* Not `rep movsb`: on Zen 4 it takes about 20 us instead of 1 us for 64 KiB when the
 * destination is a few bytes past the source modulo 4096, which a Vec body behind its
 * four CRC bytes often is. */
static void copy(uint8_t *out, const uint8_t *input, size_t size) {
    size_t i = 0;
    for (; size - i >= 64; i += 64)
        for (size_t lane = 0; lane != 64; lane += 16)
            _mm_storeu_si128((__m128i *)(out + i + lane), _mm_loadu_si128((const __m128i *)(input + i + lane)));
    for (; size - i >= 16; i += 16)
        _mm_storeu_si128((__m128i *)(out + i), _mm_loadu_si128((const __m128i *)(input + i)));
    for (; i != size; ++i) out[i] = input[i];
}

static int data(Message *m, unsigned kind, const uint8_t *body, size_t size, size_t declared) {
    if (size < 4) return 0;
    const uint32_t expected = le32(body);
    const uint8_t *input = body + 4;
    const size_t input_size = size - 4;
    size_t count = input_size;
    if (kind == 0 && !block_length(input, input_size, &count)) return 0;
    if (count > 65536 || count > declared - m->produced) return 0;
    uint8_t *target = m->extend(m->opaque, count, declared);
    if (!target) return 0;
    if (kind == 0) {
        m->decoder[10] = (uintptr_t)input;
        m->decoder[11] = input_size;
        m->decoder[12] = (uintptr_t)target;
        m->decoder[13] = count;
        if (prototype_vector(m->decoder) != 0) return 0;
    } else copy(target, input, count);
    const uint32_t actual = m->hardware ? prototype_crc_parallel(target, count)
                                        : prototype_crc_32(target, count);
    if (actual != expected) return 0;
    m->produced += count;
    return 1;
}

uint64_t prototype_message_receive(Message *m) {
    const uint8_t *prefix = m->read(m->opaque, 1 + m->context_bytes);
    if (!prefix || *prefix != 0) return 1;
    m->digest = m->context_bytes ? le32(prefix + 1) : 0;
    uint64_t declared;
    if (!length(m, &declared) || declared > m->cap) return 1;
    const size_t compressed_cap = declared + declared / 6 + 1024;
    size_t total = 0;
    unsigned first = 1;
    m->produced = 0;
    while (first || m->produced < declared) {
        const uint8_t *header = m->read(m->opaque, 4);
        if (!header) return 1;
        const unsigned kind = header[0];
        const size_t size = (size_t)header[1] | ((size_t)header[2] << 8) | ((size_t)header[3] << 16);
        if ((first && kind != 255) || size > 76490 || total + 4 + size > compressed_cap) return 1;
        if ((kind > 1 && kind < 128) || (kind == 255 && size != 6)) return 1;
        total += 4 + size;
        const uint8_t *body = m->read(m->opaque, size);
        if (!body) return 1;
        if (kind == 255) {
            if (le32(body) != UINT32_C(0x50614e73) || body[4] != 'p' || body[5] != 'Y') return 1;
        } else if (kind <= 1 && !data(m, kind, body, size, declared)) return 1;
        first = 0;
    }
    return 0;
}
