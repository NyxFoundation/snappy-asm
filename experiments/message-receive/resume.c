/* MIT, Copyright (c) 2026 Nyx Foundation.
 * Unproved resumable receive: one length-prefixed, framed message, one step a call.
 *
 * Every call gets exactly the `need` input bytes the previous one asked for, consumes
 * all of them, and returns. It never calls out, blocks or allocates, and keeps no
 * pointer, so a step is an ordinary procedure over the memory it is given. */
#include <emmintrin.h>
#include <stddef.h>
#include <stdint.h>

enum { DONE, NEED_INPUT, NEED_OUTPUT, REJECTED };
enum { LENGTH, HEADER, BODY, DATA };
enum { MAX_BODY = 76490, MAX_BLOCK = 65536 };

typedef struct {
    /* Carried from call to call. */
    uint64_t phase, cap, declared, index, produced, total, kind, need;
    /* Set by the caller for this call only. */
    const uint8_t *input;
    uint64_t input_size;
    uint8_t *output;
    uint64_t capacity;
    /* Scratch for the block decoder. */
    uint64_t decoder[32];
} Step;
_Static_assert(offsetof(Step, input) == 64 && offsetof(Step, decoder) == 96, "Rust Step layout");
_Static_assert(sizeof(Step) == 352, "Rust Step size");

#ifndef DECODER
#define DECODER prototype_merged32
#endif
extern uint64_t DECODER(uint64_t *);
extern uint32_t prototype_clmul_8_table(uint8_t *, const uint8_t *, size_t);
extern uint32_t prototype_clmul_copy(uint8_t *, const uint8_t *, size_t);

#ifndef STEP
#define STEP prototype_receive_step
#endif
#ifdef PROVED_CRC
/* The proved entries, through their context. */
extern uint64_t nyx_snappy_v1_masked_crc32c_clmul(uint64_t *);
extern uint64_t nyx_snappy_v1_copy_crc32c_clmul(uint64_t *);
#ifdef TAIL_CRC
extern uint64_t tail_masked_crc32c_clmul(uint64_t *);
extern uint64_t tail_copy_crc32c_clmul(uint64_t *);
#define nyx_snappy_v1_masked_crc32c_clmul tail_masked_crc32c_clmul
#define nyx_snappy_v1_copy_crc32c_clmul tail_copy_crc32c_clmul
#endif
static uint32_t checksum(uint64_t *context, uint8_t *out, const uint8_t *p, size_t n) {
    context[10] = (uintptr_t)p;
    context[11] = n;
    context[12] = (uintptr_t)out;
    if (out) nyx_snappy_v1_copy_crc32c_clmul(context);
    else nyx_snappy_v1_masked_crc32c_clmul(context);
    return (uint32_t)context[11];
}
#elif defined FOLD_ONLY
extern uint32_t prototype_fold_only(uint8_t *, const uint8_t *, size_t);
extern uint32_t prototype_fold_only_copy(uint8_t *, const uint8_t *, size_t);
static uint32_t checksum(uint64_t *context, uint8_t *out, const uint8_t *p, size_t n) {
    (void)context;
    return out ? prototype_fold_only_copy(out, p, n) : prototype_fold_only(0, p, n);
}
#else
static uint32_t checksum(uint64_t *context, uint8_t *out, const uint8_t *p, size_t n) {
    (void)context;
    return out ? prototype_clmul_copy(out, p, n) : prototype_clmul_8_table(0, p, n);
}
#endif

static uint32_t le32(const uint8_t *p) {
    uint32_t n;
    __builtin_memcpy(&n, p, 4);
    return n;
}

static uint64_t want(Step *s, uint64_t phase, uint64_t need) {
    s->phase = phase;
    s->need = need;
    return NEED_INPUT;
}

static int block_length(const uint8_t *p, size_t n, uint64_t *out) {
    uint32_t result = 0;
    for (unsigned i = 0; i != 5; ++i) {
        if (i == n || (i == 4 && p[i] > 15)) return 0;
        result |= (uint32_t)(p[i] & 127) << (7 * i);
        if (p[i] < 128) { *out = result; return 1; }
    }
    return 0;
}

/* After a frame: the message ends with the frame that completes its declared length. */
static uint64_t next(Step *s) {
    return s->produced == s->declared ? DONE : want(s, HEADER, 4);
}

static uint64_t length(Step *s) {
    const uint64_t byte = *s->input;
    if (s->index == 9 && byte > 1) return REJECTED;
    s->declared |= (byte & 127) << (7 * s->index);
    if (byte >= 128) {
        ++s->index;
        return want(s, LENGTH, 1);
    }
    if (s->declared > s->cap) return REJECTED;
    return want(s, HEADER, 4);
}

static uint64_t header(Step *s) {
    const uint64_t word = le32(s->input), kind = word & 255, size = word >> 8;
    if (s->total == 0 && kind != 255) return REJECTED;
    if (size > MAX_BODY || s->total + 4 + size > s->declared + s->declared / 6 + 1024) return REJECTED;
    if (kind <= 1 ? size < 4 : kind < 128 || (kind == 255 && size != 6)) return REJECTED;
    s->total += 4 + size;
    s->kind = kind;
#ifdef PIECE
    /* An uncompressed frame shows its size here. Its checksum comes first, then its bytes in
     * pieces that go straight to the output. `kind` keeps the size in its upper half. */
    if (kind == 1) {
        if (size - 4 > MAX_BLOCK || size - 4 > s->declared - s->produced) return REJECTED;
        s->kind = 1 | (size - 4) << 32;
        return want(s, BODY, 4);
    }
#endif
    return size ? want(s, BODY, size) : next(s);
}

#ifdef PIECE
extern uint32_t prototype_fold_only_piece(uint8_t *restrict, const uint8_t *, size_t, uint32_t);

/* While an uncompressed frame arrives, `index` holds the register and the expected checksum,
 * and `kind` the bytes done and the size. The bytes stay beyond `produced` until the end. */
static uint64_t piece(Step *s, uint64_t done, uint64_t count) {
    if (done == count) {
        const uint32_t crc = ~(uint32_t)s->index;
        if (((crc >> 15) | (crc << 17)) + UINT32_C(0xa282ead8) != (uint32_t)(s->index >> 32)) return REJECTED;
        s->produced += count;
        return next(s);
    }
    s->kind = done | count << 32;
    return want(s, DATA, count - done < PIECE ? count - done : PIECE);
}

static uint64_t data(Step *s) {
    const uint64_t done = (uint32_t)s->kind, count = s->kind >> 32;
    const uint32_t crc = prototype_fold_only_piece(s->output + s->produced + done, s->input, s->input_size, (uint32_t)s->index);
    s->index = (s->index >> 32 << 32) | crc;
    return piece(s, done + s->input_size, count);
}

static uint64_t start(Step *s) {
    const uint64_t count = s->kind >> 32;
    if (count > s->capacity - s->produced) {
        s->need = s->produced + count;
        return NEED_OUTPUT;
    }
    s->index = (uint64_t)le32(s->input) << 32 | UINT32_MAX;
    return piece(s, 0, count);
}
#endif

static uint64_t body(Step *s) {
#ifdef PIECE
    if ((uint32_t)s->kind == 1) return start(s);
#endif
    const uint8_t *input = s->input;
    if (s->kind == 255 && (le32(input) != UINT32_C(0x50614e73) || input[4] != 'p' || input[5] != 'Y'))
        return REJECTED;
    if (s->kind > 1) return next(s);
    const uint32_t expected = le32(input);
    uint64_t size = s->input_size - 4, count = size;
    input += 4;
    if (s->kind == 0 && !block_length(input, size, &count)) return REJECTED;
    if (count > MAX_BLOCK || count > s->declared - s->produced) return REJECTED;
    if (count > s->capacity - s->produced) {
        /* The same body comes again once the output has room for `need` bytes. */
        s->need = s->produced + count;
        return NEED_OUTPUT;
    }
    uint8_t *target = s->output + s->produced;
    uint32_t actual;
    if (s->kind == 0) {
        s->decoder[10] = (uintptr_t)input;
        s->decoder[11] = size;
        s->decoder[12] = (uintptr_t)target;
        s->decoder[13] = count;
        if (DECODER(s->decoder) != 0) return REJECTED;
        actual = checksum(s->decoder, 0, target, count);
    } else actual = checksum(s->decoder, target, input, count);
    if (actual != expected) return REJECTED;
    s->produced += count;
    return next(s);
}

uint64_t STEP(Step *s) {
    if (s->phase == LENGTH) return length(s);
    if (s->phase == HEADER) return header(s);
#ifdef PIECE
    if (s->phase == DATA) return data(s);
#endif
    return body(s);
}
