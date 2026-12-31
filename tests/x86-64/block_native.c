#define _GNU_SOURCE
#include "nyx_snappy.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef uint64_t (*leaf)(nyx_snappy_context *);
extern uint64_t nyx_snappy_test_abi(nyx_snappy_context *, leaf);
struct guarded { uint8_t *mapping, *data; size_t size, writable; };

static struct guarded guarded(size_t size, int end) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    const size_t writable = ((size + page - 1) / page + 1) * page;
    uint8_t *mapping = mmap(NULL, writable + page * 2, PROT_NONE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(mapping != MAP_FAILED);
    assert(mprotect(mapping + page, writable, PROT_READ | PROT_WRITE) == 0);
    return (struct guarded){mapping, mapping + page + (end ? writable - size : 0),
                            writable + page * 2, writable};
}

static void readonly(struct guarded buffer) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    assert(mprotect(buffer.mapping + page, buffer.writable, PROT_READ) == 0);
}

static void release(struct guarded buffer) { assert(munmap(buffer.mapping, buffer.size) == 0); }

static void initialize(nyx_snappy_context *ctx, const uint8_t *in, size_t size,
                       uint8_t *out, size_t capacity) {
    for (size_t i = 0; i < 32; ++i) ctx->words[i] = UINT64_C(0x123456789abcdef0) ^ i;
    ctx->words[10] = (uintptr_t)in;
    ctx->words[11] = size;
    ctx->words[12] = (uintptr_t)out;
    ctx->words[13] = capacity;
}

static void preserved(const nyx_snappy_context *ctx, size_t capacity) {
    for (size_t i = 0; i < 32; ++i) {
        if (i >= 10 && i <= 12) continue;
        assert(ctx->words[i] == (i == 13 ? capacity : (UINT64_C(0x123456789abcdef0) ^ i)));
    }
}

/* Where the unchanged part of the output starts: at the declared length once the header and
 * the capacity are accepted, and at the front otherwise. */
static size_t writable(const uint8_t *data, size_t size, size_t capacity) {
    uint64_t value = 0;
    for (size_t i = 0; i < 5 && i < size; ++i) {
        value |= (uint64_t)(data[i] & 127) << (7 * i);
        if (data[i] < 128) return value > UINT32_MAX || value > capacity ? 0 : (size_t)value;
    }
    return 0;
}

static void block_case(const uint8_t *data, size_t size, size_t capacity,
                       uint64_t status, const uint8_t *expected, size_t produced) {
    for (unsigned placement = 0; placement < 8; ++placement) {
        struct guarded c = guarded(256, placement & 1);
        struct guarded in = guarded(size, (placement >> 1) & 1);
        struct guarded out = guarded(capacity, (placement >> 2) & 1);
        if (size) memcpy(in.data, data, size);
        if (capacity) memset(out.data, 0xaa, capacity);
        readonly(in);
        nyx_snappy_context *ctx = (void *)c.data;
        initialize(ctx, in.data, size, out.data, capacity);
        assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_decompress_block) == status);
        assert(ctx->words[10] == status && ctx->words[11] == produced);
        assert(ctx->words[12] == (status == 0 ? size : 0));
        preserved(ctx, capacity);
        if (produced) assert(memcmp(out.data, expected, produced) == 0);
        if (status == 0) assert(writable(data, size, capacity) == produced);
        for (size_t i = writable(data, size, capacity); i < capacity; ++i) assert(out.data[i] == 0xaa);
        release(out); release(in); release(c);
    }
}

static size_t varint(uint8_t *out, uint32_t value) {
    size_t count = 0;
    while (value >= 128) { out[count++] = (value & 127) | 128; value >>= 7; }
    out[count++] = (uint8_t)value;
    return count;
}

static size_t literal(uint8_t *out, const uint8_t *bytes, size_t count) {
    assert(count > 0 && count <= 65536);
    size_t pos = 0;
    if (count <= 60) out[pos++] = (uint8_t)((count - 1) << 2);
    else {
        out[pos++] = 244;
        out[pos++] = (uint8_t)(count - 1);
        out[pos++] = (uint8_t)((count - 1) >> 8);
    }
    memcpy(out + pos, bytes, count);
    return pos + count;
}

static void literal_tests(void) {
    const size_t lengths[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
                             31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256,
                             511, 512, 513, 1024, 4096, 65536};
    uint8_t *data = malloc(65550), *expected = malloc(65536);
    assert(data && expected);
    for (size_t i = 0; i < 65536; ++i) expected[i] = (uint8_t)i;
    for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
        const size_t count = lengths[i];
        size_t size = varint(data, (uint32_t)count);
        if (count) size += literal(data + size, expected, count);
        block_case(data, size, count, 0, expected, count);
        if (count) block_case(data, size - 1, count, 1, NULL, 0);
        if (count) block_case(data, size, count - 1, 2, NULL, 0);
    }
    free(expected); free(data);
}

static void copy_tests(void) {
    const size_t offsets[] = {1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64};
    uint8_t data[256], expected[256];
    for (size_t i = 0; i < sizeof(offsets) / sizeof(*offsets); ++i) {
        const size_t offset = offsets[i];
        for (size_t count = 1; count <= 64; ++count) {
            for (size_t j = 0; j < offset + count; ++j) expected[j] = (uint8_t)(j % offset);
            size_t size = varint(data, (uint32_t)(offset + count));
            size += literal(data + size, expected, offset);
            data[size++] = (uint8_t)(((count - 1) << 2) | 2);
            data[size++] = (uint8_t)offset;
            data[size++] = 0;
            block_case(data, size, offset + count, 0, expected, offset + count);
            data[size] = 0;
            block_case(data, size + 1, offset + count, 1, expected, offset + count);
        }
    }
    const uint8_t bad[] = {5, 0, 65, 1, 0};
    const uint8_t prefix[] = {65};
    block_case(bad, sizeof(bad), 8, 1, prefix, 1);
}

enum { TAGS = 160 };
struct block { uint8_t data[1 << 16], output[1 << 16]; size_t size, produced, ends[TAGS + 1], outputs[TAGS + 1]; };

static uint32_t next(uint32_t *seed) {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    return *seed;
}

/* Many tags of every kind, so that most of them are far from both ends of the block. */
static void mix(struct block *block, uint32_t seed) {
    static uint8_t body[1 << 16];
    size_t size = 0, produced = 0;
    block->outputs[0] = 0;
    for (size_t tag = 0; tag < TAGS; ++tag) {
        block->ends[tag] = size;
        const uint32_t pick = next(&seed) % 8, bits = next(&seed);
        if (tag == 0 || pick < 3) {
            size_t count = 1 + bits % 60;
            if (pick == 1) {
                count = 1 + bits % 256;
                body[size++] = 240;
                body[size++] = (uint8_t)(count - 1);
            } else if (pick == 2) {
                count = 1 + bits % 700;
                body[size++] = 244;
                body[size++] = (uint8_t)(count - 1);
                body[size++] = (uint8_t)((count - 1) >> 8);
            } else body[size++] = (uint8_t)((count - 1) << 2);
            for (size_t i = 0; i < count; ++i) body[size++] = block->output[produced++] = (uint8_t)next(&seed);
        } else {
            const size_t near = 1 + bits % 20, far = 1 + bits % 2047;
            size_t offset = pick == 3 ? 1 : pick < 6 ? near : far, count = 1 + next(&seed) % 64;
            if (offset > produced) offset = 1 + offset % produced;
            if (pick & 1) {
                count = 4 + count % 8;
                body[size++] = (uint8_t)(1 | (count - 4) << 2 | (offset >> 8) << 5);
                body[size++] = (uint8_t)offset;
            } else {
                const unsigned width = pick == 6 && bits >> 31 ? 4 : 2;
                body[size++] = (uint8_t)((count - 1) << 2 | (width == 4 ? 3 : 2));
                for (unsigned i = 0; i < width; ++i) body[size++] = (uint8_t)(i < 2 ? offset >> (8 * i) : 0);
            }
            for (size_t i = 0; i < count; ++i, ++produced) block->output[produced] = block->output[produced - offset];
        }
        block->outputs[tag + 1] = produced;
    }
    block->ends[TAGS] = size;
    const size_t header = varint(block->data, (uint32_t)produced);
    memcpy(block->data + header, body, size);
    for (size_t tag = 0; tag <= TAGS; ++tag) block->ends[tag] += header;
    block->size = header + size;
    block->produced = produced;
}

static void mixed_tests(void) {
    static struct block block;
    for (uint32_t seed = 1; seed <= 40; ++seed) {
        mix(&block, seed * UINT32_C(2654435761));
        block_case(block.data, block.size, block.produced, 0, block.output, block.produced);
        block_case(block.data, block.size, block.produced + 9, 0, block.output, block.produced);
        block_case(block.data, block.size, block.produced - 1, 2, NULL, 0);
        /* Cut inside and between tags: the completed ones stay. */
        for (size_t cut = 0; cut < 24; ++cut) {
            const size_t size = block.ends[0] + (block.size - block.ends[0]) * cut / 24 + cut % 3;
            size_t tag = 0;
            while (tag < TAGS && block.ends[tag + 1] <= size) ++tag;
            block_case(block.data, size, block.produced + cut % 2, 1, block.output, block.outputs[tag]);
        }
        /* A copy from before the output, in the middle. */
        const size_t tag = TAGS / 2, at = block.ends[tag];
        block.data[at] = 254;
        block.data[at + 1] = block.data[at + 2] = 255;
        block_case(block.data, block.size, block.produced, 1, block.output, block.outputs[tag]);
    }
}

/* A literal, then `copies` copies of `count` bytes. Short copies leave much input with little
 * output room, long ones the reverse, so each guard of the fast path is the one that stops it. */
static void edge_tests(void) {
    static uint8_t data[1024], expected[8192];
    const size_t literals[] = {20, 60, 100, 130, 200, 256}, counts[] = {1, 2, 5, 33, 64};
    for (size_t i = 0; i < 6; ++i) for (size_t j = 0; j < 5; ++j) for (size_t copies = 4; copies <= 100; copies += 8) {
        const size_t first = 16, count = literals[i], total = first + count + copies * counts[j];
        size_t size = varint(data, (uint32_t)total), produced = 0;
        for (size_t k = 0; k < first + count; ++k) expected[k] = (uint8_t)(k * 7);
        size += literal(data + size, expected, first);
        if (count > 60) {
            data[size++] = 240;
            data[size++] = (uint8_t)(count - 1);
        } else data[size++] = (uint8_t)((count - 1) << 2);
        memcpy(data + size, expected + first, count);
        size += count;
        for (produced = first + count; produced < total; ++produced) expected[produced] = expected[produced - 17];
        for (size_t k = 0; k < copies; ++k) {
            data[size++] = (uint8_t)((counts[j] - 1) << 2 | 2);
            data[size++] = 17;
            data[size++] = 0;
        }
        block_case(data, size, total, 0, expected, total);
    }
}

/* Every distance from the end at which a copy or literal of the fast path would still write
 * past it: the output beyond the declared length, or the input beyond its last byte. Other tags
 * and, for the output, bytes after the block keep the opposite end far away. */
static void distance_tests(void) {
    static uint8_t data[4096], expected[4096];
    for (size_t left = 33; left <= 300; left += left < 80 ? 1 : 7) for (size_t shape = 0; shape < 8; ++shape) {
        static const size_t literals[] = {61, 100, 129, 200, 256};
        const size_t copy = shape < 3 ? 33 + shape * 15 : 0, count = copy ? copy : literals[shape - 3];
        if (count > left) continue;
        const size_t first = 40, total = first + left;
        size_t size = varint(data, (uint32_t)total), produced = first;
        for (size_t k = 0; k < first; ++k) expected[k] = (uint8_t)(k * 5);
        size += literal(data + size, expected, first);
        if (copy) {
            data[size++] = (uint8_t)((count - 1) << 2 | 2);
            data[size++] = 17;
            data[size++] = 0;
        } else {
            data[size++] = 240;
            data[size++] = (uint8_t)(count - 1);
        }
        for (size_t k = 0; k < count; ++k, ++produced) {
            expected[produced] = copy ? expected[produced - 17] : (uint8_t)(k * 3);
            if (!copy) data[size++] = expected[produced];
        }
        while (produced < total) {
            data[size++] = 2;
            data[size++] = 17;
            data[size++] = 0;
            expected[produced] = expected[produced - 17];
            ++produced;
        }
        block_case(data, size, total, 0, expected, total);
        memset(data + size, 0, 320);
        block_case(data, size + 320, total, 1, expected, total);
    }
    for (size_t count = 33; count <= 256; ++count) for (size_t after = 0; after <= 8; ++after) {
        if (count == 61) count = 129;
        const size_t first = 40, total = first + count + 64 * after;
        size_t size = varint(data, (uint32_t)total), produced = first + count;
        for (size_t k = 0; k < produced; ++k) expected[k] = (uint8_t)(k * 5);
        size += literal(data + size, expected, first);
        if (count <= 60) size += literal(data + size, expected + first, count);
        else {
            data[size++] = 240;
            data[size++] = (uint8_t)(count - 1);
            memcpy(data + size, expected + first, count);
            size += count;
        }
        for (; produced < total; ++produced) expected[produced] = expected[produced - 17];
        for (size_t k = 0; k < after; ++k) {
            data[size++] = 63 << 2 | 2;
            data[size++] = 17;
            data[size++] = 0;
        }
        block_case(data, size, total, 0, expected, total);
    }
}

static void header_case(const uint8_t *bytes, size_t size, uint64_t status,
                        uint64_t value, uint64_t consumed) {
    for (unsigned placement = 0; placement < 4; ++placement) {
        struct guarded c = guarded(256, placement & 1), in = guarded(size, placement >> 1);
        if (size) memcpy(in.data, bytes, size);
        readonly(in);
        nyx_snappy_context *ctx = (void *)c.data;
        initialize(ctx, in.data, size, NULL, 0);
        assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_block_length) == status);
        assert(ctx->words[10] == status && ctx->words[11] == value && ctx->words[12] == consumed);
        preserved(ctx, 0);
        release(in); release(c);
    }
}

static void header_tests(void) {
    uint8_t bytes[8];
    for (unsigned bit = 0; bit < 32; ++bit) {
        for (int delta = -1; delta <= 1; ++delta) {
            const uint32_t value = (UINT32_C(1) << bit) + (uint32_t)delta;
            const size_t size = varint(bytes, value);
            header_case(bytes, size, 0, value, size);
            header_case(bytes, size - 1, 1, 0, 0);
        }
    }
    const uint8_t overflow[] = {128, 128, 128, 128, 16};
    const uint8_t nonminimal[] = {128, 128, 128, 128, 0};
    header_case(overflow, sizeof(overflow), 1, 0, 0);
    header_case(nonminimal, sizeof(nonminimal), 0, 0, 5);
    nyx_snappy_context ctx;
    initialize(&ctx, NULL, 0, NULL, 0);
    assert(nyx_snappy_test_abi(&ctx, nyx_snappy_v1_block_length) == 1);
    initialize(&ctx, NULL, 0, NULL, 0);
    assert(nyx_snappy_test_abi(&ctx, nyx_snappy_v1_decompress_block) == 1);
}

int main(void) {
    header_tests();
    literal_tests();
    copy_tests();
    mixed_tests();
    edge_tests();
    distance_tests();
    puts("Block native guard pages, readonly input, unchanged bytes past the declared length and SysV checks passed");
    return 0;
}
