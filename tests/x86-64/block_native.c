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
        for (size_t i = produced; i < capacity; ++i) assert(out.data[i] == 0xaa);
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
    puts("Block native guard pages, readonly input, exact error tails and SysV checks passed");
    return 0;
}
