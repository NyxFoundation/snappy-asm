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

static void initialize(nyx_snappy_context *ctx) {
    for (size_t i = 0; i < 32; ++i)
        ctx->words[i] = UINT64_C(0x123456789abcdef0) ^ i;
}

static void preserved(const nyx_snappy_context *ctx) {
    for (size_t i = 0; i < 32; ++i)
        if (i < 10 || i > 12)
            assert(ctx->words[i] == (UINT64_C(0x123456789abcdef0) ^ i));
}

static void write_case(nyx_snappy_context *ctx, uint8_t *out, uint64_t value) {
    initialize(ctx);
    memset(out, 0xa5, 3);
    ctx->words[10] = value;
    ctx->words[11] = (uintptr_t)out;
    const uint64_t expected = value >= (UINT64_C(1) << 24);
    assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_write_u24_le) == expected);
    assert(ctx->words[10] == expected && ctx->words[12] == 0);
    assert(ctx->words[11] == (expected ? 0 : 3));
    for (size_t i = 0; i < 3; ++i)
        assert(out[i] == (expected ? 0xa5 : (uint8_t)(value >> (8 * i))));
    preserved(ctx);
}

static void read_case(nyx_snappy_context *ctx, const uint8_t *in) {
    const uint64_t expected = in[0] | ((uint64_t)in[1] << 8) | ((uint64_t)in[2] << 16);
    initialize(ctx);
    ctx->words[10] = (uintptr_t)in;
    assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_read_u24_le) == 0);
    assert(ctx->words[10] == 0 && ctx->words[11] == expected && ctx->words[12] == 3);
    preserved(ctx);
}

static uint32_t reference_crc(const uint8_t *in, size_t len) {
    uint32_t crc = UINT32_MAX;
    for (size_t i = 0; i < len; ++i) {
        crc ^= in[i];
        for (unsigned bit = 0; bit < 8; ++bit)
            crc = (crc >> 1) ^ ((crc & 1) ? UINT32_C(0x82f63b78) : 0);
    }
    crc ^= UINT32_MAX;
    return ((crc >> 15) | (crc << 17)) + UINT32_C(0xa282ead8);
}

static void crc_case(nyx_snappy_context *ctx, const uint8_t *in, size_t len) {
    const uint32_t expected = reference_crc(in, len);
    initialize(ctx);
    ctx->words[10] = (uintptr_t)in;
    ctx->words[11] = len;
    assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_masked_crc32c) == 0);
    assert(ctx->words[10] == 0 && ctx->words[11] == expected && ctx->words[12] == len);
    preserved(ctx);
}

static void fold_case(nyx_snappy_context *ctx, const uint8_t *in, size_t len) {
    const uint32_t expected = reference_crc(in, len);
    initialize(ctx);
    ctx->words[10] = (uintptr_t)in;
    ctx->words[11] = len;
    assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_masked_crc32c_clmul) == 0);
    assert(ctx->words[10] == 0 && ctx->words[11] == expected && ctx->words[12] == len);
    preserved(ctx);
}

static void copy_case(nyx_snappy_context *ctx, const uint8_t *in, uint8_t *out, size_t len) {
    const uint32_t expected = reference_crc(in, len);
    initialize(ctx);
    if (len) memset(out, 0x3c, len);
    ctx->words[10] = (uintptr_t)in;
    ctx->words[11] = len;
    ctx->words[12] = (uintptr_t)out;
    assert(nyx_snappy_test_abi(ctx, nyx_snappy_v1_copy_crc32c_clmul) == 0);
    assert(ctx->words[10] == 0 && ctx->words[11] == expected && ctx->words[12] == len);
    if (len) assert(memcmp(in, out, len) == 0);
    preserved(ctx);
}

struct guarded { uint8_t *mapping, *data; size_t size, page; };

static struct guarded guarded(size_t size, int end) {
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    assert(size <= page);
    uint8_t *mapping = mmap(NULL, page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(mapping != MAP_FAILED);
    assert(mprotect(mapping + page, page, PROT_READ | PROT_WRITE) == 0);
    return (struct guarded){mapping, mapping + page + (end ? page - size : 0), page * 3, page};
}

static void release(struct guarded buf) { assert(munmap(buf.mapping, buf.size) == 0); }

/* Every length around the block, lane and tail boundaries, each buffer against an
 * inaccessible page on either side. */
static size_t fold_tests(void) {
    size_t count = 0;
    uint64_t random = UINT64_C(0x9e3779b97f4a7c15);
    nyx_snappy_context ctx;
    for (size_t len = 0; len <= 4096; len += len < 420 ? 1 : 613)
        for (int ends = 0; ends < 4; ++ends) {
            struct guarded in = guarded(len, ends & 1), out = guarded(len, ends >> 1);
            for (size_t i = 0; i < len; ++i) {
                random ^= random << 13; random ^= random >> 7; random ^= random << 17;
                in.data[i] = (uint8_t)random;
            }
            assert(mprotect(in.mapping + in.page, in.page, PROT_READ) == 0);
            fold_case(&ctx, in.data, len);
            copy_case(&ctx, in.data, out.data, len);
            release(in);
            release(out);
            count += 2;
        }
    fold_case(&ctx, NULL, 0);
    copy_case(&ctx, NULL, NULL, 0);
    return count + 2;
}

static size_t guard_tests(void) {
    const size_t lengths[] = {0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 63, 64, 255, 256, 1024, 4096};
    size_t count = 0;
    for (int cend = 0; cend < 2; ++cend) {
        struct guarded context = guarded(256, cend);
        nyx_snappy_context *ctx = (void *)context.data;
        for (int bend = 0; bend < 2; ++bend) {
            struct guarded out = guarded(3, bend);
            write_case(ctx, out.data, 0xffffff);
            write_case(ctx, out.data, UINT64_MAX);
            assert(mprotect(out.mapping + out.page, out.page, PROT_READ) == 0);
            read_case(ctx, out.data);
            release(out);
            count += 3;
            for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
                struct guarded in = guarded(lengths[i], bend);
                memset(in.data, 0xed, lengths[i]);
                assert(mprotect(in.mapping + in.page, in.page, PROT_READ) == 0);
                crc_case(ctx, in.data, lengths[i]);
                release(in);
                ++count;
            }
        }
        crc_case(ctx, NULL, 0);
        release(context);
        ++count;
    }
    return count;
}

static void u24_exhaustive(void) {
    nyx_snappy_context ctx;
    uint8_t out[5] = {0x53, 0, 0, 0, 0xa7};
    initialize(&ctx);
    for (uint64_t value = 0; value < (UINT64_C(1) << 24); ++value) {
        ctx.words[10] = value;
        ctx.words[11] = (uintptr_t)(out + 1);
        assert(nyx_snappy_v1_write_u24_le(&ctx) == 0);
        assert(ctx.words[10] == 0 && ctx.words[11] == 3 && ctx.words[12] == 0);
        assert(out[0] == 0x53 && out[4] == 0xa7);
        for (unsigned i = 0; i < 3; ++i) assert(out[1 + i] == (uint8_t)(value >> (8 * i)));
        ctx.words[10] = (uintptr_t)(out + 1);
        assert(nyx_snappy_v1_read_u24_le(&ctx) == 0);
        assert(ctx.words[10] == 0 && ctx.words[11] == value && ctx.words[12] == 3);
    }
    preserved(&ctx);
}

static void u64_rejection(void) {
    nyx_snappy_context ctx;
    uint8_t out[5] = {0x53, 0, 0, 0, 0xa7};
    uint64_t random = UINT64_C(0x4d595df4d0f33173);
    for (unsigned bit = 0; bit < 64; ++bit)
        for (int d = -1; d <= 1; ++d)
            write_case(&ctx, out + 1, (UINT64_C(1) << bit) + (uint64_t)d);
    for (unsigned i = 0; i < 10000; ++i) {
        random ^= random << 13; random ^= random >> 7; random ^= random << 17;
        write_case(&ctx, out + 1, random >> (i % 64));
        assert(out[0] == 0x53 && out[4] == 0xa7);
    }
}

int main(int argc, char **argv) {
    (void)argv;
    assert(__builtin_cpu_supports("pclmul"));
    const size_t guards = guard_tests() + fold_tests();
    u64_rejection();
    if (argc == 1) u24_exhaustive();
    printf("Native checks: %zu guard/ABI cases, 10192 u64 cases%s\n", guards,
           argc == 1 ? ", all 16777216 u24 encodings and decodings" : "");
    return 0;
}
