/* MIT, Copyright (c) 2026 Nyx Foundation.
 * raw_probe FILE [trials]: checks every decoder candidate against the proved one on
 * length-prefixed raw blocks and mutations of them, both ends against unmapped pages,
 * then prints the time of each candidate over all blocks. */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef uint64_t Decoder(uint64_t *);
#define CANDIDATES(X) X(nyx_snappy_v1_decompress_block) X(prototype_vector) \
    X(prototype_merged16) X(prototype_merged32) X(prototype_merged64) \
    X(prototype_shuffled16) X(prototype_shuffled32) X(prototype_shuffled64)
#define DECLARE(name) extern Decoder name;
CANDIDATES(DECLARE)
#define ENTRY(name) {#name, name},
static const struct { const char *name; Decoder *call; } candidates[] = {CANDIDATES(ENTRY)};
enum { COUNT = sizeof candidates / sizeof *candidates, SPAN = 1 << 17, PAGE = 4096 };

static uint8_t *guarded(void) {
    uint8_t *base = mmap(0, SPAN + 2 * PAGE, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(base != MAP_FAILED && !mprotect(base + PAGE, SPAN, PROT_READ | PROT_WRITE));
    return base + PAGE;
}

static uint64_t run(Decoder *call, const uint8_t *in, size_t n, uint8_t *out, size_t cap, size_t *produced) {
    uint64_t c[32] = {0};
    c[10] = (uintptr_t)in; c[11] = n; c[12] = (uintptr_t)out; c[13] = cap;
    const uint64_t status = call(c);
    *produced = c[11];
    return status;
}

static void compare(const uint8_t *data, size_t n, uint8_t *in, uint8_t *expected, uint8_t *out) {
    size_t declared = 0, produced, other;
    for (size_t i = 0; i < 5 && i < n; ++i) { declared |= (size_t)(data[i] & 127) << (7 * i); if (data[i] < 128) break; }
    const size_t cap = declared > 65536 ? 65536 : declared;
    for (int end = 0; end < 2; ++end) {
        uint8_t *i = end ? in + SPAN - n : in, *e = end ? expected + SPAN - cap : expected, *o = end ? out + SPAN - cap : out;
        memcpy(i, data, n);
        const uint64_t status = run(candidates[0].call, i, n, e, cap, &produced);
        for (int k = 1; k < COUNT; ++k) {
            memset(o, 0xa5, cap);
            const uint64_t got = run(candidates[k].call, i, n, o, cap, &other);
            if (got != status || other != produced || memcmp(o, e, produced)) {
                fprintf(stderr, "%s differs: status %lu/%lu produced %zu/%zu\n", candidates[k].name, got, status, other, produced);
                exit(1);
            }
        }
    }
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e9 + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc > 1);
    const int trials = argc > 2 ? atoi(argv[2]) : 40;
    FILE *file = fopen(argv[1], "rb");
    assert(file);
    static uint8_t data[1 << 26];
    const size_t total = fread(data, 1, sizeof data, file);
    uint8_t *in = guarded(), *expected = guarded(), *out = guarded(), *bad = malloc(SPAN);
    uint64_t seed = 0x9368c753a1;
    size_t blocks = 0, checks = 0, bytes = 0;
    for (size_t at = 0; at < total; ++blocks) {
        uint32_t n;
        memcpy(&n, data + at, 4);
        at += 4;
        compare(data + at, n, in, expected, out);
        for (int m = 0; m < 400; ++m, ++checks) {
            seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
            /* Short prefixes keep the declared length and end inside the fast path. */
            const size_t size = m % 4 ? n : 5 + (seed >> 40) % (n - 4);
            memcpy(bad, data + at, size);
            for (int flips = m % 3 + (size == n); flips; --flips) {
                seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
                bad[(seed >> 8) % size] = (uint8_t)seed;
            }
            compare(bad, size, in, expected, out);
        }
        at += n;
    }
    fprintf(stderr, "%zu blocks and %zu mutations agree with the proved decoder\n", blocks, checks);
    for (int t = 0; t < trials; ++t)
        for (int slot = 0; slot < COUNT; ++slot) {
            const int k = (slot + t) % COUNT;
            size_t produced;
            bytes = 0;
            const double start = now();
            for (size_t at = 0; at < total;) {
                uint32_t n;
                memcpy(&n, data + at, 4);
                if (run(candidates[k].call, data + at + 4, n, out, 65536, &produced)) abort();
                bytes += produced;
                at += 4 + n;
            }
            printf("%s %.4f\n", candidates[k].name, (now() - start) / bytes);
        }
}
