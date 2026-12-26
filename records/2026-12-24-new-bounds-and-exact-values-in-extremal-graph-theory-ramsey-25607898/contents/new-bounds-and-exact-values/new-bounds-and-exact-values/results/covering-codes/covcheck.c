/*
 * covcheck.c -- exhaustive check of the covering radius of a binary code.
 *
 *   usage:  covcheck FILE N M R
 *
 * FILE holds the codewords, one binary string of length N per line.
 * If FILE ends in ".yml", only the lines of its "data: |" block are read
 * (the witness block of a decomposition.ai certificate); otherwise every
 * non-blank line must be a 0/1 word.
 *
 * The program checks that
 *   (1) the file holds exactly M distinct words of length N, and
 *   (2) the covering radius is exactly R: every one of the 2^N words of
 *       F_2^N is within Hamming distance R of some codeword, and some
 *       word is at distance exactly R.
 * It exits 0 and prints "PASS" only if both hold.
 *
 * Method (independent of any per-word min-distance loop): keep the set
 * B_r = { x : d(x, C) <= r } as a bitset of 2^N bits and grow it one step
 * at a time,
 *       B_{r+1} = B_r  U  (B_r + e_0)  U ... U  (B_r + e_{N-1}),
 * where B + e_i flips coordinate i of every element.  Word x is stored
 * as bit (x & 63) of 64-bit word x >> 6, so flipping coordinate i < 6
 * permutes bits inside one 64-bit word and flipping i >= 6 swaps 64-bit
 * words j and j ^ (1 << (i-6)).  |B_r| - |B_{r-1}| is the number of
 * words at distance exactly r; the covering radius is the first r with
 * |B_r| = 2^N.
 *
 * Memory: two bitsets of 2^N bits (2 x 128 MB for N = 30).  N <= 32.
 * Build:  gcc -O2 -fopenmp -o covcheck covcheck.c   (OpenMP optional)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>

#define MAXM 100000

static int is_word(const char *s) {          /* non-empty, only 0/1 */
    if (!*s) return 0;
    for (; *s; s++) if (*s != '0' && *s != '1') return 0;
    return 1;
}

static char *strip(char *s) {
    while (isspace((unsigned char)*s)) s++;
    char *e = s + strlen(s);
    while (e > s && isspace((unsigned char)e[-1])) *--e = 0;
    return s;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s FILE N M R\n", argv[0]);
        return 2;
    }
    const char *path = argv[1];
    int N = atoi(argv[2]), Mclaim = atoi(argv[3]), Rclaim = atoi(argv[4]);
    if (N < 6 || N > 32) { fprintf(stderr, "need 6 <= N <= 32\n"); return 2; }

    /* ---- read the codewords ---- */
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return 2; }
    size_t L = strlen(path);
    int yml = L > 4 && strcmp(path + L - 4, ".yml") == 0;
    int in_data = !yml;              /* txt: whole file is data */
    static uint64_t cw[MAXM];
    int M = 0, line = 0, bad = 0;
    char buf[4096];
    while (fgets(buf, sizeof buf, f)) {
        line++;
        if (yml) {
            /* data block = lines after "data: |" that are indented */
            if (strstr(buf, "data: |")) { in_data = 1; continue; }
            if (in_data && !isspace((unsigned char)buf[0])) in_data = 0;
        }
        char *s = strip(buf);
        if (!in_data || !*s) continue;
        if (!is_word(s)) { fprintf(stderr, "line %d: not a 0/1 word\n", line); bad = 1; continue; }
        if ((int)strlen(s) != N) { fprintf(stderr, "line %d: length %zu != %d\n", line, strlen(s), N); bad = 1; continue; }
        if (M == MAXM) { fprintf(stderr, "too many words\n"); return 2; }
        uint64_t v = 0;
        for (int k = 0; k < N; k++) v = (v << 1) | (uint64_t)(s[k] - '0');
        cw[M++] = v;
    }
    fclose(f);

    /* ---- distinctness ---- */
    static uint64_t sorted[MAXM];
    memcpy(sorted, cw, M * sizeof *cw);
    qsort(sorted, M, sizeof *sorted, cmp_u64);
    int distinct = M > 0;
    for (int i = 1; i < M; i++) if (sorted[i] != sorted[i - 1]) distinct++;

    printf("file      %s\n", path);
    printf("words     %d read, %d distinct, length %d\n", M, distinct, N);

    /* ---- grow balls B_0, B_1, ... as bitsets ---- */
    const uint64_t total = (uint64_t)1 << N;
    const uint64_t W = total >> 6;              /* 64-bit words per bitset */
    uint64_t *cur = calloc(W, 8), *nxt = calloc(W, 8);
    if (!cur || !nxt) { fprintf(stderr, "out of memory\n"); return 2; }
    for (int i = 0; i < M; i++) cur[cw[i] >> 6] |= (uint64_t)1 << (cw[i] & 63);

    static const uint64_t mask[6] = {          /* bits with coordinate i = 0 */
        0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
        0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL };

    uint64_t covered = (uint64_t)distinct;
    int radius = (covered == total) ? 0 : -1;
    printf("distance  number of words at exactly this distance from the code\n");
    printf("%8d  %llu\n", 0, (unsigned long long)covered);
    for (int r = 1; radius < 0 && r <= N; r++) {
        uint64_t cnt = 0;
        #pragma omp parallel for reduction(+:cnt) schedule(static)
        for (uint64_t j = 0; j < W; j++) {
            uint64_t w = cur[j], out = w;
            for (int i = 0; i < 6; i++) {        /* flip coordinate i < 6 */
                int s = 1 << i;
                out |= ((w & mask[i]) << s) | ((w >> s) & mask[i]);
            }
            for (int i = 6; i < N; i++)          /* flip coordinate i >= 6 */
                out |= cur[j ^ ((uint64_t)1 << (i - 6))];
            nxt[j] = out;
            cnt += (uint64_t)__builtin_popcountll(out);
        }
        printf("%8d  %llu\n", r, (unsigned long long)(cnt - covered));
        fflush(stdout);
        covered = cnt;
        uint64_t *t = cur; cur = nxt; nxt = t;
        if (covered == total) radius = r;
    }
    free(cur); free(nxt);

    printf("total     2^%d = %llu words covered\n", N, (unsigned long long)total);
    printf("radius    %d\n", radius);

    int ok = !bad && M == Mclaim && distinct == M && radius == Rclaim;
    printf("claim     K(%d,%d) <= %d : %s\n\n", N, Rclaim, Mclaim, ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
