/* Independent search for x^2 + y^3 = z^k at single values of z (cross-check of k11_sieve).
 * Different structure from k11_sieve: a residue bitmap modulo M0 = 5*7*11*13*37*41, then a
 * direct test modulo the twelve primes 43..97. It never uses the moduli 2, 3, 29 or 31 of
 * k11_sieve. Every filter is a necessary condition for z^k - y^3 to be a square (0 counts as
 * a square). Prints every surviving y; indep_k11.py checks each one exactly.
 * Usage: indep_k11 k z y_hi threads                                                       */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
typedef unsigned long long u64;
static const unsigned BASE[6] = {5, 7, 11, 13, 37, 41};
static const unsigned SEC[12] = {43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};
static u64 M0 = 1, YHI; static unsigned char *adm; static unsigned zk_sec[12];
static unsigned char sq_sec[12][97];
static int NT;
static u64 powmod(u64 b, u64 e, u64 m) { u64 r = 1 % m; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }
static void *work(void *arg) {
    long id = (long)arg; u64 found = 0;
    for (u64 r = 0; r < M0; r++) {
        if (!adm[r] || (r % NT) != (u64)id) continue;
        for (u64 y = (r == 0 ? M0 : r); y <= YHI; y += M0) {
            int ok = 1;
            for (int i = 0; i < 12 && ok; i++) {
                unsigned p = SEC[i]; u64 ym = y % p;
                unsigned c3 = (unsigned)(ym * ym % p * ym % p);
                unsigned d = (zk_sec[i] + p - c3) % p;
                ok = sq_sec[i][d];
            }
            if (ok) { printf("%llu\n", y); found++; }
        }
    }
    (void)found; return NULL;
}
int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: indep_k11 k z y_hi threads\n"); return 2; }
    u64 k = strtoull(argv[1], 0, 10), z = strtoull(argv[2], 0, 10); YHI = strtoull(argv[3], 0, 10); NT = atoi(argv[4]);
    for (int i = 0; i < 6; i++) M0 *= BASE[i];
    adm = calloc(M0, 1);
    unsigned char sq[6][41]; unsigned zkb[6];
    for (int i = 0; i < 6; i++) { unsigned p = BASE[i]; for (unsigned t = 0; t < p; t++) sq[i][t] = 0; for (unsigned t = 0; t < p; t++) sq[i][t * t % p] = 1; zkb[i] = (unsigned)powmod(z, k, p); }
    for (int i = 0; i < 12; i++) { unsigned p = SEC[i]; for (unsigned t = 0; t < p; t++) sq_sec[i][t] = 0; for (unsigned t = 0; t < p; t++) sq_sec[i][t * t % p] = 1; zk_sec[i] = (unsigned)powmod(z, k, p); }
    u64 nadm = 0;
    for (u64 r = 0; r < M0; r++) {
        int ok = 1;
        for (int i = 0; i < 6 && ok; i++) { unsigned p = BASE[i]; u64 ym = r % p; unsigned c3 = (unsigned)(ym * ym % p * ym % p); ok = sq[i][(zkb[i] + p - c3) % p]; }
        adm[r] = (unsigned char)ok; nadm += ok;
    }
    fprintf(stderr, "M0=%llu admissible=%llu\n", M0, nadm);
    pthread_t th[256]; if (NT < 1 || NT > 256) NT = 8;
    for (long t = 0; t < NT; t++) pthread_create(&th[t], 0, work, (void *)t);
    for (long t = 0; t < NT; t++) pthread_join(th[t], 0);
    return 0;
}
