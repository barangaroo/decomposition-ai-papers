/* Independent search over the Eisenstein integers Z[w], w = (1 + sqrt(-3))/2, w^2 = w - 1.
 * Shares no code with nf_power_search.cpp. Finds every relation  X + u*Y = Z  or  X + u = Z
 * (u a sixth root of unity) in which X, Y, Z are unit multiples of p-th powers of NON-units
 * (p >= KMIN) with norms below 2^H, reports the relations with gcd(X, Y) a unit, and exits 1 if any.
 * Every equation u x^p + v y^q = w z^r (x, y, z non-units, p, q, r >= KMIN) or u x^p + v y^q = 1
 * (x, y non-units) is of one of these two shapes after moving units and choosing N(X) <= N(Y).
 * Associates are represented by the unique associate a + b w with a > 0, b >= 0.
 * Build: cc -O3 -std=c11 -Wall -Wextra -Werror -pthread indep_q3.c -o indep_q3
 * Usage: indep_q3 H KMIN THREADS                                                                 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef __int128 i128;
typedef struct { int64_t a, b; } E;          /* a + b w */
static int H, KMIN, NT;
static i128 LIM;                              /* 2^H */

static i128 nrm(E x) { return (i128)x.a * x.a + (i128)x.a * x.b + (i128)x.b * x.b; }
static E mulw(E x) { E r = { -x.b, x.a + x.b }; return r; }   /* x * w */
static int canon_ok(E x) { return x.a > 0 && x.b >= 0; }
static E canon(E x) {                                           /* associate with a > 0, b >= 0 */
    for (int k = 0; k < 6; k++) { if (canon_ok(x)) return x; x = mulw(x); }
    fprintf(stderr, "canon failed\n"); exit(3);
}
static E mul(E x, E y) {                     /* (a + b w)(c + d w) = ac - bd + (ad + bc + bd) w */
    i128 a = (i128)x.a * y.a - (i128)x.b * y.b;
    i128 b = (i128)x.a * y.b + (i128)x.b * y.a + (i128)x.b * y.b;
    if (a > INT64_MAX || a < INT64_MIN || b > INT64_MAX || b < INT64_MIN) { fprintf(stderr, "overflow\n"); exit(3); }
    E r = { (int64_t)a, (int64_t)b }; return r;
}
/* Euclidean gcd in Z[w]: divide x by y, try the four roundings, keep the smallest remainder */
static E gcdE(E x, E y) {
    while (y.a || y.b) {
        i128 n = nrm(y);
        E yc = { y.a + y.b, -y.b };            /* conjugate of a + b w is (a + b) - b w */
        /* x * conj(y) as exact 128-bit coordinates */
        i128 qa = (i128)x.a * yc.a - (i128)x.b * yc.b;
        i128 qb = (i128)x.a * yc.b + (i128)x.b * yc.a + (i128)x.b * yc.b;
        i128 fa = qa / n - (qa % n < 0), fb = qb / n - (qb % n < 0);
        E best = x; i128 bn = -1;
        for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) {
            E q = { (int64_t)(fa + i), (int64_t)(fb + j) };
            E t = mul(q, y); E r = { x.a - t.a, x.b - t.b };
            i128 rn = nrm(r);
            if (bn < 0 || rn < bn) { bn = rn; best = r; }
        }
        if (!(bn < n)) { fprintf(stderr, "euclid failed\n"); exit(3); }
        x = y; y = best;
    }
    return x;
}
/* hash set of canonical power values */
static E *tab; static uint64_t mask;
static uint64_t hh(E x) { uint64_t h = (uint64_t)x.a * 0x9E3779B97F4A7C15ULL ^ ((uint64_t)x.b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL; return h ^ (h >> 29); }
static int insert(E x) {
    uint64_t i = hh(x) & mask;
    while (tab[i].a) { if (tab[i].a == x.a && tab[i].b == x.b) return 0; i = (i + 1) & mask; }
    tab[i] = x; return 1;
}
static int member(E x) {
    uint64_t i = hh(x) & mask;
    while (tab[i].a) { if (tab[i].a == x.a && tab[i].b == x.b) return 1; i = (i + 1) & mask; }
    return 0;
}
static E *P; static size_t NP;
static int cmpN(const void *u, const void *v) {
    i128 x = nrm(*(const E *)u), y = nrm(*(const E *)v); return (x > y) - (x < y);
}
static uint64_t hits_total = 0, prim_total = 0, pairs_total = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static void found(E X, int u, E Y, E Z, int catalan) {
    E g = catalan ? (E){1, 0} : gcdE(X, Y);
    int prim = nrm(g) == 1;
    pthread_mutex_lock(&mu);
    hits_total++; if (prim) prim_total++;
    if (prim) printf("PRIMITIVE %s: X=(%lld,%lld) u=w^%d Y=(%lld,%lld) Z~(%lld,%lld)\n", catalan ? "CATALAN" : "SUM",
                     (long long)X.a, (long long)X.b, u, (long long)Y.a, (long long)Y.b, (long long)Z.a, (long long)Z.b);
    pthread_mutex_unlock(&mu);
}
static void *work(void *arg) {
    long id = (long)arg; uint64_t pairs = 0;
    E one = {1, 0};
    for (size_t i = (size_t)id; i < NP; i += (size_t)NT) {
        E X = P[i];
        E uy = one;                                        /* X + u, u in mu_6 (Catalan shape) */
        for (int u = 0; u < 6; u++, uy = mulw(uy)) {
            E Z = { X.a + uy.a, X.b + uy.b };
            if ((Z.a || Z.b) && nrm(Z) < LIM && member(canon(Z))) found(X, u, one, Z, 1);
        }
        for (size_t j = i; j < NP; j++) {                  /* N(X) <= N(Y) */
            E Y = P[j]; pairs++;
            for (int u = 0; u < 6; u++, Y = mulw(Y)) {
                E Z = { X.a + Y.a, X.b + Y.b };
                if (!(Z.a || Z.b)) continue;
                if (nrm(Z) >= LIM) continue;
                if (member(canon(Z))) found(X, u, P[j], Z, 0);
            }
        }
    }
    pthread_mutex_lock(&mu); pairs_total += pairs; pthread_mutex_unlock(&mu);
    return NULL;
}
int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: indep_q3 H KMIN THREADS\n"); return 2; }
    H = atoi(argv[1]); KMIN = atoi(argv[2]); NT = atoi(argv[3]);
    if (H < 8 || H > 120 || KMIN < 2 || NT < 1 || NT > 256) return 2;
    LIM = (i128)1 << H;
    int64_t NB = 1;
    for (;;) { i128 t = 1; for (int k = 0; k < KMIN; k++) t *= (NB + 1); if (t >= LIM) break; NB++; }
    /* NB = largest norm n with n^KMIN < 2^H */
    size_t cap = 1; while (cap < (size_t)NB * 16 + 1024) cap <<= 1; cap <<= 1;
    tab = calloc(cap, sizeof(E)); mask = cap - 1;
    P = malloc(cap / 2 * sizeof(E)); NP = 0;
    int64_t R = (int64_t)sqrt((double)NB * 4.0 / 3.0) + 3;
    size_t nbases = 0;
    for (int64_t a = 1; a <= R; a++) for (int64_t b = 0; b <= R; b++) {
        E x = { a, b }; i128 n = nrm(x);
        if (n <= 1 || n > NB) continue;                  /* non-units only */
        nbases++;
        E y = x; i128 yn = n;
        for (int p = 2; ; p++) {
            if (yn >= (LIM + n - 1) / n) break;            /* stop when yn * n >= 2^H; checked before forming the power */
            y = mul(y, x); yn *= n;
            if (p >= KMIN) { E c = canon(y); if (insert(c)) P[NP++] = c; }
        }
    }
    qsort(P, NP, sizeof(E), cmpN);
    fprintf(stderr, "H=%d KMIN=%d bases=%zu canonical_powers=%zu\n", H, KMIN, nbases, NP);
    pthread_t th[256];
    for (long t = 0; t < NT; t++) pthread_create(&th[t], NULL, work, (void *)t);
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    printf("indep_q3 H=%d kmin=%d bases=%zu canonical_powers=%zu ordered_pairs=%llu hits=%llu primitive=%llu\n",
           H, KMIN, nbases, NP, (unsigned long long)pairs_total, (unsigned long long)hits_total, (unsigned long long)prim_total);
    return prim_total ? 1 : 0;
}
