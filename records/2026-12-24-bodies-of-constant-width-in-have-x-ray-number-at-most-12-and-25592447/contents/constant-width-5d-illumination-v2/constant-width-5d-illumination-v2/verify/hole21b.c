/*
 * hole21b.c -- second, separately written bound for the spherical hole of a direction set in R^5.
 *
 * Input: a file with a positive integer scale B on the first line and integer rows r (|r| <= B) after it,
 * and a threshold b = NUM/DEN with 0 < b < 1.  The hole is
 *     H(b) = { c in S^4 : r.c <= B sqrt(b) for every row r }.
 * Output: integers N, D with  sigma~(H(b)) <= N/D, where sigma~ is the normalised surface measure on S^4.
 *
 * Method (different from the first certifier): the sphere is the union of the 10 radial images of the
 * facets {u_a = +-1} of the cube [-1,1]^5; the images meet only in null sets.  A chart point z in [-1,1]^4
 * gives u = (z with +-1 inserted at position a) and c = u/|u|; the area element is (1+|z|^2)^(-5/2) dz.
 * Each chart is cut into 16 sub-cubes at every level (all four axes halved at once) down to level MAXLEV.
 * A cube is excluded from the hole when some row r has  r.u - B sqrt(b) |u| > 0  at all 16 corners; the
 * left side is concave in z (linear minus a norm), so it is then positive on the whole cube.  The corner test
 * is the exact integer test  r.u > 0  and  DEN (r.u)^2 > NUM B^2 |u|^2.  A cube left at level MAXLEV is
 * charged  vol * max (1+|z|^2)^(-5/2)  over the cube, with the maximum taken at the point of the cube
 * closest to 0 and the square root rounded down (isqrt), so the charge is rounded up.  All charges are
 * accumulated as integers in units of 2^-64.  Finally area(S^4) = 8 pi^2 / 3 with pi > 314159/100000.
 * No floating point is used anywhere.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define U 512 /* chart coordinate 1.0 in integer units */
#define MAXROWS 64

static int nrows;
static int64_t R[MAXROWS][5];
static int64_t B, NUM, DEN;
static int MAXLEV;
static int axis_fixed, sgn;
static u128 charged;      /* sum of charges, units 2^-64 of chart volume * density */
static uint64_t excluded_cubes, charged_cubes;

static void fail(const char *m) { fprintf(stderr, "hole21b: %s\n", m); exit(2); }

static uint64_t isqrt_u64(uint64_t x)
{
    uint64_t r = 0, bit = (uint64_t)1 << 62;
    while (bit > x) bit >>= 2;
    while (bit) {
        if (x >= r + bit) { x -= r + bit; r = (r >> 1) + bit; } else r >>= 1;
        bit >>= 2;
    }
    return r; /* floor(sqrt(x)) */
}

static void lift(const int64_t z[4], int64_t u[5])
{
    int k = 0;
    for (int i = 0; i < 5; i++) u[i] = (i == axis_fixed) ? sgn * (int64_t)U : z[k++];
}

static int corner_ok(int r, const int64_t u[5])
{
    i128 d = 0, n2 = 0;
    for (int i = 0; i < 5; i++) { d += (i128)R[r][i] * u[i]; n2 += (i128)u[i] * u[i]; }
    if (d <= 0) return 0;
    return (i128)DEN * d * d > (i128)NUM * B * B * n2;
}

static int cube_excluded(const int64_t lo[4], int64_t side)
{
    for (int r = 0; r < nrows; r++) {
        int ok = 1;
        for (int c = 0; c < 16 && ok; c++) {
            int64_t z[4], u[5];
            for (int i = 0; i < 4; i++) z[i] = lo[i] + (((c >> i) & 1) ? side : 0);
            lift(z, u);
            ok = corner_ok(r, u);
        }
        if (ok) return 1;
    }
    return 0;
}

static void charge(const int64_t lo[4], int64_t side)
{
    /* Q = U^2 (1 + min |z|^2) in integer units */
    uint64_t Q = (uint64_t)U * U;
    for (int i = 0; i < 4; i++) {
        int64_t a = lo[i], b = lo[i] + side, m;
        m = (a > 0) ? a : (b < 0) ? -b : 0;
        Q += (uint64_t)(m * m);
    }
    uint64_t s = isqrt_u64(Q); /* s <= sqrt(Q) */
    /* vol * (1+m)^(-5/2) = (side/U)^4 * U^5/(Q^2 sqrt Q) <= side^4 U / (Q^2 s) */
    u128 num = (u128)side * side * side * side * U;
    u128 den = (u128)Q * Q * s;
    /* ceil(num * 2^64 / den) without overflow: num < 2^49, so num << 64 < 2^113 */
    u128 t = ((num << 64) + den - 1) / den;
    charged += t;
    charged_cubes++;
}

static void refine(const int64_t lo[4], int64_t side, int lev)
{
    if (cube_excluded(lo, side)) { excluded_cubes++; return; }
    if (lev == MAXLEV) { charge(lo, side); return; }
    int64_t h = side / 2;
    for (int c = 0; c < 16; c++) {
        int64_t l2[4];
        for (int i = 0; i < 4; i++) l2[i] = lo[i] + (((c >> i) & 1) ? h : 0);
        refine(l2, h, lev + 1);
    }
}

static void print_u128(u128 x)
{
    char buf[64]; int n = 0;
    if (x == 0) { putchar('0'); return; }
    while (x) { buf[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    while (n) putchar(buf[--n]);
}

int main(int argc, char **argv)
{
    if (argc != 5) fail("usage: hole21b ROWS NUM DEN MAXLEV");
    NUM = atoll(argv[2]); DEN = atoll(argv[3]); MAXLEV = atoi(argv[4]);
    if (!(NUM > 0 && DEN > NUM && DEN <= 1000000)) fail("bad threshold");
    if (MAXLEV < 1 || MAXLEV > 10) fail("bad level (side must stay an even integer)");
    FILE *f = fopen(argv[1], "r");
    if (!f) fail("cannot open rows");
    if (fscanf(f, "%lld", (long long *)&B) != 1 || B <= 0 || B > 1000000) fail("bad scale");
    long long v;
    while (fscanf(f, "%lld", &v) == 1) {
        if (nrows >= MAXROWS) fail("too many rows");
        R[nrows][0] = v;
        for (int i = 1; i < 5; i++) { if (fscanf(f, "%lld", &v) != 1) fail("short row"); R[nrows][i] = v; }
        i128 n2 = 0;
        for (int i = 0; i < 5; i++) n2 += (i128)R[nrows][i] * R[nrows][i];
        if (n2 == 0 || n2 > (i128)B * B) fail("row of norm 0 or above the scale");
        nrows++;
    }
    fclose(f);
    if (nrows == 0) fail("no rows");

    const int64_t root_lo[4] = {-U, -U, -U, -U};
    for (axis_fixed = 0; axis_fixed < 5; axis_fixed++)
        for (sgn = -1; sgn <= 1; sgn += 2)
            refine(root_lo, 2 * U, 0);

    /* sigma~(H) <= charged * 2^-64 / (8 pi^2/3) <= charged * 3 * 10^10 / (2^64 * 8 * 314159^2) */
    u128 N = charged * 3u * (u128)10000000000ull;
    u128 D = ((u128)1 << 64) * 8u * (u128)314159u * 314159u;
    if (N / 3u / (u128)10000000000ull != charged) fail("overflow");
    printf("rows %d threshold %lld/%lld level %d excluded %llu charged %llu\n", nrows, (long long)NUM,
           (long long)DEN, MAXLEV, (unsigned long long)excluded_cubes, (unsigned long long)charged_cubes);
    printf("hole <= ");
    print_u128(N);
    printf(" / ");
    print_u128(D);
    printf("\n");
    return 0;
}
