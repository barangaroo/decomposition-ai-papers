/* capmc.c -- Monte Carlo estimate of the hole probability
 *     P_L(s) = sigma~{ u in S^{d-1} : max_l <u,n_l>^2 <= s }
 * by sampling only inside caps around the facet normals of Z = conv(+-n_l).
 * Used by stress.py as a floating-point sanity check of program B's upper bound (not part of the proof).
 *
 * Why the caps contain every hole point: u is a hole point iff x = u/sqrt(s) lies in the polar body
 * Z° = conv{ a_F } (a_F = facet normal / facet distance, |a_F| = 1/sqrt(s_F)).  Writing x as a convex
 * combination of the a_F, some a_F has <a_F, u> >= |x| = 1/sqrt(s), i.e. <a_F/|a_F|, u> >= sqrt(s_F/s).
 * So the holes lie in the union of the caps C_F = { u : <u, â_F> >= sqrt(s_F/s) } over facets with s_F <= s.
 * The union is estimated by sampling each cap uniformly and weighting a hole point by 1/(number of caps
 * containing it).  Facet normals are read from a file (one direction per line); s_F is recomputed here.
 *
 * usage: capmc LINES FACETS p q samples_per_cap seed   ->  prints  "estimate=<P> hits=<h> caps=<c>"
 * Written for this archive; shares no code with refbb.c or cw_haar_verify.c.  Floating point only. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

#define MD 12
static int d, k, nf;
static double N[512][MD], A[400000][MD], CF[400000];

static uint64_t rs;
static double urand(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return ((rs >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
static double grand(void) { double u = urand(), v = urand(); return sqrt(-2 * log(u)) * cos(2 * M_PI * v); }
static double hmax2(const double *u) { double m = 0; for (int t = 0; t < k; t++) { double ip = 0; for (int j = 0; j < d; j++) ip += u[j] * N[t][j]; ip *= ip; if (ip > m) m = ip; } return m; }

/* normalised measure of a cap of angular radius r on S^{d-1}: int_0^r sin^{d-2} / int_0^pi sin^{d-2} (Simpson) */
static double capmeas(double r) {
    int n = 20000; double a = 0, b = 0;
    for (int i = 0; i <= n; i++) { double w = (i == 0 || i == n) ? 1 : (i % 2 ? 4 : 2);
        a += w * pow(sin(r * i / n), d - 2); b += w * pow(sin(M_PI * i / n), d - 2); }
    return (a * r) / (b * M_PI);
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f || fscanf(f, "%d %d", &d, &k) != 2) return 2;
    for (int t = 0; t < k; t++) { double n2 = 0; for (int j = 0; j < d; j++) { long long v; if (fscanf(f, "%lld", &v) != 1) return 2; N[t][j] = v; n2 += (double)v * v; } for (int j = 0; j < d; j++) N[t][j] /= sqrt(n2); }
    fclose(f);
    double s = atof(argv[3]) / atof(argv[4]);
    long per = atol(argv[5]); rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)atoll(argv[6]);
    FILE *g = fopen(argv[2], "r"); if (!g) return 2;
    double tmp[MD];
    nf = 0;
    while (1) {
        int ok = 1; double n2 = 0;
        for (int j = 0; j < d; j++) { if (fscanf(g, "%lf", &tmp[j]) != 1) { ok = 0; break; } n2 += tmp[j] * tmp[j]; }
        if (!ok) break;
        for (int j = 0; j < d; j++) tmp[j] /= sqrt(n2);
        double sF = hmax2(tmp);
        if (sF > s) continue;                      /* such a cap holds no hole point */
        for (int j = 0; j < d; j++) A[nf][j] = tmp[j];
        CF[nf] = sqrt(sF / s);
        nf++;
    }
    fclose(g);
    double est = 0; long hits = 0;
    for (int c = 0; c < nf; c++) {
        double r = acos(CF[c]), meas = capmeas(r), acc = 0;
        for (long i = 0; i < per; i++) {
            double th;                              /* density ∝ sin^{d-2} on [0, r] by rejection */
            do { th = r * urand(); } while (urand() > pow(sin(th) / sin(r), d - 2));
            double v[MD], vn = 0, ip = 0;
            for (int j = 0; j < d; j++) v[j] = grand();
            for (int j = 0; j < d; j++) ip += v[j] * A[c][j];
            for (int j = 0; j < d; j++) { v[j] -= ip * A[c][j]; vn += v[j] * v[j]; }
            vn = sqrt(vn);
            double u[MD];
            for (int j = 0; j < d; j++) u[j] = cos(th) * A[c][j] + sin(th) * v[j] / vn;
            if (hmax2(u) > s) continue;
            int m = 0;
            for (int e = 0; e < nf; e++) { double q = 0; for (int j = 0; j < d; j++) q += u[j] * A[e][j]; if (q >= CF[e]) m++; }
            if (m < 1) m = 1;
            acc += 1.0 / m; hits++;
        }
        est += meas * acc / per;
    }
    printf("estimate=%.6e hits=%ld caps=%d\n", est, hits, nf);
    return 0;
}
