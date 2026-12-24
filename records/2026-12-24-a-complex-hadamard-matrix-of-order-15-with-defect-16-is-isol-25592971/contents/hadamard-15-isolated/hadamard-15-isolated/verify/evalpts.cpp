// Exact integer evaluation of the degree-8 certificate terms at the 720 sample points.
// Input: a whitespace-separated integer file written by prepare.py (see the order below).
// For every point p_s it prints, in exact decimal:
//   n2 = p^T G0 p,
//   Id[r] = sum_sigma g0(rho(sigma)p) * (w_r . rho(sigma)p)^6           (r = 0..691)
//   Gpiv[k] = sum_sigma F_i(rho(sigma)p) F_j(rho(sigma)p) at the 28 free Gram positions (i,j)
//   S0 = sum over the other (fixed) upper-triangular positions t of mult_t * b_t * Gram_t
// with F = U * m4(y), m4 the 3876 degree-4 monomials y_i y_j y_k y_l (i<=j<=k<=l, lexicographic).
// All arithmetic is integer; every multiply and add on __int128 is overflow-checked.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <thread>
#include <string>
#include <atomic>
#include <algorithm>

typedef __int128 i128;
static void die(const char* m) { fprintf(stderr, "FAIL: %s\n", m); exit(2); }
static inline i128 mul_chk(i128 a, i128 b) { i128 r; if (__builtin_mul_overflow(a, b, &r)) die("int128 mul overflow"); return r; }
static inline i128 add_chk(i128 a, i128 b) { i128 r; if (__builtin_add_overflow(a, b, &r)) die("int128 add overflow"); return r; }
static inline int64_t mul64(int64_t a, int64_t b) { int64_t r; if (__builtin_mul_overflow(a, b, &r)) die("int64 mul overflow"); return r; }
static inline int64_t add64(int64_t a, int64_t b) { int64_t r; if (__builtin_add_overflow(a, b, &r)) die("int64 add overflow"); return r; }

static std::string to_dec(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0; unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
    std::string s; while (u) { s.push_back('0' + (int)(u % 10)); u /= 10; }
    if (neg) s.push_back('-');
    return std::string(s.rbegin(), s.rend());
}

int main(int argc, char** argv) {
    if (argc < 4) die("usage: evalpts input.txt output.txt nthreads");
    FILE* f = fopen(argv[1], "r"); if (!f) die("cannot open input");
    auto rd = [&]() -> long long { long long x; if (fscanf(f, "%lld", &x) != 1) die("short input"); return x; };
    const int d = 16;
    int NG = rd(), NP = rd(), NW = rd(), NF = rd(), NM = rd(), NB = rd(), NPIV = rd();
    if (NM != 3876 || rd() != d) die("bad header");
    std::vector<int> rho(NG * 256), T0(256), G0(256), pts(NP * d), W(NW * d), U((size_t)NF * NM), mlist(NB);
    for (auto& x : rho) x = rd();
    for (auto& x : T0) x = rd();
    for (auto& x : G0) x = rd();
    for (auto& x : pts) x = rd();
    for (auto& x : W) x = rd();
    for (auto& x : U) x = rd();
    for (auto& x : mlist) x = rd();
    int ntri = 0; for (int m : mlist) ntri += m * (m + 1) / 2;
    std::vector<long long> bflat(ntri); for (auto& x : bflat) x = rd();   // numerators, column-major upper triangle
    std::vector<int> piv(NPIV); for (auto& x : piv) x = rd();
    fclose(f);
    // monomial table
    std::vector<int> mi, mj, mk, ml;
    for (int i = 0; i < d; i++) for (int j = i; j < d; j++) for (int k = j; k < d; k++) for (int l = k; l < d; l++) {
        mi.push_back(i); mj.push_back(j); mk.push_back(k); ml.push_back(l); }
    if ((int)mi.size() != NM) die("monomial count");
    // flattened triangle -> (block, r, c); order: for c in 0..m-1, for r in 0..c
    std::vector<int> tb(ntri), tr(ntri), tc(ntri), foff(NB);
    { int t = 0, fo = 0; for (int b = 0; b < NB; b++) { foff[b] = fo; for (int c = 0; c < mlist[b]; c++) for (int r = 0; r <= c; r++) { tb[t] = b; tr[t] = r; tc[t] = c; t++; } fo += mlist[b]; } if (fo != NF) die("block sizes"); }
    std::vector<char> isfree(ntri, 0); for (int t : piv) { if (t < 0 || t >= ntri || isfree[t]) die("bad pivot list"); isfree[t] = 1; }
    // bound check for int64 F accumulation: sum_m |U| * |m4| with |y| <= ymax checked per point
    long long umax = 0; for (int x : U) umax = std::max<long long>(umax, std::llabs(x));

    std::vector<std::string> out(NP);
    int nth = atoi(argv[3]); std::atomic<int> next(0);
    auto worker = [&]() {
        std::vector<int> Y(NG * d); std::vector<int> mono((size_t)NG * NM); std::vector<int64_t> F((size_t)NF * NG);
        std::vector<i128> Id(NW);
        for (;;) {
            int s = next++; if (s >= NP) break;
            const int* p = &pts[s * d];
            int64_t n2 = 0; for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) n2 = add64(n2, mul64((int64_t)G0[i * d + j] * p[i], p[j]));
            int ymax = 0;
            for (int g = 0; g < NG; g++) for (int i = 0; i < d; i++) { int a = 0; for (int j = 0; j < d; j++) a += rho[g * 256 + i * d + j] * p[j]; Y[g * d + i] = a; ymax = std::max(ymax, std::abs(a)); }
            // int64 safety for F: NM * umax * ymax^4 < 2^62
            { if (ymax > 200) die("point orbit entries too large"); i128 bnd = (i128)NM * umax * ymax * ymax * ymax * ymax; if (bnd > ((i128)1 << 62)) die("F bound too large"); }
            for (int r = 0; r < NW; r++) Id[r] = 0;
            for (int g = 0; g < NG; g++) {
                const int* y = &Y[g * d];
                int64_t gv = 0; for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) gv = add64(gv, mul64((int64_t)T0[i * d + j] * y[i], y[j]));
                for (int r = 0; r < NW; r++) {
                    int64_t lin = 0; for (int j = 0; j < d; j++) lin += (int64_t)W[r * d + j] * y[j];
                    int64_t l3 = mul64(mul64(lin, lin), lin); i128 l6 = mul_chk(l3, l3);
                    Id[r] = add_chk(Id[r], mul_chk(gv, l6));
                }
                int* mg = &mono[(size_t)g * NM];
                for (int m = 0; m < NM; m++) mg[m] = y[mi[m]] * y[mj[m]] * y[mk[m]] * y[ml[m]];
            }
            for (int b = 0; b < NF; b++) {
                const int* ub = &U[(size_t)b * NM];
                for (int g = 0; g < NG; g += 4) {
                    const int* m0 = &mono[(size_t)g * NM]; const int* m1 = m0 + NM; const int* m2 = m1 + NM; const int* m3 = m2 + NM;
                    int64_t a0 = 0, a1 = 0, a2 = 0, a3 = 0;
                    for (int m = 0; m < NM; m++) { int64_t u = ub[m]; a0 += u * m0[m]; a1 += u * m1[m]; a2 += u * m2[m]; a3 += u * m3[m]; }
                    F[(size_t)b * NG + g] = a0; F[(size_t)b * NG + g + 1] = a1; F[(size_t)b * NG + g + 2] = a2; F[(size_t)b * NG + g + 3] = a3;
                }
            }
            i128 S0 = 0; std::vector<i128> Gp(NPIV);
            for (int t = 0; t < ntri; t++) {
                const int64_t* fr = &F[(size_t)(foff[tb[t]] + tr[t]) * NG];
                const int64_t* fc = &F[(size_t)(foff[tb[t]] + tc[t]) * NG];
                i128 acc = 0; for (int g = 0; g < NG; g++) acc = add_chk(acc, mul_chk(fr[g], fc[g]));
                if (isfree[t]) continue;
                int mult = (tr[t] == tc[t]) ? 1 : 2;
                S0 = add_chk(S0, mul_chk(mul_chk(acc, mult), bflat[t]));
            }
            for (int k = 0; k < NPIV; k++) {
                int t = piv[k];
                const int64_t* fr = &F[(size_t)(foff[tb[t]] + tr[t]) * NG];
                const int64_t* fc = &F[(size_t)(foff[tb[t]] + tc[t]) * NG];
                i128 acc = 0; for (int g = 0; g < NG; g++) acc = add_chk(acc, mul_chk(fr[g], fc[g]));
                Gp[k] = acc;
            }
            std::string o = std::to_string(s) + " " + std::to_string(n2);
            for (int r = 0; r < NW; r++) o += " " + to_dec(Id[r]);
            for (int k = 0; k < NPIV; k++) o += " " + to_dec(Gp[k]);
            o += " " + to_dec(S0) + "\n";
            out[s] = o;
        }
    };
    std::vector<std::thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker); for (auto& t : th) t.join();
    FILE* fo = fopen(argv[2], "w"); if (!fo) die("cannot open output");
    for (auto& o : out) fputs(o.c_str(), fo);
    fclose(fo);
    fprintf(stderr, "done %d points\n", NP);
    return 0;
}
