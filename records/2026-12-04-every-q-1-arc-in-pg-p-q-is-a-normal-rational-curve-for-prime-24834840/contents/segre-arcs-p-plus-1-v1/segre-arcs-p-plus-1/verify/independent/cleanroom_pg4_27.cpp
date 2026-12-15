// Independent C++17 exact integer-only verifier for PG(4, 27) Theorem 4(2) & Comp Result 5(1).
// Uses row-space RREF on M_G^{\uparrow 1}, verifies BOTH:
//   (A) Exact reproduction on the base 7-NRC {0..6} in F_3[x]/(x^3 + 2x + 1), PLUS explicit
//       verification of lambda_C = e_2(G \ C)/Delta(C) in left kernel on all 20 affine NRC 8-arcs!
//   (B) Independent 7-NRC orbit (with point at infinity + 6 affine pts) in F_3[x]/(x^3 + 2x^2 + 1)!
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>

struct GF27 {
    uint8_t add[27][27], sub[27][27], mul[27][27], inv[27];
    // poly = c0 + c1 x + c2 x^2 + x^3 over F_3
    explicit GF27(std::array<int, 3> c) {
        int v[27][3];
        for (int a = 0; a < 27; ++a) {
            v[a][0] = a % 3;
            v[a][1] = (a / 3) % 3;
            v[a][2] = (a / 9) % 3;
        }
        for (int a = 0; a < 27; ++a) {
            for (int b = 0; b < 27; ++b) {
                int s0 = (v[a][0] + v[b][0]) % 3, s1 = (v[a][1] + v[b][1]) % 3, s2 = (v[a][2] + v[b][2]) % 3;
                int d0 = (v[a][0] - v[b][0] + 3) % 3, d1 = (v[a][1] - v[b][1] + 3) % 3, d2 = (v[a][2] - v[b][2] + 3) % 3;
                add[a][b] = static_cast<uint8_t>(s0 + 3 * s1 + 9 * s2);
                sub[a][b] = static_cast<uint8_t>(d0 + 3 * d1 + 9 * d2);
                int p[5] = {0, 0, 0, 0, 0};
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j)
                        p[i + j] = (p[i + j] + v[a][i] * v[b][j]) % 3;
                for (int k = 4; k >= 3; --k) {
                    int lead = p[k];
                    if (lead) {
                        p[k] = 0;
                        for (int j = 0; j < 3; ++j)
                            p[k - 3 + j] = (p[k - 3 + j] - lead * c[j] % 3 + 3) % 3;
                    }
                }
                mul[a][b] = static_cast<uint8_t>(p[0] + 3 * p[1] + 9 * p[2]);
            }
        }
        inv[0] = 0;
        for (int a = 1; a < 27; ++a) {
            int cnt = 0;
            for (int b = 1; b < 27; ++b) {
                if (mul[a][b] == 1) { inv[a] = static_cast<uint8_t>(b); ++cnt; }
            }
            if (cnt != 1) { std::cerr << "Not a field!\n"; std::exit(2); }
        }
        // Associativity & distributivity spot check on all 27^3 triples
        for (int a = 0; a < 27; ++a)
            for (int b = 0; b < 27; ++b)
                for (int d = 0; d < 27; ++d)
                    if (mul[mul[a][b]][d] != mul[a][mul[b][d]] ||
                        mul[a][add[b][d]] != add[mul[a][b]][mul[a][d]]) {
                        std::cerr << "Field axioms failed!\n"; std::exit(2);
                    }
    }
    uint8_t det5(std::array<std::array<uint8_t, 5>, 5> M) const {
        uint8_t det = 1;
        for (int c = 0; c < 5; ++c) {
            int p = -1;
            for (int r = c; r < 5; ++r) if (M[r][c]) { p = r; break; }
            if (p < 0) return 0;
            if (p != c) { std::swap(M[c], M[p]); det = sub[0][det]; }
            det = mul[det][M[c][c]];
            uint8_t iv = inv[M[c][c]];
            for (int r = c + 1; r < 5; ++r) {
                if (!M[r][c]) continue;
                uint8_t f = mul[M[r][c]][iv];
                for (int j = c; j < 5; ++j) M[r][j] = sub[M[r][j]][mul[f][M[c][j]]];
            }
        }
        return det;
    }
};

struct CombTables {
    std::array<std::array<uint8_t, 4>, 70> C4;
    std::array<std::array<uint8_t, 3>, 56> C3;
    int idx4[256];
    CombTables() {
        std::memset(idx4, -1, sizeof(idx4));
        int k = 0;
        for (int a = 0; a < 8; ++a)
            for (int b = a + 1; b < 8; ++b)
                for (int c = b + 1; c < 8; ++c)
                    for (int d = c + 1; d < 8; ++d) {
                        C4[k] = {(uint8_t)a, (uint8_t)b, (uint8_t)c, (uint8_t)d};
                        idx4[(1 << a) | (1 << b) | (1 << c) | (1 << d)] = k++;
                    }
        int m = 0;
        for (int a = 0; a < 8; ++a)
            for (int b = a + 1; b < 8; ++b)
                for (int c = b + 1; c < 8; ++c)
                    C3[m++] = {(uint8_t)a, (uint8_t)b, (uint8_t)c};
    }
};

struct SweepResult {
    long total_pts = 0, valid_8 = 0, nrc_cnt = 0, nrc_rk69 = 0, non_nrc_cnt = 0, non_nrc_rk70 = 0, unexpected = 0;
    long closed_ker_ok = 0;
};

static SweepResult run_sweep(const GF27 &F, const CombTables &T,
                             const std::array<std::array<uint8_t, 5>, 7> &base7,
                             bool check_affine_kernel,
                             const std::array<uint8_t, 7> &base_ts) {
    // Precompute 35 hyperplane equations (4x5 nullspaces) + base 5x5 determinants
    std::array<std::array<uint8_t, 5>, 35> H;
    int hi = 0;
    uint8_t base_det[70][8];
    std::memset(base_det, 0, sizeof(base_det));
    for (int ri = 0; ri < 70; ++ri) {
        int m4 = (1 << T.C4[ri][0]) | (1 << T.C4[ri][1]) | (1 << T.C4[ri][2]) | (1 << T.C4[ri][3]);
        if (m4 & (1 << 7)) continue;
        // Compute cofactor vector of 4 rows in F^5 directly via 4x4 minors!
        for (int col = 0; col < 5; ++col) {
            std::array<std::array<uint8_t, 5>, 5> M{};
            M[0][col] = 1;
            for (int r = 0; r < 4; ++r) M[r + 1] = base7[T.C4[ri][r]];
            H[hi][col] = F.det5(M);
        }
        // Verify orthogonal to all 4 base rows and nonzero on remaining 3 base points
        for (int u = 0; u < 7; ++u) {
            uint8_t s = 0;
            for (int j = 0; j < 5; ++j) s = F.add[s][F.mul[H[hi][j]][base7[u][j]]];
            if (m4 & (1 << u)) { if (s != 0) { std::cerr << "Normal bug\n"; std::exit(2); } }
            else {
                if (s == 0) { std::cerr << "Base 7 not an arc\n"; std::exit(2); }
                base_det[ri][u] = s; // Notice s == det(base7[u], C4[ri]) directly!
            }
        }
        ++hi;
    }

    SweepResult R;
    std::array<std::array<uint8_t, 5>, 8> pts{};
    for (int i = 0; i < 7; ++i) pts[i] = base7[i];

    // Enumerate all (27^5 - 1)/26 = 551,881 projective points of PG(4, 27)
    for (int lead = 0; lead < 5; ++lead) {
        int lim[5];
        for (int j = 0; j < 5; ++j) lim[j] = (j <= lead) ? 1 : 27;
        for (int x0 = 0; x0 < lim[0]; ++x0)
        for (int x1 = 0; x1 < lim[1]; ++x1)
        for (int x2 = 0; x2 < lim[2]; ++x2)
        for (int x3 = 0; x3 < lim[3]; ++x3)
        for (int x4 = 0; x4 < lim[4]; ++x4) {
            std::array<uint8_t, 5> pt = {(uint8_t)x0, (uint8_t)x1, (uint8_t)x2, (uint8_t)x3, (uint8_t)x4};
            pt[lead] = 1;
            ++R.total_pts;

            bool arc_ok = true;
            uint8_t det_with_7[35];
            for (int i = 0; i < 35; ++i) {
                uint8_t s = 0;
                for (int j = 0; j < 5; ++j) s = F.add[s][F.mul[H[i][j]][pt[j]]];
                if (s == 0) { arc_ok = false; break; }
                det_with_7[i] = s;
            }
            if (!arc_ok) continue;

            ++R.valid_8;
            pts[7] = pt;

            // Check if pt lies on the standard NRC {(1,t,t^2,t^3,t^4)} U {(0,0,0,0,1)}
            bool on_nrc = false;
            if (pt[0] == 1) {
                uint8_t t = pt[1];
                uint8_t t2 = F.mul[t][t], t3 = F.mul[t2][t], t4 = F.mul[t3][t];
                on_nrc = (pt[2] == t2 && pt[3] == t3 && pt[4] == t4);
            } else {
                on_nrc = (pt[0] == 0 && pt[1] == 0 && pt[2] == 0 && pt[3] == 0 && pt[4] == 1);
            }

            // Fill full det(u, C) table for all 70 rows and u not in C
            uint8_t dtab[70][8];
            std::memcpy(dtab, base_det, sizeof(dtab));
            int h_idx = 0;
            for (int ri = 0; ri < 70; ++ri) {
                int m4 = (1 << T.C4[ri][0]) | (1 << T.C4[ri][1]) | (1 << T.C4[ri][2]) | (1 << T.C4[ri][3]);
                if (!(m4 & (1 << 7))) {
                    dtab[ri][7] = det_with_7[h_idx++];
                } else {
                    for (int u = 0; u < 7; ++u) {
                        if (m4 & (1 << u)) continue;
                        std::array<std::array<uint8_t, 5>, 5> M;
                        M[0] = pts[u];
                        for (int j = 0; j < 4; ++j) M[j + 1] = pts[T.C4[ri][j]];
                        uint8_t dv = F.det5(M);
                        if (dv == 0) { std::cerr << "Arc filter bug!\n"; std::exit(2); }
                        dtab[ri][u] = dv;
                    }
                }
            }

            // Compute exact rank of M_G^{\uparrow 1} (70 x 280) via row elimination on columns
            // (Incremental column echelon on transpose = exact rank of 70-row matrix)
            uint8_t echelon[70][70];
            bool used[70] = {};
            int rk = 0;
            uint8_t col[70];
            for (int u = 0; u < 8 && rk < 70; ++u) {
                for (int ai = 0; ai < 56 && rk < 70; ++ai) {
                    int a0 = T.C3[ai][0], a1 = T.C3[ai][1], a2 = T.C3[ai][2];
                    if (a0 == u || a1 == u || a2 == u) continue;
                    int am = (1 << a0) | (1 << a1) | (1 << a2);
                    std::memset(col, 0, 70);
                    int p0 = 70;
                    for (int x = 0; x < 8; ++x) {
                        if (x == u || (am & (1 << x))) continue;
                        int ri = T.idx4[am | (1 << x)];
                        col[ri] = dtab[ri][u];
                        if (ri < p0) p0 = ri;
                    }
                    for (int p = p0; p < 70; ++p) {
                        uint8_t v = col[p];
                        if (!v) continue;
                        if (used[p]) {
                            const uint8_t *b = echelon[p];
                            for (int r = p; r < 70; ++r)
                                if (b[r]) col[r] = F.sub[col[r]][F.mul[v][b[r]]];
                        } else {
                            uint8_t iv = F.inv[v];
                            for (int r = p; r < 70; ++r) echelon[p][r] = F.mul[col[r]][iv];
                            used[p] = true;
                            ++rk;
                            break;
                        }
                    }
                }
            }

            if (on_nrc) {
                ++R.nrc_cnt;
                if (rk == 69) ++R.nrc_rk69; else ++R.unexpected;
                // Directly check Theorem 4(2) closed-form kernel lambda_C = e_2(G\C)/Delta(C) on all affine NRCs
                if (check_affine_kernel && pt[0] == 1) {
                    uint8_t ts[8];
                    for (int i = 0; i < 7; ++i) ts[i] = base_ts[i];
                    ts[7] = pt[1];
                    uint8_t lam[70];
                    bool any_nz = false;
                    for (int ri = 0; ri < 70; ++ri) {
                        auto c = T.C4[ri];
                        int m4 = (1 << c[0]) | (1 << c[1]) | (1 << c[2]) | (1 << c[3]);
                        uint8_t q[4]; int qi = 0;
                        for (int x = 0; x < 8; ++x) if (!(m4 & (1 << x))) q[qi++] = ts[x];
                        uint8_t e2 = 0;
                        for (int a = 0; a < 4; ++a)
                            for (int b = a + 1; b < 4; ++b)
                                e2 = F.add[e2][F.mul[q[a]][q[b]]];
                        uint8_t del = 1;
                        for (int a = 0; a < 4; ++a)
                            for (int b = a + 1; b < 4; ++b)
                                del = F.mul[del][F.sub[ts[c[b]]][ts[c[a]]]];
                        lam[ri] = F.mul[e2][F.inv[del]];
                        if (lam[ri]) any_nz = true;
                    }
                    if (!any_nz) { std::cerr << "Closed-form kernel vanished!\n"; std::exit(2); }
                    for (int u = 0; u < 8; ++u) {
                        for (int ai = 0; ai < 56; ++ai) {
                            int a0 = T.C3[ai][0], a1 = T.C3[ai][1], a2 = T.C3[ai][2];
                            if (a0 == u || a1 == u || a2 == u) continue;
                            int am = (1 << a0) | (1 << a1) | (1 << a2);
                            uint8_t s = 0;
                            for (int x = 0; x < 8; ++x) {
                                if (x == u || (am & (1 << x))) continue;
                                int ri = T.idx4[am | (1 << x)];
                                s = F.add[s][F.mul[lam[ri]][dtab[ri][u]]];
                            }
                            if (s != 0) { std::cerr << "Closed-form kernel failed!\n"; std::exit(2); }
                        }
                    }
                    ++R.closed_ker_ok;
                }
            } else {
                ++R.non_nrc_cnt;
                if (rk == 70) ++R.non_nrc_rk70; else ++R.unexpected;
            }
        }
    }
    return R;
}

int main() {
    CombTables T;

    // Sweep A: Same field F_3[x]/(x^3 + 2x + 1) and base 7-NRC {0..6} (reproduces Comp Result 5(1))
    GF27 F1({1, 2, 0});
    std::array<std::array<uint8_t, 5>, 7> baseA{};
    std::array<uint8_t, 7> tsA = {0, 1, 2, 3, 4, 5, 6};
    for (int i = 0; i < 7; ++i) {
        uint8_t t = tsA[i], p = 1;
        baseA[i][0] = 1;
        for (int j = 1; j < 5; ++j) { p = F1.mul[p][t]; baseA[i][j] = p; }
    }
    auto rA = run_sweep(F1, T, baseA, true, tsA);
    std::cout << "[Sweep A: F_3[x]/(x^3+2x+1), base={0..6}] pts=" << rA.total_pts
              << " valid=" << rA.valid_8 << " nrc=" << rA.nrc_cnt << "(rk69=" << rA.nrc_rk69
              << ", closed_ker_ok=" << rA.closed_ker_ok << ") non_nrc=" << rA.non_nrc_cnt
              << "(rk70=" << rA.non_nrc_rk70 << ") unexpected=" << rA.unexpected << "\n";
    if (rA.total_pts != 551881 || rA.valid_8 != 123608 || rA.nrc_cnt != 21 ||
        rA.nrc_rk69 != 21 || rA.closed_ker_ok != 20 || rA.non_nrc_cnt != 123587 ||
        rA.non_nrc_rk70 != 123587 || rA.unexpected != 0) {
        std::cerr << "FAIL Sweep A!\n"; return 1;
    }

    // Sweep B: DIFFERENT irreducible poly F_3[x]/(x^3 + 2x^2 + 1) & DIFFERENT base 7-NRC orbit (incl. infinity!)
    GF27 F2({1, 0, 2});
    std::array<std::array<uint8_t, 5>, 7> baseB{};
    std::array<uint8_t, 7> tsB = {0, 1, 2, 3, 4, 9, 0}; // 0, 1, 2, x, x+1, x^2, inf
    for (int i = 0; i < 6; ++i) {
        uint8_t t = tsB[i], p = 1;
        baseB[i][0] = 1;
        for (int j = 1; j < 5; ++j) { p = F2.mul[p][t]; baseB[i][j] = p; }
    }
    baseB[6] = {0, 0, 0, 0, 1};
    auto rB = run_sweep(F2, T, baseB, false, tsB);
    std::cout << "[Sweep B: F_3[x]/(x^3+2x^2+1), distinct 7-NRC w/ inf] pts=" << rB.total_pts
              << " valid=" << rB.valid_8 << " nrc=" << rB.nrc_cnt << "(rk69=" << rB.nrc_rk69
              << ") non_nrc=" << rB.non_nrc_cnt << "(rk70=" << rB.non_nrc_rk70
              << ") unexpected=" << rB.unexpected << "\n";
    if (rB.total_pts != 551881 || rB.nrc_cnt != 21 || rB.nrc_rk69 != 21 ||
        rB.non_nrc_rk70 != rB.non_nrc_cnt || rB.unexpected != 0) {
        std::cerr << "FAIL Sweep B!\n"; return 1;
    }

    std::cout << "CLEANROOM_PG4_27_V2_PASS\n";
    return 0;
}
