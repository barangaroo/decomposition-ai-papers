#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using namespace std;

static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
static constexpr uint8_t GF4_FROB[4] = {0, 1, 3, 2};

static uint8_t dist_KT[16384];
static uint16_t mul2_tab[16384];
static uint16_t mul3_tab[16384];
static uint8_t zero_mask_tab[16384];

static constexpr uint8_t ROW5_U[9] = {1, 0, 1, 0, 1, 1, 1, 1, 1};
static constexpr uint8_t ROW6_U[9] = {0, 1, 0, 1, 1, 1, 2, 2, 3};

using Mat = vector<vector<uint8_t>>;

static Mat rref(Mat A) {
    int m = static_cast<int>(A.size());
    int n = static_cast<int>(A[0].size());
    int r = 0;
    for (int c = 0; c < n && r < m; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i) if (A[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(A[r], A[piv]);
        uint8_t inv = GF4_INV[A[r][c]];
        for (int j = c; j < n; ++j) A[r][j] = GF4_MUL[A[r][j]][inv];
        for (int i = 0; i < m; ++i) {
            if (i != r && A[i][c]) {
                uint8_t f = A[i][c];
                for (int j = c; j < n; ++j) A[i][j] ^= GF4_MUL[f][A[r][j]];
            }
        }
        ++r;
    }
    return A;
}

static int gf4_rank(Mat A) {
    A = rref(std::move(A));
    int rk = 0;
    for (const auto& row : A) {
        bool nz = false;
        for (auto x : row) if (x) { nz = true; break; }
        if (nz) rk++;
    }
    return rk;
}

static int dim_W(const Mat& G1, const Mat& G2) {
    int k = static_cast<int>(G1.size());
    int n = static_cast<int>(G1[0].size());
    Mat M(n, vector<uint8_t>(k * k, 0));
    for (int r = 0; r < n; ++r)
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                M[r][i * k + j] = GF4_MUL[G1[i][r]][G2[j][r]];
    return gf4_rank(std::move(M));
}

static Mat gf4_dual(Mat G) {
    G = rref(std::move(G));
    int k = static_cast<int>(G.size());
    int n = static_cast<int>(G[0].size());
    vector<int> piv_cols;
    vector<bool> is_piv(n, false);
    for (int i = 0; i < k; ++i)
        for (int c = 0; c < n; ++c)
            if (G[i][c]) { piv_cols.push_back(c); is_piv[c] = true; break; }
    vector<int> free_cols;
    for (int c = 0; c < n; ++c) if (!is_piv[c]) free_cols.push_back(c);
    Mat H(n - k, vector<uint8_t>(n, 0));
    for (int i = 0; i < n - k; ++i) {
        int fc = free_cols[i];
        H[i][fc] = 1;
        for (int j = 0; j < k; ++j) H[i][piv_cols[j]] = G[j][fc];
    }
    return H;
}

static Mat permute_cols(const Mat& G, const array<int, 15>& p) {
    Mat R(G.size(), vector<uint8_t>(15, 0));
    for (size_t i = 0; i < G.size(); ++i)
        for (int j = 0; j < 15; ++j)
            R[i][p[j]] = G[i][j];
    return R;
}

static Mat frob_mat(Mat G) {
    for (auto& r : G) for (auto& x : r) x = GF4_FROB[x];
    return G;
}

static Mat rows_to_G(const array<uint16_t, 5>& rows) {
    Mat G(7, vector<uint8_t>(15, 0));
    for (int r = 0; r < 5; ++r) {
        G[r][r] = 1;
        G[r][7] = 1;
        for (int j = 0; j < 7; ++j)
            G[r][8 + j] = static_cast<uint8_t>((rows[r] >> (2 * j)) & 3u);
    }
    const int u_pos[9] = {5, 6, 8, 9, 10, 11, 12, 13, 14};
    for (int j = 0; j < 9; ++j) {
        G[5][u_pos[j]] = ROW5_U[j];
        G[6][u_pos[j]] = ROW6_U[j];
    }
    return G;
}

static bool diag_equiv(const Mat& H1, const Mat& G2, array<uint8_t, 15>* D_out = nullptr) {
    Mat Sys(56, vector<uint8_t>(15, 0));
    int row = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 7; ++j) {
            for (int c = 0; c < 15; ++c)
                Sys[row][c] = GF4_MUL[H1[i][c]][G2[j][c]];
            row++;
        }
    Mat R = rref(std::move(Sys));
    vector<int> piv_col;
    vector<bool> is_piv(15, false);
    int rk = 0;
    for (int i = 0; i < 56; ++i) {
        for (int c = 0; c < 15; ++c) {
            if (R[i][c]) { piv_col.push_back(c); is_piv[c] = true; rk++; break; }
        }
    }
    int nullity = 15 - rk;
    if (nullity == 0) return false;
    vector<int> free_c;
    for (int c = 0; c < 15; ++c) if (!is_piv[c]) free_c.push_back(c);
    if (nullity == 1) {
        int fc = free_c[0];
        array<uint8_t, 15> v{};
        v[fc] = 1;
        for (int i = 0; i < rk; ++i) {
            if (R[i][fc] == 0) return false;
            v[piv_col[i]] = R[i][fc];
        }
        if (D_out) *D_out = v;
        return true;
    }
    vector<array<uint8_t, 15>> basis;
    for (int fc : free_c) {
        array<uint8_t, 15> v{};
        v[fc] = 1;
        for (int i = 0; i < rk; ++i) v[piv_col[i]] = R[i][fc];
        basis.push_back(v);
    }
    int tot = 1 << (2 * min(nullity, 6));
    for (int m = 1; m < tot; ++m) {
        array<uint8_t, 15> v{};
        for (int b = 0; b < min(nullity, 6); ++b) {
            uint8_t sc = static_cast<uint8_t>((m >> (2 * b)) & 3u);
            if (!sc) continue;
            for (int c = 0; c < 15; ++c) v[c] ^= GF4_MUL[sc][basis[b][c]];
        }
        bool ok = true;
        for (int c = 0; c < 15; ++c) if (!v[c]) { ok = false; break; }
        if (ok) { if (D_out) *D_out = v; return true; }
    }
    return false;
}

static void init_tables() {
    array<array<uint8_t, 9>, 16> kt_words{};
    int idx = 0;
    for (uint8_t a = 0; a < 4; ++a)
        for (uint8_t b = 0; b < 4; ++b) {
            for (int j = 0; j < 9; ++j)
                kt_words[idx][j] = GF4_MUL[a][ROW5_U[j]] ^ GF4_MUL[b][ROW6_U[j]];
            idx++;
        }
    for (uint32_t m = 0; m < 16384; ++m) {
        uint8_t v[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
        uint16_t m2 = 0, m3 = 0;
        uint8_t zm = 0;
        for (int j = 0; j < 7; ++j) {
            uint8_t x = static_cast<uint8_t>((m >> (2 * j)) & 3u);
            v[j + 2] = x;
            m2 |= static_cast<uint16_t>(GF4_MUL[2][x] << (2 * j));
            m3 |= static_cast<uint16_t>(GF4_MUL[3][x] << (2 * j));
            if (x == 0) zm |= static_cast<uint8_t>(1u << j);
        }
        mul2_tab[m] = m2;
        mul3_tab[m] = m3;
        zero_mask_tab[m] = zm;
        uint8_t best = 9;
        for (int c = 0; c < 16; ++c) {
            uint8_t w = 0;
            for (int j = 0; j < 9; ++j) if (v[j] != kt_words[c][j]) w++;
            if (w < best) best = w;
        }
        dist_KT[m] = best;
    }
}

struct USym {
    array<int, 9> perm;
    array<uint8_t, 9> diag;
    bool frob;
    uint8_t row_scale;
};

static vector<USym> build_U_symmetries(bool include_frob) {
    const uint8_t pts[5][2] = {{1,0}, {0,1}, {1,1}, {1,2}, {1,3}};
    const int pairs[4][2] = {{0,2}, {1,3}, {4,5}, {6,7}};
    struct ProjMap {
        array<int, 4> pair_perm;
        array<uint8_t, 5> pt_scale;
        bool frob;
    };
    vector<ProjMap> pmaps;
    set<pair<array<int, 4>, bool>> seen_pm;

    for (int f = 0; f < (include_frob ? 2 : 1); ++f) {
        for (uint8_t a = 0; a < 4; ++a)
        for (uint8_t b = 0; b < 4; ++b)
        for (uint8_t c = 0; c < 4; ++c)
        for (uint8_t d = 0; d < 4; ++d) {
            uint8_t det = GF4_MUL[a][d] ^ GF4_MUL[b][c];
            if (!det) continue;
            auto apply = [&](int i) -> pair<uint8_t, uint8_t> {
                uint8_t x = f ? GF4_FROB[pts[i][0]] : pts[i][0];
                uint8_t y = f ? GF4_FROB[pts[i][1]] : pts[i][1];
                return {static_cast<uint8_t>(GF4_MUL[a][x] ^ GF4_MUL[b][y]),
                        static_cast<uint8_t>(GF4_MUL[c][x] ^ GF4_MUL[d][y])};
            };
            auto p4 = apply(4);
            if (p4.first != 1 || p4.second != 3) continue;
            array<int, 4> pp{};
            array<uint8_t, 5> sc{};
            sc[4] = 1;
            bool ok = true;
            for (int i = 0; i < 4; ++i) {
                auto pi = apply(i);
                int match = -1;
                uint8_t s = 0;
                for (int t = 0; t < 4; ++t) {
                    for (uint8_t lam = 1; lam <= 3; ++lam) {
                        if (GF4_MUL[lam][pts[t][0]] == pi.first && GF4_MUL[lam][pts[t][1]] == pi.second) {
                            match = t; s = lam; break;
                        }
                    }
                    if (match != -1) break;
                }
                if (match == -1) { ok = false; break; }
                pp[i] = match; sc[i] = s;
            }
            if (ok && seen_pm.insert({pp, f != 0}).second) pmaps.push_back({pp, sc, f != 0});
        }
    }
    vector<USym> syms;
    for (const auto& pm : pmaps) {
        for (int sw = 0; sw < 16; ++sw) {
            USym s{};
            s.frob = pm.frob;
            s.perm[8] = 8; s.diag[8] = 1;
            for (int i = 0; i < 4; ++i) {
                int t = pm.pair_perm[i];
                int b = (sw >> i) & 1;
                int src0 = pairs[i][0], src1 = pairs[i][1];
                int dst0 = pairs[t][b], dst1 = pairs[t][1 - b];
                uint8_t d = GF4_INV[pm.pt_scale[i]];
                s.perm[src0] = dst0; s.diag[src0] = d;
                s.perm[src1] = dst1; s.diag[src1] = d;
            }
            for (uint8_t rs = 1; rs <= 3; ++rs) {
                s.row_scale = rs;
                syms.push_back(s);
            }
        }
    }
    return syms;
}

static uint16_t apply_usym(uint16_t v_pack, const USym& s) {
    uint8_t u[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
    for (int j = 0; j < 7; ++j) u[j + 2] = static_cast<uint8_t>((v_pack >> (2 * j)) & 3u);
    uint8_t w[9]{};
    for (int j = 0; j < 9; ++j) {
        uint8_t x = s.frob ? GF4_FROB[u[j]] : u[j];
        x = GF4_MUL[x][s.diag[j]];
        x = GF4_MUL[x][s.row_scale];
        w[s.perm[j]] = x;
    }
    uint8_t a = w[0], b = w[1];
    uint16_t res = 0;
    for (int j = 0; j < 7; ++j) {
        uint8_t val = w[j + 2] ^ GF4_MUL[a][ROW5_U[j + 2]] ^ GF4_MUL[b][ROW6_U[j + 2]];
        res |= static_cast<uint16_t>(val << (2 * j));
    }
    return res;
}

// Canonicalize a code G to ALL its normalized forms under a chosen weight-6 dual support T?
// Even better: to test monomial equivalence between ANY two [15,7,7]_4 codes G1 and G2,
// compute a canonical signature from S6_dual or directly test via S6_dual + triple-co-occurrence backtrack!
struct CodeData {
    array<uint16_t, 5> rows;
    Mat G, H, Gbar;
    array<uint32_t, 16> wd, dwd;
    vector<uint32_t> S7, S8, S6d;
    vector<uint8_t> in_S7, in_S6d;
    uint8_t trip_c7[15][15][15];
    uint8_t trip_c6d[15][15][15];
    uint8_t pair_c7[15][15];
    uint8_t pair_c6d[15][15];
    array<int, 15> deg7, deg6d;
};

static CodeData build_code_data(const array<uint16_t, 5>& rows) {
    CodeData cd;
    cd.rows = rows;
    cd.G = rows_to_G(rows);
    cd.H = gf4_dual(cd.G);
    cd.Gbar = frob_mat(cd.G);
    cd.wd.fill(0); cd.dwd.fill(0);
    cd.in_S7.assign(32768, 0);
    cd.in_S6d.assign(32768, 0);

    auto gen = [](const Mat& M, array<uint32_t, 16>& wd, vector<uint32_t>& Sa, int wa, vector<uint32_t>* Sb, int wb) {
        int k = static_cast<int>(M.size());
        vector<uint32_t> rlo(k, 0), rhi(k, 0);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < 15; ++j) {
                if (M[i][j] & 1) rlo[i] |= (1u << j);
                if (M[i][j] & 2) rhi[i] |= (1u << j);
            }
        vector<uint32_t> clo = {0}, chi = {0};
        clo.reserve(1u << (2 * k)); chi.reserve(1u << (2 * k));
        for (int i = 0; i < k; ++i) {
            size_t sz = clo.size();
            uint32_t slo[4] = {0, rlo[i], rhi[i], rlo[i] ^ rhi[i]};
            uint32_t shi[4] = {0, rhi[i], rlo[i] ^ rhi[i], rlo[i]};
            for (int s = 1; s <= 3; ++s)
                for (size_t idx = 0; idx < sz; ++idx) {
                    clo.push_back(clo[idx] ^ slo[s]);
                    chi.push_back(chi[idx] ^ shi[s]);
                }
        }
        set<uint32_t> sa, sb;
        for (size_t idx = 0; idx < clo.size(); ++idx) {
            uint32_t m = clo[idx] | chi[idx];
            int w = __builtin_popcount(m);
            wd[w]++;
            if (w == wa) sa.insert(m);
            if (Sb && w == wb) sb.insert(m);
        }
        Sa.assign(sa.begin(), sa.end());
        if (Sb) Sb->assign(sb.begin(), sb.end());
    };
    gen(cd.G, cd.wd, cd.S7, 7, &cd.S8, 8);
    gen(cd.H, cd.dwd, cd.S6d, 6, nullptr, -1);
    for (uint32_t m : cd.S7) cd.in_S7[m] = 1;
    for (uint32_t m : cd.S6d) cd.in_S6d[m] = 1;

    cd.deg7.fill(0); cd.deg6d.fill(0);
    for (uint32_t m : cd.S7) for (int i = 0; i < 15; ++i) if (m & (1u << i)) cd.deg7[i]++;
    for (uint32_t m : cd.S6d) for (int i = 0; i < 15; ++i) if (m & (1u << i)) cd.deg6d[i]++;
    for (int i = 0; i < 15; ++i)
        for (int j = 0; j < 15; ++j) {
            uint32_t m = (1u << i) | (1u << j);
            uint8_t c7 = 0, c6 = 0;
            for (uint32_t b : cd.S7) if ((b & m) == m) c7++;
            for (uint32_t b : cd.S6d) if ((b & m) == m) c6++;
            cd.pair_c7[i][j] = c7;
            cd.pair_c6d[i][j] = c6;
        }
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            for (int l = j + 1; l < 15; ++l) {
                uint32_t m = (1u << i) | (1u << j) | (1u << l);
                uint8_t c7 = 0, c6 = 0;
                for (uint32_t b : cd.S7) if ((b & m) == m) c7++;
                for (uint32_t b : cd.S6d) if ((b & m) == m) c6++;
                cd.trip_c7[i][j][l] = cd.trip_c7[i][l][j] = cd.trip_c7[j][i][l] =
                cd.trip_c7[j][l][i] = cd.trip_c7[l][i][j] = cd.trip_c7[l][j][i] = c7;
                cd.trip_c6d[i][j][l] = cd.trip_c6d[i][l][j] = cd.trip_c6d[j][i][l] =
                cd.trip_c6d[j][l][i] = cd.trip_c6d[l][i][j] = cd.trip_c6d[l][j][i] = c6;
            }
    return cd;
}

static uint32_t apply_perm_mask(uint32_t m, const array<int, 15>& p) {
    uint32_t r = 0;
    while (m) {
        int b = __builtin_ctz(m);
        r |= (1u << p[b]);
        m &= m - 1;
    }
    return r;
}

// Find ALL support isomorphisms S7(A) -> S7(B) AND S6d(A) -> S6d(B) (or stop at first monomial/semilinear equiv!)
// Uses point degree + pair + triple invariants of BOTH S7 and S6d -> ultra fast!
static int find_equivs(const CodeData& A, const CodeData& B, bool find_all,
                       int& aut_supp_cnt, int& mon_cnt, int& frob_cnt,
                       array<int, 15>* first_mon_perm = nullptr,
                       array<uint8_t, 15>* first_mon_diag = nullptr) {
    aut_supp_cnt = mon_cnt = frob_cnt = 0;
    if (A.wd != B.wd || A.dwd != B.dwd) return 0;

    // Order vertices of A smartly: pick vertices with rarest (deg7, deg6d) or connected via rare triples
    // Compute vertex signature: (deg7, deg6d, sorted pair_c7, sorted pair_c6d, sorted trip_c7, sorted trip_c6d)
    auto vtx_sig = [](const CodeData& C, int v) {
        vector<int> sig;
        sig.push_back(C.deg7[v]);
        sig.push_back(C.deg6d[v]);
        vector<int> p7, p6;
        for (int j = 0; j < 15; ++j) if (j != v) { p7.push_back(C.pair_c7[v][j]); p6.push_back(C.pair_c6d[v][j]); }
        sort(p7.begin(), p7.end()); sort(p6.begin(), p6.end());
        sig.insert(sig.end(), p7.begin(), p7.end());
        sig.insert(sig.end(), p6.begin(), p6.end());
        vector<int> t7, t6;
        for (int j = 0; j < 15; ++j) if (j != v)
            for (int l = j + 1; l < 15; ++l) if (l != v) {
                t7.push_back(C.trip_c7[v][j][l]);
                t6.push_back(C.trip_c6d[v][j][l]);
            }
        sort(t7.begin(), t7.end()); sort(t6.begin(), t6.end());
        sig.insert(sig.end(), t7.begin(), t7.end());
        sig.insert(sig.end(), t6.begin(), t6.end());
        return sig;
    };
    vector<vector<int>> sigA(15), sigB(15);
    for (int i = 0; i < 15; ++i) { sigA[i] = vtx_sig(A, i); sigB[i] = vtx_sig(B, i); }
    vector<vector<int>> cands(15);
    for (int i = 0; i < 15; ++i) {
        for (int j = 0; j < 15; ++j) if (sigA[i] == sigB[j]) cands[i].push_back(j);
        if (cands[i].empty()) return 0;
    }

    // Order vertices by fewest candidates first (with tie-breaking to include rare triples early)
    vector<int> order(15);
    iota(order.begin(), order.end(), 0);
    // Greedy ordering: first pick vertex with smallest cand size, then pick vertices sharing rare pair/triple with placed!
    vector<int> placed_order;
    vector<bool> in_ord(15, false);
    for (int step = 0; step < 15; ++step) {
        int best = -1;
        pair<int, int> best_score = {1e9, 1e9};
        for (int v = 0; v < 15; ++v) {
            if (in_ord[v]) continue;
            // Count how many distinct trip values it forms with placed pairs
            int score2 = 0;
            if (placed_order.size() >= 2) {
                for (size_t a = 0; a < placed_order.size(); ++a)
                    for (size_t b = a + 1; b < placed_order.size(); ++b) {
                        uint8_t c6 = A.trip_c6d[placed_order[a]][placed_order[b]][v];
                        if (c6 == 0) score2 -= 100; // strongly prefer completing a special triple!
                    }
            }
            pair<int, int> sc = {static_cast<int>(cands[v].size()), score2};
            if (sc < best_score) { best_score = sc; best = v; }
        }
        placed_order.push_back(best);
        in_ord[best] = true;
    }

    array<int, 15> p{};
    p.fill(-1);
    bool usedB[15]{};
    bool stop = false;

    auto dfs = [&](auto&& self, int step) -> void {
        if (stop) return;
        if (step == 15) {
            // Check exact S6d and S7 preservation
            for (uint32_t m : A.S6d) if (!B.in_S6d[apply_perm_mask(m, p)]) return;
            for (uint32_t m : A.S7) if (!B.in_S7[apply_perm_mask(m, p)]) return;
            aut_supp_cnt++;
            array<uint8_t, 15> D{};
            if (diag_equiv(B.H, permute_cols(A.G, p), &D)) {
                mon_cnt++;
                if (mon_cnt == 1) {
                    if (first_mon_perm) *first_mon_perm = p;
                    if (first_mon_diag) *first_mon_diag = D;
                }
                if (!find_all) { stop = true; return; }
            }
            if (find_all || mon_cnt == 0) {
                if (diag_equiv(B.H, permute_cols(A.Gbar, p))) {
                    frob_cnt++;
                }
            }
            return;
        }
        int u = placed_order[step];
        for (int v : cands[u]) {
            if (usedB[v]) continue;
            bool ok = true;
            for (int a = 0; a < step && ok; ++a) {
                int ua = placed_order[a], va = p[ua];
                if (A.pair_c7[u][ua] != B.pair_c7[v][va] || A.pair_c6d[u][ua] != B.pair_c6d[v][va]) {
                    ok = false; break;
                }
                for (int b = a + 1; b < step; ++b) {
                    int ub = placed_order[b], vb = p[ub];
                    if (A.trip_c7[u][ua][ub] != B.trip_c7[v][va][vb] ||
                        A.trip_c6d[u][ua][ub] != B.trip_c6d[v][va][vb]) {
                        ok = false; break;
                    }
                }
            }
            if (!ok) continue;
            p[u] = v; usedB[v] = true;
            self(self, step + 1);
            usedB[v] = false; p[u] = -1;
            if (stop) return;
        }
    };
    dfs(dfs, 0);
    return mon_cnt;
}

struct Combo {
    uint16_t vec;
    uint8_t lw;
    uint8_t sum_a;
};

static vector<pair<array<uint16_t, 5>, uint64_t>> enumerate_all(bool include_frob, bool use_orb_filter, bool use_max_z, uint64_t& total_nodes) {
    auto syms = build_U_symmetries(include_frob);
    vector<uint16_t> all_cands;
    for (uint16_t m = 0; m < 16384; ++m) if (dist_KT[m] >= 5) all_cands.push_back(m);

    vector<bool> vis(16384, false);
    vector<pair<uint16_t, int>> orbits;
    vector<int> orb_id(16384, -1);
    for (uint16_t v : all_cands) {
        if (vis[v]) continue;
        set<uint16_t> orb;
        for (const auto& s : syms) orb.insert(apply_usym(v, s));
        int oi = static_cast<int>(orbits.size());
        for (uint16_t u : orb) { vis[u] = true; orb_id[u] = oi; }
        orbits.push_back({*orb.begin(), static_cast<int>(orb.size())});
    }

    static constexpr uint8_t MAX_Z[7] = {1, 1, 2, 2, 2, 2, 2};
    vector<pair<array<uint16_t, 5>, uint64_t>> out;
    total_nodes = 0;

    for (size_t oi = 0; oi < orbits.size(); ++oi) {
        uint16_t row0 = orbits[oi].first;
        uint64_t weight = static_cast<uint64_t>(orbits[oi].second);
        array<uint16_t, 5> cur_rows{};
        cur_rows[0] = row0;
        array<uint8_t, 7> cz0{};
        uint8_t zm0 = zero_mask_tab[row0];
        for (int j = 0; j < 7; ++j) if (zm0 & (1u << j)) cz0[j]++;

        vector<Combo> combos0 = {{row0, 1, 1}, {mul2_tab[row0], 1, 2}, {mul3_tab[row0], 1, 3}};
        vector<uint16_t> cands1;
        for (uint16_t v : all_cands) {
            if (v == row0) continue;
            if (use_orb_filter && orb_id[v] < static_cast<int>(oi)) continue;
            if (use_max_z) {
                uint8_t zm = zero_mask_tab[v];
                bool zok = true;
                for (int j = 0; j < 7; ++j) if ((zm & (1u << j)) && cz0[j] + 1 > MAX_Z[j]) { zok = false; break; }
                if (!zok) continue;
            }
            if (dist_KT[v ^ row0] < 5) continue;
            if (dist_KT[v ^ mul2_tab[row0]] < 4) continue;
            if (dist_KT[v ^ mul3_tab[row0]] < 4) continue;
            cands1.push_back(v);
        }

        auto bt = [&](auto&& self, int r, const vector<uint16_t>& cands,
                      const vector<Combo>& combos, array<uint8_t, 7> cz) -> void {
            total_nodes++;
            int rem = 5 - r;
            if (static_cast<int>(cands.size()) < rem) return;
            if (r == 4) {
                for (uint16_t v : cands) {
                    if (use_max_z) {
                        uint8_t zm = zero_mask_tab[v];
                        bool zok = true;
                        for (int j = 0; j < 7; ++j) if ((zm & (1u << j)) && cz[j] + 1 > MAX_Z[j]) { zok = false; break; }
                        if (!zok) continue;
                    }
                    bool ok = true;
                    for (const auto& cb : combos) {
                        uint8_t tw = static_cast<uint8_t>((cb.lw + 1) + ((cb.sum_a ^ 1u) != 0 ? 1 : 0));
                        if (dist_KT[cb.vec ^ v] < 7 - tw) { ok = false; break; }
                    }
                    if (ok) {
                        cur_rows[4] = v;
                        out.push_back({cur_rows, weight});
                    }
                }
                return;
            }
            vector<uint16_t> nxt;
            vector<Combo> new_cb, all_cb;
            for (size_t idx = 0; idx + static_cast<size_t>(rem) <= cands.size(); ++idx) {
                uint16_t v = cands[idx];
                array<uint8_t, 7> ncz = cz;
                if (use_max_z) {
                    uint8_t zm = zero_mask_tab[v];
                    bool zok = true;
                    for (int j = 0; j < 7; ++j) if ((zm & (1u << j)) && ++ncz[j] > MAX_Z[j]) { zok = false; break; }
                    if (!zok) continue;
                }
                cur_rows[r] = v;
                uint16_t v2 = mul2_tab[v], v3 = mul3_tab[v];
                new_cb.clear();
                new_cb.push_back({v, 1, 1});
                new_cb.push_back({v2, 1, 2});
                new_cb.push_back({v3, 1, 3});
                for (const auto& cb : combos) {
                    uint8_t nlw = static_cast<uint8_t>(cb.lw + 1);
                    new_cb.push_back({static_cast<uint16_t>(cb.vec ^ v), nlw, static_cast<uint8_t>(cb.sum_a ^ 1u)});
                    new_cb.push_back({static_cast<uint16_t>(cb.vec ^ v2), nlw, static_cast<uint8_t>(cb.sum_a ^ 2u)});
                    new_cb.push_back({static_cast<uint16_t>(cb.vec ^ v3), nlw, static_cast<uint8_t>(cb.sum_a ^ 3u)});
                }
                nxt.clear();
                for (size_t j = idx + 1; j < cands.size(); ++j) {
                    uint16_t w = cands[j];
                    if (use_max_z) {
                        uint8_t wzm = zero_mask_tab[w];
                        bool wzok = true;
                        for (int c = 0; c < 7; ++c) if ((wzm & (1u << c)) && ncz[c] + 1 > MAX_Z[c]) { wzok = false; break; }
                        if (!wzok) continue;
                    }
                    bool ok = true;
                    for (const auto& nc : new_cb) {
                        uint8_t tw = static_cast<uint8_t>((nc.lw + 1) + ((nc.sum_a ^ 1u) != 0 ? 1 : 0));
                        if (dist_KT[nc.vec ^ w] < 7 - tw) { ok = false; break; }
                    }
                    if (ok) nxt.push_back(w);
                }
                if (static_cast<int>(nxt.size()) < rem - 1) continue;
                all_cb = combos;
                all_cb.insert(all_cb.end(), new_cb.begin(), new_cb.end());
                self(self, r + 1, nxt, all_cb, ncz);
            }
        };
        bt(bt, 1, cands1, combos0, cz0);
    }
    return out;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    init_tables();

    // 1. Run THREE independent enumerations:
    //    (A) Semilinear + orb_id + MAX_Z (fast)
    //    (B) Pure Monomial, NO orb_id, WITH MAX_Z (exact normalized count!)
    //    (C) Pure Monomial, NO orb_id, NO MAX_Z (100% unpruned cross-check!)
    uint64_t nA = 0, nB = 0, nC = 0;
    auto solsA = enumerate_all(true, true, true, nA);
    auto solsB = enumerate_all(false, false, true, nB);
    auto solsC = enumerate_all(false, false, false, nC);

    uint64_t normB = 0, normC = 0;
    for (const auto& [r, w] : solsB) normB += w * 24ULL; // 4! = 24 permutations of rows 1..4
    for (const auto& [r, w] : solsC) normC += w * 24ULL;
    cout << "=== Independent Lossless Enumeration Cross-Check ===\n";
    cout << "  (A) Semilinear + orb_id + MAX_Z:       nodes=" << nA << ", raw_sols=" << solsA.size() << "\n";
    cout << "  (B) Pure Monomial, NO orb_id, MAX_Z:   nodes=" << nB << ", raw_sols=" << solsB.size()
         << ", total normalized |N|=" << normB << "\n";
    cout << "  (C) Pure Monomial, NO orb_id, NO MAX_Z:nodes=" << nC << ", raw_sols=" << solsC.size()
         << ", total normalized |N|=" << normC << "\n";
    if (normB != normC || solsB.size() != solsC.size()) {
        cerr << "ERROR: MAX_Z pruning mismatch!\n";
        return 1;
    }
    cout << "  EXACT MATCH between MAX_Z and NO-MAX_Z unpruned enumeration!\n\n";

    // 2. Exact Monomial Classification of ALL solsB (pure monomial, no orb_id -> covers EVERY normalized matrix!)
    vector<CodeData> classes;
    vector<uint64_t> class_norm_cnt;
    vector<uint64_t> class_rawB_cnt;

    for (size_t idx = 0; idx < solsB.size(); ++idx) {
        CodeData cd = build_code_data(solsB[idx].first);
        uint64_t w = solsB[idx].second * 24ULL;
        int matched = -1;
        for (size_t ci = 0; ci < classes.size(); ++ci) {
            int as = 0, mc = 0, fc = 0;
            if (find_equivs(cd, classes[ci], false, as, mc, fc) > 0) {
                matched = static_cast<int>(ci);
                break;
            }
        }
        if (matched == -1) {
            classes.push_back(std::move(cd));
            class_norm_cnt.push_back(w);
            class_rawB_cnt.push_back(1);
        } else {
            class_norm_cnt[matched] += w;
            class_rawB_cnt[matched]++;
        }
    }

    cout << "=== EXACT COMPLETE CLASSIFICATION OF ALL [15, 7, >=7]_4 CODES ===\n";
    cout << "Total monomial equivalence classes: " << classes.size() << "\n\n";

    uint64_t expected_norm_total = 0;
    for (size_t ci = 0; ci < classes.size(); ++ci) {
        const auto& C = classes[ci];
        int as = 0, paut_mon = 0, paut_frob = 0;
        find_equivs(C, C, true, as, paut_mon, paut_frob);
        // Check ProjDiagAut nullity
        Mat Sys(56, vector<uint8_t>(15, 0));
        int row = 0;
        for (int i = 0; i < 8; ++i)
            for (int j = 0; j < 7; ++j) {
                for (int c = 0; c < 15; ++c) Sys[row][c] = GF4_MUL[C.H[i][c]][C.G[j][c]];
                row++;
            }
        int diag_null = 15 - gf4_rank(Sys);
        int dW_self = dim_W(C.G, C.G);
        int dW_frob = dim_W(C.G, C.Gbar);

        // Self-intersection counts
        int c77 = 0, c78 = 0, c87 = 0;
        for (uint32_t a : C.S7) {
            for (uint32_t b : C.S7) if ((a & b) == 0) c77++;
            for (uint32_t b : C.S8) if ((a & b) == 0) c78++;
        }
        for (uint32_t a : C.S8)
            for (uint32_t b : C.S7) if ((a & b) == 0) c87++;

        uint64_t expected_N = (414720ULL * static_cast<uint64_t>(C.S6d.size())) / static_cast<uint64_t>(paut_mon);
        expected_norm_total += expected_N;

        cout << "Class M_" << ci << ":\n";
        cout << "  W(C):     ";
        for (int w = 7; w <= 15; ++w) cout << "A" << w << "=" << C.wd[w] << (w < 15 ? ", " : "\n");
        cout << "  W(C^perp):";
        for (int w = 6; w <= 15; ++w) cout << "B" << w << "=" << C.dwd[w] << (w < 15 ? ", " : "\n");
        cout << "  |S_7|=" << C.S7.size() << ", |S_8|=" << C.S8.size() << ", |S_6(C^perp)|=" << C.S6d.size() << "\n";
        cout << "  |Aut(S_7, S_6d)|=" << as << ", |PAut_mon|=" << paut_mon
             << ", |PAut_frob_coset|=" << paut_frob << ", |PAut_semi|=" << (paut_mon + paut_frob)
             << ", DiagAut_nullity=" << diag_null << "\n";
        cout << "  dim W(G,G)=" << dW_self << ", dim W(G,Gbar)=" << dW_frob
             << ", self-disjoint=(7x7:" << c77 << ", 7x8:" << c78 << ", 8x7:" << c87 << ")\n";
        cout << "  Normalized |N(M_" << ci << ")|: observed=" << class_norm_cnt[ci]
             << ", Orbit-Stabilizer predicted=" << expected_N
             << (class_norm_cnt[ci] == expected_N ? " [EXACT MATCH!]" : " [MISMATCH!]") << "\n";
        cout << "  Canonical Generator Matrix G_" << ci << " (7 x 15):\n";
        for (int r = 0; r < 7; ++r) {
            cout << "    [";
            for (int c = 0; c < 15; ++c) cout << (int)C.G[r][c] << (c < 14 ? "," : "]\n");
        }
        // Print degree/pair/triple histograms
        map<int, int> h7, h6, t7, t6;
        for (int i = 0; i < 15; ++i) { h7[C.deg7[i]]++; h6[C.deg6d[i]]++; }
        for (int i = 0; i < 15; ++i)
            for (int j = i + 1; j < 15; ++j)
                for (int l = j + 1; l < 15; ++l) {
                    t7[C.trip_c7[i][j][l]]++;
                    t6[C.trip_c6d[i][j][l]]++;
                }
        cout << "  deg(S_7): "; for (auto [k, v] : h7) cout << k << ":" << v << " ";
        cout << "| deg(S_6d): "; for (auto [k, v] : h6) cout << k << ":" << v << " ";
        cout << "\n  trip(S_7): "; for (auto [k, v] : t7) cout << k << ":" << v << " ";
        cout << "\n  trip(S_6d): "; for (auto [k, v] : t6) cout << k << ":" << v << " ";
        cout << "\n\n";
    }

    cout << "TOTAL |N| observed=" << normB << ", Orbit-Stabilizer sum=" << expected_norm_total
         << (normB == expected_norm_total ? " [100% EXACT ORBIT-STABILIZER CLOSURE!]" : " [MISMATCH!]") << "\n";

    // Also check if any two distinct monomial classes are Frobenius-conjugate (semilinear equiv)!
    cout << "\nSemilinear (Frobenius) equivalence check across distinct monomial classes:\n";
    for (size_t i = 0; i < classes.size(); ++i) {
        for (size_t j = i + 1; j < classes.size(); ++j) {
            int as = 0, mc = 0, fc = 0;
            find_equivs(classes[i], classes[j], true, as, mc, fc);
            if (fc > 0) cout << "  M_" << i << " and M_" << j << " are Frobenius-conjugate (fc=" << fc << ")!\n";
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "Total elapsed: " << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms\n";
    return 0;
}
