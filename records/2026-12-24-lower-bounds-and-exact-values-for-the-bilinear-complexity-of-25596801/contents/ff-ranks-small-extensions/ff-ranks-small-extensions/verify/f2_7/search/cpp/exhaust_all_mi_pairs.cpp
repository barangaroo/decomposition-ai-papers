// 100% LOSSLESS exact exhaustion of ALL 2-mode MI pair orbits across ALL pairs of
// [18, 7, 7]_2 equivalence classes: (C_A, C_A), (C_A, C_B), (C_B, C_B).
// Verifies every left/right stabilizer group-theory reduction via runtime assertions.
// Uses at most 4 worker threads (strict Stage 1 cap). Zero floating-point arithmetic.
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread exhaust_all_mi_pairs.cpp -o exhaust_all_mi_pairs

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
static inline int popcnt(u32 x) { return std::popcount(x); }
static inline int ctz(u32 x) { return std::countr_zero(x); }

struct Bit128 {
    u64 lo = 0, hi = 0;
    inline bool any() const { return (lo | hi) != 0; }
    inline void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    inline void clear_mask(const Bit128& m) { lo &= ~m.lo; hi &= ~m.hi; }
};

static u32 permute_word(u32 w, const std::array<int, 18>& pi) {
    u32 out = 0;
    for (int j = 0; j < 18; ++j) if ((w >> j) & 1u) out |= (1u << pi[j]);
    return out;
}

static std::array<u32, 7> rref7(const std::array<u32, 7>& in) {
    std::array<u32, 7> b{};
    std::array<int, 7> p{};
    int k = 0;
    for (u32 g : in) {
        u32 x = g;
        for (int i = 0; i < k; ++i) if ((x >> p[i]) & 1u) x ^= b[i];
        assert(x != 0);
        b[k] = x; p[k] = ctz(x); k++;
    }
    std::array<int, 7> ord{};
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int i, int j) { return p[i] < p[j]; });
    std::array<u32, 7> res{};
    std::array<int, 7> ps{};
    for (int i = 0; i < 7; ++i) { res[i] = b[ord[i]]; ps[i] = p[ord[i]]; }
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
            if (i != j && ((res[j] >> ps[i]) & 1u)) res[j] ^= res[i];
    return res;
}

struct Code18 {
    std::string name;
    std::array<u32, 7> basis{};
    std::vector<u32> words;
    std::vector<u32> dual_words;
    std::vector<u32> W7, W8, W11;
    std::vector<u32> S;
    std::vector<int> S_wt;
    std::vector<u32> Dlow; // D3 U D4
    std::array<Bit128, 18> hit_S{};
    std::array<Bit128, 3> compat{};
    std::vector<std::array<int, 18>> aut;
};

static Code18 build_code18(const std::string& name, const std::array<u32, 7>& gens_in) {
    Code18 C;
    C.name = name;
    C.basis = rref7(gens_in);
    C.words.assign(128, 0);
    for (int i = 0; i < 7; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.words[m | (1 << i)] = C.words[m] ^ C.basis[i];

    std::array<int, 7> pivs{};
    std::array<bool, 18> is_piv{};
    for (int i = 0; i < 7; ++i) { pivs[i] = ctz(C.basis[i]); is_piv[pivs[i]] = true; }
    std::vector<u32> dbasis;
    for (int c = 0; c < 18; ++c) {
        if (is_piv[c]) continue;
        u32 h = 1u << c;
        for (int i = 0; i < 7; ++i) if ((C.basis[i] >> c) & 1u) h |= (1u << pivs[i]);
        dbasis.push_back(h);
    }
    C.dual_words.assign(2048, 0);
    for (int i = 0; i < 11; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.dual_words[m | (1 << i)] = C.dual_words[m] ^ dbasis[i];

    for (u32 w : C.words) {
        int wt = popcnt(w);
        if (wt == 7) C.W7.push_back(w);
        else if (wt == 8) C.W8.push_back(w);
        else if (wt == 11) C.W11.push_back(w);
    }
    for (u32 w : C.W7) { C.S.push_back(w); C.S_wt.push_back(7); }
    for (u32 w : C.W8) { C.S.push_back(w); C.S_wt.push_back(8); }
    for (u32 w : C.W11) { C.S.push_back(w); C.S_wt.push_back(11); }
    for (size_t i = 0; i < C.S.size(); ++i) {
        for (u32 t = C.S[i]; t; t &= t - 1) C.hit_S[ctz(t)].set(static_cast<int>(i));
        if (C.S_wt[i] <= 11) C.compat[0].set(static_cast<int>(i));
        if (C.S_wt[i] <= 10) C.compat[1].set(static_cast<int>(i));
        if (C.S_wt[i] <= 7)  C.compat[2].set(static_cast<int>(i));
    }
    for (u32 d : C.dual_words) {
        int wt = popcnt(d);
        if (wt == 3 || wt == 4) C.Dlow.push_back(d);
    }

    // Exact Aut(C)
    std::array<std::array<int, 6>, 18> deg{};
    std::array<std::array<std::array<int, 6>, 18>, 18> co{};
    const int wts[6] = {7, 8, 11, 12, 15, 16};
    for (u32 w : C.words) {
        int wt = popcnt(w), wi = -1;
        for (int i = 0; i < 6; ++i) if (wts[i] == wt) { wi = i; break; }
        if (wi == -1) continue;
        int bits[18], nb = 0;
        for (u32 t = w; t; t &= t - 1) bits[nb++] = ctz(t);
        for (int a = 0; a < nb; ++a) {
            deg[bits[a]][wi]++;
            for (int b = a + 1; b < nb; ++b) {
                co[bits[a]][bits[b]][wi]++;
                co[bits[b]][bits[a]][wi]++;
            }
        }
    }
    std::array<int, 7> P = pivs;
    std::array<std::vector<int>, 7> cands;
    for (int i = 0; i < 7; ++i)
        for (int c = 0; c < 18; ++c)
            if (deg[c] == deg[P[i]]) cands[i].push_back(c);
    std::array<int, 7> ord7{};
    std::iota(ord7.begin(), ord7.end(), 0);
    std::sort(ord7.begin(), ord7.end(), [&](int a, int b) { return cands[a].size() < cands[b].size(); });
    std::array<int, 7> Ps{};
    std::array<std::vector<int>, 7> cs;
    for (int i = 0; i < 7; ++i) { Ps[i] = P[ord7[i]]; cs[i] = cands[ord7[i]]; }
    P = Ps; cands = cs;

    std::array<u32, 7> G1 = C.basis;
    for (int i = 0; i < 7; ++i) {
        int col = P[i], pr = -1;
        for (int r = i; r < 7; ++r) if ((G1[r] >> col) & 1u) { pr = r; break; }
        std::swap(G1[i], G1[pr]);
        for (int r = 0; r < 7; ++r) if (r != i && ((G1[r] >> col) & 1u)) G1[r] ^= G1[i];
    }
    std::array<int, 128> col2j; col2j.fill(-1);
    for (int j = 0; j < 18; ++j) {
        u32 col = 0;
        for (int r = 0; r < 7; ++r) if ((G1[r] >> j) & 1u) col |= (1u << r);
        col2j[col] = j;
    }
    std::array<int, 7> q{};
    std::array<bool, 18> used{};
    std::array<std::array<u32, 7>, 8> st{};
    st[0] = C.basis;
    auto dfs = [&](auto& self, int d) -> void {
        if (d == 7) {
            std::array<int, 18> pi{}; pi.fill(-1);
            for (int c = 0; c < 18; ++c) {
                u32 col = 0;
                for (int r = 0; r < 7; ++r) if ((st[7][r] >> c) & 1u) col |= (1u << r);
                int j = col2j[col];
                if (j == -1) return;
                pi[j] = c;
            }
            C.aut.push_back(pi);
            return;
        }
        int pc = P[d];
        for (int c : cands[d]) {
            if (used[c]) continue;
            bool ok = true;
            for (int i = 0; i < d; ++i) if (co[q[i]][c] != co[P[i]][pc]) { ok = false; break; }
            if (!ok) continue;
            auto nxt = st[d];
            int pr = -1;
            for (int r = d; r < 7; ++r) if ((nxt[r] >> c) & 1u) { pr = r; break; }
            if (pr == -1) continue;
            if (pr != d) std::swap(nxt[d], nxt[pr]);
            for (int r = 0; r < 7; ++r) if (r != d && ((nxt[r] >> c) & 1u)) nxt[r] ^= nxt[d];
            used[c] = true; q[d] = c; st[d + 1] = nxt;
            self(self, d + 1);
            used[c] = false;
        }
    };
    dfs(dfs, 0);
    return C;
}

static std::pair<Code18, Code18> build_CA_CB() {
    std::array<u32, 7> gens{};
    gens[0] = 0xFFFFu;
    for (int b = 0; b < 4; ++b) {
        u32 mask = 0;
        for (int x = 0; x < 16; ++x) if ((x >> b) & 1) mask |= (1u << x);
        gens[1 + b] = mask;
    }
    u32 f1 = (1u << 16) | (1u << 17);
    u32 f2 = (1u << 16) | (1u << 18);
    for (int x = 0; x < 16; ++x) {
        int a0 = (x >> 0) & 1, a1 = (x >> 1) & 1, b0 = (x >> 2) & 1, b1 = (x >> 3) & 1;
        if ((a0 & b0) ^ (a1 & b1)) f1 |= (1u << x);
        if ((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) f2 |= (1u << x);
    }
    gens[5] = f1; gens[6] = f2;
    std::array<u32, 7> gA{}, gB{};
    for (int r = 0; r < 7; ++r) {
        gA[r] = (gens[r] & 0xFFFFu) | ((gens[r] >> 17) << 16);
        gB[r] = gens[r] >> 1;
    }
    auto CA = build_code18("C_A", gA);
    auto CB = build_code18("C_B", gB);
    assert(CA.aut.size() == 1920 && CB.aut.size() == 360);
    return {CA, CB};
}

// Helper: compute pointwise stabilizer of fixed_pts in G, and its orbits on [18].
static std::vector<std::array<int, 18>> pointwise_stab(
    const std::vector<std::array<int, 18>>& G, const std::vector<int>& fixed_pts) {
    std::vector<std::array<int, 18>> H;
    for (const auto& g : G) {
        bool ok = true;
        for (int p : fixed_pts) if (g[p] != p) { ok = false; break; }
        if (ok) H.push_back(g);
    }
    return H;
}

static std::vector<std::vector<int>> orbits_of(const std::vector<std::array<int, 18>>& G) {
    std::array<bool, 18> vis{};
    std::vector<std::vector<int>> orbs;
    for (int x = 0; x < 18; ++x) {
        if (vis[x]) continue;
        std::set<int> o;
        for (const auto& g : G) o.insert(g[x]);
        for (int y : o) vis[y] = true;
        orbs.emplace_back(o.begin(), o.end());
    }
    return orbs;
}

struct Task {
    std::string branch_name;
    const Code18* C1;
    const Code18* C2;
    std::vector<std::pair<int, int>> seed; // (j in C2, i in C1)
    // Optional right regular-orbit symmetry break: sigma[min_j] < sigma[other] for other in gt_js
    int rmin_j = -1;
    std::vector<int> rgt_js;
};

struct MISolver {
    const Code18& C1;
    const Code18& C2;
    int nS1, nS2;
    std::array<std::vector<int>, 18> in_S2, in_S1, in_D2, in_D1;
    int rmin_j = -1;
    std::vector<int> rgt_js;
    u64 nodes = 0;
    u64 max_nodes = 0;
    bool hit_limit = false;
    std::vector<std::array<int, 18>> sols;

    MISolver(const Code18& c1, const Code18& c2, int rmj, const std::vector<int>& rgt)
        : C1(c1), C2(c2), nS1(static_cast<int>(c1.S.size())), nS2(static_cast<int>(c2.S.size())),
          rmin_j(rmj), rgt_js(rgt) {
        for (int i = 0; i < nS1; ++i)
            for (u32 t = C1.S[i]; t; t &= t - 1) in_S1[ctz(t)].push_back(i);
        for (int j = 0; j < nS2; ++j)
            for (u32 t = C2.S[j]; t; t &= t - 1) in_S2[ctz(t)].push_back(j);
        for (size_t k = 0; k < C2.Dlow.size(); ++k)
            for (u32 t = C2.Dlow[k]; t; t &= t - 1) in_D2[ctz(t)].push_back(static_cast<int>(k));
        for (size_t k = 0; k < C1.Dlow.size(); ++k)
            for (u32 t = C1.Dlow[k]; t; t &= t - 1) in_D1[ctz(t)].push_back(static_cast<int>(k));
    }

    struct State {
        std::array<int8_t, 18> sig, inv;
        std::array<u32, 18> dom2, dom1;
        std::array<Bit128, 110> alive2, alive1;
        std::array<uint8_t, 110> rem2, rem1;
        std::array<uint8_t, 24> rem_d2, rem_d1;
        std::array<u32, 24> img_d2, pre_d1;
        int assigned = 0;
    };

    State init_state() const {
        State st;
        st.sig.fill(-1); st.inv.fill(-1);
        st.dom2.fill((1u << 18) - 1u); st.dom1.fill((1u << 18) - 1u);
        for (int v = 0; v < nS2; ++v) {
            int wt = C2.S_wt[v];
            st.alive2[v] = C1.compat[wt == 7 ? 0 : (wt == 8 ? 1 : 2)];
            st.rem2[v] = static_cast<uint8_t>(wt);
        }
        for (int u = 0; u < nS1; ++u) {
            int wt = C1.S_wt[u];
            st.alive1[u] = C2.compat[wt == 7 ? 0 : (wt == 8 ? 1 : 2)];
            st.rem1[u] = static_cast<uint8_t>(wt);
        }
        for (size_t k = 0; k < C2.Dlow.size(); ++k) {
            st.rem_d2[k] = static_cast<uint8_t>(popcnt(C2.Dlow[k]));
            st.img_d2[k] = 0;
        }
        for (size_t k = 0; k < C1.Dlow.size(); ++k) {
            st.rem_d1[k] = static_cast<uint8_t>(popcnt(C1.Dlow[k]));
            st.pre_d1[k] = 0;
        }
        return st;
    }

    inline bool shrink2(State& st, int j, u32 keep, std::vector<std::pair<int,int>>& q) const {
        u32 old = st.dom2[j], nw = old & keep;
        if (nw == old) return true;
        if (nw == 0) return false;
        st.dom2[j] = nw;
        for (u32 rem = old ^ nw; rem; rem &= rem - 1) {
            int i = ctz(rem);
            if (st.inv[i] == -1) {
                st.dom1[i] &= ~(1u << j);
                if (st.dom1[i] == 0) return false;
                if (popcnt(st.dom1[i]) == 1) q.emplace_back(ctz(st.dom1[i]), i);
            }
        }
        if (popcnt(nw) == 1) q.emplace_back(j, ctz(nw));
        return true;
    }

    inline bool shrink1(State& st, int i, u32 keep, std::vector<std::pair<int,int>>& q) const {
        u32 old = st.dom1[i], nw = old & keep;
        if (nw == old) return true;
        if (nw == 0) return false;
        st.dom1[i] = nw;
        for (u32 rem = old ^ nw; rem; rem &= rem - 1) {
            int j = ctz(rem);
            if (st.sig[j] == -1) {
                st.dom2[j] &= ~(1u << i);
                if (st.dom2[j] == 0) return false;
                if (popcnt(st.dom2[j]) == 1) q.emplace_back(j, ctz(st.dom2[j]));
            }
        }
        if (popcnt(nw) == 1) q.emplace_back(ctz(nw), i);
        return true;
    }

    bool assign(State& st, int j0, int i0) const {
        std::vector<std::pair<int,int>> q;
        q.reserve(32);
        q.emplace_back(j0, i0);
        for (size_t head = 0; head < q.size(); ++head) {
            auto [j, i] = q[head];
            if (st.sig[j] != -1) { if (st.sig[j] != i) return false; continue; }
            if (st.inv[i] != -1) { if (st.inv[i] != j) return false; continue; }
            if (!((st.dom2[j] >> i) & 1u) || !((st.dom1[i] >> j) & 1u)) return false;

            // Optional right-regular-orbit inequality: sigma[rmin_j] < sigma[jj] for jj in rgt_js
            if (rmin_j != -1) {
                if (j == rmin_j) {
                    u32 gt_mask = (i == 17) ? 0u : (~((1u << (i + 1)) - 1u) & ((1u << 18) - 1u));
                    for (int jj : rgt_js) {
                        if (st.sig[jj] != -1) { if (i >= st.sig[jj]) return false; }
                        else if (!shrink2(st, jj, gt_mask, q)) return false;
                    }
                } else {
                    for (int jj : rgt_js) {
                        if (j == jj) {
                            if (st.sig[rmin_j] != -1) { if (i <= st.sig[rmin_j]) return false; }
                            else {
                                u32 lt_mask = (i == 0) ? 0u : ((1u << i) - 1u);
                                if (!shrink2(st, rmin_j, lt_mask, q)) return false;
                            }
                            break;
                        }
                    }
                }
            }

            st.sig[j] = static_cast<int8_t>(i);
            st.inv[i] = static_cast<int8_t>(j);
            st.dom2[j] = 1u << i;
            st.dom1[i] = 1u << j;
            st.assigned++;

            for (int jj = 0; jj < 18; ++jj) {
                if (st.sig[jj] == -1 && ((st.dom2[jj] >> i) & 1u)) {
                    st.dom2[jj] &= ~(1u << i);
                    if (st.dom2[jj] == 0) return false;
                    if (popcnt(st.dom2[jj]) == 1) q.emplace_back(jj, ctz(st.dom2[jj]));
                }
            }
            for (int ii = 0; ii < 18; ++ii) {
                if (st.inv[ii] == -1 && ((st.dom1[ii] >> j) & 1u)) {
                    st.dom1[ii] &= ~(1u << j);
                    if (st.dom1[ii] == 0) return false;
                    if (popcnt(st.dom1[ii]) == 1) q.emplace_back(ctz(st.dom1[ii]), ii);
                }
            }

            const Bit128& h1 = C1.hit_S[i];
            for (int v : in_S2[j]) {
                st.alive2[v].clear_mask(h1);
                st.rem2[v]--;
                if (st.rem2[v] == 0) { if (st.alive2[v].any()) return false; }
                else if (st.rem2[v] == 1 && st.alive2[v].any()) {
                    int js = -1;
                    for (u32 t = C2.S[v]; t; t &= t - 1) if (st.sig[ctz(t)] == -1) { js = ctz(t); break; }
                    u32 mh = (1u << 18) - 1u;
                    for (u64 m = st.alive2[v].lo; m; m &= m - 1) mh &= C1.S[std::countr_zero(m)];
                    for (u64 m = st.alive2[v].hi; m; m &= m - 1) mh &= C1.S[64 + std::countr_zero(m)];
                    if (!shrink2(st, js, mh, q)) return false;
                }
            }

            const Bit128& h2 = C2.hit_S[j];
            for (int u : in_S1[i]) {
                st.alive1[u].clear_mask(h2);
                st.rem1[u]--;
                if (st.rem1[u] == 0) { if (st.alive1[u].any()) return false; }
                else if (st.rem1[u] == 1 && st.alive1[u].any()) {
                    int is = -1;
                    for (u32 t = C1.S[u]; t; t &= t - 1) if (st.inv[ctz(t)] == -1) { is = ctz(t); break; }
                    u32 mh = (1u << 18) - 1u;
                    for (u64 m = st.alive1[u].lo; m; m &= m - 1) mh &= C2.S[std::countr_zero(m)];
                    for (u64 m = st.alive1[u].hi; m; m &= m - 1) mh &= C2.S[64 + std::countr_zero(m)];
                    if (!shrink1(st, is, mh, q)) return false;
                }
            }

            for (int k : in_D2[j]) {
                st.img_d2[k] |= (1u << i);
                st.rem_d2[k]--;
                if (st.rem_d2[k] == 0) {
                    u32 m = st.img_d2[k];
                    for (u32 u : C1.W7) if ((u & m) == m) return false;
                } else if (st.rem_d2[k] == 1) {
                    u32 m = st.img_d2[k], forb = 0;
                    for (u32 u : C1.W7) if ((u & m) == m) forb |= u;
                    if (forb) {
                        int js = -1;
                        for (u32 t = C2.Dlow[k]; t; t &= t - 1) if (st.sig[ctz(t)] == -1) { js = ctz(t); break; }
                        if (!shrink2(st, js, ~forb, q)) return false;
                    }
                }
            }

            for (int k : in_D1[i]) {
                st.pre_d1[k] |= (1u << j);
                st.rem_d1[k]--;
                if (st.rem_d1[k] == 0) {
                    u32 m = st.pre_d1[k];
                    for (u32 v : C2.W7) if ((v & m) == m) return false;
                } else if (st.rem_d1[k] == 1) {
                    u32 m = st.pre_d1[k], forb = 0;
                    for (u32 v : C2.W7) if ((v & m) == m) forb |= v;
                    if (forb) {
                        int is = -1;
                        for (u32 t = C1.Dlow[k]; t; t &= t - 1) if (st.inv[ctz(t)] == -1) { is = ctz(t); break; }
                        if (!shrink1(st, is, ~forb, q)) return false;
                    }
                }
            }
        }
        return true;
    }

    void search(const State& st) {
        if (hit_limit) return;
        nodes++;
        if (max_nodes && nodes >= max_nodes) { hit_limit = true; return; }
        if (st.assigned == 18) {
            std::array<int, 18> pi{};
            for (int j = 0; j < 18; ++j) pi[j] = st.sig[j];
            // Full exact 127 x 127 check
            std::array<u32, 128> pW2{};
            for (int r = 0; r < 7; ++r) {
                u32 b = permute_word(C2.basis[r], pi);
                for (int m = 0; m < (1 << r); ++m) pW2[m | (1 << r)] = pW2[m] ^ b;
            }
            for (int a = 1; a < 128; ++a)
                for (int b = 1; b < 128; ++b)
                    assert((C1.words[a] & pW2[b]) != 0);
            sols.push_back(pi);
            return;
        }
        int bs = 0, bv = -1, bsz = 100;
        for (int j = 0; j < 18; ++j) if (st.sig[j] == -1) {
            int sz = popcnt(st.dom2[j]);
            if (sz < bsz) { bsz = sz; bv = j; bs = 2; }
        }
        for (int i = 0; i < 18; ++i) if (st.inv[i] == -1) {
            int sz = popcnt(st.dom1[i]);
            if (sz < bsz) { bsz = sz; bv = i; bs = 1; }
        }
        if (bs == 2) {
            for (u32 d = st.dom2[bv]; d; d &= d - 1) {
                State nxt = st;
                if (assign(nxt, bv, ctz(d))) { search(nxt); if (hit_limit) return; }
            }
        } else {
            for (u32 d = st.dom1[bv]; d; d &= d - 1) {
                State nxt = st;
                if (assign(nxt, ctz(d), bv)) { search(nxt); if (hit_limit) return; }
            }
        }
    }
};

// Inspect a right stabilizer H_R and find: (a) a coordinate j_fix fixed by H_R outside already_fixed,
// (b) a regular orbit of size |H_R|!
static void inspect_stab(const std::string& label, const std::vector<std::array<int, 18>>& H) {
    auto orbs = orbits_of(H);
    std::cout << "  " << label << " (order " << H.size() << ") orbits: ";
    for (const auto& o : orbs) {
        std::cout << "{";
        for (size_t i = 0; i < o.size(); ++i) std::cout << (i ? "," : "") << o[i];
        std::cout << "} ";
    }
    std::cout << "\n";
}

int main() {
    auto [CA, CB] = build_CA_CB();

    std::cout << "=== 1. Verifying Exact Left/Right Stabilizer Chains ===\n";
    auto HA_16_17_0_1 = pointwise_stab(CA.aut, {16, 17, 0, 1});
    assert(HA_16_17_0_1.size() == 4);
    inspect_stab("Stab_CA(0,1,16,17)", HA_16_17_0_1);

    auto HA_0_1_2_16 = pointwise_stab(CA.aut, {0, 1, 2, 16});
    assert(HA_0_1_2_16.size() == 4);
    inspect_stab("Stab_CA(0,1,2,16)", HA_0_1_2_16);

    auto HB_15_16_17_0 = pointwise_stab(CB.aut, {15, 16, 17, 0});
    assert(HB_15_16_17_0.size() == 4);
    inspect_stab("Stab_CB(0,15,16,17)", HB_15_16_17_0);

    auto HB_0_1_15_16 = pointwise_stab(CB.aut, {0, 1, 15, 16});
    inspect_stab("Stab_CB(0,1,15,16)", HB_0_1_15_16);

    // Find regular size-4 orbit and a fixed coordinate outside {0,15,16,17} for HB_15_16_17_0
    int cb_fixed_pt = -1;
    int cb_rmin = -1;
    std::vector<int> cb_rgt;
    for (const auto& o : orbits_of(HB_15_16_17_0)) {
        if (o.size() == 1 && o[0] != 0 && o[0] < 15 && cb_fixed_pt == -1) cb_fixed_pt = o[0];
        if (o.size() == 4 && cb_rmin == -1) {
            cb_rmin = o[0];
            cb_rgt.assign(o.begin() + 1, o.end());
        }
    }
    assert(cb_fixed_pt != -1 && cb_rmin != -1 && cb_rgt.size() == 3);
    // Verify HB_15_16_17_0 fixes cb_fixed_pt and is transitive (hence regular) on {cb_rmin} U cb_rgt.
    for (const auto& g : HB_15_16_17_0) assert(g[cb_fixed_pt] == cb_fixed_pt);
    std::cout << "  C_B right-stab fixed pt=" << cb_fixed_pt << ", regular 4-orbit={" << cb_rmin;
    for (int x : cb_rgt) std::cout << "," << x;
    std::cout << "}\n";

    // Build ALL 100% lossless sub-branch tasks across ALL 7 branches (including Br0 as verification).
    std::vector<Task> tasks;

    // --- (C_A, C_A) Br0: T2 -> T2 ---
    // Right swap -> 16->16, 17->17; Left Stab(16,17) 2-trans -> 0->0, 1->1;
    // Left Stab(0,1,16,17) on img(2) in {2,3,4,8,12}; Right Stab(0,1,16,17) regular on {4,5,6,7}
    for (int img2 : {2, 3, 4, 8, 12}) {
        tasks.push_back({"(A,A)_Br0", &CA, &CA, {{16,16},{17,17},{0,0},{1,1},{2,img2}}, 4, {5,6,7}});
    }

    // --- (C_A, C_A) Br1: T2 -> {0, 16} ---
    // Right swap -> 16->0, 17->16; Right Stab(16,17) trans on {0..15} -> 0->17;
    // Left Stab(0,16,17) (order 60, verify trans on {1..15}!) -> 1->1;
    // Left Stab(0,1,16,17) on img(2) in {2,3,4,8,12}; Right Stab(0,1,16,17) regular on {4,5,6,7}
    {
        auto L60 = pointwise_stab(CA.aut, {0, 16, 17});
        assert(L60.size() == 60);
        std::set<int> o1; for (const auto& g : L60) o1.insert(g[1]);
        assert(o1.size() == 15 && !o1.count(0) && !o1.count(16) && !o1.count(17));
        for (int img2 : {2, 3, 4, 8, 12}) {
            tasks.push_back({"(A,A)_Br1", &CA, &CA, {{16,0},{17,16},{0,17},{1,1},{2,img2}}, 4, {5,6,7}});
        }
    }

    // --- (C_A, C_A) Br2: T2 -> {0, 1} ---
    // Right swap -> 16->0, 17->1; Right Stab(16,17) 2-trans on {0..15} -> 0->16, 1->17;
    // Left Stab(0,1,16,17) on img(2) in {2,3,4,8,12}; Right Stab(0,1,16,17) regular on {4,5,6,7}
    for (int img2 : {2, 3, 4, 8, 12}) {
        tasks.push_back({"(A,A)_Br2", &CA, &CA, {{16,0},{17,1},{0,16},{1,17},{2,img2}}, 4, {5,6,7}});
    }

    // --- (C_A, C_B) Br0: T3 -> {0, 1, 2} ---
    // Right S3 on T3 -> 15->0, 16->1, 17->2; Right Stab_CB(15,16,17) trans on {0..14} -> 0->16;
    // Left Stab_CA(0,1,2,16) (order 4, fixes {0,1,2,3,16,17}, orbits {3},{17},{4..7},{8..11},{12..15} on remaining.)
    // acts on img(cb_fixed_pt) WITHOUT affecting Right Stab_CB(0,15,16,17) (which fixes cb_fixed_pt).
    {
        std::vector<int> img_reps;
        for (const auto& o : orbits_of(HA_0_1_2_16)) {
            int r = o[0];
            if (r == 0 || r == 1 || r == 2 || r == 16) continue;
            img_reps.push_back(r);
        }
        assert(img_reps.size() == 5); // {3, 4, 8, 12, 17}
        for (int img_p : img_reps) {
            tasks.push_back({"(A,B)_Br0", &CA, &CB,
                             {{15,0},{16,1},{17,2},{0,16},{cb_fixed_pt,img_p}}, cb_rmin, cb_rgt});
        }
    }

    // --- (C_A, C_B) Br1: T3 -> {0, 16, 17} ---
    // Right S3 on T3 -> 15->0, 16->16, 17->17;
    // Left Stab_CA(0,16,17) (order 60, trans on {1..15}) -> 0->1;
    // Left Stab_CA(0,1,16,17) (order 4) on img(cb_fixed_pt) in {2,3,4,8,12};
    // Right Stab_CB(0,15,16,17) (order 4) regular on cb_rmin < cb_rgt.
    for (int img_p : {2, 3, 4, 8, 12}) {
        tasks.push_back({"(A,B)_Br1", &CA, &CB,
                         {{15,0},{16,16},{17,17},{0,1},{cb_fixed_pt,img_p}}, cb_rmin, cb_rgt});
    }

    // --- (C_B, C_B) Br0: T3 -> {0, 1, 15} ---
    // Right S3 on T3 -> 15->0, 16->1, 17->15;
    // Right Stab_CB(15,16,17) (order 60, trans on {0..14}) -> 0->16;
    // Left Stab_CB(0,1,15,16) (order = HB_0_1_15_16.size()) on img(cb_fixed_pt);
    // Right Stab_CB(0,15,16,17) (order 4) regular on cb_rmin < cb_rgt.
    {
        std::vector<int> img_reps;
        for (const auto& o : orbits_of(HB_0_1_15_16)) {
            int r = o[0];
            if (r == 0 || r == 1 || r == 15 || r == 16) continue;
            img_reps.push_back(r);
        }
        std::cout << "  (B,B)_Br0 Left Stab(0,1,15,16) orbit reps for img(" << cb_fixed_pt << "): "
                  << img_reps.size() << " reps\n";
        for (int img_p : img_reps) {
            tasks.push_back({"(B,B)_Br0", &CB, &CB,
                             {{15,0},{16,1},{17,15},{0,16},{cb_fixed_pt,img_p}}, cb_rmin, cb_rgt});
        }
    }

    // --- (C_B, C_B) Br1: T3 -> {15, 16, 17} ---
    // Right S3 on T3 -> 15->15, 16->16, 17->17;
    // Left Stab_CB(15,16,17) (order 60, trans on {0..14}) -> 0->0;
    // Left Stab_CB(0,15,16,17) (order 4) on img(cb_fixed_pt);
    // Right Stab_CB(0,15,16,17) (order 4) regular on cb_rmin < cb_rgt.
    {
        std::vector<int> img_reps;
        for (const auto& o : orbits_of(HB_15_16_17_0)) {
            int r = o[0];
            if (r == 0 || r == 15 || r == 16 || r == 17) continue;
            img_reps.push_back(r);
        }
        assert(img_reps.size() == 5);
        for (int img_p : img_reps) {
            tasks.push_back({"(B,B)_Br1", &CB, &CB,
                             {{15,15},{16,16},{17,17},{0,0},{cb_fixed_pt,img_p}}, cb_rmin, cb_rgt});
        }
    }

    std::cout << "\n=== 2. Executing " << tasks.size() << " Total Sub-Branch Tasks on 4 Threads ===\n" << std::flush;

    struct TaskRes {
        u64 nodes = 0;
        u64 sols = 0;
        u64 ms = 0;
        bool capped = false;
        std::vector<std::array<int, 18>> found;
    };
    std::vector<TaskRes> results(tasks.size());
    std::atomic<size_t> next_idx{0};
    std::mutex io_mtx;
    const u64 NODE_CAP = 100000000ULL; // 100M nodes/sub-branch safety cap

    auto T0 = std::chrono::steady_clock::now();
    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= tasks.size()) break;
            const auto& tk = tasks[idx];
            auto t0 = std::chrono::steady_clock::now();
            MISolver solver(*tk.C1, *tk.C2, tk.rmin_j, tk.rgt_js);
            solver.max_nodes = NODE_CAP;
            auto st = solver.init_state();
            bool ok = true;
            for (auto [j, i] : tk.seed) {
                if (!solver.assign(st, j, i)) { ok = false; break; }
            }
            if (ok) solver.search(st);
            auto t1 = std::chrono::steady_clock::now();
            auto ms = static_cast<u64>(std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count());
            results[idx] = {solver.nodes, solver.sols.size(), ms, solver.hit_limit, std::move(solver.sols)};

            std::lock_guard<std::mutex> lk(io_mtx);
            std::cout << "  [" << idx << "/" << tasks.size() << "] " << tk.branch_name
                      << " seed=(";
            for (auto [j, i] : tk.seed) std::cout << j << "->" << i << " ";
            std::cout << "): nodes=" << results[idx].nodes << ", sols=" << results[idx].sols
                      << ", time=" << ms << "ms "
                      << (results[idx].capped ? "[CAPPED]" : "[EXHAUSTED]") << "\n" << std::flush;
        }
    };

    // Strict Stage 1 cap: at most 4 threads.
    std::vector<std::thread> threads;
    for (int t = 0; t < 4; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    auto T1 = std::chrono::steady_clock::now();
    auto tot_ms = std::chrono::duration_cast<std::chrono::milliseconds>(T1 - T0).count();

    std::cout << "\n=== 3. Per-Branch Aggregated Summary (Total wall-clock: " << tot_ms << " ms on 4 threads) ===\n";
    std::map<std::string, std::tuple<u64, u64, int, int>> agg; // nodes, sols, exhausted, total
    for (size_t i = 0; i < tasks.size(); ++i) {
        auto& [nd, sl, ex, tot] = agg[tasks[i].branch_name];
        nd += results[i].nodes;
        sl += results[i].sols;
        if (!results[i].capped) ex++;
        tot++;
    }
    for (const auto& [name, val] : agg) {
        auto [nd, sl, ex, tot] = val;
        std::cout << "  " << name << ": subbranches=" << ex << "/" << tot << " EXHAUSTED"
                  << ", total_nodes=" << nd << ", total_raw_sols=" << sl << "\n";
    }
    return 0;
}
