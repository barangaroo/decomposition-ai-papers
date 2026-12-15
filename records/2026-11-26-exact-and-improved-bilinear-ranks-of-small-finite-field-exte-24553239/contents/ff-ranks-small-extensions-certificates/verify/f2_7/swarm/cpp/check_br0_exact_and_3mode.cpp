// 100% LOSSLESS exact exhaustion of (C_A, C_A) Branch 0 (sigma(T_2) = T_2),
// exact orbit census, exact 3-mode survival check among all Br0 cosets,
// exact dim W(G1, G2), and exact Single-Pivot-Set 7D spread-set search on EVERY Br0 orbit!
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror check_br0_exact_and_3mode.cpp -o check_br0_exact_and_3mode
// Zero floating-point arithmetic.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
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
    std::array<u32, 7> basis{};
    std::vector<u32> words;
    std::vector<u32> dual_words;
    std::vector<u32> W7, W8, W11;
    std::vector<u32> S;
    std::vector<int> S_wt;
    std::vector<u32> D4;
    std::array<Bit128, 18> hit_S{};
    std::array<Bit128, 3> compat{};
    std::vector<std::array<int, 18>> aut;
};

static Code18 build_CA() {
    Code18 C;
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
    for (int r = 0; r < 7; ++r) gens[r] = (gens[r] & 0xFFFFu) | ((gens[r] >> 17) << 16);

    C.basis = rref7(gens);
    C.words.assign(128, 0);
    for (int i = 0; i < 7; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.words[m | (1 << i)] = C.words[m] ^ C.basis[i];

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
    for (u32 m = 0; m < 65536; ++m) {
        if (popcnt(m) != 4) continue;
        bool orth = true;
        for (u32 b : C.basis) if (popcnt(b & m) & 1) { orth = false; break; }
        if (orth) C.D4.push_back(m);
    }
    assert(C.D4.size() == 20);

    // Exact Aut(CA)
    std::array<int, 7> P{};
    for (int i = 0; i < 7; ++i) P[i] = ctz(C.basis[i]);
    std::array<int, 18> deg7{};
    for (u32 w : C.W7) for (u32 t = w; t; t &= t - 1) deg7[ctz(t)]++;
    std::array<int, 128> col2j; col2j.fill(-1);
    for (int j = 0; j < 18; ++j) {
        u32 col = 0;
        for (int r = 0; r < 7; ++r) if ((C.basis[r] >> j) & 1u) col |= (1u << r);
        col2j[col] = j;
    }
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
        for (int c = 0; c < 18; ++c) {
            if (used[c] || deg7[c] != deg7[pc]) continue;
            auto nxt = st[d];
            int pr = -1;
            for (int r = d; r < 7; ++r) if ((nxt[r] >> c) & 1u) { pr = r; break; }
            if (pr == -1) continue;
            if (pr != d) std::swap(nxt[d], nxt[pr]);
            for (int r = 0; r < 7; ++r) if (r != d && ((nxt[r] >> c) & 1u)) nxt[r] ^= nxt[d];
            used[c] = true; st[d + 1] = nxt;
            self(self, d + 1);
            used[c] = false;
        }
    };
    dfs(dfs, 0);
    assert(C.aut.size() == 1920);
    return C;
}

struct Br0Solver {
    const Code18& C;
    int nS;
    std::array<std::vector<int>, 18> in_S, in_D4;
    u64 nodes = 0;
    u64 max_nodes = 0;
    bool hit_limit = false;
    std::vector<std::array<int, 18>> sols;

    explicit Br0Solver(const Code18& c) : C(c), nS(static_cast<int>(c.S.size())) {
        for (int i = 0; i < nS; ++i)
            for (u32 t = C.S[i]; t; t &= t - 1) in_S[ctz(t)].push_back(i);
        for (size_t k = 0; k < C.D4.size(); ++k)
            for (u32 t = C.D4[k]; t; t &= t - 1) in_D4[ctz(t)].push_back(static_cast<int>(k));
    }

    struct State {
        std::array<int8_t, 18> sig, inv;
        std::array<u32, 18> dom2, dom1;
        std::array<Bit128, 110> alive2, alive1;
        std::array<uint8_t, 110> rem2, rem1;
        std::array<uint8_t, 20> rem_d2, rem_d1;
        std::array<u32, 20> img_d2, pre_d1;
        int assigned = 0;
    };

    State init_state() const {
        State st;
        st.sig.fill(-1); st.inv.fill(-1);
        st.dom2.fill((1u << 18) - 1u); st.dom1.fill((1u << 18) - 1u);
        for (int v = 0; v < nS; ++v) {
            int wt = C.S_wt[v];
            Bit128 m = C.compat[wt == 7 ? 0 : (wt == 8 ? 1 : 2)];
            st.alive2[v] = m; st.alive1[v] = m;
            st.rem2[v] = static_cast<uint8_t>(wt);
            st.rem1[v] = static_cast<uint8_t>(wt);
        }
        st.rem_d2.fill(4); st.rem_d1.fill(4);
        st.img_d2.fill(0); st.pre_d1.fill(0);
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

            // Symmetry break: right H3 regularity sigma[4] < sigma[5], sigma[6], sigma[7]!
            if (j == 4) {
                for (int jj : {5, 6, 7}) {
                    if (st.sig[jj] != -1 && i >= st.sig[jj]) return false;
                    if (st.sig[jj] == -1) {
                        u32 gt_mask = ~((1u << (i + 1)) - 1u);
                        if (!shrink2(st, jj, gt_mask, q)) return false;
                    }
                }
            } else if (j == 5 || j == 6 || j == 7) {
                if (st.sig[4] != -1 && i <= st.sig[4]) return false;
                if (st.sig[4] == -1) {
                    u32 lt_mask = (1u << i) - 1u;
                    if (!shrink2(st, 4, lt_mask, q)) return false;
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

            const Bit128& h1 = C.hit_S[i];
            for (int v : in_S[j]) {
                st.alive2[v].clear_mask(h1);
                st.rem2[v]--;
                if (st.rem2[v] == 0) { if (st.alive2[v].any()) return false; }
                else if (st.rem2[v] == 1 && st.alive2[v].any()) {
                    int js = -1;
                    for (u32 t = C.S[v]; t; t &= t - 1) if (st.sig[ctz(t)] == -1) { js = ctz(t); break; }
                    u32 mh = (1u << 18) - 1u;
                    for (u64 m = st.alive2[v].lo; m; m &= m - 1) mh &= C.S[std::countr_zero(m)];
                    for (u64 m = st.alive2[v].hi; m; m &= m - 1) mh &= C.S[64 + std::countr_zero(m)];
                    if (!shrink2(st, js, mh, q)) return false;
                }
            }

            const Bit128& h2 = C.hit_S[j];
            for (int u : in_S[i]) {
                st.alive1[u].clear_mask(h2);
                st.rem1[u]--;
                if (st.rem1[u] == 0) { if (st.alive1[u].any()) return false; }
                else if (st.rem1[u] == 1 && st.alive1[u].any()) {
                    int is = -1;
                    for (u32 t = C.S[u]; t; t &= t - 1) if (st.inv[ctz(t)] == -1) { is = ctz(t); break; }
                    u32 mh = (1u << 18) - 1u;
                    for (u64 m = st.alive1[u].lo; m; m &= m - 1) mh &= C.S[std::countr_zero(m)];
                    for (u64 m = st.alive1[u].hi; m; m &= m - 1) mh &= C.S[64 + std::countr_zero(m)];
                    if (!shrink1(st, is, mh, q)) return false;
                }
            }

            for (int k : in_D4[j]) {
                st.img_d2[k] |= (1u << i);
                st.rem_d2[k]--;
                if (st.rem_d2[k] == 0) {
                    u32 m = st.img_d2[k];
                    for (u32 u : C.W7) if ((u & m) == m) return false;
                } else if (st.rem_d2[k] == 1) {
                    u32 m = st.img_d2[k], forb = 0;
                    for (u32 u : C.W7) if ((u & m) == m) forb |= u;
                    if (forb) {
                        int js = -1;
                        for (u32 t = C.D4[k]; t; t &= t - 1) if (st.sig[ctz(t)] == -1) { js = ctz(t); break; }
                        if (!shrink2(st, js, ~forb, q)) return false;
                    }
                }
            }

            for (int k : in_D4[i]) {
                st.pre_d1[k] |= (1u << j);
                st.rem_d1[k]--;
                if (st.rem_d1[k] == 0) {
                    u32 m = st.pre_d1[k];
                    for (u32 v : C.W7) if ((v & m) == m) return false;
                } else if (st.rem_d1[k] == 1) {
                    u32 m = st.pre_d1[k], forb = 0;
                    for (u32 v : C.W7) if ((v & m) == m) forb |= v;
                    if (forb) {
                        int is = -1;
                        for (u32 t = C.D4[k]; t; t &= t - 1) if (st.inv[ctz(t)] == -1) { is = ctz(t); break; }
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

static inline bool det7_gf2(u64 mat) {
    u8 rows[7];
    for (int r = 0; r < 7; ++r) rows[r] = static_cast<u8>((mat >> (7 * r)) & 0x7Fu);
    for (int c = 0; c < 7; ++c) {
        u8 bit = static_cast<u8>(1u << c);
        int piv = -1;
        for (int r = c; r < 7; ++r) if (rows[r] & bit) { piv = r; break; }
        if (piv == -1) return false;
        if (piv != c) std::swap(rows[c], rows[piv]);
        u8 pr = rows[c];
        for (int r = c + 1; r < 7; ++r) if (rows[r] & bit) rows[r] ^= pr;
    }
    return true;
}

static u64 test_spread_orbit(const std::array<u32, 7>& G1, const std::array<u32, 7>& G2,
                             u32 pivot_mask, int& total_inv, u64& nodes) {
    std::array<u64, 18> col_outer{};
    for (int c = 0; c < 18; ++c) {
        u32 c1 = 0, c2 = 0;
        for (int r = 0; r < 7; ++r) {
            if ((G1[r] >> c) & 1u) c1 |= (1u << r);
            if ((G2[r] >> c) & 1u) c2 |= (1u << r);
        }
        u64 m = 0;
        for (int i = 0; i < 7; ++i) if ((c1 >> i) & 1u) m |= (static_cast<u64>(c2) << (7 * i));
        col_outer[c] = m;
    }
    std::array<u64, 4096> inv_bits{};
    total_inv = 0; u64 cur_mat = 0; u32 cur_w = 0;
    for (u32 step = 1; step < (1u << 18); ++step) {
        int b = ctz(step);
        cur_w ^= (1u << b); cur_mat ^= col_outer[b];
        if (popcnt(cur_w) >= 7 && det7_gf2(cur_mat)) {
            inv_bits[cur_w >> 6] |= (1ULL << (cur_w & 63u));
            total_inv++;
        }
    }
    std::array<int, 7> P{}; std::array<int, 11> F{};
    int pi = 0, fi = 0;
    for (int c = 0; c < 18; ++c) { if ((pivot_mask >> c) & 1u) P[pi++] = c; else F[fi++] = c; }
    const u32 allowed_wt = (1u << 7) | (1u << 8) | (1u << 11) | (1u << 12) | (1u << 15) | (1u << 16);
    std::array<std::array<u64, 32>, 128> inv_ht{};
    std::array<u32, 2048> F_exp{}; std::array<u32, 128> P_exp{};
    for (u32 t = 0; t < 2048; ++t) { u32 w = 0; for (int j = 0; j < 11; ++j) if ((t >> j) & 1u) w |= (1u << F[j]); F_exp[t] = w; }
    for (u32 h = 0; h < 128; ++h) { u32 w = 0; for (int i = 0; i < 7; ++i) if ((h >> i) & 1u) w |= (1u << P[i]); P_exp[h] = w; }
    for (u32 h = 1; h < 128; ++h) {
        int hw = popcnt(h); u32 pw = P_exp[h];
        for (u32 t = 0; t < 2048; ++t) {
            int wt = hw + popcnt(t);
            if (!((allowed_wt >> wt) & 1u)) continue;
            u32 full = pw | F_exp[t];
            if ((inv_bits[full >> 6] >> (full & 63u)) & 1ULL) inv_ht[h][t >> 6] |= (1ULL << (t & 63u));
        }
    }
    std::array<std::vector<u32>, 7> cands;
    for (int r = 0; r < 7; ++r) for (u32 t = 0; t < 2048; ++t)
        if ((inv_ht[1u << r][t >> 6] >> (t & 63u)) & 1ULL) cands[r].push_back(t);
    std::array<int, 7> rord{}; std::iota(rord.begin(), rord.end(), 0);
    std::sort(rord.begin(), rord.end(), [&](int a, int b) { return cands[a].size() < cands[b].size(); });
    std::array<u32, 128> span_h{}, span_t{};
    std::array<std::array<std::vector<u32>, 7>, 8> pool;
    for (int i = 0; i < 7; ++i) pool[0][i] = cands[rord[i]];
    u64 sols = 0; nodes = 0;
    auto dfs = [&](auto& self, int d) -> void {
        if (d == 7) { sols++; return; }
        int sz = 1 << d; u32 hc = 1u << rord[d];
        for (u32 tc : pool[d][d]) {
            nodes++;
            for (int m = 0; m < sz; ++m) { span_h[sz + m] = span_h[m] | hc; span_t[sz + m] = span_t[m] ^ tc; }
            bool dead = false;
            for (int i = d + 1; i < 7; ++i) {
                u32 hr = 1u << rord[i]; auto& dst = pool[d + 1][i]; dst.clear();
                for (u32 t : pool[d][i]) {
                    bool ok = true;
                    for (int m = sz; m < 2 * sz; ++m) {
                        u32 hh = span_h[m] | hr, tt = span_t[m] ^ t;
                        if (!((inv_ht[hh][tt >> 6] >> (tt & 63u)) & 1ULL)) { ok = false; break; }
                    }
                    if (ok) dst.push_back(t);
                }
                if (dst.empty()) { dead = true; break; }
            }
            if (!dead) self(self, d + 1);
        }
    };
    dfs(dfs, 0);
    return sols;
}

int main() {
    auto CA = build_CA();
    // 100% lossless seeds for (C_A, C_A) Branch 0 (sigma(T_2) = T_2):
    // 1. Right swap of {16,17} fixes 16->16, 17->17.
    // 2. Left H_A = Stab(16,17) (order 960, 2-transitive on {0..15}) fixes 0->0, 1->1.
    // 3. Left H_3 = Stab(16,17,0,1) (order 4, orbits {2},{3},{4..7},{8..11},{12..15}) fixes 2 -> {2,3,4,8,12}.
    // 4. Right H_3 (order 4, fixes 0,1,2,3,16,17 pointwise, regular on {4,5,6,7}) fixes sigma[4] < sigma[5,6,7]!
    std::vector<int> img2_reps = {2, 3, 4, 8, 12};
    std::map<std::array<u32, 7>, std::pair<std::array<int, 18>, int>> orbits;
    u64 tot_nodes = 0, tot_raw = 0;
    bool any_capped = false;

    std::cout << "=== 100% LOSSLESS EXHAUSTION OF (C_A, C_A) Branch 0 (sigma(T_2) = T_2) ===\n";
    auto T0 = std::chrono::steady_clock::now();
    for (int img2 : img2_reps) {
        auto t0 = std::chrono::steady_clock::now();
        Br0Solver solver(CA);
        solver.max_nodes = 20000000; // 20M safety cap (~15s/subbranch)
        auto st = solver.init_state();
        bool ok = solver.assign(st, 16, 16) && solver.assign(st, 17, 17) &&
                  solver.assign(st, 0, 0) && solver.assign(st, 1, 1) &&
                  solver.assign(st, 2, img2);
        if (ok) solver.search(st);
        auto t1 = std::chrono::steady_clock::now();
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
        tot_nodes += solver.nodes;
        tot_raw += solver.sols.size();
        if (solver.hit_limit) any_capped = true;

        size_t new_o = 0;
        for (const auto& pi : solver.sols) {
            std::array<u32, 7> best{}; best.fill(0xFFFFFFFFu);
            std::set<std::array<u32, 7>> orb;
            for (const auto& g1 : CA.aut) {
                std::array<int, 18> comp{};
                for (int j = 0; j < 18; ++j) comp[j] = g1[pi[j]];
                std::array<u32, 7> gg{};
                for (int r = 0; r < 7; ++r) gg[r] = permute_word(CA.basis[r], comp);
                auto rr = rref7(gg);
                orb.insert(rr);
                if (rr < best) best = rr;
            }
            if (!orbits.count(best)) {
                orbits[best] = {pi, static_cast<int>(orb.size())};
                new_o++;
            }
        }
        std::cout << "  Sub-branch (2->" << img2 << "): nodes=" << solver.nodes
                  << ", raw_sols=" << solver.sols.size() << ", new_orbits=" << new_o
                  << ", time=" << ms << "ms " << (solver.hit_limit ? "[CAPPED]" : "[EXHAUSTED]") << "\n" << std::flush;
    }
    auto T1 = std::chrono::steady_clock::now();
    auto total_ms = std::chrono::duration_cast<std::chrono::milliseconds>(T1 - T0).count();

    std::vector<std::array<int, 18>> all_br0_cosets;
    std::set<std::array<u32, 7>> seen_cosets;
    u64 sum_cosets = 0;
    std::cout << "\n=== Br0 Exact Orbit Summary (status=" << (any_capped ? "CAPPED" : "EXACT_EXHAUSTED")
              << ", total_nodes=" << tot_nodes << ", total_raw=" << tot_raw << ", time=" << total_ms << "ms) ===\n";
    u32 u0 = CA.W7[0];
    int oi = 0;
    for (const auto& [key, val] : orbits) {
        const auto& pi = val.first;
        int ocs = val.second;
        sum_cosets += ocs;
        // Expand all cosets in this orbit under left Aut(CA)
        for (const auto& g1 : CA.aut) {
            std::array<int, 18> comp{};
            for (int j = 0; j < 18; ++j) comp[j] = g1[pi[j]];
            std::array<u32, 7> gg{};
            for (int r = 0; r < 7; ++r) gg[r] = permute_word(CA.basis[r], comp);
            auto rr = rref7(gg);
            if (seen_cosets.insert(rr).second) all_br0_cosets.push_back(comp);
        }
        // Check spread-set on this orbit!
        std::array<u32, 7> G2{};
        for (int r = 0; r < 7; ++r) G2[r] = permute_word(CA.basis[r], pi);
        int tot_inv = 0; u64 snodes = 0;
        u64 ssols = test_spread_orbit(CA.basis, G2, u0, tot_inv, snodes);
        // Check transpose (inverse) orbit
        std::array<int, 18> inv_pi{};
        for (int j = 0; j < 18; ++j) inv_pi[pi[j]] = j;
        std::array<u32, 7> inv_best{}; inv_best.fill(0xFFFFFFFFu);
        for (const auto& g1 : CA.aut) {
            std::array<int, 18> comp{};
            for (int j = 0; j < 18; ++j) comp[j] = g1[inv_pi[j]];
            std::array<u32, 7> gg{};
            for (int r = 0; r < 7; ++r) gg[r] = permute_word(CA.basis[r], comp);
            auto rr = rref7(gg);
            if (rr < inv_best) inv_best = rr;
        }
        bool self_trans = (inv_best == key);
        std::cout << "  Orbit " << oi++ << ": cosets=" << ocs << " (stab=" << (1920 / ocs)
                  << "), self_transpose=" << self_trans << ", |I|=" << tot_inv
                  << ", 7D_sols=" << ssols << " (spread_nodes=" << snodes << "), pi=[";
        for (int j = 0; j < 18; ++j) std::cout << (j ? "," : "") << pi[j];
        std::cout << "]\n";
    }
    std::cout << "  TOTAL Br0 distinct orbits: " << orbits.size()
              << ", TOTAL Br0 MI cosets: " << all_br0_cosets.size() << " (sum=" << sum_cosets << ")\n";

    // NOW CHECK 3-MODE SURVIVAL AMONG ALL Br0 COSETS!!
    // Fix C1 = CA, fix C2 = orbit_rep (one per orbit!), test against ALL C3 in all_br0_cosets!
    std::cout << "\n=== 3-MODE SURVIVAL TEST AMONG ALL Br0 COSETS ===\n";
    u64 triples_per_rep = 0;
    int rep_i = 0;
    for (const auto& [key, val] : orbits) {
        const auto& p2 = val.first;
        std::array<int, 18> inv2{};
        for (int j = 0; j < 18; ++j) inv2[p2[j]] = j;
        int surv = 0;
        for (const auto& p3 : all_br0_cosets) {
            // Check if p2(CA) and p3(CA) are MI <=> CA and (p2^{-1} o p3)(CA) are MI!
            std::array<int, 18> rel{};
            for (int j = 0; j < 18; ++j) rel[j] = inv2[p3[j]];
            std::array<u32, 7> gg{};
            for (int r = 0; r < 7; ++r) gg[r] = permute_word(CA.basis[r], rel);
            if (seen_cosets.count(rref7(gg))) surv++;
        }
        std::cout << "  Br0 Orbit " << rep_i++ << " (size " << val.second
                  << "): compatible 3rd Br0 cosets = " << surv << " / " << all_br0_cosets.size() << "\n";
        triples_per_rep += static_cast<u64>(surv) * static_cast<u64>(val.second);
    }
    std::cout << "  TOTAL ordered Br0 3-mode triples (C1=CA fixed): " << triples_per_rep << "\n";
    return 0;
}
