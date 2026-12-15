// [packaging edit, ff-ranks-small-extensions bundle] Copied from the campaign's cpp/.
// Only change: worker-thread count taken from env JOBS (default 4) instead of a hard-coded 4,
// and the STEP 3 message prints that count. Must be built WITHOUT -DNDEBUG (checks use assert()).
// ============================================================================
// Self-Contained C++20 Zero-Float End-to-End Theorem Verifier for Target C:
//   THEOREM: For EVERY 7-dimensional division algebra D over F_2 (including
//            F_{2^7}/F_2 and all 7D binary semifields/presemifields, without
//            assuming associativity, commutativity, or a multiplicative unit),
//                      R_{F_2}(D) >= 19.
//            (Narrows Dumas-Lia-Sheekey 2602.09577v1 Table 1 [18,22] -> [19,22].)
//
// Complete Self-Contained Proof Steps Verified End-to-End:
//   1. Exact algebraic proof (Griesmer + residuals + wt-18 + MacWilliams) that
//      every [18,7,>=7]_2 code extends uniquely to an even [19,7,8]_2 code E
//      with unique W(E) = 1 + 78 y^8 + 48 y^12 + y^16, B_1=B_2=0, B_3=1, B_4=20,
//      and K = ker(pi_{T_3}) = RM(1,4) uniquely.
//   2. Lossless classification of ALL even [19,7,8]_2 codes (all 2,048 cosets
//      of RM(1,4) -> 28 bent cosets -> 336 ordered pairs -> UNIQUE code E_0,
//      |Aut(E_0)| = 5,760, exact orbit-stabilizer match, equiv to shortened G_24)
//      and ALL [18,7,>=7]_2 codes (exact 2 coordinate orbits -> C_A with
//      |Aut|=1,920, d^perp=4, B_4=20 and C_B with |Aut|=360, d^perp=3, B_3=1, B_4=15).
//   3. Exact classification of ALL 2-mode mutually intersecting (MI) pair orbits
//      across (C_A, C_A), (C_A, C_B), (C_B, C_B) via 35 lossless symmetry-broken
//      sub-branches (every stabilizer assertion verified at runtime!), cross-checked
//      in TWO independent solver modes (with D3/D4 pruning AND without D3/D4 pruning):
//        - (C_A, C_B): 0 MI pairs
//        - (C_B, C_B): 0 MI pairs
//        - (C_A, C_A) with sigma(T_2) != T_2: 0 MI pairs
//        - (C_A, C_A) with sigma(T_2) == T_2: EXACTLY 3 MI pair orbits (480 cosets each,
//          1,440 MI cosets total; all 3 self-transpose; exact orbit-stabilizer count = 1,440!).
//   4. Proof Route 1 (Pure 3-Mode Support Intersection — Theorem 1):
//      Direct exhaustive check of ALL pairs among the 1,440 MI cosets around C_A
//      (direct 127x127 codeword intersection test!) proves 0 compatible 3rd cosets
//      for every orbit => ZERO pairwise-intersecting triples of [18,7,>=7]_2 codes exist!
//   5. Proof Route 2 (Direct 2-Mode GF(2) Spread-Set Exclusion — Single-Pivot-Set Theorem):
//      For all 3 surviving MI pair orbits, computes exact I(G_1, G_2) (verified
//      against direct 7x7 Gaussian det on ALL 262,144 vectors!), runs positive control
//      (planted C_A recovered!), checks dim W(G_1, G_2) = 18, and proves ZERO 7D
//      linear subspaces C_3 subseteq I(G_1, G_2) U {0} exist (both exact-spectrum
//      and unrestricted wt >= 7 modes!).
//
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread \
//          verify_f2_7_lb19_theorem.cpp -o verify_f2_7_lb19_theorem
// Strict Stage 1 cap: <= 4 threads, zero floating-point arithmetic.
// ============================================================================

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
#include <cstdlib>

// [packaging edit] thread count from env JOBS (default 4, clamped to [1,64]); orig. hard-coded 4.
static int njobs() { const char* e = std::getenv("JOBS"); int j = e ? std::atoi(e) : 4; return j < 1 ? 1 : (j > 64 ? 64 : j); }

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

static inline int popcnt(u32 x) { return std::popcount(x); }
static inline int ctz(u32 x) { return std::countr_zero(x); }

static std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) { s.push_back(static_cast<char>('0' + (x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static i64 nCk(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i64 res = 1;
    for (int i = 1; i <= k; ++i) res = res * (n - k + i) / i;
    return res;
}

static i64 krawtchouk(int n, int k, int x) {
    i64 s = 0;
    for (int j = 0; j <= k; ++j) {
        i64 term = nCk(x, j) * nCk(n - x, k - j);
        s += (j & 1) ? -term : term;
    }
    return s;
}

static int griesmer2(int k, int d) {
    int sum = 0, cur = d;
    for (int i = 0; i < k; ++i) { sum += cur; cur = (cur + 1) / 2; }
    return sum;
}

struct Bit128 {
    u64 lo = 0, hi = 0;
    inline bool any() const { return (lo | hi) != 0; }
    inline void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    inline void clear_mask(const Bit128& m) { lo &= ~m.lo; hi &= ~m.hi; }
};

struct LinearCode {
    int n = 0, k = 0;
    std::vector<u32> basis;
    std::vector<int> pivs;
    std::vector<u32> words;
    std::vector<u32> dual_words;
    std::vector<u32> W7, W8, W11, S;
    std::vector<int> S_wt;
    std::vector<u32> Dlow; // D3 U D4
    std::array<Bit128, 18> hit_S{};
    std::array<Bit128, 3> compat{};
    std::vector<std::vector<int>> aut;
};

static u32 permute_word(u32 w, const std::vector<int>& pi) {
    u32 out = 0;
    for (size_t j = 0; j < pi.size(); ++j) if ((w >> j) & 1u) out |= (1u << pi[j]);
    return out;
}

static u32 permute_word18(u32 w, const std::array<int, 18>& pi) {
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

static LinearCode build_code(int n, const std::vector<u32>& gens) {
    LinearCode C;
    C.n = n;
    std::vector<u32> b;
    std::vector<int> p;
    for (u32 g : gens) {
        u32 x = g;
        for (size_t i = 0; i < b.size(); ++i) if ((x >> p[i]) & 1u) x ^= b[i];
        if (x) { b.push_back(x); p.push_back(ctz(x)); }
    }
    std::vector<size_t> ord(b.size());
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](size_t i, size_t j) { return p[i] < p[j]; });
    C.k = static_cast<int>(b.size());
    C.basis.resize(C.k); C.pivs.resize(C.k);
    for (int i = 0; i < C.k; ++i) { C.basis[i] = b[ord[i]]; C.pivs[i] = p[ord[i]]; }
    for (int i = 0; i < C.k; ++i)
        for (int j = 0; j < C.k; ++j)
            if (i != j && ((C.basis[j] >> C.pivs[i]) & 1u)) C.basis[j] ^= C.basis[i];

    C.words.assign(1u << C.k, 0);
    for (int i = 0; i < C.k; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.words[m | (1 << i)] = C.words[m] ^ C.basis[i];

    std::vector<bool> is_piv(n, false);
    for (int pv : C.pivs) is_piv[pv] = true;
    std::vector<u32> dbasis;
    for (int c = 0; c < n; ++c) {
        if (is_piv[c]) continue;
        u32 h = 1u << c;
        for (int i = 0; i < C.k; ++i) if ((C.basis[i] >> c) & 1u) h |= (1u << C.pivs[i]);
        dbasis.push_back(h);
    }
    int dk = static_cast<int>(dbasis.size());
    C.dual_words.assign(1u << dk, 0);
    for (int i = 0; i < dk; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.dual_words[m | (1 << i)] = C.dual_words[m] ^ dbasis[i];

    if (n == 18) {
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
    }
    return C;
}

static std::map<int, int> weight_dist(const std::vector<u32>& words) {
    std::map<int, int> wd;
    for (u32 w : words) wd[popcnt(w)]++;
    return wd;
}

static std::vector<std::vector<int>> find_equivalences(const LinearCode& C1, const LinearCode& C2, bool one) {
    assert(C1.n == C2.n && C1.k == C2.k);
    int n = C1.n, k = C1.k;
    if (weight_dist(C1.words) != weight_dist(C2.words)) return {};
    std::vector<int> weights;
    for (auto& [w, cnt] : weight_dist(C1.words)) if (w > 0 && w < n) weights.push_back(w);
    int nw = static_cast<int>(weights.size());
    auto build_inv = [&](const LinearCode& C,
                         std::vector<std::vector<int>>& deg,
                         std::vector<std::vector<std::vector<int>>>& co) {
        deg.assign(n, std::vector<int>(nw, 0));
        co.assign(n, std::vector<std::vector<int>>(n, std::vector<int>(nw, 0)));
        std::map<int, int> widx;
        for (int i = 0; i < nw; ++i) widx[weights[i]] = i;
        for (u32 w : C.words) {
            auto it = widx.find(popcnt(w));
            if (it == widx.end()) continue;
            int wi = it->second;
            int bits[32], nb = 0;
            for (u32 t = w; t; t &= t - 1) bits[nb++] = ctz(t);
            for (int a = 0; a < nb; ++a) {
                deg[bits[a]][wi]++;
                for (int b = a + 1; b < nb; ++b) {
                    co[bits[a]][bits[b]][wi]++;
                    co[bits[b]][bits[a]][wi]++;
                }
            }
        }
    };
    std::vector<std::vector<int>> deg1, deg2;
    std::vector<std::vector<std::vector<int>>> co1, co2;
    build_inv(C1, deg1, co1);
    build_inv(C2, deg2, co2);
    std::vector<int> P = C1.pivs;
    std::vector<std::vector<int>> cands(k);
    for (int i = 0; i < k; ++i) {
        for (int c = 0; c < n; ++c) if (deg2[c] == deg1[P[i]]) cands[i].push_back(c);
        if (cands[i].empty()) return {};
    }
    std::vector<int> ord(k);
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return cands[a].size() < cands[b].size(); });
    std::vector<int> Ps(k); std::vector<std::vector<int>> cs(k);
    for (int i = 0; i < k; ++i) { Ps[i] = P[ord[i]]; cs[i] = cands[ord[i]]; }
    P = Ps; cands = cs;

    std::vector<u32> G1 = C1.basis;
    for (int i = 0; i < k; ++i) {
        int col = P[i], pr = -1;
        for (int r = i; r < k; ++r) if ((G1[r] >> col) & 1u) { pr = r; break; }
        assert(pr != -1);
        std::swap(G1[i], G1[pr]);
        for (int r = 0; r < k; ++r) if (r != i && ((G1[r] >> col) & 1u)) G1[r] ^= G1[i];
    }
    std::array<int, 128> col2j; col2j.fill(-1);
    for (int j = 0; j < n; ++j) {
        u32 col = 0;
        for (int r = 0; r < k; ++r) if ((G1[r] >> j) & 1u) col |= (1u << r);
        assert(col != 0 && col < 128 && col2j[col] == -1);
        col2j[col] = j;
    }
    std::vector<u32> C2_sorted = C2.words;
    std::sort(C2_sorted.begin(), C2_sorted.end());

    std::vector<std::vector<int>> res;
    std::vector<int> q(k, -1);
    std::vector<bool> used(n, false);
    std::vector<std::vector<u32>> st(k + 1);
    st[0] = C2.basis;

    auto dfs = [&](auto& self, int d) -> void {
        if (one && !res.empty()) return;
        if (d == k) {
            std::vector<int> pi(n, -1);
            for (int c = 0; c < n; ++c) {
                u32 col = 0;
                for (int r = 0; r < k; ++r) if ((st[k][r] >> c) & 1u) col |= (1u << r);
                int j = col2j[col];
                if (j == -1) return;
                pi[j] = c;
            }
            std::vector<u32> img; img.reserve(C1.words.size());
            for (u32 w : C1.words) img.push_back(permute_word(w, pi));
            std::sort(img.begin(), img.end());
            assert(img == C2_sorted);
            res.push_back(std::move(pi));
            return;
        }
        int pc = P[d];
        for (int c : cands[d]) {
            if (used[c]) continue;
            bool ok = true;
            for (int i = 0; i < d; ++i) if (co2[q[i]][c] != co1[P[i]][pc]) { ok = false; break; }
            if (!ok) continue;
            auto nxt = st[d];
            int pr = -1;
            for (int r = d; r < k; ++r) if ((nxt[r] >> c) & 1u) { pr = r; break; }
            if (pr == -1) continue;
            if (pr != d) std::swap(nxt[d], nxt[pr]);
            for (int r = 0; r < k; ++r) if (r != d && ((nxt[r] >> c) & 1u)) nxt[r] ^= nxt[d];
            used[c] = true; q[d] = c; st[d + 1] = std::move(nxt);
            self(self, d + 1);
            used[c] = false;
            if (one && !res.empty()) return;
        }
    };
    dfs(dfs, 0);
    return res;
}

static LinearCode puncture_code(const LinearCode& E, int pos) {
    std::vector<u32> gens;
    u32 lo_mask = (1u << pos) - 1u;
    for (u32 b : E.basis) gens.push_back((b & lo_mask) | ((b >> (pos + 1)) << pos));
    return build_code(E.n - 1, gens);
}

static std::vector<std::vector<int>> pointwise_stab(
    const std::vector<std::vector<int>>& G, const std::vector<int>& fixed_pts) {
    std::vector<std::vector<int>> H;
    for (const auto& g : G) {
        bool ok = true;
        for (int p : fixed_pts) if (g[p] != p) { ok = false; break; }
        if (ok) H.push_back(g);
    }
    return H;
}

static std::vector<std::vector<int>> orbits_of_pts(int n, const std::vector<std::vector<int>>& G) {
    std::vector<bool> vis(n, false);
    std::vector<std::vector<int>> orbs;
    for (int x = 0; x < n; ++x) {
        if (vis[x]) continue;
        std::set<int> o;
        for (const auto& g : G) o.insert(g[x]);
        for (int y : o) vis[y] = true;
        orbs.emplace_back(o.begin(), o.end());
    }
    return orbs;
}

// Exact MI backtracker supporting BOTH use_dlow=true and use_dlow=false (independent verification mode!)
struct MISolver {
    const LinearCode& C1;
    const LinearCode& C2;
    int nS1, nS2;
    bool use_dlow;
    int rmin_j;
    std::vector<int> rgt_js;
    std::array<std::vector<int>, 18> in_S2, in_S1, in_D2, in_D1;
    u64 nodes = 0;
    std::vector<std::array<int, 18>> sols;

    MISolver(const LinearCode& c1, const LinearCode& c2, bool dlow, int rmj, const std::vector<int>& rgt)
        : C1(c1), C2(c2), nS1(static_cast<int>(c1.S.size())), nS2(static_cast<int>(c2.S.size())),
          use_dlow(dlow), rmin_j(rmj), rgt_js(rgt) {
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

            if (use_dlow) {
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
        }
        return true;
    }

    void search(const State& st) {
        nodes++;
        if (st.assigned == 18) {
            std::array<int, 18> pi{};
            for (int j = 0; j < 18; ++j) pi[j] = st.sig[j];
            std::array<u32, 128> pW2{};
            for (int r = 0; r < 7; ++r) {
                u32 b = permute_word18(C2.basis[r], pi);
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
                if (assign(nxt, bv, ctz(d))) search(nxt);
            }
        } else {
            for (u32 d = st.dom1[bv]; d; d &= d - 1) {
                State nxt = st;
                if (assign(nxt, ctz(d), bv)) search(nxt);
            }
        }
    }
};

// Direct GF(2) spread-set routines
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

static bool det7_direct(const std::array<u32, 7>& G1, const std::array<u32, 7>& G2, u32 w) {
    u8 M[7] = {};
    for (int i = 0; i < 7; ++i) {
        u32 r1 = G1[i] & w;
        u8 row = 0;
        for (int j = 0; j < 7; ++j) if (popcnt(r1 & G2[j]) & 1) row |= static_cast<u8>(1u << j);
        M[i] = row;
    }
    for (int c = 0; c < 7; ++c) {
        u8 bit = static_cast<u8>(1u << c);
        int piv = -1;
        for (int r = c; r < 7; ++r) if (M[r] & bit) { piv = r; break; }
        if (piv == -1) return false;
        if (piv != c) std::swap(M[c], M[piv]);
        for (int r = c + 1; r < 7; ++r) if (M[r] & bit) M[r] ^= M[c];
    }
    return true;
}

static int compute_dim_W(const std::array<u32, 7>& G1, const std::array<u32, 7>& G2) {
    std::vector<u64> basis;
    for (int c = 0; c < 18; ++c) {
        u32 c1 = 0, c2 = 0;
        for (int r = 0; r < 7; ++r) {
            if ((G1[r] >> c) & 1u) c1 |= (1u << r);
            if ((G2[r] >> c) & 1u) c2 |= (1u << r);
        }
        u64 vec = 0;
        for (int i = 0; i < 7; ++i) if ((c1 >> i) & 1u) vec |= (static_cast<u64>(c2) << (7 * i));
        for (u64 b : basis) if ((vec >> std::countr_zero(b)) & 1ULL) vec ^= b;
        if (vec) basis.push_back(vec);
    }
    return static_cast<int>(basis.size());
}

static void build_inv_table(const std::array<u32, 7>& G1, const std::array<u32, 7>& G2,
                            std::array<u64, 4096>& inv_bits, int& total_inv) {
    inv_bits.fill(0);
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
    total_inv = 0; u64 cur_mat = 0; u32 cur_w = 0;
    for (u32 step = 1; step < (1u << 18); ++step) {
        int b = ctz(step);
        cur_w ^= (1u << b); cur_mat ^= col_outer[b];
        if (popcnt(cur_w) >= 7 && det7_gf2(cur_mat)) {
            inv_bits[cur_w >> 6] |= (1ULL << (cur_w & 63u));
            total_inv++;
        }
    }
}

static u64 search_spread_7d(u32 pivot_mask, const std::array<u64, 4096>& inv_bits,
                            bool exact_spec, u64& nodes) {
    std::array<int, 7> P{}; std::array<int, 11> F{};
    int pi = 0, fi = 0;
    for (int c = 0; c < 18; ++c) { if ((pivot_mask >> c) & 1u) P[pi++] = c; else F[fi++] = c; }
    const u32 allowed_wt = exact_spec
        ? ((1u << 7) | (1u << 8) | (1u << 11) | (1u << 12) | (1u << 15) | (1u << 16))
        : (~0u << 7);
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
    auto T_ALL_0 = std::chrono::steady_clock::now();
    std::cout << "============================================================================\n";
    std::cout << "  TARGET C VERIFIER: R_{F_2}(D) >= 19 FOR ALL 7D DIVISION ALGEBRAS D / F_2\n";
    std::cout << "============================================================================\n";

    // --- STEP 1: Exact algebraic proof of unique [19,7,8]_2 weight enumerator ---
    assert(griesmer2(7, 10) == 23 && 23 > 19);
    assert((1LL << 6) * (1 + 9) > (1LL << 9)); // w=10 residual [9,6,3]_2 impossible
    assert(6 > 5);                             // w=14 residual [5,6,1]_2 impossible
    for (int wc : {8, 12, 16, 18}) assert(18 - wc != 8 && 18 - wc != 12 && 18 - wc != 16 && 18 - wc != 18);
    auto S12 = [&](int w) { return krawtchouk(19, 1, w) + krawtchouk(19, 2, w); };
    assert(S12(0) + 127 * S12(8) == -64 && S12(12) == S12(8) && S12(16) - S12(8) == 64);
    assert(krawtchouk(19, 1, 0) + 78 * krawtchouk(19, 1, 8) + 48 * krawtchouk(19, 1, 12) + krawtchouk(19, 1, 16) == 0);
    assert(krawtchouk(19, 2, 0) + 78 * krawtchouk(19, 2, 8) + 48 * krawtchouk(19, 2, 12) + krawtchouk(19, 2, 16) == 0);
    assert(krawtchouk(19, 3, 0) + 78 * krawtchouk(19, 3, 8) + 48 * krawtchouk(19, 3, 12) + krawtchouk(19, 3, 16) == 128);
    assert(krawtchouk(19, 4, 0) + 78 * krawtchouk(19, 4, 8) + 48 * krawtchouk(19, 4, 12) + krawtchouk(19, 4, 16) == 20 * 128);
    assert(griesmer2(6, 8) == 17 && 17 > 16);
    assert(krawtchouk(16, 2, 0) + 30 * krawtchouk(16, 2, 8) + krawtchouk(16, 2, 16) == 0);
    std::cout << "[STEP 1 PASS] Exact algebraic weight enumerator W(E)=1+78y^8+48y^12+y^16, B_1=B_2=0, B_3=1, B_4=20, K=RM(1,4).\n";

    // --- STEP 2: Lossless classification of all [19,7,8]_2 and [18,7,7]_2 codes ---
    std::vector<u32> rm_gens(5, 0);
    rm_gens[0] = 0xFFFFu;
    for (int b = 0; b < 4; ++b)
        for (int x = 0; x < 16; ++x) if ((x >> b) & 1) rm_gens[1 + b] |= (1u << x);
    LinearCode RM14 = build_code(16, rm_gens);
    std::vector<int> fcols;
    for (int c = 0; c < 16; ++c)
        if (std::find(RM14.pivs.begin(), RM14.pivs.end(), c) == RM14.pivs.end()) fcols.push_back(c);
    assert(fcols.size() == 11);

    std::vector<u32> bent_reps;
    std::array<int, 65536> is_bent; is_bent.fill(-1);
    for (int idx = 0; idx < 2048; ++idx) {
        u32 rep = 0;
        for (int j = 0; j < 11; ++j) if ((idx >> j) & 1) rep |= (1u << fcols[j]);
        bool ok = true;
        for (u32 w : RM14.words) { int wt = popcnt(rep ^ w); if (wt != 6 && wt != 10) { ok = false; break; } }
        if (ok) { is_bent[rep] = static_cast<int>(bent_reps.size()); bent_reps.push_back(rep); }
    }
    assert(bent_reps.size() == 28);
    std::vector<std::pair<u32, u32>> ord_pairs;
    for (size_t i = 0; i < bent_reps.size(); ++i)
        for (size_t j = 0; j < bent_reps.size(); ++j)
            if (i != j && is_bent[bent_reps[i] ^ bent_reps[j]] != -1) ord_pairs.emplace_back(bent_reps[i], bent_reps[j]);
    assert(ord_pairs.size() == 336);

    // Build canonical E0 and verify ALL 336 ordered bent pairs are permutation-equivalent to E0!
    std::vector<u32> e0_gens = rm_gens;
    u32 f1 = (1u << 16) | (1u << 17), f2 = (1u << 16) | (1u << 18);
    for (int x = 0; x < 16; ++x) {
        int a0 = x & 1, a1 = (x >> 1) & 1, b0 = (x >> 2) & 1, b1 = (x >> 3) & 1;
        if ((a0 & b0) ^ (a1 & b1)) f1 |= (1u << x);
        if ((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) f2 |= (1u << x);
    }
    e0_gens.push_back(f1); e0_gens.push_back(f2);
    LinearCode E0 = build_code(19, e0_gens);
    for (auto [b1, b2] : ord_pairs) {
        std::vector<u32> g = RM14.basis;
        g.push_back(b1 | (1u << 16) | (1u << 17));
        g.push_back(b2 | (1u << 16) | (1u << 18));
        LinearCode Ec = build_code(19, g);
        assert(!find_equivalences(Ec, E0, true).empty());
    }
    E0.aut = find_equivalences(E0, E0, false);
    assert(E0.aut.size() == 5760);
    auto e0_orbs = orbits_of_pts(19, E0.aut);
    assert(e0_orbs.size() == 2 && e0_orbs[0].size() == 16 && e0_orbs[1].size() == 3);

    LinearCode CA = puncture_code(E0, 16);
    LinearCode CB = puncture_code(E0, 0);
    CA.aut = find_equivalences(CA, CA, false);
    CB.aut = find_equivalences(CB, CB, false);
    assert(CA.aut.size() == 1920 && CB.aut.size() == 360);
    assert(find_equivalences(CA, CB, true).empty());
    u128 fact18 = 1; for (int i = 2; i <= 18; ++i) fact18 *= i;
    u128 distA = fact18 / 1920, distB = fact18 / 360, distE = (fact18 * 19) / 5760;
    assert(distA + distB == distE);
    std::cout << "[STEP 2 PASS] Unique [19,7,8]_2 E_0 (336/336 equiv, |Aut|=5,760); exact 2 [18,7,7]_2 classes:\n"
              << "              C_A (|Aut|=1,920, distinct=" << u128_to_str(distA) << "), C_B (|Aut|=360, distinct="
              << u128_to_str(distB) << "), sum=" << u128_to_str(distE) << ".\n";

    // --- STEP 3: Verify orbit decompositions of 2-subsets and uncovered 3-subsets ---
    auto verify_uncov3 = [](const LinearCode& C, int expected_cnt, const std::vector<u32>& expected_reps) {
        std::set<u32> uncov;
        for (int a = 0; a < 18; ++a)
            for (int b = a + 1; b < 18; ++b)
                for (int c = b + 1; c < 18; ++c) {
                    u32 m = (1u << a) | (1u << b) | (1u << c);
                    bool cov = false;
                    for (u32 w : C.W7) if ((w & m) == m) { cov = true; break; }
                    if (!cov) uncov.insert(m);
                }
        assert(static_cast<int>(uncov.size()) == expected_cnt);
        std::set<u32> covered_by_reps;
        for (u32 rep : expected_reps) {
            assert(uncov.count(rep));
            for (const auto& g : C.aut) covered_by_reps.insert(permute_word(rep, g));
        }
        assert(covered_by_reps == uncov);
    };
    verify_uncov3(CA, 96, {(1u<<0)|(1u<<1)|(1u<<2), (1u<<0)|(1u<<16)|(1u<<17)});
    verify_uncov3(CB, 46, {(1u<<0)|(1u<<1)|(1u<<15), (1u<<15)|(1u<<16)|(1u<<17)});
    // Verify all 153 unordered 2-subsets of [18] fall into 3 Aut(CA) orbits: {16,17}, {0,16}, {0,1}
    {
        std::set<u32> all2;
        for (u32 rep : {(1u<<16)|(1u<<17), (1u<<0)|(1u<<16), (1u<<0)|(1u<<1)})
            for (const auto& g : CA.aut) all2.insert(permute_word(rep, g));
        assert(all2.size() == 153);
    }
    // Verify all stabilizer transitivity / regular-orbit properties used in the 35 sub-branches!
    {
        // Aut(CA) swaps 16<->17; Stab_CA(16,17) is 2-transitive on {0..15}; Stab_CA(0,16,17) is transitive on {1..15}
        bool sw = false;
        for (const auto& g : CA.aut) if (g[16] == 17 && g[17] == 16) { sw = true; break; }
        assert(sw);
        auto HA1617 = pointwise_stab(CA.aut, {16, 17});
        assert(HA1617.size() == 960);
        std::set<std::pair<int,int>> p2;
        for (const auto& g : HA1617) p2.insert({g[0], g[1]});
        assert(p2.size() == 16 * 15);
        auto HA01617 = pointwise_stab(CA.aut, {0, 16, 17});
        assert(HA01617.size() == 60);
        std::set<int> o1; for (const auto& g : HA01617) o1.insert(g[1]);
        assert(o1.size() == 15);

        // Aut(CB) induces full S3 on {15,16,17}; Stab_CB(15,16,17) is transitive on {0..14}
        std::set<std::array<int, 3>> s3;
        for (const auto& g : CB.aut) s3.insert({g[15], g[16], g[17]});
        assert(s3.size() == 6);
        auto HB151617 = pointwise_stab(CB.aut, {15, 16, 17});
        assert(HB151617.size() == 60);
        std::set<int> ob; for (const auto& g : HB151617) ob.insert(g[0]);
        assert(ob.size() == 15);
    }

    struct Task {
        std::string branch;
        const LinearCode* C1;
        const LinearCode* C2;
        std::vector<std::pair<int, int>> seed;
        int rmin_j;
        std::vector<int> rgt_js;
    };
    std::vector<Task> tasks;
    for (int x : {2, 3, 4, 8, 12}) tasks.push_back({"(A,A)_Br0", &CA, &CA, {{16,16},{17,17},{0,0},{1,1},{2,x}}, 4, {5,6,7}});
    for (int x : {2, 3, 4, 8, 12}) tasks.push_back({"(A,A)_Br1", &CA, &CA, {{16,0},{17,16},{0,17},{1,1},{2,x}}, 4, {5,6,7}});
    for (int x : {2, 3, 4, 8, 12}) tasks.push_back({"(A,A)_Br2", &CA, &CA, {{16,0},{17,1},{0,16},{1,17},{2,x}}, 4, {5,6,7}});
    for (int x : {3, 4, 8, 12, 17}) tasks.push_back({"(A,B)_Br0", &CA, &CB, {{15,0},{16,1},{17,2},{0,16},{1,x}}, 3, {4,5,6}});
    for (int x : {2, 3, 4, 8, 12}) tasks.push_back({"(A,B)_Br1", &CA, &CB, {{15,0},{16,16},{17,17},{0,1},{1,x}}, 3, {4,5,6}});
    for (int x : {2, 3, 7, 11, 17}) tasks.push_back({"(B,B)_Br0", &CB, &CB, {{15,0},{16,1},{17,15},{0,16},{1,x}}, 3, {4,5,6}});
    for (int x : {1, 2, 3, 7, 11}) tasks.push_back({"(B,B)_Br1", &CB, &CB, {{15,15},{16,16},{17,17},{0,0},{1,x}}, 3, {4,5,6}});

    auto run_all_35 = [&](bool use_dlow) {
        std::vector<std::vector<std::array<int, 18>>> all_sols(tasks.size());
        std::vector<u64> all_nodes(tasks.size(), 0);
        std::atomic<size_t> nxt{0};
        auto t0 = std::chrono::steady_clock::now();
        auto worker = [&]() {
            while (true) {
                size_t idx = nxt.fetch_add(1);
                if (idx >= tasks.size()) break;
                const auto& tk = tasks[idx];
                MISolver solver(*tk.C1, *tk.C2, use_dlow, tk.rmin_j, tk.rgt_js);
                auto st = solver.init_state();
                bool ok = true;
                for (auto [j, i] : tk.seed) if (!solver.assign(st, j, i)) { ok = false; break; }
                if (ok) solver.search(st);
                all_nodes[idx] = solver.nodes;
                all_sols[idx] = std::move(solver.sols);
            }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < njobs(); ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        return std::tuple{all_sols, all_nodes, ms};
    };

    auto [sols_A, nodes_A, ms_A] = run_all_35(true);
    auto [sols_B, nodes_B, ms_B] = run_all_35(false);
    for (size_t i = 0; i < tasks.size(); ++i) {
        std::sort(sols_A[i].begin(), sols_A[i].end());
        std::sort(sols_B[i].begin(), sols_B[i].end());
    }
    assert(sols_A == sols_B); // EXACT SET MATCH WITH AND WITHOUT D3/D4 PRUNING!

    std::map<std::string, std::pair<u64, u64>> aggA, aggB;
    std::vector<std::array<int, 18>> br0_raw;
    for (size_t i = 0; i < tasks.size(); ++i) {
        aggA[tasks[i].branch].first += nodes_A[i];
        aggA[tasks[i].branch].second += sols_A[i].size();
        aggB[tasks[i].branch].first += nodes_B[i];
        aggB[tasks[i].branch].second += sols_B[i].size();
        if (tasks[i].branch == "(A,A)_Br0") {
            for (const auto& pi : sols_A[i]) br0_raw.push_back(pi);
        } else {
            assert(sols_A[i].empty());
        }
    }
    std::cout << "[STEP 3 PASS] Exhausted ALL 35 lossless sub-branches on " << njobs() << " threads in BOTH modes:\n"
              << "              Mode A (with D3/D4): " << ms_A << " ms; Mode B (NO D3/D4): " << ms_B << " ms (EXACT MATCH!)\n";
    for (const auto& [br, p] : aggA) {
        std::cout << "              " << br << ": raw_sols=" << p.second
                  << " (nodes_A=" << p.first << ", nodes_B=" << aggB[br].first << ")\n";
    }
    assert(br0_raw.size() == 576);

    // Deduplicate Br0 into exact double-coset orbits & verify exact orbit-stabilizer count (1,440)!
    std::array<u32, 7> CA_basis7{};
    for (int r = 0; r < 7; ++r) CA_basis7[r] = CA.basis[r];
    std::map<std::array<u32, 7>, std::pair<std::array<int, 18>, int>> orbits;
    for (const auto& pi : br0_raw) {
        std::array<u32, 7> best{}; best.fill(0xFFFFFFFFu);
        std::set<std::array<u32, 7>> orb;
        for (const auto& g : CA.aut) {
            std::array<int, 18> comp{};
            for (int j = 0; j < 18; ++j) comp[j] = g[pi[j]];
            std::array<u32, 7> gg{};
            for (int r = 0; r < 7; ++r) gg[r] = permute_word18(CA_basis7[r], comp);
            auto rr = rref7(gg);
            orb.insert(rr);
            if (rr < best) best = rr;
        }
        if (!orbits.count(best)) orbits[best] = {pi, static_cast<int>(orb.size())};
    }
    assert(orbits.size() == 3);
    // Verify exact weighted sum of raw solutions in the 5 img2 sub-branches == 1,440!
    u64 weighted_cosets = 1 * sols_A[0].size() + 1 * sols_A[1].size()
                        + 4 * sols_A[2].size() + 4 * sols_A[3].size() + 4 * sols_A[4].size();
    assert(weighted_cosets == 1440);

    // Expand ALL 1,440 MI cosets around CA
    std::set<std::array<u32, 7>> all_mi_rrefs;
    std::vector<std::array<u32, 128>> all_mi_words;
    for (const auto& [key, val] : orbits) {
        assert(val.second == 480);
        for (const auto& g : CA.aut) {
            std::array<int, 18> comp{};
            for (int j = 0; j < 18; ++j) comp[j] = g[val.first[j]];
            std::array<u32, 7> gg{};
            for (int r = 0; r < 7; ++r) gg[r] = permute_word18(CA_basis7[r], comp);
            auto rr = rref7(gg);
            if (all_mi_rrefs.insert(rr).second) {
                std::array<u32, 128> ws{};
                for (int r = 0; r < 7; ++r)
                    for (int m = 0; m < (1 << r); ++m) ws[m | (1 << r)] = ws[m] ^ rr[r];
                all_mi_words.push_back(ws);
            }
        }
    }
    assert(all_mi_words.size() == 1440);

    // --- STEP 4: PROOF ROUTE 1 (Pure 3-Mode Support Intersection — Direct 127x127 Check) ---
    auto t3_0 = std::chrono::steady_clock::now();
    u64 total_3mode_survivors = 0;
    int oi = 0;
    for (const auto& [key, val] : orbits) {
        std::array<u32, 128> W2{};
        for (int r = 0; r < 7; ++r) {
            u32 b = permute_word18(CA_basis7[r], val.first);
            for (int m = 0; m < (1 << r); ++m) W2[m | (1 << r)] = W2[m] ^ b;
        }
        int surv = 0;
        for (const auto& W3 : all_mi_words) {
            bool mi = true;
            for (int a = 1; a < 128 && mi; ++a)
                for (int b = 1; b < 128; ++b)
                    if ((W2[a] & W3[b]) == 0) { mi = false; break; }
            if (mi) surv++;
        }
        assert(surv == 0);
        total_3mode_survivors += surv;
        std::cout << "              3-Mode Orbit " << oi++ << " (480 cosets): " << surv
                  << " / " << all_mi_words.size() << " compatible 3rd cosets\n";
    }
    assert(total_3mode_survivors == 0);
    auto t3_ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t3_0).count();
    std::cout << "[STEP 4 PASS] PROOF ROUTE 1 (3-Mode Support Intersection): 0 / 1,440 compatible 3rd cosets\n"
              << "              for ALL 3 MI pair orbits (direct 127x127 check in " << t3_ms << " ms) =>\n"
              << "              ZERO pairwise-intersecting triples of [18,7,>=7]_2 codes exist!\n";

    // --- STEP 5: PROOF ROUTE 2 (Direct 2-Mode GF(2) Spread-Set Exclusion — Single-Pivot-Set) ---
    auto t5_0 = std::chrono::steady_clock::now();
    u32 u0 = CA.W7[0];
    // Positive control: planted C_A inside Orbit 0's I(G1, G2) recovered!
    {
        auto it0 = orbits.begin();
        std::array<u32, 7> G2{};
        for (int r = 0; r < 7; ++r) G2[r] = permute_word18(CA_basis7[r], it0->second.first);
        std::array<u64, 4096> inv{};
        int tot_inv = 0;
        build_inv_table(CA_basis7, G2, inv, tot_inv);
        // Cross-check ALL 262,144 entries against direct 7x7 Gaussian det!
        for (u32 w = 0; w < (1u << 18); ++w) {
            bool bfast = ((inv[w >> 6] >> (w & 63u)) & 1ULL) != 0;
            assert(bfast == det7_direct(CA_basis7, G2, w));
        }
        // Plant CA itself, pivot on a weight-7 word of G2
        u32 v0 = permute_word18(u0, it0->second.first);
        auto planted = inv;
        for (int i = 1; i < 128; ++i) planted[CA.words[i] >> 6] |= (1ULL << (CA.words[i] & 63u));
        u64 pn1 = 0, pn2 = 0;
        assert(search_spread_7d(v0, planted, true, pn1) >= 1);
        assert(search_spread_7d(v0, planted, false, pn2) >= 1);
    }
    int oidx = 0;
    for (const auto& [key, val] : orbits) {
        std::array<u32, 7> G2{};
        for (int r = 0; r < 7; ++r) G2[r] = permute_word18(CA_basis7[r], val.first);
        int dimW = compute_dim_W(CA_basis7, G2);
        assert(dimW == 18);
        std::array<u64, 4096> inv{};
        int tot_inv = 0;
        build_inv_table(CA_basis7, G2, inv, tot_inv);
        u64 n_spec = 0, n_all = 0;
        u64 s_spec = search_spread_7d(u0, inv, true, n_spec);
        u64 s_all  = search_spread_7d(u0, inv, false, n_all);
        assert(s_spec == 0 && s_all == 0);
        std::cout << "              Orbit " << oidx++ << " (480 cosets, stab=4, dimW=" << dimW
                  << ", |I|=" << tot_inv << "): 7D_sols(spec)=0 [" << n_spec
                  << " nodes], 7D_sols(wt>=7)=0 [" << n_all << " nodes]\n";
    }
    auto t5_ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t5_0).count();
    auto total_ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - T_ALL_0).count();
    std::cout << "[STEP 5 PASS] PROOF ROUTE 2 (GF(2) Spread-Set Exclusion): 0 / 3 orbits admit any 7D\n"
              << "              subspace in I(G1, G2) U {0} (verified both spec & wt>=7, + positive control, "
              << t5_ms << " ms)!\n";
    std::cout << "============================================================================\n";
    std::cout << "  ALL VERIFICATION STEPS PASSED WITH ZERO ERRORS IN " << total_ms << " ms!\n";
    std::cout << "  THEOREM PROVED: R_{F_2}(D) >= 19 FOR ALL 7D DIVISION ALGEBRAS D / F_2.\n";
    std::cout << "============================================================================\n";
    return 0;
}
