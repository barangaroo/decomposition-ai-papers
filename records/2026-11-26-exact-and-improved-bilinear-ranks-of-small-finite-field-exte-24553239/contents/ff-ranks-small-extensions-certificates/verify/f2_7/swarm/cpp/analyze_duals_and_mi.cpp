// Structural analysis of C_A and C_B duals (AG(2,4) geometry), uncovered 3/4-subsets,
// Barrier 4b witness geometry, and fast lossless pruning diagnostics for MI pair enumeration.
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror analyze_duals_and_mi.cpp -o analyze_duals_and_mi
// Zero floating-point arithmetic.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

static int popcnt(u32 x) { return std::popcount(x); }

struct LinearCode {
    int n = 0, k = 0;
    std::vector<u32> basis;
    std::vector<int> pivs;
    std::vector<u32> words;
    std::vector<u32> dual_basis;
    std::vector<u32> dual_words;
    std::vector<u32> W7, W8;
    std::vector<u32> D3, D4, D5, D6, D7;
};

static LinearCode build_code(int n, const std::vector<u32>& gens) {
    LinearCode C;
    C.n = n;
    std::vector<u32> b;
    std::vector<int> p;
    for (u32 g : gens) {
        u32 x = g;
        for (size_t i = 0; i < b.size(); ++i)
            if ((x >> p[i]) & 1u) x ^= b[i];
        if (x) {
            b.push_back(x);
            p.push_back(std::countr_zero(x));
        }
    }
    std::vector<size_t> ord(b.size());
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](size_t i, size_t j) { return p[i] < p[j]; });
    C.k = static_cast<int>(b.size());
    C.basis.resize(C.k);
    C.pivs.resize(C.k);
    for (int i = 0; i < C.k; ++i) {
        C.basis[i] = b[ord[i]];
        C.pivs[i] = p[ord[i]];
    }
    for (int i = 0; i < C.k; ++i)
        for (int j = 0; j < C.k; ++j)
            if (i != j && ((C.basis[j] >> C.pivs[i]) & 1u)) C.basis[j] ^= C.basis[i];

    C.words.assign(1u << C.k, 0);
    for (int i = 0; i < C.k; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.words[m | (1 << i)] = C.words[m] ^ C.basis[i];

    std::vector<bool> is_piv(n, false);
    for (int piv : C.pivs) is_piv[piv] = true;
    for (int c = 0; c < n; ++c) {
        if (is_piv[c]) continue;
        u32 h = 1u << c;
        for (int i = 0; i < C.k; ++i)
            if ((C.basis[i] >> c) & 1u) h |= (1u << C.pivs[i]);
        C.dual_basis.push_back(h);
    }
    int dk = static_cast<int>(C.dual_basis.size());
    C.dual_words.assign(1u << dk, 0);
    for (int i = 0; i < dk; ++i)
        for (int m = 0; m < (1 << i); ++m)
            C.dual_words[m | (1 << i)] = C.dual_words[m] ^ C.dual_basis[i];

    for (u32 w : C.words) {
        int wt = popcnt(w);
        if (wt == 7) C.W7.push_back(w);
        else if (wt == 8) C.W8.push_back(w);
    }
    for (u32 w : C.dual_words) {
        int wt = popcnt(w);
        if (wt == 3) C.D3.push_back(w);
        else if (wt == 4) C.D4.push_back(w);
        else if (wt == 5) C.D5.push_back(w);
        else if (wt == 6) C.D6.push_back(w);
        else if (wt == 7) C.D7.push_back(w);
    }
    return C;
}

static u32 permute_word(u32 w, const std::vector<int>& pi) {
    u32 out = 0;
    for (size_t j = 0; j < pi.size(); ++j)
        if ((w >> j) & 1u) out |= (1u << pi[j]);
    return out;
}

static LinearCode puncture_code(const LinearCode& E, int pos) {
    std::vector<u32> gens;
    u32 lo_mask = (1u << pos) - 1u;
    for (u32 b : E.basis)
        gens.push_back((b & lo_mask) | ((b >> (pos + 1)) << pos));
    return build_code(E.n - 1, gens);
}

static LinearCode build_canonical_E0() {
    // RM(1, 4) on {0..15} with F_2^4 = F_4^2:
    // Let x = (a0, a1, b0, b1) where a = a0 + a1*w, b = b0 + b1*w in F_4.
    // Standard symplectic forms:
    //   q1(x) = a0*b0 + a1*b1  (A1 = [[0, I2], [I2, 0]])
    //   q2(x) = a0*b1 + a1*b0 + a1*b1 (A2 = [[0, J], [J, 0]])
    std::vector<u32> gens(7, 0);
    gens[0] = 0xFFFFu;
    for (int b = 0; b < 4; ++b) {
        u32 mask = 0;
        for (int x = 0; x < 16; ++x)
            if ((x >> b) & 1) mask |= (1u << x);
        gens[1 + b] = mask;
    }
    u32 f1 = (1u << 16) | (1u << 17);
    u32 f2 = (1u << 16) | (1u << 18);
    for (int x = 0; x < 16; ++x) {
        int a0 = (x >> 0) & 1, a1 = (x >> 1) & 1, b0 = (x >> 2) & 1, b1 = (x >> 3) & 1;
        if ((a0 & b0) ^ (a1 & b1)) f1 |= (1u << x);
        if ((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) f2 |= (1u << x);
    }
    gens[5] = f1;
    gens[6] = f2;
    LinearCode E = build_code(19, gens);
    assert(E.k == 7);
    int c8 = 0, c12 = 0, c16 = 0;
    for (u32 w : E.words) {
        int wt = popcnt(w);
        if (wt == 8) c8++;
        else if (wt == 12) c12++;
        else if (wt == 16) c16++;
        else assert(wt == 0);
    }
    assert(c8 == 78 && c12 == 48 && c16 == 1);
    return E;
}

static LinearCode build_shortened_golay_19() {
    std::set<int> qr = {1, 3, 4, 5, 9};
    u32 row_bits[12] = {};
    for (int r = 0; r < 12; ++r) {
        u32 v = (1u << r);
        for (int c = 0; c < 12; ++c) {
            int pbit = 0;
            if (r == 0 && c == 0) pbit = 0;
            else if (r == 0 || c == 0) pbit = 1;
            else {
                int diff = ((c - 1) - (r - 1) + 11) % 11;
                if (!qr.count(diff)) pbit = 1;
            }
            if (pbit) v |= (1u << (12 + c));
        }
        row_bits[r] = v;
    }
    std::vector<u32> words19;
    for (u32 m = 0; m < 4096; ++m) {
        u32 v = 0;
        for (int r = 0; r < 12; ++r)
            if ((m >> r) & 1u) v ^= row_bits[r];
        if ((v >> 19) == 0) words19.push_back(v);
    }
    return build_code(19, words19);
}

static bool get_basis_on_pivots(int k, const std::vector<u32>& basis_in,
                                const std::vector<int>& q, std::vector<u32>& out_rows) {
    out_rows = basis_in;
    for (int i = 0; i < k; ++i) {
        int col = q[i], piv_row = -1;
        for (int r = i; r < k; ++r)
            if ((out_rows[r] >> col) & 1u) { piv_row = r; break; }
        if (piv_row == -1) return false;
        if (piv_row != i) std::swap(out_rows[i], out_rows[piv_row]);
        for (int r = 0; r < k; ++r)
            if (r != i && ((out_rows[r] >> col) & 1u)) out_rows[r] ^= out_rows[i];
    }
    return true;
}

static std::vector<std::vector<int>> find_equivalences(const LinearCode& C1, const LinearCode& C2, bool one) {
    int n = C1.n, k = C1.k;
    std::vector<int> weights = {7, 8, 11, 12, 15, 16};
    int nw = static_cast<int>(weights.size());
    auto build_inv = [&](const LinearCode& C,
                         std::vector<std::vector<int>>& deg,
                         std::vector<std::vector<std::vector<int>>>& co) {
        deg.assign(n, std::vector<int>(nw, 0));
        co.assign(n, std::vector<std::vector<int>>(n, std::vector<int>(nw, 0)));
        for (u32 w : C.words) {
            int wt = popcnt(w);
            int wi = -1;
            for (int i = 0; i < nw; ++i) if (weights[i] == wt) { wi = i; break; }
            if (wi == -1) continue;
            int bits[32], nb = 0;
            for (u32 t = w; t; t &= t - 1) bits[nb++] = std::countr_zero(t);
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
        for (int c = 0; c < n; ++c)
            if (deg2[c] == deg1[P[i]]) cands[i].push_back(c);
        if (cands[i].empty()) return {};
    }
    std::vector<int> ord(k);
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return cands[a].size() < cands[b].size(); });
    std::vector<int> Ps(k);
    std::vector<std::vector<int>> cs(k);
    for (int i = 0; i < k; ++i) { Ps[i] = P[ord[i]]; cs[i] = cands[ord[i]]; }
    P = Ps; cands = cs;

    std::vector<u32> G1_rows;
    assert(get_basis_on_pivots(k, C1.basis, P, G1_rows));
    std::array<int, 128> col_to_j1;
    col_to_j1.fill(-1);
    for (int j = 0; j < n; ++j) {
        u32 col = 0;
        for (int r = 0; r < k; ++r)
            if ((G1_rows[r] >> j) & 1u) col |= (1u << r);
        col_to_j1[col] = j;
    }

    std::vector<std::vector<int>> res;
    std::vector<int> q(k, -1);
    std::vector<bool> used(n, false);
    std::vector<std::vector<u32>> stack(k + 1);
    stack[0] = C2.basis;

    auto dfs = [&](auto& self, int d) -> void {
        if (one && !res.empty()) return;
        if (d == k) {
            std::vector<int> pi(n, -1);
            for (int c = 0; c < n; ++c) {
                u32 col = 0;
                for (int r = 0; r < k; ++r)
                    if ((stack[k][r] >> c) & 1u) col |= (1u << r);
                int j = col_to_j1[col];
                if (j == -1) return;
                pi[j] = c;
            }
            res.push_back(std::move(pi));
            return;
        }
        int pc = P[d];
        for (int c : cands[d]) {
            if (used[c]) continue;
            bool ok = true;
            for (int i = 0; i < d; ++i)
                if (co2[q[i]][c] != co1[P[i]][pc]) { ok = false; break; }
            if (!ok) continue;
            auto nxt = stack[d];
            int pr = -1;
            for (int r = d; r < k; ++r)
                if ((nxt[r] >> c) & 1u) { pr = r; break; }
            if (pr == -1) continue;
            if (pr != d) std::swap(nxt[d], nxt[pr]);
            for (int r = 0; r < k; ++r)
                if (r != d && ((nxt[r] >> c) & 1u)) nxt[r] ^= nxt[d];
            used[c] = true;
            q[d] = c;
            stack[d + 1] = std::move(nxt);
            self(self, d + 1);
            used[c] = false;
            if (one && !res.empty()) return;
        }
    };
    dfs(dfs, 0);
    return res;
}

static void print_subset(u32 m) {
    std::cout << "{";
    bool first = true;
    for (int b = 0; b < 18; ++b) {
        if ((m >> b) & 1u) { if (!first) std::cout << ","; first = false; std::cout << b; }
    }
    std::cout << "}";
}

// Compute exact dim W(G1, G2) where W(G1, G2) = span_{r=0..17} { g1_r * g2_r^T } subset F_2^{7x7}.
static int compute_dim_W(const std::vector<u32>& G1, const std::vector<u32>& G2) {
    // Each rank-1 matrix g1_r (7-bit) outer g2_r (7-bit) is a 49-bit vector!
    std::vector<u64> basis;
    for (int c = 0; c < 18; ++c) {
        u32 col1 = 0, col2 = 0;
        for (int r = 0; r < 7; ++r) {
            if ((G1[r] >> c) & 1u) col1 |= (1u << r);
            if ((G2[r] >> c) & 1u) col2 |= (1u << r);
        }
        u64 vec = 0;
        for (int i = 0; i < 7; ++i) {
            if ((col1 >> i) & 1u) vec |= (static_cast<u64>(col2) << (7 * i));
        }
        for (u64 b : basis) {
            int p = std::countr_zero(b);
            if ((vec >> p) & 1ULL) vec ^= b;
        }
        if (vec) basis.push_back(vec);
    }
    return static_cast<int>(basis.size());
}

int main() {
    LinearCode E0 = build_canonical_E0();
    LinearCode CA = puncture_code(E0, 16); // {0..15} = AG(2,4), {16,17} = T_2
    LinearCode CB = puncture_code(E0, 0);  // {0..14} = AG(2,4)\{0}, {15,16,17} = T_3
    auto autA = find_equivalences(CA, CA, false);
    auto autB = find_equivalences(CB, CB, false);
    assert(autA.size() == 1920 && autB.size() == 360);

    std::cout << "=== 1. AG(2,4) Line Structure of D4(CA^perp) and D4(CB^perp) ===\n";
    // Group D4(CA) into parallel classes (4 pairwise disjoint 4-sets partitioning {0..15})
    std::cout << "  D4(CA^perp) has " << CA.D4.size() << " weight-4 words; union mask = 0x"
              << std::hex << std::accumulate(CA.D4.begin(), CA.D4.end(), 0u, std::bit_or<u32>{})
              << std::dec << "\n";
    // Check parallel classes
    std::vector<bool> used_l(CA.D4.size(), false);
    int pclasses = 0;
    for (size_t i = 0; i < CA.D4.size(); ++i) {
        if (used_l[i]) continue;
        std::vector<u32> cls = {CA.D4[i]};
        used_l[i] = true;
        for (size_t j = i + 1; j < CA.D4.size(); ++j) {
            if (used_l[j]) continue;
            bool disj = true;
            for (u32 x : cls) if (x & CA.D4[j]) { disj = false; break; }
            if (disj) { cls.push_back(CA.D4[j]); used_l[j] = true; }
        }
        assert(cls.size() == 4);
        pclasses++;
        std::cout << "    Parallel class " << pclasses << ": ";
        for (u32 x : cls) { print_subset(x); std::cout << " "; }
        std::cout << "\n";
    }
    assert(pclasses == 5);

    // Check D3, D4, D5 for CB
    std::cout << "  D3(CB^perp): ";
    for (u32 x : CB.D3) { print_subset(x); std::cout << " "; }
    std::cout << "\n  D4(CB^perp) has " << CB.D4.size() << " words, union mask = 0x"
              << std::hex << std::accumulate(CB.D4.begin(), CB.D4.end(), 0u, std::bit_or<u32>{})
              << std::dec << "\n";

    // Analyze uncovered 3-subsets and 4-subsets of W7(CA) and W7(CB) by Aut-orbits!
    auto analyze_uncovered = [](const std::string& name, const LinearCode& C,
                                const std::vector<std::vector<int>>& aut, int r) {
        std::vector<u32> uncov;
        std::vector<int> sel(18, 0);
        std::fill(sel.end() - r, sel.end(), 1);
        do {
            u32 m = 0;
            for (int b = 0; b < 18; ++b) if (sel[b]) m |= (1u << b);
            bool cov = false;
            for (u32 w : C.W7) if ((w & m) == m) { cov = true; break; }
            if (!cov) uncov.push_back(m);
        } while (std::next_permutation(sel.begin(), sel.end()));

        std::set<u32> rem(uncov.begin(), uncov.end());
        std::cout << "\n  " << name << " uncovered " << r << "-subsets (" << uncov.size() << " total) Aut-orbits:\n";
        int oi = 0;
        while (!rem.empty()) {
            u32 rep = *rem.begin();
            std::set<u32> orb;
            for (const auto& pi : aut) orb.insert(permute_word(rep, pi));
            for (u32 x : orb) rem.erase(x);
            bool is_dual = std::find(C.dual_words.begin(), C.dual_words.end(), rep) != C.dual_words.end();
            int cov8 = 0;
            for (u32 w : C.W8) if ((w & rep) == rep) cov8++;
            std::cout << "    Orbit " << oi++ << ": size=" << orb.size()
                      << ", rep="; print_subset(rep);
            std::cout << ", in_dual=" << is_dual << ", W8_cover_cnt=" << cov8 << "\n";
        }
    };

    std::cout << "\n=== 2. Orbit Decomposition of Uncovered 3-Subsets & 4-Subsets ===";
    analyze_uncovered("C_A", CA, autA, 3);
    analyze_uncovered("C_A", CA, autA, 4);
    analyze_uncovered("C_B", CB, autB, 3);
    analyze_uncovered("C_B", CB, autB, 4);

    // Analyze uncovered 4-subsets of CA: how many 4-tuples of PAIRWISE DISJOINT uncovered 4-subsets exist?
    // Also inspect Barrier 4b witness!
    std::cout << "\n=== 3. Inspecting Barrier 4b Explicit MI Pair (C_A, pi18(C_A)) ===\n";
    LinearCode E_gol = build_shortened_golay_19();
    u32 w16_gol = 0;
    for (u32 w : E_gol.words) if (popcnt(w) == 16) w16_gol = w;
    int pos_gol = -1;
    for (int i = 0; i < 19; ++i) if (!((w16_gol >> i) & 1u)) { pos_gol = i; break; }
    LinearCode CA_gol = puncture_code(E_gol, pos_gol);
    auto eq_gol = find_equivalences(CA_gol, CA, true);
    assert(!eq_gol.empty());
    std::vector<int> phi = eq_gol[0]; // phi(CA_gol) = CA
    std::vector<int> inv_phi(18);
    for (int i = 0; i < 18; ++i) inv_phi[phi[i]] = i;

    std::vector<int> pi18_gol = {10, 0, 3, 2, 16, 17, 9, 6, 12, 5, 15, 7, 1, 11, 13, 8, 4, 14};
    // Conjugated sigma = phi o pi18_gol o phi^{-1}: then (CA, sigma(CA)) is MI!
    std::vector<int> sigma(18);
    for (int i = 0; i < 18; ++i) sigma[i] = phi[pi18_gol[inv_phi[i]]];

    std::vector<u32> CA2_words, CA2_basis;
    for (u32 w : CA.words) CA2_words.push_back(permute_word(w, sigma));
    for (u32 b : CA.basis) CA2_basis.push_back(permute_word(b, sigma));
    int disj = 0;
    for (u32 u : CA.words) if (u) for (u32 v : CA2_words) if (v && (u & v) == 0) disj++;
    assert(disj == 0);
    std::cout << "  Verified sigma(CA) is MI with CA (0 disjoint pairs). sigma = [";
    for (int i = 0; i < 18; ++i) std::cout << (i ? "," : "") << sigma[i];
    std::cout << "]\n";
    std::cout << "  sigma(T_2={16,17}) = {" << sigma[16] << "," << sigma[17] << "}\n";
    // Check which AG(2,4) lines of CA are mapped to which types of uncovered 4-subsets of CA!
    std::map<std::pair<int,int>, int> line_types;
    for (u32 L : CA.D4) {
        u32 sL = permute_word(L, sigma);
        int hit_T2 = popcnt(sL & ((1u << 16) | (1u << 17)));
        bool is_line_A = std::find(CA.D4.begin(), CA.D4.end(), sL) != CA.D4.end();
        // Check if sL is an affine 2-plane of F_2^4 (XOR of 4 points == 0 when hit_T2==0)
        int xor4 = 0;
        if (hit_T2 == 0) {
            for (int b = 0; b < 16; ++b) if ((sL >> b) & 1u) xor4 ^= b;
        }
        int kind = (hit_T2 > 0) ? (10 + hit_T2) : (is_line_A ? 1 : (xor4 == 0 ? 2 : 3));
        line_types[{hit_T2, kind}]++;
    }
    std::cout << "  Image of the 20 AG(2,4) lines of CA under sigma:\n";
    for (auto& [k, cnt] : line_types) {
        std::cout << "    (hit_T2=" << k.first << ", kind=" << k.second << "): " << cnt << " lines\n";
    }
    int dimW = compute_dim_W(CA.basis, CA2_basis);
    std::cout << "  dim W(G_A, sigma(G_A)) = " << dimW << " / 18\n";
    std::cout << "  dim W(G_A, G_A)        = " << compute_dim_W(CA.basis, CA.basis) << " / 18\n";
    std::cout << "  dim W(G_B, G_B)        = " << compute_dim_W(CB.basis, CB.basis) << " / 18\n";

    // Also check: how many lines of AG(2,4) in CA are covered by W7(CA)?
    int lines_in_W7 = 0, lines_in_W8 = 0;
    for (u32 L : CA.D4) {
        for (u32 w : CA.W7) if ((w & L) == L) { lines_in_W7++; break; }
        for (u32 w : CA.W8) if ((w & L) == L) { lines_in_W8++; break; }
    }
    std::cout << "  Self-covering of CA's 20 D4 lines: by W7(CA)=" << lines_in_W7
              << "/20, by W8(CA)=" << lines_in_W8 << "/20\n";

    // Check D3={15,16,17} and D4(CB) against W7(CA) and W7(CB)!
    // Specifically: in CA, which 3-subsets are uncovered by W7(CA)?
    // Wait: we just printed all Aut-orbits of uncovered 3-subsets of CA and CB!
    return 0;
}
