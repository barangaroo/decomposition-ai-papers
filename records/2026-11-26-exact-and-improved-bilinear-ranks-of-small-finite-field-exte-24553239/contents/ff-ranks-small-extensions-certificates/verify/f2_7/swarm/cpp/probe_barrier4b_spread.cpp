// Phase 1 probe & benchmark for exact GF(2) spread-set 7D subspace search
// I(G1, G2) = {w in F_2^{18} : det(G1 diag(w) G2^T) != 0} using Single-Pivot-Set Theorem.
// Tests:
//   1. Self-test: Gray-code outer-product det7 vs direct 7x7 Gaussian elimination (all 262,144 w on 1 pair)
//   2. Positive control: planted valid 7D subspace C3 inside synthetic I, AND real [15,6,6]_2 / [13,5,5]_2 check
//   3. Exact spread-set search on Barrier 4b MI pair (C_A, sigma(C_A)) with exact timing & node counts!
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror probe_barrier4b_spread.cpp -o probe_barrier4b_spread
// Zero floating-point arithmetic.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;

static inline int popcnt(u32 x) { return std::popcount(x); }

// Fast exact determinant of a 7x7 binary matrix packed as 7 rows of 7 bits in u64
// (row r occupies bits [7*r .. 7*r+6], i.e. 7 bits per row).
static inline bool det7_gf2(u64 mat) {
    u8 rows[7];
    for (int r = 0; r < 7; ++r) rows[r] = static_cast<u8>((mat >> (7 * r)) & 0x7Fu);
    for (int c = 0; c < 7; ++c) {
        u8 bit = static_cast<u8>(1u << c);
        int piv = -1;
        for (int r = c; r < 7; ++r) {
            if (rows[r] & bit) { piv = r; break; }
        }
        if (piv == -1) return false;
        if (piv != c) std::swap(rows[c], rows[piv]);
        u8 pr = rows[c];
        for (int r = c + 1; r < 7; ++r) {
            if (rows[r] & bit) rows[r] ^= pr;
        }
    }
    return true;
}

// Direct reference det7 from G1, G2 (7 rows of 18 bits) and 18-bit vector w
static bool det7_direct(const std::array<u32, 7>& G1, const std::array<u32, 7>& G2, u32 w) {
    u8 M[7] = {};
    for (int i = 0; i < 7; ++i) {
        u32 r1 = G1[i] & w;
        u8 row = 0;
        for (int j = 0; j < 7; ++j) {
            if (popcnt(r1 & G2[j]) & 1) row |= static_cast<u8>(1u << j);
        }
        M[i] = row;
    }
    for (int c = 0; c < 7; ++c) {
        u8 bit = static_cast<u8>(1u << c);
        int piv = -1;
        for (int r = c; r < 7; ++r) {
            if (M[r] & bit) { piv = r; break; }
        }
        if (piv == -1) return false;
        if (piv != c) std::swap(M[c], M[piv]);
        for (int r = c + 1; r < 7; ++r) {
            if (M[r] & bit) M[r] ^= M[c];
        }
    }
    return true;
}

// Build full bitset of I(G1, G2) over all 2^18 vectors w in F_2^{18} using Gray code!
// Bit w is set in inv_bits[w >> 6] iff det(G1 diag(w) G2^T) != 0.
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
        for (int i = 0; i < 7; ++i) {
            if ((c1 >> i) & 1u) m |= (static_cast<u64>(c2) << (7 * i));
        }
        col_outer[c] = m;
    }

    total_inv = 0;
    u64 cur_mat = 0;
    u32 cur_w = 0;
    for (u32 step = 1; step < (1u << 18); ++step) {
        int b = std::countr_zero(step);
        cur_w ^= (1u << b);
        cur_mat ^= col_outer[b];
        // Note: any w with popcount < 7 has rank <= wt(w) < 7 so det = 0 automatically!
        if (popcnt(cur_w) >= 7 && det7_gf2(cur_mat)) {
            inv_bits[cur_w >> 6] |= (1ULL << (cur_w & 63u));
            total_inv++;
        }
    }
}

// Lossless Single-Pivot-Set 7D subspace search in I(G1, G2) U {0}!
// Choose ANY weight-7 codeword u0 in C1 (supp(u0) = P0 of size 7, complement F0 of size 11).
// Theorem (Single-Pivot-Set): EVERY 7D linear subspace C3 subseteq I(G1, G2) U {0} MUST have
// P0 as an information set! Proof: if the 7 cols of C3 on P0 were linearly dependent, some nonzero
// w in C3 would vanish on P0, so u0 * diag(w) = 0, making row u0 of G1 diag(w) G2^T zero => det=0.
// Moreover, EVERY 7D subspace C3 subseteq I(G1, G2) U {0} is a [18, 7, >=7]_2 code, hence by our
// exact theorem EVERY nonzero codeword of C3 MUST have weight in {7, 8, 11, 12, 15, 16}!!
// Even better: we can ALSO run WITHOUT the weight-set filter (only wt >= 7) to double-check!
struct SpreadSearchStats {
    u64 nodes = 0;
    u64 solutions = 0;
    std::array<int, 7> cand_sizes{};
    std::vector<std::array<u32, 7>> sample_sols;
};

static SpreadSearchStats search_7d_subspaces(
    u32 pivot_mask,
    const std::array<u64, 4096>& inv_bits,
    bool use_exact_weight_spectrum,
    bool stop_on_first) {

    assert(popcnt(pivot_mask) == 7);
    std::array<int, 7> P{};
    std::array<int, 11> F{};
    int pi = 0, fi = 0;
    for (int c = 0; c < 18; ++c) {
        if ((pivot_mask >> c) & 1u) P[pi++] = c;
        else F[fi++] = c;
    }
    assert(pi == 7 && fi == 11);

    // Valid nonzero codeword weights of ANY [18, 7, >=7]_2 code: {7, 8, 11, 12, 15, 16}
    // Mask of allowed weights:
    const u32 allowed_wt_mask = use_exact_weight_spectrum
        ? ((1u << 7) | (1u << 8) | (1u << 11) | (1u << 12) | (1u << 15) | (1u << 16))
        : (~0u << 7);

    // Reindex inv_bits into head-tail layout: inv_ht[head (7 bits)][tail (11 bits)]!
    // Each head in [0..127] has a 2048-bit table = 32 x u64!!
    // WAIT A SECOND! 128 * 32 * 8 bytes = ONLY 32 KB — FITS COMPLETELY IN L1 CACHE!!
    std::array<std::array<u64, 32>, 128> inv_ht{};
    // Precompute F_expand[tail (11 bits)] -> 18-bit word on F
    std::array<u32, 2048> F_exp{};
    for (u32 t = 0; t < 2048; ++t) {
        u32 w = 0;
        for (int j = 0; j < 11; ++j) if ((t >> j) & 1u) w |= (1u << F[j]);
        F_exp[t] = w;
    }
    std::array<u32, 128> P_exp{};
    for (u32 h = 0; h < 128; ++h) {
        u32 w = 0;
        for (int i = 0; i < 7; ++i) if ((h >> i) & 1u) w |= (1u << P[i]);
        P_exp[h] = w;
    }
    for (u32 h = 1; h < 128; ++h) {
        int hw = popcnt(h);
        u32 pw = P_exp[h];
        for (u32 t = 0; t < 2048; ++t) {
            int wt = hw + popcnt(t);
            if (!((allowed_wt_mask >> wt) & 1u)) continue;
            u32 full = pw | F_exp[t];
            if ((inv_bits[full >> 6] >> (full & 63u)) & 1ULL) {
                inv_ht[h][t >> 6] |= (1ULL << (t & 63u));
            }
        }
    }

    // Collect candidate tails for each row r in 0..6 (head = 1 << r)
    SpreadSearchStats stats;
    std::array<std::vector<u32>, 7> cands;
    for (int r = 0; r < 7; ++r) {
        u32 h = 1u << r;
        for (u32 t = 0; t < 2048; ++t) {
            if ((inv_ht[h][t >> 6] >> (t & 63u)) & 1ULL) cands[r].push_back(t);
        }
        stats.cand_sizes[r] = static_cast<int>(cands[r].size());
    }

    // Sort pivot rows by fewest candidates first for fastest branching!
    std::array<int, 7> rord{};
    std::iota(rord.begin(), rord.end(), 0);
    std::sort(rord.begin(), rord.end(), [&](int a, int b) {
        return cands[a].size() < cands[b].size();
    });

    // At depth d, we have chosen tails chosen_t[0..d-1] for rows rord[0..d-1].
    // Maintain span_h[0..(1<<d)-1] and span_t[0..(1<<d)-1]!
    // Even better: for the NEXT row r_next = rord[d], maintain a 2048-bit mask (32 x u64)
    // OR simply filter cands[r_next] against all existing span elements!
    // Wait: at depth d, checking candidate t against all 2^d - 1 nonzero span elements:
    // For d=1 (1 check), d=2 (3 checks), d=3 (7 checks), d=4 (15 checks), d=5 (31 checks), d=6 (63 checks)!
    // AND we can maintain valid_cands[d][r] (forward-checking!) for ALL remaining rows r >= d!
    // Wait: when we pick t_cur at depth d (with head h_cur = 1 << rord[d]), every remaining row r_rem
    // only keeps candidates t in valid[r_rem] such that for ALL m in 0..(1<<d)-1:
    //   inv_ht[span_h[m] | h_cur | (1<<r_rem)][span_t[m] ^ t_cur ^ t] == 1!
    // Since at depth 0, valid[r] has ~230 elements, after depth 0 (picking row 0), filtering all 6
    // remaining rows checks 6 * 230 = 1,380 table lookups and shrinks each remaining row from ~230 to ~40!!
    // After depth 1 (picking row 1), filtering all 5 remaining rows checks 5 * 40 * 2 = 400 lookups
    // and shrinks each remaining row from ~40 to ~4!!
    // After depth 2 (picking row 2), filtering all 4 remaining rows shrinks each to ~0-1!!
    // WAIT A SECOND! Forward-checking on ALL remaining rows at EVERY depth will obliterate the tree!!

    std::array<u32, 128> span_h{};
    std::array<u32, 128> span_t{};
    span_h[0] = 0;
    span_t[0] = 0;

    std::array<std::array<std::vector<u32>, 7>, 8> pool;
    for (int i = 0; i < 7; ++i) pool[0][i] = cands[rord[i]];

    std::array<u32, 7> cur_sol{};

    auto dfs = [&](auto& self, int d) -> void {
        if (stop_on_first && stats.solutions > 0) return;
        if (d == 7) {
            stats.solutions++;
            if (stats.sample_sols.size() < 5) {
                std::array<u32, 7> G3{};
                for (int i = 0; i < 7; ++i) {
                    int r = rord[i];
                    G3[r] = (1u << P[r]) | F_exp[cur_sol[i]];
                }
                stats.sample_sols.push_back(G3);
            }
            return;
        }
        int sz_before = 1 << d;
        u32 h_cur = 1u << rord[d];

        for (u32 t_cur : pool[d][d]) {
            stats.nodes++;
            cur_sol[d] = t_cur;
            // Extend span with (h_cur, t_cur)
            for (int m = 0; m < sz_before; ++m) {
                span_h[sz_before + m] = span_h[m] | h_cur;
                span_t[sz_before + m] = span_t[m] ^ t_cur;
            }
            // Forward-check all remaining rows i = d+1 .. 6 against ONLY the NEW span half [sz_before .. 2*sz_before - 1]!
            // (Old span half [0 .. sz_before - 1] was ALREADY checked at earlier depths!)
            bool dead = false;
            for (int i = d + 1; i < 7; ++i) {
                u32 h_rem = 1u << rord[i];
                auto& dst = pool[d + 1][i];
                dst.clear();
                for (u32 t_cand : pool[d][i]) {
                    bool ok = true;
                    for (int m = sz_before; m < 2 * sz_before; ++m) {
                        u32 hh = span_h[m] | h_rem;
                        u32 tt = span_t[m] ^ t_cand;
                        if (!((inv_ht[hh][tt >> 6] >> (tt & 63u)) & 1ULL)) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) dst.push_back(t_cand);
                }
                if (dst.empty()) {
                    dead = true;
                    break;
                }
            }
            if (!dead) {
                self(self, d + 1);
                if (stop_on_first && stats.solutions > 0) return;
            }
        }
    };

    dfs(dfs, 0);
    return stats;
}

static std::array<u32, 7> build_CA_basis() {
    // Canonical E0 -> puncture coord 16 -> CA on [18]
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
    gens[5] = f1;
    gens[6] = f2;
    // Puncture coord 16: bits 0..15 stay, bit 17 -> 16, bit 18 -> 17
    for (int r = 0; r < 7; ++r) {
        u32 lo = gens[r] & 0xFFFFu;
        u32 hi = gens[r] >> 17;
        gens[r] = lo | (hi << 16);
    }
    return gens;
}

static u32 permute_word(u32 w, const std::array<int, 18>& pi) {
    u32 out = 0;
    for (int j = 0; j < 18; ++j) if ((w >> j) & 1u) out |= (1u << pi[j]);
    return out;
}

int main() {
    auto G1 = build_CA_basis();
    // Barrier 4b sigma from analyze_duals_and_mi.out:
    std::array<int, 18> sigma = {11,0,6,15,12,7,1,8,3,14,2,10,4,9,5,13,17,16};
    std::array<u32, 7> G2{};
    for (int r = 0; r < 7; ++r) G2[r] = permute_word(G1[r], sigma);

    // Verify mutual intersection of G1 and G2
    std::vector<u32> W1(128, 0), W2(128, 0);
    for (int r = 0; r < 7; ++r) {
        for (int m = 0; m < (1 << r); ++m) {
            W1[m | (1 << r)] = W1[m] ^ G1[r];
            W2[m | (1 << r)] = W2[m] ^ G2[r];
        }
    }
    u32 u0 = 0;
    for (int i = 1; i < 128; ++i) {
        if (popcnt(W1[i]) == 7) { u0 = W1[i]; break; }
    }
    assert(u0 != 0);
    for (int i = 1; i < 128; ++i)
        for (int j = 1; j < 128; ++j)
            assert((W1[i] & W2[j]) != 0);

    std::cout << "=== 1. Self-Test: Gray-Code det7_gf2 vs Direct Gaussian on ALL 262,144 Vectors ===\n";
    std::array<u64, 4096> inv_bits{};
    int total_inv = 0;
    auto t0 = std::chrono::steady_clock::now();
    build_inv_table(G1, G2, inv_bits, total_inv);
    auto t1 = std::chrono::steady_clock::now();
    auto inv_us = std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count();

    // Exhaustively check ALL 262,144 entries against det7_direct!
    for (u32 w = 0; w < (1u << 18); ++w) {
        bool fast_bit = ((inv_bits[w >> 6] >> (w & 63u)) & 1ULL) != 0;
        bool ref_bit = det7_direct(G1, G2, w);
        assert(fast_bit == ref_bit);
    }
    std::cout << "  [OK] 262,144 / 262,144 EXACT MATCH! |I(G1, G2)| = " << total_inv
              << " (" << inv_us << " us to build table).\n";

    std::cout << "\n=== 2. Positive Control: Planted 7D Subspace C_A Inside Synthetic I ===\n";
    {
        // Plant G1 itself (which is a valid [18,7,7]_2 code) into inv_bits!
        // Choose a weight-7 word u_test of G2 as pivot_mask (since G1 and G2 are MI,
        // supp(u_test) MUST be an information set of G1!).
        u32 v0 = 0;
        for (int i = 1; i < 128; ++i) if (popcnt(W2[i]) == 7) { v0 = W2[i]; break; }
        assert(v0 != 0);
        auto planted = inv_bits;
        for (int i = 1; i < 128; ++i) {
            u32 w = W1[i];
            planted[w >> 6] |= (1ULL << (w & 63u));
        }
        auto ps_spec = search_7d_subspaces(v0, planted, true, false);
        auto ps_all  = search_7d_subspaces(v0, planted, false, false);
        assert(ps_spec.solutions >= 1 && ps_all.solutions >= 1);
        std::cout << "  [OK] Planted G1 recovered! solutions (exact-spec)=" << ps_spec.solutions
                  << " (nodes=" << ps_spec.nodes << "), (wt>=7 only)=" << ps_all.solutions
                  << " (nodes=" << ps_all.nodes << ").\n";
    }

    std::cout << "\n=== 3. Exact Spread-Set Search on Barrier 4b MI Pair (C_A, sigma(C_A)) ===\n";
    auto s0 = std::chrono::steady_clock::now();
    auto st_spec = search_7d_subspaces(u0, inv_bits, true, false);
    auto s1 = std::chrono::steady_clock::now();
    auto st_all = search_7d_subspaces(u0, inv_bits, false, false);
    auto s2 = std::chrono::steady_clock::now();
    auto us_spec = std::chrono::duration_cast<std::chrono::microseconds>(s1 - s0).count();
    auto us_all  = std::chrono::duration_cast<std::chrono::microseconds>(s2 - s1).count();

    std::cout << "  Pivot u0 = 0x" << std::hex << u0 << std::dec << " (wt=" << popcnt(u0) << ")\n";
    std::cout << "  Row cand sizes (exact-spec): ";
    for (int x : st_spec.cand_sizes) std::cout << x << " ";
    std::cout << "\n  [Exact weight spectrum {7,8,11,12,15,16}]: solutions=" << st_spec.solutions
              << ", nodes=" << st_spec.nodes << ", search_time=" << us_spec << " us (total=" << (inv_us + us_spec) << " us)\n";
    std::cout << "  Row cand sizes (wt>=7 only): ";
    for (int x : st_all.cand_sizes) std::cout << x << " ";
    std::cout << "\n  [Unrestricted wt>=7]:                      solutions=" << st_all.solutions
              << ", nodes=" << st_all.nodes << ", search_time=" << us_all << " us (total=" << (inv_us + us_all) << " us)\n";

    // Also benchmark 100 repeated runs to measure clean steady-state throughput!
    auto b0 = std::chrono::steady_clock::now();
    u64 tot_sol = 0;
    for (int rep = 0; rep < 100; ++rep) {
        build_inv_table(G1, G2, inv_bits, total_inv);
        auto st = search_7d_subspaces(u0, inv_bits, true, true);
        tot_sol += st.solutions;
    }
    auto b1 = std::chrono::steady_clock::now();
    auto bench_us = std::chrono::duration_cast<std::chrono::microseconds>(b1 - b0).count();
    assert(tot_sol == 0);
    std::cout << "\n  Benchmark (100 full orbits = inv_table + exact search on 1 thread): "
              << bench_us << " us total -> " << (bench_us / 100) << " us/orbit!\n";

    return 0;
}
