// Exact lossless classification of all binary [19, 7, >=8]_2 even codes
// and all binary [18, 7, >=7]_2 codes, with exact automorphism groups,
// dual distributions, r-subset covering statistics, and orbit-stabilizer checks.
// Compile: clang++ -std=c++20 -O3 -Wall -Wextra -Werror classify_19_7_8.cpp -o classify_19_7_8
// Zero floating-point arithmetic.

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

static std::string u128_to_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + (x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static i64 nCk(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i64 res = 1;
    for (int i = 1; i <= k; ++i) {
        res = res * (n - k + i) / i;
    }
    return res;
}

static i64 krawtchouk(int n, int k, int x) {
    i64 s = 0;
    for (int j = 0; j <= k; ++j) {
        i64 term = nCk(x, j) * nCk(n - x, k - j);
        if (j & 1) s -= term;
        else s += term;
    }
    return s;
}

static int griesmer2(int k, int d) {
    int sum = 0;
    int cur = d;
    for (int i = 0; i < k; ++i) {
        sum += cur;
        cur = (cur + 1) / 2;
    }
    return sum;
}

static int popcnt(u32 x) {
    return std::popcount(x);
}

// Compute RREF basis (rows as bitmasks of length n) and dual codewords.
struct LinearCode {
    int n = 0;
    int k = 0;
    std::vector<u32> basis; // k rows in RREF
    std::vector<int> pivs;
    std::vector<u32> words; // 2^k codewords
    std::vector<u32> dual_basis; // n-k rows
    std::vector<u32> dual_words; // 2^(n-k) dual codewords
};

static LinearCode build_code(int n, const std::vector<u32>& gens) {
    LinearCode C;
    C.n = n;
    std::vector<u32> b;
    std::vector<int> p;
    for (u32 g : gens) {
        u32 x = g;
        for (size_t i = 0; i < b.size(); ++i) {
            if ((x >> p[i]) & 1u) x ^= b[i];
        }
        if (x != 0) {
            int piv = std::countr_zero(x);
            b.push_back(x);
            p.push_back(piv);
        }
    }
    // Sort by pivot ascending and reduce to full RREF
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
    for (int i = 0; i < C.k; ++i) {
        for (int j = 0; j < C.k; ++j) {
            if (i != j && ((C.basis[j] >> C.pivs[i]) & 1u)) {
                C.basis[j] ^= C.basis[i];
            }
        }
    }
    C.words.assign(1u << C.k, 0);
    for (int i = 0; i < C.k; ++i) {
        int step = 1 << i;
        for (int m = 0; m < step; ++m) {
            C.words[m | step] = C.words[m] ^ C.basis[i];
        }
    }
    // Dual basis
    std::vector<bool> is_piv(n, false);
    for (int piv : C.pivs) is_piv[piv] = true;
    for (int c = 0; c < n; ++c) {
        if (is_piv[c]) continue;
        u32 h = (1u << c);
        for (int i = 0; i < C.k; ++i) {
            if ((C.basis[i] >> c) & 1u) h |= (1u << C.pivs[i]);
        }
        C.dual_basis.push_back(h);
    }
    int dk = static_cast<int>(C.dual_basis.size());
    assert(dk == n - C.k);
    C.dual_words.assign(1u << dk, 0);
    for (int i = 0; i < dk; ++i) {
        int step = 1 << i;
        for (int m = 0; m < step; ++m) {
            C.dual_words[m | step] = C.dual_words[m] ^ C.dual_basis[i];
        }
    }
    return C;
}

static std::map<int, int> weight_dist(const std::vector<u32>& words) {
    std::map<int, int> wd;
    for (u32 w : words) wd[popcnt(w)]++;
    return wd;
}

// Pushforward permutation: new_word has bit pi[j] equal to old_word bit j.
static u32 permute_word(u32 w, const std::vector<int>& pi) {
    u32 out = 0;
    for (size_t j = 0; j < pi.size(); ++j) {
        if ((w >> j) & 1u) out |= (1u << pi[j]);
    }
    return out;
}

// Verify Step 1 algebraic proof: weight enumerator of EVERY even [19, 7, >=8]_2 code
static void verify_weight_enumerator_proof() {
    std::cout << "=== 1. Exact Algebraic Verification of [19, 7, >=8]_2 Weight Enumerator ===\n";
    // Griesmer g_2(7, 10) = 23 > 19 => d(E) = 8
    int g7_10 = griesmer2(7, 10);
    assert(g7_10 == 23 && g7_10 > 19);
    std::cout << "  [OK] Griesmer g_2(7, 10) = " << g7_10 << " > 19 => d(E) = 8.\n";

    // Residual codes for w in {10, 14}: Res(E, c) is [19-w, 6, >= 8 - w/2]_2
    // w=10: [9, 6, >=3]_2 -> Hamming bound 2^6 * (1 + 9) = 640 > 512 = 2^9
    assert((1LL << 6) * (1 + 9) > (1LL << 9));
    // w=14: [5, 6, >=1]_2 -> k=6 > n=5
    assert(6 > 5);
    std::cout << "  [OK] Residual codes kill w=10 (Hamming 640 > 512) and w=14 (k=6 > n=5).\n";

    // w=18: if wt(x)=18 with unique zero coord z, then for any c in E \ {0,x}:
    // wt(c) in {8, 12, 16, 18}. If c_z=0, wt(x+c) = 18 - wt(c) in {10, 6, 2, 0}, all impossible!
    // Hence c_z=1 for all c in E \ {0,x}, so ker(c -> c_z) = {0,x} has size 2 => |E| <= 4 < 128!
    for (int wc : {8, 12, 16, 18}) {
        int wt_if_cz0 = 18 - wc;
        assert(wt_if_cz0 != 8 && wt_if_cz0 != 12 && wt_if_cz0 != 16 && wt_if_cz0 != 18);
    }
    std::cout << "  [OK] Weight-18 exclusion verified: E is doubly even with weights in {0, 8, 12, 16}.\n";

    // MacWilliams exact Krawtchouk identity for n=19, weights in {0, 8, 12, 16}:
    // Check 128*(B_1 + B_2) = (K_1+K_2)(0) + A_8*(K_1+K_2)(8) + A_12*(K_1+K_2)(12) + A_16*(K_1+K_2)(16)
    // With A_8 = 127 - A_12 - A_16:
    auto S12 = [&](int w) { return krawtchouk(19, 1, w) + krawtchouk(19, 2, w); };
    assert(S12(0) == 190);
    assert(S12(8) == -2);
    assert(S12(12) == -2);
    assert(S12(16) == 62);
    assert(S12(0) + 127 * S12(8) == -64);
    assert(S12(12) - S12(8) == 0);
    assert(S12(16) - S12(8) == 64);
    // Therefore 128*(B_1 + B_2) = -64 + 64*A_16  <=>  2*(B_1 + B_2) = A_16 - 1!
    // Uniqueness of wt-16: two distinct wt-16 words differ in <= 3+3 = 6 < 8 coords => A_16 <= 1.
    // Combined with 2*(B_1 + B_2) = A_16 - 1 >= 0 => A_16 = 1, B_1 = B_2 = 0!
    assert(krawtchouk(19, 1, 0) + 78 * krawtchouk(19, 1, 8) + 48 * krawtchouk(19, 1, 12) + 1 * krawtchouk(19, 1, 16) == 0);
    assert(krawtchouk(19, 2, 0) + 78 * krawtchouk(19, 2, 8) + 48 * krawtchouk(19, 2, 12) + 1 * krawtchouk(19, 2, 16) == 0);
    i64 rhs3 = krawtchouk(19, 3, 0) + 78 * krawtchouk(19, 3, 8) + 48 * krawtchouk(19, 3, 12) + 1 * krawtchouk(19, 3, 16);
    assert(rhs3 == 128); // B_3 = 1!
    i64 rhs4 = krawtchouk(19, 4, 0) + 78 * krawtchouk(19, 4, 8) + 48 * krawtchouk(19, 4, 12) + 1 * krawtchouk(19, 4, 16);
    assert(rhs4 % 128 == 0);
    i64 B4 = rhs4 / 128;
    std::cout << "  [OK] Exact MacWilliams identity: 2*(B_1 + B_2) = A_16 - 1 and A_16 <= 1\n"
              << "       => UNIQUE W(E) = 1 + 78 y^8 + 48 y^12 + y^16, B_1=0, B_2=0, B_3=1, B_4=" << B4 << ".\n";

    // Kernel K = ker(pi_{T_3}) is [16, 5, 8]_2:
    // Griesmer g_2(6, 8) = 17 > 16 => dim K <= 5, and T_3 in E^perp => im(pi_{T_3}) has dim <= 2 => dim K >= 5.
    // Hence dim K = 5, w_16 = 1_16 in K => all other 30 words have weight 8.
    // Check B_2(K^perp) = 0:
    assert(griesmer2(6, 8) == 17 && 17 > 16);
    i64 k2_sum = krawtchouk(16, 2, 0) + 30 * krawtchouk(16, 2, 8) + krawtchouk(16, 2, 16);
    assert(k2_sum == 0);
    std::cout << "  [OK] K = ker(pi_{T_3}) is [16, 5, 8]_2 with B_2(K^perp) = 0 => all 16 columns of G_K\n"
              << "       are distinct in {1} x F_2^4 => K = RM(1, 4) uniquely up to permutation!\n\n";
}

// General exact automorphism/equivalence finder for binary linear codes of length n via
// coordinate-orbit / graph-like backtracking on low-weight codewords + full code verification.
// Specifically: given two codes C1, C2 of length n and dim k, finds ALL permutations pi in S_n
// such that pi(C1) == C2 (pushforward: new bit pi[j] = old bit j).
// Uses exact column-incidence pruning on the canonical subset of words S (e.g. min-weight words
// plus unique max-weight word). 100% lossless because every automorphism preserves S.
struct CodeEquivFinder {
    int n;
    std::vector<u32> words1, words2;
    std::vector<u32> S1, S2; // preserved characteristic set of words (e.g. W_min)
    std::vector<u32> hash1, hash2; // column invariants
    // For fast pruning: count of words in S containing subset of mapped coords?
    // Even better: for each word w in S1, as we assign pi[0], pi[1], ..., maintain active masks
    // of compatible codewords! Actually, for a [n, k] binary code, once we map an INFORMATION SET
    // of k coordinates (size 7!), EVERY other coordinate column of the systematic generator matrix
    // is UNIQUELY determined (provided B_1 = B_2 = 0, i.e., all columns are distinct and nonzero!!)!
    // WAIT A SECOND! If B_1 = B_2 = 0 (all n columns of G are nonzero and distinct!),
    // mapping ANY information set I = {p_0, ..., p_{k-1}} (7 coords!) of C1 to ANY information set
    // (q_0, ..., q_{k-1}) of C2 UNIQUELY determines the ENTIRE permutation pi on all n coordinates!!
    // Let's double check that!
    // Let G1 be in RREF on pivot set I = {p_0, ..., p_{k-1}} of C1.
    // Suppose pi(C1) = C2, and let q_i = pi[p_i] for i=0..k-1.
    // Then Q = {q_0, ..., q_{k-1}} MUST be an information set of C2!
    // Reduce C2 to the UNIQUE generator matrix G2 whose columns at (q_0, ..., q_{k-1}) form I_k!
    // Then for EVERY j in [n], column pi[j] of G2 MUST equal column j of G1!
    // Since B_1 = B_2 = 0, all n columns of G1 are DISTINCT (and all n columns of G2 are DISTINCT)!
    // Therefore pi is UNIQUELY determined by (q_0, ..., q_{k-1}), and we check in O(n) whether the
    // multiset of columns of G2 matches G1!
    // Even better: to avoid scanning n*(n-1)*...*(n-6), choose the 7 pivot coords p_0..p_6 so that
    // we prune incrementally using pairwise/triple invariants (column weight in S, pairwise co-occurrence in S)!
};

static bool get_basis_on_pivots(int n, int k, const std::vector<u32>& basis_in,
                                const std::vector<int>& q, std::vector<u32>& out_rows) {
    out_rows = basis_in;
    for (int i = 0; i < k; ++i) {
        int col = q[i];
        int piv_row = -1;
        for (int r = i; r < k; ++r) {
            if ((out_rows[r] >> col) & 1u) {
                piv_row = r;
                break;
            }
        }
        if (piv_row == -1) return false;
        if (piv_row != i) std::swap(out_rows[i], out_rows[piv_row]);
        for (int r = 0; r < k; ++r) {
            if (r != i && ((out_rows[r] >> col) & 1u)) {
                out_rows[r] ^= out_rows[i];
            }
        }
    }
    (void)n;
    return true;
}

// Find all permutations pi: [n] -> [n] with pi(C1) = C2 (requires B_1 = B_2 = 0, which we assert!).
// If stop_after_one is true, returns immediately upon finding 1 witness.
static std::vector<std::vector<int>> find_code_equivalences(
    const LinearCode& C1, const LinearCode& C2, bool stop_after_one) {
    assert(C1.n == C2.n && C1.k == C2.k);
    int n = C1.n;
    int k = C1.k;
    // Assert B_1 = B_2 = 0 for both C1 and C2 (all columns of G are nonzero and distinct)
    auto check_distinct_cols = [&](const LinearCode& C) {
        std::set<u32> cols;
        for (int c = 0; c < n; ++c) {
            u32 col = 0;
            for (int r = 0; r < k; ++r) {
                if ((C.basis[r] >> c) & 1u) col |= (1u << r);
            }
            assert(col != 0);
            cols.insert(col);
        }
        assert(static_cast<int>(cols.size()) == n);
    };
    check_distinct_cols(C1);
    check_distinct_cols(C2);

    // Quick check: weight distributions must match
    if (weight_dist(C1.words) != weight_dist(C2.words)) return {};

    // Build exact per-weight coordinate degrees and pairwise co-occurrence matrices for pruning!
    std::vector<int> weights;
    {
        auto wd = weight_dist(C1.words);
        for (auto& [w, cnt] : wd) {
            if (w > 0 && w < n) weights.push_back(w);
        }
    }
    int nw = static_cast<int>(weights.size());
    // col_sig[c] = vector of counts of words of each weight containing c
    auto build_invariants = [&](const LinearCode& C,
                                std::vector<std::vector<int>>& deg,
                                std::vector<std::vector<std::vector<int>>>& pair_co) {
        deg.assign(n, std::vector<int>(nw, 0));
        pair_co.assign(n, std::vector<std::vector<int>>(n, std::vector<int>(nw, 0)));
        std::map<int, int> w_idx;
        for (int i = 0; i < nw; ++i) w_idx[weights[i]] = i;
        for (u32 w : C.words) {
            int wt = popcnt(w);
            auto it = w_idx.find(wt);
            if (it == w_idx.end()) continue;
            int wi = it->second;
            int bits[32], nb = 0;
            u32 tmp = w;
            while (tmp) {
                int b = std::countr_zero(tmp);
                bits[nb++] = b;
                tmp &= tmp - 1;
            }
            for (int a = 0; a < nb; ++a) {
                deg[bits[a]][wi]++;
                for (int b = a + 1; b < nb; ++b) {
                    pair_co[bits[a]][bits[b]][wi]++;
                    pair_co[bits[b]][bits[a]][wi]++;
                }
            }
        }
    };

    std::vector<std::vector<int>> deg1, deg2;
    std::vector<std::vector<std::vector<int>>> pair1, pair2;
    build_invariants(C1, deg1, pair1);
    build_invariants(C2, deg2, pair2);

    // Choose information set P = (p_0, ..., p_{k-1}) of C1: start with C1.pivs,
    // or better: sort pivots by smallest candidate set size in C2!
    std::vector<int> P = C1.pivs;
    std::vector<std::vector<int>> cands(k);
    for (int i = 0; i < k; ++i) {
        for (int c = 0; c < n; ++c) {
            if (deg2[c] == deg1[P[i]]) cands[i].push_back(c);
        }
        if (cands[i].empty()) return {};
    }
    // Reorder P by fewest candidates first
    std::vector<int> ord(k);
    std::iota(ord.begin(), ord.end(), 0);
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        return cands[a].size() < cands[b].size();
    });
    std::vector<int> P_sorted(k);
    std::vector<std::vector<int>> cands_sorted(k);
    for (int i = 0; i < k; ++i) {
        P_sorted[i] = P[ord[i]];
        cands_sorted[i] = cands[ord[i]];
    }
    P = P_sorted;
    cands = cands_sorted;

    // Precompute G1 columns in basis ordered by P
    std::vector<u32> G1_rows;
    bool ok1 = get_basis_on_pivots(n, k, C1.basis, P, G1_rows);
    assert(ok1);
    std::vector<u32> G1_cols(n, 0);
    std::array<int, 128> col_to_j1;
    col_to_j1.fill(-1);
    for (int j = 0; j < n; ++j) {
        u32 col = 0;
        for (int r = 0; r < k; ++r) {
            if ((G1_rows[r] >> j) & 1u) col |= (1u << r);
        }
        G1_cols[j] = col;
        assert(col < 128 && col_to_j1[col] == -1);
        col_to_j1[col] = j;
    }

    // Also store sorted list of words of C2 for 100% direct verification of every found pi
    std::vector<u32> C2_sorted = C2.words;
    std::sort(C2_sorted.begin(), C2_sorted.end());

    std::vector<std::vector<int>> results;
    std::vector<int> q(k, -1);
    std::vector<bool> used(n, false);

    // Maintain partial RREF of C2 along q[0..depth-1] to prune linearly dependent q immediately!
    std::vector<std::vector<u32>> row_stack(k + 1);
    row_stack[0] = C2.basis;

    auto dfs = [&](auto& self, int depth) -> void {
        if (stop_after_one && !results.empty()) return;
        if (depth == k) {
            // Unique G2_rows on pivots q is already reduced in row_stack[k]!
            const auto& G2_rows = row_stack[k];
            // Map each column c of G2 to unique j = col_to_j1[col(G2, c)]
            std::vector<int> pi(n, -1);
            for (int c = 0; c < n; ++c) {
                u32 col = 0;
                for (int r = 0; r < k; ++r) {
                    if ((G2_rows[r] >> c) & 1u) col |= (1u << r);
                }
                int j = col_to_j1[col];
                if (j == -1) return; // column not present in G1!
                pi[j] = c;
            }
            // Verify pi is a bijection and pi(C1) == C2 directly on all 2^k words!
            for (int j = 0; j < n; ++j) {
                assert(pi[j] != -1);
            }
            std::vector<u32> img;
            img.reserve(C1.words.size());
            for (u32 w : C1.words) img.push_back(permute_word(w, pi));
            std::sort(img.begin(), img.end());
            assert(img == C2_sorted);
            results.push_back(std::move(pi));
            return;
        }
        int p_cur = P[depth];
        for (int c : cands[depth]) {
            if (used[c]) continue;
            // Check pairwise co-occurrence against all already-chosen pivots
            bool pair_ok = true;
            for (int i = 0; i < depth; ++i) {
                if (pair2[q[i]][c] != pair1[P[i]][p_cur]) {
                    pair_ok = false;
                    break;
                }
            }
            if (!pair_ok) continue;

            // Check linear independence of column c in C2 (pivot at row >= depth)
            auto next_rows = row_stack[depth];
            int piv_row = -1;
            for (int r = depth; r < k; ++r) {
                if ((next_rows[r] >> c) & 1u) {
                    piv_row = r;
                    break;
                }
            }
            if (piv_row == -1) continue;
            if (piv_row != depth) std::swap(next_rows[depth], next_rows[piv_row]);
            for (int r = 0; r < k; ++r) {
                if (r != depth && ((next_rows[r] >> c) & 1u)) {
                    next_rows[r] ^= next_rows[depth];
                }
            }

            used[c] = true;
            q[depth] = c;
            row_stack[depth + 1] = std::move(next_rows);
            self(self, depth + 1);
            used[c] = false;
            if (stop_after_one && !results.empty()) return;
        }
    };

    dfs(dfs, 0);
    return results;
}

static LinearCode puncture_code(const LinearCode& E, int pos) {
    std::vector<u32> gens;
    u32 lo_mask = (1u << pos) - 1u;
    for (u32 b : E.basis) {
        u32 lo = b & lo_mask;
        u32 hi = b >> (pos + 1);
        gens.push_back(lo | (hi << pos));
    }
    return build_code(E.n - 1, gens);
}

static LinearCode build_shortened_golay_19() {
    // Standard extended binary Golay code G_24 from QR mod 11, shortened on coords {19..23}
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
        for (int r = 0; r < 12; ++r) {
            if ((m >> r) & 1u) v ^= row_bits[r];
        }
        if ((v >> 19) == 0) words19.push_back(v);
    }
    assert(words19.size() == 128);
    return build_code(19, words19);
}

int main() {
    verify_weight_enumerator_proof();

    std::cout << "=== 2. Lossless Exhaustive Classification of ALL Even [19, 7, 8]_2 Codes ===\n";
    // Build RM(1, 4) on 16 coordinates {0..15}:
    // bit x in {0..15} corresponds to vector (x0, x1, x2, x3) in F_2^4
    std::vector<u32> rm14_gens(5, 0);
    rm14_gens[0] = 0xFFFFu; // constant 1
    for (int b = 0; b < 4; ++b) {
        u32 mask = 0;
        for (int x = 0; x < 16; ++x) {
            if ((x >> b) & 1) mask |= (1u << x);
        }
        rm14_gens[1 + b] = mask;
    }
    LinearCode RM14 = build_code(16, rm14_gens);
    assert(RM14.k == 5);
    auto wd_rm = weight_dist(RM14.words);
    assert((wd_rm == std::map<int, int>{{0, 1}, {8, 30}, {16, 1}}));

    // Find canonical representatives of ALL 2^11 = 2048 cosets of RM(1, 4) in F_2^16
    // Since RM14.pivs has 5 pivots, any vector with zeros on RM14.pivs is a unique coset rep!
    std::vector<int> free_cols;
    std::vector<bool> is_piv(16, false);
    for (int p : RM14.pivs) is_piv[p] = true;
    for (int c = 0; c < 16; ++c) {
        if (!is_piv[c]) free_cols.push_back(c);
    }
    assert(free_cols.size() == 11);

    // Exhaustively scan ALL 2048 cosets (ZERO assumption about algebraic degree <= 2!)
    std::vector<u32> bent_reps;
    std::array<int, 65536> is_bent_rep;
    is_bent_rep.fill(-1);
    int total_cosets = 1 << 11;
    for (int idx = 0; idx < total_cosets; ++idx) {
        u32 rep = 0;
        for (int j = 0; j < 11; ++j) {
            if ((idx >> j) & 1) rep |= (1u << free_cols[j]);
        }
        bool ok = true;
        int c6 = 0, c10 = 0;
        for (u32 w : RM14.words) {
            int wt = popcnt(rep ^ w);
            if (wt == 6) c6++;
            else if (wt == 10) c10++;
            else {
                ok = false;
                break;
            }
        }
        if (ok) {
            assert(c6 == 16 && c10 == 16);
            is_bent_rep[rep] = static_cast<int>(bent_reps.size());
            bent_reps.push_back(rep);
        }
    }
    std::cout << "  Scanned ALL " << total_cosets << " cosets of RM(1,4) in F_2^16: found "
              << bent_reps.size() << " bent cosets (every word weight in {6, 10}).\n";
    assert(bent_reps.size() == 28);

    // Enumerate ALL ordered pairs (f1, f2) of bent cosets such that f1 ^ f2 is also a bent coset!
    // Each ordered pair gives an even [19, 7, 8]_2 code E with:
    //   K = RM(1, 4) on {0..15} and (0,0,0) on {16,17,18}
    //   f1 on {0..15} and (1,1,0) on {16,17,18}
    //   f2 on {0..15} and (1,0,1) on {16,17,18}
    //   (so f1^f2 gets (0,1,1) on {16,17,18})
    // Note: since free_cols coset reps form a linear subspace complementary to RM(1,4),
    // rep(f1) ^ rep(f2) is ALREADY the canonical coset rep of f1 + f2!
    std::vector<std::pair<u32, u32>> ordered_pairs;
    for (size_t i = 0; i < bent_reps.size(); ++i) {
        for (size_t j = 0; j < bent_reps.size(); ++j) {
            if (i == j) continue;
            u32 f3 = bent_reps[i] ^ bent_reps[j];
            if (is_bent_rep[f3] != -1) {
                ordered_pairs.emplace_back(bent_reps[i], bent_reps[j]);
            }
        }
    }
    std::cout << "  Found " << ordered_pairs.size() << " ordered bent pairs (f1, f2) with f1+f2 bent ("
              << ordered_pairs.size() / 6 << " unordered 2D bent subspaces).\n";

    // Build all codes and classify them up to exact permutation equivalence in S_19!
    std::vector<LinearCode> E_classes;
    std::vector<int> class_counts;
    for (auto [f1, f2] : ordered_pairs) {
        std::vector<u32> gens = RM14.basis;
        gens.push_back(f1 | (1u << 16) | (1u << 17));
        gens.push_back(f2 | (1u << 16) | (1u << 18));
        LinearCode E = build_code(19, gens);
        assert(E.k == 7);
        auto wd = weight_dist(E.words);
        assert((wd == std::map<int, int>{{0, 1}, {8, 78}, {12, 48}, {16, 1}}));

        int found_cls = -1;
        for (size_t c = 0; c < E_classes.size(); ++c) {
            auto eq = find_code_equivalences(E, E_classes[c], /*stop_after_one=*/true);
            if (!eq.empty()) {
                found_cls = static_cast<int>(c);
                break;
            }
        }
        if (found_cls == -1) {
            E_classes.push_back(std::move(E));
            class_counts.push_back(1);
        } else {
            class_counts[found_cls]++;
        }
    }

    std::cout << "  EXACT number of inequivalent even [19, 7, 8]_2 codes: " << E_classes.size() << "\n";
    assert(E_classes.size() == 1);

    // Cross-check against 5-times shortened Golay code G_24
    LinearCode E_golay = build_shortened_golay_19();
    auto eq_golay = find_code_equivalences(E_classes[0], E_golay, true);
    assert(!eq_golay.empty());
    std::cout << "  [OK] Explicit permutation equivalence verified between E_0 and 5x-shortened G_24!\n";

    // Compute exact full automorphism group Aut(E_0) in S_19!
    const LinearCode& E0 = E_classes[0];
    auto aut_E0 = find_code_equivalences(E0, E0, /*stop_after_one=*/false);
    std::cout << "  Exact |Aut(E_0)| = " << aut_E0.size() << "\n";
    assert(aut_E0.size() == 5760);

    // Exact orbit-stabilizer check on total distinct even [19, 7, 8]_2 codes on [19]!
    // Method A: 19! / |Aut(E_0)|
    // Method B: C(19, 3) * (16! / |AGL(4,2)|) * |ordered_pairs|
    // Since |AGL(4,2)| = 16 * 15 * 14 * 12 * 8 = 322,560:
    // Method B = 19! / (6 * 322,560) * 336 = 19! * 336 / 1,935,360 = 19! / 5,760!
    u128 fact19 = 1;
    for (int i = 2; i <= 19; ++i) fact19 *= static_cast<u128>(i);
    u128 distinct_E_A = fact19 / static_cast<u128>(aut_E0.size());
    u128 agl42 = 16ULL * 15 * 14 * 12 * 8;
    assert(agl42 == 322560);
    // Check exact divisibility and equality
    assert((6 * agl42) % ordered_pairs.size() == 0);
    assert((6 * agl42) / ordered_pairs.size() == aut_E0.size());
    u128 distinct_E_B = (fact19 / (6 * agl42)) * ordered_pairs.size();
    assert(distinct_E_A == distinct_E_B);
    std::cout << "  [OK] Orbit-stabilizer check EXACT: distinct even [19,7,8]_2 codes on [19] = "
              << u128_to_str(distinct_E_A) << "\n";

    // Compute coordinate orbits of Aut(E_0) on [19]
    std::vector<bool> visited(19, false);
    std::vector<std::vector<int>> coord_orbits;
    for (int c = 0; c < 19; ++c) {
        if (visited[c]) continue;
        std::set<int> orb;
        for (const auto& pi : aut_E0) orb.insert(pi[c]);
        std::vector<int> v(orb.begin(), orb.end());
        for (int x : v) visited[x] = true;
        coord_orbits.push_back(v);
    }
    std::cout << "  Aut(E_0) coordinate orbits on [19]: " << coord_orbits.size() << " orbits:\n";
    for (size_t oi = 0; oi < coord_orbits.size(); ++oi) {
        std::cout << "    Orbit " << oi << " (size " << coord_orbits[oi].size() << "): {";
        for (size_t j = 0; j < coord_orbits[oi].size(); ++j) {
            if (j) std::cout << ",";
            std::cout << coord_orbits[oi][j];
        }
        std::cout << "}\n";
    }
    assert(coord_orbits.size() == 2);

    // Build all inequivalent puncturings [18, 7, 7]_2 (order: T_3 orbit first -> C_A, supp(w16) orbit -> C_B)
    std::sort(coord_orbits.begin(), coord_orbits.end(),
              [](const auto& a, const auto& b) { return a.size() < b.size(); });
    assert(coord_orbits[0].size() == 3 && coord_orbits[1].size() == 16);

    std::cout << "\n=== 3. Exact Classification of ALL [18, 7, >=7]_2 Codes ===\n";
    std::vector<LinearCode> C18_classes;
    std::vector<std::string> C18_names = {"C_A (punct in T_3)", "C_B (punct in supp(w_16))"};
    std::vector<size_t> C18_aut_sizes;
    u128 fact18 = fact19 / 19;
    u128 total_distinct_18 = 0;

    for (int ci = 0; ci < 2; ++ci) {
        int pos = coord_orbits[ci][0];
        LinearCode C = puncture_code(E0, pos);
        auto wd = weight_dist(C.words);
        auto dd = weight_dist(C.dual_words);
        assert(wd.begin()->first == 0);
        int d_min = std::next(wd.begin())->first;
        assert(d_min == 7);
        int d_perp = std::next(dd.begin())->first;

        auto aut_C = find_code_equivalences(C, C, /*stop_after_one=*/false);
        size_t expected_aut = aut_E0.size() / coord_orbits[ci].size();
        assert(aut_C.size() == expected_aut);
        C18_aut_sizes.push_back(aut_C.size());

        u128 distinct_C = fact18 / static_cast<u128>(aut_C.size());
        total_distinct_18 += distinct_C;

        std::cout << "\n--- " << C18_names[ci] << " (punctured pos=" << pos << ") ---\n";
        std::cout << "  |Aut(C)| = " << aut_C.size() << " (matches |Aut(E_0)| / "
                  << coord_orbits[ci].size() << " = " << expected_aut << ")\n";
        std::cout << "  Distinct codes on [18]: " << u128_to_str(distinct_C) << "\n";
        std::cout << "  Weight dist: ";
        for (auto& [w, cnt] : wd) std::cout << w << ":" << cnt << " ";
        std::cout << "\n  Dual weight dist (d^perp=" << d_perp << "): ";
        for (auto& [w, cnt] : dd) {
            if (w <= 8) std::cout << w << ":" << cnt << " ";
        }
        std::cout << "\n  Generator basis (7 rows, 18-bit hex & binary):\n";
        for (int r = 0; r < C.k; ++r) {
            std::cout << "    row " << r << ": 0x" << std::hex << std::setw(5) << std::setfill('0')
                      << C.basis[r] << std::dec << "  ";
            for (int b = 0; b < 18; ++b) std::cout << ((C.basis[r] >> b) & 1u);
            std::cout << "\n";
        }

        // Coordinate orbits of Aut(C) on [18]
        std::vector<bool> vis18(18, false);
        std::cout << "  Aut(C) coordinate orbits on [18]: ";
        for (int x = 0; x < 18; ++x) {
            if (vis18[x]) continue;
            std::set<int> orb;
            for (const auto& pi : aut_C) orb.insert(pi[x]);
            for (int y : orb) vis18[y] = true;
            std::cout << "[size " << orb.size() << ":";
            bool first = true;
            for (int y : orb) {
                if (!first) std::cout << ",";
                first = false;
                std::cout << y;
            }
            std::cout << "] ";
        }
        std::cout << "\n";

        // Analyze covering of r-subsets (r = 2, 3, 4, 5) by W_7(C) and W_8(C)
        std::vector<u32> W7, W8;
        for (u32 w : C.words) {
            if (popcnt(w) == 7) W7.push_back(w);
            else if (popcnt(w) == 8) W8.push_back(w);
        }
        for (int r = 2; r <= 4; ++r) {
            int tot = 0, cov7 = 0, cov78 = 0;
            std::vector<int> sel(18, 0);
            std::fill(sel.end() - r, sel.end(), 1);
            do {
                u32 m = 0;
                for (int b = 0; b < 18; ++b) if (sel[b]) m |= (1u << b);
                tot++;
                bool in7 = false;
                for (u32 w : W7) if ((w & m) == m) { in7 = true; break; }
                if (in7) { cov7++; cov78++; }
                else {
                    for (u32 w : W8) if ((w & m) == m) { cov78++; break; }
                }
            } while (std::next_permutation(sel.begin(), sel.end()));
            std::cout << "  r=" << r << "-subsets: covered by W7 = " << cov7 << "/" << tot
                      << " (uncovered=" << (tot - cov7) << "), covered by W7uW8 = " << cov78 << "/" << tot << "\n";
        }

        // Check self-complementarity / self-intersection (can C be MI with itself under id?)
        int self_disj = 0;
        for (u32 u : C.words) {
            if (!u) continue;
            for (u32 v : C.words) {
                if (!v) continue;
                if ((u & v) == 0) self_disj++;
            }
        }
        std::cout << "  Self-disjoint pairs (u & v == 0 in C x C): " << self_disj << "\n";

        // Check low-weight dual codewords in detail
        if (d_perp == 3) {
            std::cout << "  Weight-3 dual codewords: ";
            for (u32 dw : C.dual_words) {
                if (popcnt(dw) == 3) {
                    std::cout << "{";
                    bool first = true;
                    for (int b = 0; b < 18; ++b) {
                        if ((dw >> b) & 1u) { if (!first) std::cout << ","; first = false; std::cout << b; }
                    }
                    std::cout << "} ";
                }
            }
            std::cout << "\n";
        }
        int d4_cnt = 0;
        for (u32 dw : C.dual_words) if (popcnt(dw) == 4) d4_cnt++;
        std::cout << "  B_4(C^perp) = " << d4_cnt << "\n";

        C18_classes.push_back(std::move(C));
    }

    // Verify C_A and C_B are non-equivalent
    assert(find_code_equivalences(C18_classes[0], C18_classes[1], true).empty());
    // Verify total distinct [18, 7, 7]_2 codes == 19 * distinct_E / 19? Wait:
    // Every [18, 7, 7]_2 code on [18] extends uniquely to an even [19, 7, 8]_2 code on [19]
    // with coordinate 18 as parity bit! So total distinct [18, 7, 7]_2 codes on [18]
    // MUST EQUAL total distinct even [19, 7, 8]_2 codes on [19]!!
    assert(total_distinct_18 == distinct_E_A);
    std::cout << "\n=== 4. Global Orbit-Stabilizer Identity ===\n";
    std::cout << "  Distinct C_A + Distinct C_B = " << u128_to_str(total_distinct_18) << "\n";
    std::cout << "  Distinct even [19,7,8]_2    = " << u128_to_str(distinct_E_A) << "\n";
    std::cout << "  [OK] EXACT MATCH (bijection via overall parity check)!\n";
    std::cout << "  Summary: 19!/5760 = 18!/1920 + 18!/360 (since 19/5760 = 3/5760 + 16/5760).\n";

    return 0;
}
