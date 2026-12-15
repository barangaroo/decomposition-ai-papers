// Fast C++20 filter: given parent {0,1} matrices, enumerate all k x k submatrices
// that are basic, have NO 2-sum property, and have no k-sum (actually check 2-sum & 3-sum?),
// wait: strictly basic + NO 2-sum property (exact necessary condition for R_bin(k x k) == k).
// Also checks exact R_real == d via exact integer elimination (zero float).
// Compile: clang++ -O3 -std=c++20 -march=native classify_kxk.cpp -o classify_kxk

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>

static int exact_rank_int(const std::vector<uint32_t>& rows, int k) {
    // Fraction-free exact integer elimination on k x k binary matrix (k <= 12)
    std::vector<std::vector<__int128>> A(k, std::vector<__int128>(k));
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            A[i][j] = (rows[i] >> j) & 1;

    int rank = 0;
    for (int col = 0; col < k; ++col) {
        int piv = -1;
        for (int r = rank; r < k; ++r) {
            if (A[r][col] != 0) { piv = r; break; }
        }
        if (piv == -1) continue;
        std::swap(A[rank], A[piv]);
        __int128 pv = A[rank][col];
        for (int r = rank + 1; r < k; ++r) {
            __int128 rv = A[r][col];
            if (rv != 0) {
                for (int c = col; c < k; ++c) {
                    A[r][c] = pv * A[r][c] - rv * A[rank][c];
                }
            }
        }
        rank++;
    }
    return rank;
}

static bool has_2sum_rows(const uint32_t* r, int k) {
    for (int a = 0; a < k; ++a) {
        uint32_t ra = r[a];
        for (int b = a + 1; b < k; ++b) {
            uint32_t rb = r[b];
            if ((ra & rb) == 0) {
                uint32_t s = ra | rb;
                for (int c = 0; c < k; ++c) {
                    if (r[c] == s) return true;
                }
            }
        }
    }
    return false;
}

static bool is_basic_no2sum(const uint32_t* r, int k) {
    // Check no zero row and all rows distinct
    for (int i = 0; i < k; ++i) {
        if (r[i] == 0) return false;
        for (int j = i + 1; j < k; ++j) {
            if (r[i] == r[j]) return false;
        }
    }
    if (has_2sum_rows(r, k)) return false;

    // Build column masks
    uint32_t cols[16];
    for (int j = 0; j < k; ++j) {
        uint32_t cm = 0;
        for (int i = 0; i < k; ++i) {
            if ((r[i] >> j) & 1) cm |= (1u << i);
        }
        if (cm == 0) return false;
        for (int p = 0; p < j; ++p) {
            if (cols[p] == cm) return false;
        }
        cols[j] = cm;
    }
    if (has_2sum_rows(cols, k)) return false;
    return true;
}

// Next combination of k bits in [0, n) using Gosper's hack
static inline uint32_t next_comb(uint32_t v) {
    uint32_t t = v | (v - 1);
    return (t + 1) | (((~t & -~t) - 1) >> (std::countr_zero(v) + 1));
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    int k, target_d, num_parents;
    if (!(std::cin >> k >> target_d >> num_parents)) return 0;

    // Quick row-sorted hash to suppress trivial duplicates within same parent
    std::unordered_set<std::string> seen_sorted;
    uint64_t total_sub = 0;
    uint64_t passed = 0;

    for (int p = 0; p < num_parents; ++p) {
        int pid, s, t;
        std::cin >> pid >> s >> t;
        std::vector<uint32_t> P(s, 0);
        for (int i = 0; i < s; ++i) {
            std::string row;
            std::cin >> row;
            uint32_t mask = 0;
            for (int j = 0; j < t; ++j) {
                if (row[j] == '1') mask |= (1u << j);
            }
            P[i] = mask;
        }
        if (s < k || t < k) continue;

        uint32_t r_limit = (1u << s);
        uint32_t c_limit = (1u << t);
        uint32_t r_start = (1u << k) - 1;
        uint32_t c_start = (1u << k) - 1;

        int r_idx[16], c_idx[16];
        uint32_t sub[16];
        uint32_t sorted_sub[16];

        for (uint32_t cm = c_start; cm < c_limit; cm = next_comb(cm)) {
            int ci = 0;
            for (int j = 0; j < t; ++j) if ((cm >> j) & 1) c_idx[ci++] = j;

            // Project all s rows of P onto selected k columns
            uint32_t proj[32];
            for (int i = 0; i < s; ++i) {
                uint32_t pr = 0;
                uint32_t pi = P[i];
                for (int j = 0; j < k; ++j) {
                    if ((pi >> c_idx[j]) & 1) pr |= (1u << j);
                }
                proj[i] = pr;
            }

            for (uint32_t rm = r_start; rm < r_limit; rm = next_comb(rm)) {
                total_sub++;
                int ri = 0;
                bool ok_zero = true;
                for (int i = 0; i < s; ++i) {
                    if ((rm >> i) & 1) {
                        uint32_t val = proj[i];
                        if (val == 0) { ok_zero = false; break; }
                        sub[ri++] = val;
                    }
                }
                if (!ok_zero) continue;
                if (!is_basic_no2sum(sub, k)) continue;

                std::vector<uint32_t> rv(sub, sub + k);
                if (exact_rank_int(rv, k) != target_d) continue;

                // Sort rows & also sort cols for quick pre-dedup key
                std::copy(sub, sub + k, sorted_sub);
                std::sort(sorted_sub, sorted_sub + k);
                std::string key(k * 2, '\0');
                for (int i = 0; i < k; ++i) {
                    key[2 * i] = static_cast<char>(sorted_sub[i] & 0xFF);
                    key[2 * i + 1] = static_cast<char>((sorted_sub[i] >> 8) & 0xFF);
                }
                if (seen_sorted.insert(key).second) {
                    passed++;
                    std::cout << pid;
                    for (int i = 0; i < k; ++i) {
                        std::cout << " ";
                        for (int j = 0; j < k; ++j) {
                            std::cout << (((sorted_sub[i] >> j) & 1) ? '1' : '0');
                        }
                    }
                    std::cout << "\n";
                }
            }
        }
    }
    std::cerr << "Scanned " << total_sub << " submatrices, emitted " << passed << " pre-deduped basic non-2-sum rank-" << target_d << " candidates\n";
    return 0;
}
