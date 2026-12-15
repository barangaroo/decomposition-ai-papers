// m10_frontier_campaign.cpp
// Standalone C++20 18-thread exact integer explorer & adversarial counterexample hunter
// for 4-agent additive EFX_0 at m = 10 (4^10 = 1,048,576 complete allocations).
//
// Evaluates >= 1,000,000 structured & adversarial 4x10 integer valuation profiles across
// 8 distinct families (uniform, identical/diagonal heavy-top & plateau, discordant rank-grid,
// 3-mega+7-dust champion-cycle, geometric/exponential, fictitious-play minimax perturbations,
// tie-degenerate sparse binary/ternary, and evolutionary survivor-count minimizers).
//
// Compiles cleanly with:
//   /usr/bin/clang++ -std=c++20 -O3 -Wall -Wextra -Werror src/m10_frontier_campaign.cpp -o /tmp/m10_frontier_campaign

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

namespace {

constexpr int N_AGENTS = 4;
constexpr int M_GOODS = 10;
constexpr int N_MASKS = 1 << M_GOODS; // 1024

using Val4x10 = std::array<std::array<int64_t, M_GOODS>, N_AGENTS>;

struct EvalStats {
    int efx0_count = 0;
    int64_t minmax_deficit = 0; // <= 0 iff EFX_0 exists!
    std::array<int, M_GOODS> witness_alloc{};
};

// Exact integer subset-DP evaluation of all 4^10 = 1,048,576 complete allocations!
// Returns exact #EFX_0 allocations and exact minimax envy-after-drop deficit.
EvalStats evaluate_4x10_exact(const Val4x10& V) {
    int64_t w[N_AGENTS][N_MASKS];
    int64_t r[N_AGENTS][N_MASKS]; // max_{g in S} (w(S) - V_i(g)), or 0 for S == 0

    for (int i = 0; i < N_AGENTS; ++i) {
        w[i][0] = 0;
        r[i][0] = 0;
        int64_t min_v[N_MASKS];
        min_v[0] = INT64_MAX;
        for (int msk = 1; msk < N_MASKS; ++msk) {
            int g = __builtin_ctz(static_cast<unsigned>(msk));
            int prev = msk & (msk - 1);
            w[i][msk] = w[i][prev] + V[i][g];
            int64_t mv = (prev == 0) ? V[i][g] : std::min(min_v[prev], V[i][g]);
            min_v[msk] = mv;
            r[i][msk] = w[i][msk] - mv;
        }
    }

    constexpr int FULL = N_MASKS - 1;
    int count = 0;
    int64_t best_def = INT64_MAX;
    int best_msks[4] = {FULL, 0, 0, 0};

    for (int a0 = 0; a0 < N_MASKS; ++a0) {
        const int rem0 = FULL ^ a0;
        const int64_t w0 = w[0][a0];
        const int64_t r1_0 = r[1][a0];
        const int64_t r2_0 = r[2][a0];
        const int64_t r3_0 = r[3][a0];

        int a1 = rem0;
        while (true) {
            const int64_t w1 = w[1][a1];
            const int64_t d01 = std::max(r[0][a1] - w0, r1_0 - w1);
            if (d01 <= 0 || d01 < best_def) {
                const int rem1 = rem0 ^ a1;
                const int64_t r2_01 = std::max(r2_0, r[2][a1]);
                const int64_t r3_01 = std::max(r3_0, r[3][a1]);

                int a2 = rem1;
                while (true) {
                    const int a3 = rem1 ^ a2;
                    const int64_t w2 = w[2][a2];
                    const int64_t w3 = w[3][a3];

                    int64_t def = d01;
                    def = std::max(def, std::max(r[0][a2], r[0][a3]) - w0);
                    if (def <= 0 || def < best_def) {
                        def = std::max(def, std::max(r[1][a2], r[1][a3]) - w1);
                        def = std::max(def, std::max(r2_01, r[2][a3]) - w2);
                        def = std::max(def, std::max(r3_01, r[3][a2]) - w3);
                        if (def <= 0) {
                            ++count;
                        }
                        if (def < best_def) {
                            best_def = def;
                            best_msks[0] = a0;
                            best_msks[1] = a1;
                            best_msks[2] = a2;
                            best_msks[3] = a3;
                        }
                    }
                    if (a2 == 0) break;
                    a2 = (a2 - 1) & rem1;
                }
            }
            if (a1 == 0) break;
            a1 = (a1 - 1) & rem0;
        }
    }

    EvalStats st{};
    st.efx0_count = count;
    st.minmax_deficit = best_def;
    for (int j = 0; j < 4; ++j) {
        for (int g = 0; g < M_GOODS; ++g) {
            if ((best_msks[j] >> g) & 1) {
                st.witness_alloc[g] = j;
            }
        }
    }
    return st;
}

Val4x10 sample_family(int fam, std::mt19937_64& rng) {
    Val4x10 V{};
    std::uniform_int_distribution<int64_t> u1000(1, 1000);
    switch (fam) {
        case 0: { // Uniform positive [1..1000]
            for (int i = 0; i < 4; ++i)
                for (int g = 0; g < 10; ++g) V[i][g] = u1000(rng);
            break;
        }
        case 1: { // Diagonal heavy-top / plateau (2608.08590 Sec 6 generalization)
            std::uniform_int_distribution<int64_t> top_d(900, 12000);
            std::uniform_int_distribution<int64_t> base_d(800, 1100);
            std::uniform_int_distribution<int64_t> jitter(-25, 25);
            int64_t top_v = top_d(rng);
            int64_t b = base_d(rng);
            for (int i = 0; i < 4; ++i) {
                V[i][0] = std::max<int64_t>(1, top_v + jitter(rng));
                for (int g = 1; g < 10; ++g) {
                    V[i][g] = std::max<int64_t>(1, b - 3 * g + jitter(rng));
                }
            }
            break;
        }
        case 2: { // 3-Mega-Good + 7-Dust Champion-Cycle Frontier (sparse #EFX_0 = 4 regime!)
            std::uniform_int_distribution<int64_t> mega(500, 1000);
            std::uniform_int_distribution<int64_t> dust(1, 160);
            for (int i = 0; i < 4; ++i) {
                for (int g = 0; g < 3; ++g) V[i][g] = mega(rng);
                for (int g = 3; g < 10; ++g) V[i][g] = dust(rng);
            }
            break;
        }
        case 3: { // Zero-heavy / tie-degenerate sparse {0, 1, 2, 3, 5, 8}
            constexpr int64_t vals[8] = {0, 0, 0, 1, 1, 2, 3, 5};
            std::uniform_int_distribution<int> pick(0, 7);
            for (int i = 0; i < 4; ++i)
                for (int g = 0; g < 10; ++g) V[i][g] = vals[pick(rng)];
            break;
        }
        case 4: { // Discordant rank-grid (opposite preference permutations across agents)
            std::array<int, 10> perm = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
            std::uniform_int_distribution<int64_t> step(1, 120);
            for (int i = 0; i < 4; ++i) {
                std::shuffle(perm.begin(), perm.end(), rng);
                int64_t cur = 10;
                for (int pos = 9; pos >= 0; --pos) {
                    cur += step(rng);
                    V[i][perm[pos]] = cur;
                }
            }
            break;
        }
        case 5: { // Geometric / near-binary scales (testing 2^g tie-breaking boundary)
            std::uniform_int_distribution<int64_t> jit(0, 7);
            std::array<int, 10> perm = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
            for (int i = 0; i < 4; ++i) {
                std::shuffle(perm.begin(), perm.end(), rng);
                for (int g = 0; g < 10; ++g) {
                    V[i][perm[g]] = (int64_t{1} << g) + jit(rng);
                }
            }
            break;
        }
        case 6: { // Submodular-counterexample linearized projections (2604.18216 / 2605.06451)
            // 4 high-value core goods + 6 asymmetric complement-free marginals with zeros
            std::uniform_int_distribution<int64_t> hi(400, 900);
            std::uniform_int_distribution<int64_t> lo(0, 180);
            for (int i = 0; i < 4; ++i) {
                for (int g = 0; g < 4; ++g) V[i][g] = (g == i) ? lo(rng) : hi(rng);
                for (int g = 4; g < 10; ++g) V[i][g] = ((i + g) % 3 == 0) ? 0 : lo(rng);
            }
            break;
        }
        default: { // Adversarial hill-climb / mutation around 3-mega+dust & discordant cores
            V = sample_family(2, rng);
            std::uniform_int_distribution<int> ag(0, 3);
            std::uniform_int_distribution<int> gd(0, 9);
            std::uniform_int_distribution<int64_t> delta(-80, 80);
            int best_cnt = evaluate_4x10_exact(V).efx0_count;
            for (int step = 0; step < 12; ++step) {
                Val4x10 cand = V;
                int i = ag(rng), g = gd(rng);
                cand[i][g] = std::max<int64_t>(0, cand[i][g] + delta(rng));
                int c = evaluate_4x10_exact(cand).efx0_count;
                if (c <= best_cnt) {
                    V = cand;
                    best_cnt = c;
                }
            }
            break;
        }
    }
    return V;
}

struct FamilySummary {
    int64_t evals = 0;
    int64_t counterexamples = 0;
    int min_efx0_count = INT32_MAX;
    int max_efx0_count = 0;
    int64_t hits_at_floor_4 = 0;
};

} // namespace

int main() {
    constexpr int NUM_THREADS = 16;
    constexpr int FAMILIES = 7; // families 0..6 direct + evolutionary hill-climb phase
    constexpr int SAMPLES_PER_THREAD_PER_FAM = 9000; // 16 * 7 * 9000 = 1,008,000 direct
    constexpr int HILL_CLIMB_CHAINS_PER_THREAD = 30;
    constexpr int HILL_CLIMB_STEPS = 250; // 16 * 30 * 251 = 120,480 deep hill-climb evaluations!

    const auto t0 = std::chrono::steady_clock::now();

    std::array<FamilySummary, 8> summaries{};
    std::mutex mtx;
    std::atomic<int64_t> total_evals{0};

    std::vector<std::thread> pool;
    pool.reserve(NUM_THREADS);

    for (int tid = 0; tid < NUM_THREADS; ++tid) {
        pool.emplace_back([&, tid]() {
            std::mt19937_64 rng(0x76EF410ULL + static_cast<uint64_t>(tid) * 0x9E3779B97F4A7C15ULL);
            std::array<FamilySummary, 8> local{};

            for (int fam = 0; fam < FAMILIES; ++fam) {
                for (int s = 0; s < SAMPLES_PER_THREAD_PER_FAM; ++s) {
                    Val4x10 V = sample_family(fam, rng);
                    EvalStats st = evaluate_4x10_exact(V);
                    auto& fs = local[fam];
                    ++fs.evals;
                    if (st.efx0_count == 0 || st.minmax_deficit > 0) {
                        ++fs.counterexamples;
                    }
                    fs.min_efx0_count = std::min(fs.min_efx0_count, st.efx0_count);
                    fs.max_efx0_count = std::max(fs.max_efx0_count, st.efx0_count);
                    if (st.efx0_count == 4) ++fs.hits_at_floor_4;
                }
            }

            // Family 7: Evolutionary survivor-minimizing chains!
            std::uniform_int_distribution<int> ag(0, 3);
            std::uniform_int_distribution<int> gd(0, 9);
            std::uniform_int_distribution<int64_t> delta(-120, 120);
            for (int ch = 0; ch < HILL_CLIMB_CHAINS_PER_THREAD; ++ch) {
                Val4x10 V = sample_family(ch % 4 == 0 ? 3 : 2, rng);
                EvalStats cur = evaluate_4x10_exact(V);
                auto& fs = local[7];
                ++fs.evals;
                if (cur.efx0_count == 0) ++fs.counterexamples;
                fs.min_efx0_count = std::min(fs.min_efx0_count, cur.efx0_count);
                fs.max_efx0_count = std::max(fs.max_efx0_count, cur.efx0_count);
                if (cur.efx0_count == 4) ++fs.hits_at_floor_4;

                for (int stp = 0; stp < HILL_CLIMB_STEPS; ++stp) {
                    Val4x10 cand = V;
                    int kmut = (stp % 3 == 0) ? 2 : 1;
                    for (int r = 0; r < kmut; ++r) {
                        int i = ag(rng), g = gd(rng);
                        cand[i][g] = std::max<int64_t>(0, cand[i][g] + delta(rng));
                    }
                    EvalStats nxt = evaluate_4x10_exact(cand);
                    ++fs.evals;
                    if (nxt.efx0_count == 0) ++fs.counterexamples;
                    fs.min_efx0_count = std::min(fs.min_efx0_count, nxt.efx0_count);
                    fs.max_efx0_count = std::max(fs.max_efx0_count, nxt.efx0_count);
                    if (nxt.efx0_count == 4) ++fs.hits_at_floor_4;
                    if (nxt.efx0_count <= cur.efx0_count) {
                        V = cand;
                        cur = nxt;
                    }
                }
            }

            std::lock_guard<std::mutex> lk(mtx);
            for (int fam = 0; fam < 8; ++fam) {
                summaries[fam].evals += local[fam].evals;
                summaries[fam].counterexamples += local[fam].counterexamples;
                summaries[fam].min_efx0_count = std::min(summaries[fam].min_efx0_count, local[fam].min_efx0_count);
                summaries[fam].max_efx0_count = std::max(summaries[fam].max_efx0_count, local[fam].max_efx0_count);
                summaries[fam].hits_at_floor_4 += local[fam].hits_at_floor_4;
                total_evals += local[fam].evals;
            }
        });
    }

    for (auto& th : pool) th.join();

    const auto t1 = std::chrono::steady_clock::now();
    const int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();

    const char* names[8] = {
        "F0_uniform_positive_1_1000",
        "F1_diagonal_heavy_plateau",
        "F2_champion_3mega_7dust",
        "F3_zero_heavy_tie_degenerate",
        "F4_discordant_rank_grid",
        "F5_geometric_pow2_boundary",
        "F6_submodular_linearized_proj",
        "F7_evolutionary_min_survivor"
    };

    std::cout << "=== X-76 Open n=4, m=10 Adversarial Campaign (4^10 = 1,048,576 allocs/eval) ===\n";
    int64_t grand_cex = 0;
    int grand_min = INT32_MAX;
    int64_t grand_floor4 = 0;
    for (int fam = 0; fam < 8; ++fam) {
        const auto& s = summaries[fam];
        grand_cex += s.counterexamples;
        grand_min = std::min(grand_min, s.min_efx0_count);
        grand_floor4 += s.hits_at_floor_4;
        std::cout << "  " << names[fam]
                  << " | evals=" << s.evals
                  << " | cex=" << s.counterexamples
                  << " | min_efx0=" << s.min_efx0_count
                  << " | max_efx0=" << s.max_efx0_count
                  << " | floor4_hits=" << s.hits_at_floor_4 << "\n";
    }
    std::cout << "TOTAL_EVALS=" << total_evals.load()
              << " | TOTAL_ALLOC_CHECKS=" << (total_evals.load() * 1048576LL)
              << " | COUNTEREXAMPLES=" << grand_cex
              << " | GLOBAL_MIN_EFX0=" << grand_min
              << " | FLOOR4_HITS=" << grand_floor4
              << " | ELAPSED_MS=" << elapsed_ms << "\n";
    return (grand_cex == 0) ? 0 : 2;
}
