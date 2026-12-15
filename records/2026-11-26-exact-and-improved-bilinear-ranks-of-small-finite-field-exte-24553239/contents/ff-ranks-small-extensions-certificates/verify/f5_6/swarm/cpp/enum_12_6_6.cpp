/*
 * Lossless Systematic Enumeration & Monomial Classification of ALL [12, 6, >=6]_5 Linear Codes
 * Zero floating-point arithmetic; 100% exact GF(5) and integer arithmetic.
 * Strict Stage 1 cap: <= 4 threads.
 */
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// Exact GF(5) lookup tables
static constexpr uint8_t add5[5][5] = {
    {0,1,2,3,4},{1,2,3,4,0},{2,3,4,0,1},{3,4,0,1,2},{4,0,1,2,3}
};
static constexpr uint8_t mul5[5][5] = {
    {0,0,0,0,0},{0,1,2,3,4},{0,2,4,1,3},{0,3,1,4,2},{0,4,3,2,1}
};
static constexpr uint8_t inv5[5] = {0, 1, 3, 2, 4};

using Row6 = array<uint8_t, 6>;
using Mat6x6 = array<Row6, 6>;
using Mat6x12 = array<array<uint8_t, 12>, 6>;

int griesmer(int q, int k, int d) {
    int s = 0;
    long long qi = 1;
    for (int i = 0; i < k; i++) {
        s += static_cast<int>((d + qi - 1) / qi);
        qi *= q;
    }
    return s;
}

static constexpr int NROWS_MAX = 1620;
static constexpr int NWORDS = (NROWS_MAX + 63) / 64; // 26

struct RowBitset {
    uint64_t w[NWORDS];
    void clear() { memset(w, 0, sizeof(w)); }
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    bool any() const {
        uint64_t x = 0;
        for (int i = 0; i < NWORDS; i++) x |= w[i];
        return x != 0;
    }
};

struct Combo {
    uint8_t v[6];
    uint8_t lhs_wt;
};

// Check pair compatibility of two rows (with row0 = (0,1,1,1,1,1))
bool pair_ok(const Row6 &a, const Row6 &b) {
    // 1. At most 1 zero per col j=1..5
    for (int j = 1; j < 6; j++) {
        if (a[j] == 0 && b[j] == 0) return false;
    }
    // 2. Dual col-pair rule on row0 + {a, b}: cols j1 < j2 cannot agree on BOTH rows a and b
    //    because col_{j1} - col_{j2} is already 0 in row0, so 2 more zeros => 3 zeros => dual wt <= 5!
    for (int j1 = 1; j1 < 6; j1++) {
        for (int j2 = j1 + 1; j2 < 6; j2++) {
            if (a[j1] == a[j2] && b[j1] == b[j2]) return false;
        }
    }
    // 3. Row combinations s0*r0 + s1*a + b (s0 in 0..4, s1 in 1..4) must have total weight >= 6
    for (int s1 = 1; s1 <= 4; s1++) {
        uint8_t base[6];
        for (int j = 0; j < 6; j++) base[j] = add5[b[j]][mul5[s1][a[j]]];
        // s0 = 0: lhs_wt = 2 => need wt(base) >= 4
        int w0 = 0;
        for (int j = 0; j < 6; j++) if (base[j]) w0++;
        if (w0 < 4) return false;
        // s0 in 1..4: lhs_wt = 3 => need wt(base + s0*r0) >= 3
        // Note r0 = (0,1,1,1,1,1), so base[0] unchanged, cols 1..5 shift by s0
        int c0_nz = (base[0] != 0) ? 1 : 0;
        int need_tail = 3 - c0_nz; // 2 if base[0]!=0, 3 if base[0]==0
        // max multiplicity of any nonzero value in base[1..5] must be <= 5 - need_tail
        int max_mult = 5 - need_tail;
        int cnt[5] = {};
        for (int j = 1; j < 6; j++) cnt[base[j]]++;
        for (int s = 1; s <= 4; s++) {
            if (cnt[s] > max_mult) return false;
        }
    }
    return true;
}

Row6 canon_row1_mon(const Row6 &r) {
    Row6 best = {5, 5, 5, 5, 5, 5};
    for (int s = 1; s <= 4; s++) {
        Row6 t;
        t[0] = 1;
        for (int j = 1; j < 6; j++) t[j] = mul5[s][r[j]];
        sort(t.begin() + 1, t.end());
        if (t < best) best = t;
    }
    return best;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // 1. Verify Griesmer / NMDS bounds
    assert(griesmer(5, 6, 7) == 13);
    for (int w = 1; w <= 5; w++) {
        int g = griesmer(5, 7 - w, 6);
        assert(g == 13 - w && g > 12 - w);
    }
    cout << "[OK] Griesmer/NMDS verified: g_5(6,7)=13>12, g_5(7-w,6)=13-w>12-w for w=1..5 => d=d^perp=6.\n";

    // 2. Generate all candidate rows (1, a1, a2, a3, a4, a5)
    vector<Row6> all_rows;
    for (int a1 = 0; a1 < 5; a1++)
    for (int a2 = 0; a2 < 5; a2++)
    for (int a3 = 0; a3 < 5; a3++)
    for (int a4 = 0; a4 < 5; a4++)
    for (int a5 = 0; a5 < 5; a5++) {
        int cnt[5] = {};
        cnt[a1]++; cnt[a2]++; cnt[a3]++; cnt[a4]++; cnt[a5]++;
        if (cnt[0] > 1) continue;
        bool ok = true;
        for (int s = 1; s <= 4; s++) if (cnt[s] > 2) { ok = false; break; }
        if (ok) all_rows.push_back({1, (uint8_t)a1, (uint8_t)a2, (uint8_t)a3, (uint8_t)a4, (uint8_t)a5});
    }
    assert(static_cast<int>(all_rows.size()) == 1620);
    sort(all_rows.begin(), all_rows.end());
    cout << "[OK] Generated " << all_rows.size() << " valid candidate rows.\n";

    // 3. Orbits of row 1 under S_5 x F_5^*
    map<Row6, int> r1_orbs;
    map<Row6, int> row_to_idx;
    for (int i = 0; i < 1620; i++) {
        row_to_idx[all_rows[i]] = i;
        r1_orbs[canon_row1_mon(all_rows[i])]++;
    }
    int r1_sum = 0;
    for (const auto &[k, cnt] : r1_orbs) r1_sum += cnt;
    assert(r1_sum == 1620);
    cout << "[OK] Row-1 S_5 x F_5^* orbits: " << r1_orbs.size() << " reps (sum=" << r1_sum << ")\n";
    vector<pair<Row6, int>> r1_list(r1_orbs.begin(), r1_orbs.end());
    for (size_t i = 0; i < r1_list.size(); i++) {
        const auto &[r, cnt] = r1_list[i];
        cout << "  orb " << i << ": r1=(" << (int)r[0] << "," << (int)r[1] << "," << (int)r[2]
             << "," << (int)r[3] << "," << (int)r[4] << "," << (int)r[5] << ") size=" << cnt << "\n";
    }

    // 4. Precompute 1620x1620 pairwise compatibility bitset
    vector<RowBitset> compat(1620);
    long long pair_edges = 0;
    for (int i = 0; i < 1620; i++) {
        compat[i].clear();
        for (int j = 0; j < 1620; j++) {
            if (i != j && pair_ok(all_rows[i], all_rows[j])) {
                compat[i].set(j);
                pair_edges++;
            }
        }
    }
    cout << "[OK] Precomputed 1620x1620 pair compatibility (avg degree = "
         << (pair_edges / 1620) << ")\n" << flush;

    // Precompute suffix masks (indices > i) for lex ordering r2 < r3 < r4 < r5
    vector<RowBitset> gt_mask(1620);
    for (int i = 0; i < 1620; i++) {
        gt_mask[i].clear();
        for (int j = i + 1; j < 1620; j++) gt_mask[i].set(j);
    }

    // Precompute for each row i, the 1620-bit compat with column constraints?
    // Already included col_zero and col_equal in pair_ok!
    // What about 3-row dual column constraints:
    //   - each col j=1..5 can have value v in {1..4} at most TWICE across rows 1..5
    //   - for each pair j1<j2 and ratio alpha in {2,3,4}, P[r][j1] == alpha*P[r][j2] at most TWICE across rows 1..5!
    // We can check those dynamically in O(1) when extending!

    // Run across the 10 row-1 orbits using 4 threads!
    atomic<size_t> next_orb{0};
    mutex mtx;
    vector<long long> orb_nodes(r1_list.size(), 0);
    vector<long long> orb_sols(r1_list.size(), 0);
    vector<vector<Mat6x6>> orb_mats(r1_list.size());

    auto worker = [&]() {
        while (true) {
            size_t oi = next_orb.fetch_add(1);
            if (oi >= r1_list.size()) break;
            auto to0 = chrono::steady_clock::now();
            Row6 r1 = r1_list[oi].first;
            int r1_idx = row_to_idx[r1];

            Mat6x6 P{};
            P[0] = {0, 1, 1, 1, 1, 1};
            P[1] = r1;

            // Track col value counts on rows 1..r-1 for cols 1..5: col_val_cnt[j][v]
            uint8_t col_val_cnt[6][5] = {};
            for (int j = 1; j < 6; j++) col_val_cnt[j][r1[j]]++;

            // Track ratio counts between cols j1 < j2 for alpha in 1..4 (ratio[j1][j2][alpha] = count of rows with P[i][j1]==alpha*P[i][j2])
            // Wait: for alpha=1 max is 1 (already checked in pair_ok!), for alpha=2,3,4 max is 2.
            uint8_t ratio_cnt[6][6][5] = {};
            for (int j1 = 1; j1 < 6; j1++)
                for (int j2 = j1 + 1; j2 < 6; j2++)
                    if (r1[j2] != 0) {
                        uint8_t a = mul5[r1[j1]][inv5[r1[j2]]];
                        if (a != 0) ratio_cnt[j1][j2][a]++;
                    }

            // Initial combos of rows {0, 1} with lhs_wt <= 2
            vector<Combo> combos0;
            for (int s0 = 0; s0 < 5; s0++)
            for (int s1 = 0; s1 < 5; s1++) {
                if (!s0 && !s1) continue;
                Combo cb;
                cb.lhs_wt = static_cast<uint8_t>((s0 != 0) + (s1 != 0));
                for (int j = 0; j < 6; j++) cb.v[j] = add5[mul5[s0][P[0][j]]][mul5[s1][P[1][j]]];
                combos0.push_back(cb);
            }

            long long nodes = 0;
            vector<Mat6x6> local_sols;

            // Initial candidate list for row 2: all j in compat[r1_idx]
            vector<int> cands2;
            for (int w = 0; w < NWORDS; w++) {
                uint64_t b = compat[r1_idx].w[w];
                while (b) {
                    int idx = (w << 6) + __builtin_ctzll(b);
                    b &= b - 1;
                    cands2.push_back(idx);
                }
            }

            // Recursive backtracker for rows r = 2, 3, 4, 5
            // Note: combos only stores combinations with lhs_wt <= 4.
            // Wait: pair_ok ALREADY checks all combinations of {r0, prev_row, cand} (lhs_wt <= 3 with only 1 prev row >= 1)!
            // So at r=2, ALL combos of {r0, r1} are ALREADY satisfied by compat[r1_idx]!
            // At r=3, we only need to check NEW combos that use BOTH r1 and r2 (plus optionally r0), i.e.,
            //   - s1*r1 + s2*r2 + s3*r3 (lhs_wt=3 => need >= 3)
            //   - s0*r0 + s1*r1 + s2*r2 + s3*r3 (lhs_wt=4 => need >= 2)
            // At r=4, combos with lhs_wt in {2,3,4} that involve r3 (Wait: combos not involving r3 were already checked on cand at r=3!).
            // YES!! Incremental combo checking! Only check NEWLY ADDED combos at each depth!!
            // Let's verify: if cand passed all combos of rows {0..r-1} at depth r, and we add row r,
            // then at depth r+1, any remaining cand ONLY needs to pass:
            //   (a) compat[row_r_idx] (which covers {r0, row_r, cand} + col zeros + col equalities),
            //   (b) dual col_val_cnt and ratio_cnt with row_r, and
            //   (c) ONLY the NEW combos formed by adding s*row_r to existing combos of {0..r-1} (with resulting lhs_wt <= 4)!
            // Wait: let's check lhs_wt = 5 (for r=5, lhs_wt of combo = 4 => total lhs_wt = 5 => need weight >= 1 on P, i.e., != 0)!
            // Yes! Including combos with lhs_wt <= 4 handles lhs_wt_total <= 5 (need >= 1)!
            // And for lhs_wt_total == 6, need = 0, always true!

            auto check_new_combos = [](const Row6 &cand, const vector<Combo> &new_cbs) -> bool {
                for (const auto &cb : new_cbs) {
                    int need = 6 - (cb.lhs_wt + 1);
                    if (need <= 0) continue;
                    // For s = 1..4, check wt(cb.v + s*cand) >= need
                    // Note: cand[0] == 1 always!
                    // For need == 1: wt == 0 iff cb.v == (-s)*cand, i.e., cb.v[0] != 0 and for all j, cb.v[j] == cb.v[0]*cand[j]
                    if (need == 1) {
                        uint8_t c0 = cb.v[0];
                        if (c0 != 0) {
                            if (cb.v[1] == mul5[c0][cand[1]] &&
                                cb.v[2] == mul5[c0][cand[2]] &&
                                cb.v[3] == mul5[c0][cand[3]] &&
                                cb.v[4] == mul5[c0][cand[4]] &&
                                cb.v[5] == mul5[c0][cand[5]]) return false;
                        }
                        continue;
                    }
                    for (int s = 1; s <= 4; s++) {
                        int w = 0;
                        const uint8_t *ms = mul5[s];
                        w += (add5[cb.v[0]][ms[cand[0]]] != 0);
                        w += (add5[cb.v[1]][ms[cand[1]]] != 0);
                        w += (add5[cb.v[2]][ms[cand[2]]] != 0);
                        w += (add5[cb.v[3]][ms[cand[3]]] != 0);
                        w += (add5[cb.v[4]][ms[cand[4]]] != 0);
                        w += (add5[cb.v[5]][ms[cand[5]]] != 0);
                        if (w < need) return false;
                    }
                }
                return true;
            };

            function<void(int, const vector<Combo>&, const vector<int>&)> dfs =
                [&](int r, const vector<Combo> &all_cbs, const vector<int> &cands) {
                    nodes++;
                    if (r == 5) {
                        for (int idx : cands) {
                            P[5] = all_rows[idx];
                            local_sols.push_back(P);
                        }
                        return;
                    }
                    int need_more = 5 - r; // need at least need_more rows strictly after chosen
                    int nc = static_cast<int>(cands.size());
                    for (int ci = 0; ci + need_more < nc; ci++) {
                        int ridx = cands[ci];
                        const Row6 &row = all_rows[ridx];
                        P[r] = row;

                        // Update col_val_cnt and ratio_cnt
                        for (int j = 1; j < 6; j++) col_val_cnt[j][row[j]]++;
                        for (int j1 = 1; j1 < 6; j1++)
                            for (int j2 = j1 + 1; j2 < 6; j2++)
                                if (row[j2] != 0) {
                                    uint8_t a = mul5[row[j1]][inv5[row[j2]]];
                                    if (a != 0) ratio_cnt[j1][j2][a]++;
                                }

                        // Build NEW combos involving row (only those with new lhs_wt <= 4,
                        // and note combos of just {row} or {r0, row} are already covered by compat[ridx]!)
                        // Wait: to keep all_cbs complete for deeper levels, we append ALL new combos with lhs_wt <= 4,
                        // while only checking combos with `from_prev_ge1` (actually checking all new_cbs is tiny at r=2,3).
                        vector<Combo> new_check_cbs;
                        vector<Combo> next_all_cbs;
                        if (r < 4) {
                            next_all_cbs = all_cbs;
                            next_all_cbs.reserve(all_cbs.size() * 5 + 4);
                            for (int s = 1; s <= 4; s++) {
                                Combo nc1;
                                nc1.lhs_wt = 1;
                                for (int j = 0; j < 6; j++) nc1.v[j] = mul5[s][row[j]];
                                next_all_cbs.push_back(nc1);
                            }
                        }
                        new_check_cbs.reserve(all_cbs.size() * 4);
                        for (const auto &cb : all_cbs) {
                            if (cb.lhs_wt >= 4) continue;
                            uint8_t nlw = static_cast<uint8_t>(cb.lhs_wt + 1);
                            for (int s = 1; s <= 4; s++) {
                                Combo nc2;
                                nc2.lhs_wt = nlw;
                                const uint8_t *ms = mul5[s];
                                for (int j = 0; j < 6; j++) nc2.v[j] = add5[cb.v[j]][ms[row[j]]];
                                if (r < 4) next_all_cbs.push_back(nc2);
                                // Only need to check if nlw >= 2 (actually nlw >= 3 if cb wasn't just r0, but checking all nlw >= 2 is safe!)
                                // Even safer: check all nc2 with nlw <= 4!
                                new_check_cbs.push_back(nc2);
                            }
                        }

                        // Filter remaining cands[ci+1 .. nc-1]
                        const RowBitset &cm = compat[ridx];
                        vector<int> next_cands;
                        next_cands.reserve(nc - ci - 1);
                        for (int cj = ci + 1; cj < nc; cj++) {
                            int jidx = cands[cj];
                            if (!cm.get(jidx)) continue;
                            const Row6 &cand = all_rows[jidx];
                            bool col_ok = true;
                            for (int j = 1; j < 6; j++) {
                                uint8_t v = cand[j];
                                if (v == 0) {
                                    if (col_val_cnt[j][0] >= 1) { col_ok = false; break; }
                                } else {
                                    if (col_val_cnt[j][v] >= 2) { col_ok = false; break; }
                                }
                            }
                            if (!col_ok) continue;
                            for (int j1 = 1; j1 < 6 && col_ok; j1++) {
                                for (int j2 = j1 + 1; j2 < 6; j2++) {
                                    if (cand[j2] != 0) {
                                        uint8_t a = mul5[cand[j1]][inv5[cand[j2]]];
                                        if (a >= 2 && ratio_cnt[j1][j2][a] >= 2) { col_ok = false; break; }
                                    }
                                }
                            }
                            if (!col_ok) continue;
                            if (!check_new_combos(cand, new_check_cbs)) continue;
                            next_cands.push_back(jidx);
                        }

                        if (static_cast<int>(next_cands.size()) >= need_more) {
                            dfs(r + 1, next_all_cbs, next_cands);
                        }

                        // Undo col_val_cnt and ratio_cnt
                        for (int j = 1; j < 6; j++) col_val_cnt[j][row[j]]--;
                        for (int j1 = 1; j1 < 6; j1++)
                            for (int j2 = j1 + 1; j2 < 6; j2++)
                                if (row[j2] != 0) {
                                    uint8_t a = mul5[row[j1]][inv5[row[j2]]];
                                    if (a != 0) ratio_cnt[j1][j2][a]--;
                                }
                    }
                };

            dfs(2, combos0, cands2);

            auto to1 = chrono::steady_clock::now();
            long long ms = chrono::duration_cast<chrono::milliseconds>(to1 - to0).count();
            orb_nodes[oi] = nodes;
            orb_sols[oi] = static_cast<long long>(local_sols.size());
            orb_mats[oi] = std::move(local_sols);

            lock_guard<mutex> lk(mtx);
            cout << "  [orb " << oi << " done] cands2=" << cands2.size()
                 << " nodes=" << nodes << " sols=" << orb_sols[oi]
                 << " time=" << ms << " ms\n" << flush;
        }
    };

    vector<thread> threads;
    for (int t = 0; t < 4; t++) threads.emplace_back(worker);
    for (auto &th : threads) th.join();

    long long total_nodes = 0, total_sols = 0, total_norm = 0;
    for (size_t i = 0; i < r1_list.size(); i++) {
        total_nodes += orb_nodes[i];
        total_sols += orb_sols[i];
        total_norm += 24LL * r1_list[i].second * orb_sols[i];
    }
    auto t1 = chrono::steady_clock::now();
    long long total_ms = chrono::duration_cast<chrono::milliseconds>(t1 - t0).count();
    cout << "\n=== ENUMERATION COMPLETE ===\n";
    cout << "Total nodes     : " << total_nodes << "\n";
    cout << "Total solutions : " << total_sols << "\n";
    cout << "Total |N|       : " << total_norm << "\n";
    cout << "Elapsed         : " << total_ms << " ms\n";
    return 0;
}
