// [package copy] Edited for the publication bundle: thread count capped by env JOBS (default 4).
#include <cstdlib>
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <thread>
#include <vector>

using namespace std;

// GF(4) arithmetic: 0=0, 1=1, 2=w, 3=w^2=w+1
static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
static constexpr uint8_t GF4_FROB[4] = {0, 1, 3, 2};

// Packed 7-coordinate vector in GF(4)^7 -> uint16_t (14 bits: coord j at bits 2j, 2j+1)
static uint8_t dist_KT[16384];
static uint16_t mul2_tab[16384];
static uint16_t mul3_tab[16384];
static uint8_t zero_mask_tab[16384]; // bit j set iff coord j == 0

static constexpr uint8_t ROW5_U[9] = {1, 0, 1, 0, 1, 1, 1, 1, 1};
static constexpr uint8_t ROW6_U[9] = {0, 1, 0, 1, 1, 1, 2, 2, 3};

static array<uint8_t, 7> unpack7(uint16_t m) {
    array<uint8_t, 7> v{};
    for (int j = 0; j < 7; ++j) v[j] = static_cast<uint8_t>((m >> (2 * j)) & 3u);
    return v;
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

// Build exact semilinear automorphism group of K_T|_U (size 1152 = 24 * 16 * 3)
// Each symmetry maps a packed v in GF(4)^7 to another packed v' in GF(4)^7
// preserving the entire code space [15, 7, 7]_4!
struct USym {
    array<int, 9> perm;       // new_col[perm[j]] = old_col[j]
    array<uint8_t, 9> diag;   // multiplied on old_col[j] before perm (or after)
    bool frob;
    uint8_t row_scale;        // uniform scale on v (from scaling col 7)
};

static vector<USym> build_U_symmetries() {
    // 9 columns of U have projective points:
    // 0:(1,0), 1:(0,1), 2:(1,0), 3:(0,1), 4:(1,1), 5:(1,1), 6:(1,2), 7:(1,2), 8:(1,3)
    // Pairs of indices: P0={0,2}->(1,0), P1={1,3}->(0,1), P2={4,5}->(1,1), P3={6,7}->(1,2), S={8}->(1,3)
    const uint8_t pts[5][2] = {{1,0}, {0,1}, {1,1}, {1,2}, {1,3}};
    const int pairs[4][2] = {{0,2}, {1,3}, {4,5}, {6,7}};

    // Enumerate all invertible 2x2 matrices M over GF(4) (normalized so first nz in col 0 or row 0? Let's mod scalars: |PGL_2(4)| = 60)
    // Check which (M, frob) fix point 4 = (1,3)^T.
    struct ProjMap {
        array<int, 4> pair_perm;
        array<uint8_t, 5> pt_scale; // M * frob(pts[i]) = pt_scale[i] * pts[target[i]]
        bool frob;
    };
    vector<ProjMap> pmaps;
    set<pair<array<int, 4>, bool>> seen_pm;

    for (int f = 0; f < 2; ++f) {
        for (uint8_t a = 0; a < 4; ++a)
        for (uint8_t b = 0; b < 4; ++b)
        for (uint8_t c = 0; c < 4; ++c)
        for (uint8_t d = 0; d < 4; ++d) {
            uint8_t det = GF4_MUL[a][d] ^ GF4_MUL[b][c];
            if (!det) continue;
            // Apply M to frob(pts[i])
            auto apply = [&](int i) -> pair<uint8_t, uint8_t> {
                uint8_t x = f ? GF4_FROB[pts[i][0]] : pts[i][0];
                uint8_t y = f ? GF4_FROB[pts[i][1]] : pts[i][1];
                return {static_cast<uint8_t>(GF4_MUL[a][x] ^ GF4_MUL[b][y]),
                        static_cast<uint8_t>(GF4_MUL[c][x] ^ GF4_MUL[d][y])};
            };
            // Check point 4 -> scalar * (1, 3)
            auto p4 = apply(4);
            if (p4.first == 0 || GF4_MUL[p4.first][3] != p4.second) continue;
            // Normalize M so that p4 = (1, 3) (scale M by inv(p4.first))
            if (p4.first != 1) continue; // unique representative in PGL_2(4).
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
                pp[i] = match;
                sc[i] = s;
            }
            if (!ok) continue;
            if (seen_pm.insert({pp, f != 0}).second) {
                pmaps.push_back({pp, sc, f != 0});
            }
        }
    }
    // Check |pmaps| == 24 (all of S_4!)
    if (pmaps.size() != 24) {
        cerr << "Expected 24 projective maps, got " << pmaps.size() << "\n";
        exit(1);
    }

    // Now expand by 2^4 = 16 intra-pair swaps and 3 row_scales
    vector<USym> syms;
    for (const auto& pm : pmaps) {
        for (int sw = 0; sw < 16; ++sw) {
            USym s{};
            s.frob = pm.frob;
            // Column j gets mapped to perm[j], with column scaling diag[j] so that
            // row-space K_T|_U is preserved:
            // Specifically, if M * frob(col_j) = sc * col_{perm[j]}, then multiplying col_j by inv(sc)
            // after frob gives M * (inv(sc) * frob(col_j)) = col_{perm[j]}.
            // So applying frob then scaling col j by inv(sc) then moving col j -> perm[j]
            // maps K_T|_U identically to itself.
            s.perm[8] = 8;
            s.diag[8] = 1;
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
    // Restore 0, 0 at positions 0, 1 (coords 5, 6) by subtracting w[0]*ROW5_U + w[1]*ROW6_U
    uint8_t a = w[0], b = w[1];
    uint16_t res = 0;
    for (int j = 0; j < 7; ++j) {
        uint8_t val = w[j + 2] ^ GF4_MUL[a][ROW5_U[j + 2]] ^ GF4_MUL[b][ROW6_U[j + 2]];
        res |= static_cast<uint16_t>(val << (2 * j));
    }
    return res;
}

// Compute exact weight distribution of a solution (5 packed rows v[0..4])
static array<uint32_t, 16> compute_wd(const array<uint16_t, 5>& rows) {
    // 7x15 generator matrix in bit-sliced form
    uint32_t rlo[7]{}, rhi[7]{};
    for (int r = 0; r < 5; ++r) {
        rlo[r] |= (1u << r) | (1u << 7);
        for (int j = 0; j < 7; ++j) {
            uint8_t x = static_cast<uint8_t>((rows[r] >> (2 * j)) & 3u);
            if (x & 1) rlo[r] |= (1u << (8 + j));
            if (x & 2) rhi[r] |= (1u << (8 + j));
        }
    }
    // rows 5, 6
    const int u_pos[9] = {5, 6, 8, 9, 10, 11, 12, 13, 14};
    for (int j = 0; j < 9; ++j) {
        if (ROW5_U[j] & 1) rlo[5] |= (1u << u_pos[j]);
        if (ROW5_U[j] & 2) rhi[5] |= (1u << u_pos[j]);
        if (ROW6_U[j] & 1) rlo[6] |= (1u << u_pos[j]);
        if (ROW6_U[j] & 2) rhi[6] |= (1u << u_pos[j]);
    }
    uint32_t clo[16384], chi[16384];
    clo[0] = 0; chi[0] = 0;
    size_t sz = 1;
    for (int i = 0; i < 7; ++i) {
        uint32_t slo[4] = {0, rlo[i], rhi[i], rlo[i] ^ rhi[i]};
        uint32_t shi[4] = {0, rhi[i], rlo[i] ^ rhi[i], rlo[i]};
        for (int s = 1; s <= 3; ++s) {
            for (size_t idx = 0; idx < sz; ++idx) {
                clo[s * sz + idx] = clo[idx] ^ slo[s];
                chi[s * sz + idx] = chi[idx] ^ shi[s];
            }
        }
        sz *= 4;
    }
    array<uint32_t, 16> wd{};
    for (size_t idx = 0; idx < 16384; ++idx) {
        wd[__builtin_popcount(clo[idx] | chi[idx])]++;
    }
    return wd;
}

// Compute B6 (number of weight-6 dual codewords) via exact MacWilliams or direct dual?
// Wait: we only compute B6 on unique weight distributions. Let's compute dual weight dist cleanly.
static array<uint32_t, 16> compute_dual_wd(const array<uint16_t, 5>& rows) {
    // G = [I_7 | P], so H = [P^T | I_8] (char 2!)
    uint8_t P[7][8]{};
    for (int r = 0; r < 5; ++r) {
        P[r][0] = 1;
        for (int j = 0; j < 7; ++j) P[r][j + 1] = static_cast<uint8_t>((rows[r] >> (2 * j)) & 3u);
    }
    for (int j = 0; j < 7; ++j) {
        P[5][j + 1] = ROW5_U[j + 2];
        P[6][j + 1] = ROW6_U[j + 2];
    }
    uint32_t hlo[8]{}, hhi[8]{};
    for (int c = 0; c < 8; ++c) {
        hlo[c] |= (1u << (7 + c));
        for (int r = 0; r < 7; ++r) {
            if (P[r][c] & 1) hlo[c] |= (1u << r);
            if (P[r][c] & 2) hhi[c] |= (1u << r);
        }
    }
    static thread_local uint32_t clo[65536], chi[65536];
    clo[0] = 0; chi[0] = 0;
    size_t sz = 1;
    for (int i = 0; i < 8; ++i) {
        uint32_t slo[4] = {0, hlo[i], hhi[i], hlo[i] ^ hhi[i]};
        uint32_t shi[4] = {0, hhi[i], hlo[i] ^ hhi[i], hlo[i]};
        for (int s = 1; s <= 3; ++s) {
            for (size_t idx = 0; idx < sz; ++idx) {
                clo[s * sz + idx] = clo[idx] ^ slo[s];
                chi[s * sz + idx] = chi[idx] ^ shi[s];
            }
        }
        sz *= 4;
    }
    array<uint32_t, 16> wd{};
    for (size_t idx = 0; idx < 65536; ++idx) {
        wd[__builtin_popcount(clo[idx] | chi[idx])]++;
    }
    return wd;
}

struct Combo {
    uint16_t vec;
    uint8_t lw;     // number of nonzero coefficients in rows 0..r-1
    uint8_t sum_a;  // XOR of coefficients in rows 0..r-1
};

struct BranchResult {
    int branch_idx;
    uint16_t row0;
    int orbit_size;
    uint64_t nodes = 0;
    uint64_t sols = 0;
    bool hit_sol_cap = false;
    bool hit_time_cap = false;
    map<array<uint32_t, 16>, uint64_t> wd_counts;
    map<array<uint32_t, 16>, array<uint16_t, 5>> wd_sample;
};

int main(int argc, char** argv) {
    uint64_t per_branch_sol_cap = 10000;
    int max_seconds = 180; // STRICT well below 5 min.
    int num_threads = 4;   // STRICT <= 4 threads.
    if (const char* e = std::getenv("JOBS")) { int j = std::atoi(e); if (j > 0 && j < 4) num_threads = j; }
    if (argc >= 2) per_branch_sol_cap = stoull(argv[1]);
    if (argc >= 3) max_seconds = stoi(argv[2]);

    auto t_start = chrono::steady_clock::now();
    init_tables();
    auto syms = build_U_symmetries();
    cout << "=== Bounded Lossless Classification Probe of [15, 7, 7]_4 ===\n";
    cout << "U-symmetry group size (semilinear preserving K_T|_U + col 7): " << syms.size() << "\n";

    // Sanity check: every symmetry preserves dist_KT == 5..7!
    vector<uint16_t> all_cands;
    for (uint16_t m = 0; m < 16384; ++m) {
        if (dist_KT[m] >= 5) all_cands.push_back(m);
    }
    cout << "Candidate rows (dist_KT >= 5): " << all_cands.size() << "\n";
    for (const auto& s : syms) {
        uint16_t img = apply_usym(all_cands[0], s);
        if (dist_KT[img] < 5) {
            cerr << "Symmetry verification FAILED.\n";
            return 1;
        }
    }
    // Partition all_cands into orbits under syms
    vector<bool> vis(16384, false);
    vector<pair<uint16_t, int>> orbits;
    for (uint16_t v : all_cands) {
        if (vis[v]) continue;
        set<uint16_t> orb;
        for (const auto& s : syms) {
            uint16_t u = apply_usym(v, s);
            if (dist_KT[u] < 5) { cerr << "Orbit error.\n"; return 1; }
            orb.insert(u);
        }
        for (uint16_t u : orb) vis[u] = true;
        orbits.push_back({*orb.begin(), static_cast<int>(orb.size())});
    }
    int orb_sum = 0;
    for (auto [rep, sz] : orbits) orb_sum += sz;
    cout << "Row-0 semilinear orbits: " << orbits.size() << " (sum of sizes = " << orb_sum << ")\n";
    for (size_t i = 0; i < orbits.size(); ++i) {
        auto v = unpack7(orbits[i].first);
        cout << "  Orbit " << i << ": rep=(";
        for (int j = 0; j < 7; ++j) cout << (int)v[j] << (j < 6 ? "," : "");
        cout << "), size=" << orbits[i].second << ", dist_KT=" << (int)dist_KT[orbits[i].first] << "\n";
    }
    cout << "Running lossless backtrack across all " << orbits.size()
         << " row-0 orbits (threads=" << num_threads
         << ", per_branch_sol_cap=" << per_branch_sol_cap
         << ", wall_cap=" << max_seconds << "s)...\n" << flush;

    // Note on lossless ordering:
    // Any [15,7,7]_4 code in our canonical form has 5 rows {v_0, v_1, v_2, v_3, v_4} in all_cands.
    // By picking the row v_i whose orbit representative is smallest (or simply picking ANY row v_0 and mapping it to its orbit rep),
    // wait: if we map v_0 to its orbit rep AND do NOT require v_1 > v_0, then every code is hit (with v_1 < v_2 < v_3 < v_4).
    // Even better & still 100% lossless: choose the row in {v_0..v_4} with MINIMUM orbit index.
    // Then every other row v_1 < v_2 < v_3 < v_4 must have orbit_index >= orbit_index(row0).
    vector<int> orb_id(16384, -1);
    for (size_t oi = 0; oi < orbits.size(); ++oi) {
        for (const auto& s : syms) {
            orb_id[apply_usym(orbits[oi].first, s)] = static_cast<int>(oi);
        }
    }
    for (uint16_t v : all_cands) if (orb_id[v] < 0) { cerr << "orb_id bug.\n"; return 1; }

    vector<BranchResult> results(orbits.size());
    atomic<size_t> next_orb{0};
    auto deadline = t_start + chrono::seconds(max_seconds);

    auto worker = [&]() {
        while (true) {
            size_t oi = next_orb.fetch_add(1);
            if (oi >= orbits.size()) break;
            BranchResult& res = results[oi];
            res.branch_idx = static_cast<int>(oi);
            res.row0 = orbits[oi].first;
            res.orbit_size = orbits[oi].second;

            if (chrono::steady_clock::now() >= deadline) {
                res.hit_time_cap = true;
                continue;
            }

            array<uint16_t, 5> cur_rows{};
            cur_rows[0] = res.row0;
            array<uint8_t, 7> col_zeros{};
            uint8_t zm0 = zero_mask_tab[res.row0];
            for (int j = 0; j < 7; ++j) if (zm0 & (1u << j)) col_zeros[j]++;

            // Column zero limits across rows 0..4 (100% lossless from d_perp = 6):
            // cols 0,1 (coords 8,9): max 1 zero; cols 2..6 (coords 10..14): max 2 zeros.
            static constexpr uint8_t MAX_Z[7] = {1, 1, 2, 2, 2, 2, 2};

            // Initial combos from row 0: s * v0 for s=1,2,3
            vector<Combo> combos0;
            combos0.push_back({res.row0, 1, 1});
            combos0.push_back({mul2_tab[res.row0], 1, 2});
            combos0.push_back({mul3_tab[res.row0], 1, 3});

            // Filter initial candidates for row 1 (must have orb_id >= oi, and v != row0)
            vector<uint16_t> cands1;
            cands1.reserve(all_cands.size());
            for (uint16_t v : all_cands) {
                if (orb_id[v] < static_cast<int>(oi) || v == res.row0) continue;
                // Check column zero limit
                uint8_t zm = zero_mask_tab[v];
                bool zok = true;
                for (int j = 0; j < 7; ++j) {
                    if ((zm & (1u << j)) && col_zeros[j] + 1 > MAX_Z[j]) { zok = false; break; }
                }
                if (!zok) continue;
                // Check combinations with row 0:
                // v + v0: lw=2, sum=0 -> t_wt=2 -> dist_KT >= 5
                // v + 2*v0: lw=2, sum=3 -> t_wt=3 -> dist_KT >= 4
                // v + 3*v0: lw=2, sum=2 -> t_wt=3 -> dist_KT >= 4
                if (dist_KT[v ^ res.row0] < 5) continue;
                if (dist_KT[v ^ mul2_tab[res.row0]] < 4) continue;
                if (dist_KT[v ^ mul3_tab[res.row0]] < 4) continue;
                cands1.push_back(v);
            }

            // Recursive backtrack for r = 1..4
            auto bt = [&](auto&& self, int r, size_t start_idx,
                          const vector<uint16_t>& cands,
                          const vector<Combo>& combos,
                          array<uint8_t, 7> cz) -> void {
                if (res.hit_sol_cap || res.hit_time_cap) return;
                res.nodes++;
                if ((res.nodes & 4095u) == 0 && chrono::steady_clock::now() >= deadline) {
                    res.hit_time_cap = true;
                    return;
                }
                if (r == 5) {
                    res.sols++;
                    auto wd = compute_wd(cur_rows);
                    if (res.wd_counts[wd] == 0) res.wd_sample[wd] = cur_rows;
                    res.wd_counts[wd]++;
                    if (res.sols >= per_branch_sol_cap) res.hit_sol_cap = true;
                    return;
                }
                int rem = 5 - r;
                if (cands.size() < start_idx + static_cast<size_t>(rem)) return;

                if (r == 4) {
                    // Leaf level: just test remaining candidates directly against combos.
                    for (size_t idx = start_idx; idx < cands.size(); ++idx) {
                        uint16_t v = cands[idx];
                        uint8_t zm = zero_mask_tab[v];
                        bool zok = true;
                        for (int j = 0; j < 7; ++j)
                            if ((zm & (1u << j)) && cz[j] + 1 > MAX_Z[j]) { zok = false; break; }
                        if (!zok) continue;
                        // Test all combos with s=1,2,3 (Wait: by projective scaling of combo+s*v,
                        // since combos contains all 3 nonzero multiples of each projective combo,
                        // we ONLY need to test s=1! Let's verify: {s*c + t*v} = t*(t^-1*s*c + v).)
                        bool ok = true;
                        for (const auto& cb : combos) {
                            uint8_t tw = static_cast<uint8_t>((cb.lw + 1) + ((cb.sum_a ^ 1u) != 0 ? 1 : 0));
                            if (dist_KT[cb.vec ^ v] < 7 - tw) { ok = false; break; }
                        }
                        if (ok) {
                            cur_rows[4] = v;
                            res.sols++;
                            auto wd = compute_wd(cur_rows);
                            if (res.wd_counts[wd] == 0) res.wd_sample[wd] = cur_rows;
                            res.wd_counts[wd]++;
                            if (res.sols >= per_branch_sol_cap) { res.hit_sol_cap = true; return; }
                        }
                    }
                    return;
                }

                // Filter candidates for deeper levels (only those compatible with chosen v)
                // Actually: at level r, we iterate idx from start_idx..cands.size()-rem,
                // pick v = cands[idx], and filter cands[idx+1..] against NEW combos generated by v.
                vector<uint16_t> nxt_cands;
                nxt_cands.reserve(cands.size() - start_idx);
                vector<Combo> new_combos;
                new_combos.reserve(combos.size() * 3 + 3);
                vector<Combo> all_combos;
                all_combos.reserve(combos.size() * 4 + 3);

                for (size_t idx = start_idx; idx + static_cast<size_t>(rem) <= cands.size(); ++idx) {
                    if (res.hit_sol_cap || res.hit_time_cap) return;
                    uint16_t v = cands[idx];
                    uint8_t zm = zero_mask_tab[v];
                    array<uint8_t, 7> ncz = cz;
                    bool zok = true;
                    for (int j = 0; j < 7; ++j) {
                        if (zm & (1u << j)) {
                            ncz[j]++;
                            if (ncz[j] > MAX_Z[j]) { zok = false; break; }
                        }
                    }
                    if (!zok) continue;
                    cur_rows[r] = v;
                    uint16_t v2 = mul2_tab[v], v3 = mul3_tab[v];

                    // Build ONLY the new combos involving v (since cands[idx+1..] ALREADY passed old combos.)
                    new_combos.clear();
                    new_combos.push_back({v, 1, 1});
                    new_combos.push_back({v2, 1, 2});
                    new_combos.push_back({v3, 1, 3});
                    for (const auto& cb : combos) {
                        uint8_t nlw = static_cast<uint8_t>(cb.lw + 1);
                        new_combos.push_back({static_cast<uint16_t>(cb.vec ^ v), nlw, static_cast<uint8_t>(cb.sum_a ^ 1u)});
                        new_combos.push_back({static_cast<uint16_t>(cb.vec ^ v2), nlw, static_cast<uint8_t>(cb.sum_a ^ 2u)});
                        new_combos.push_back({static_cast<uint16_t>(cb.vec ^ v3), nlw, static_cast<uint8_t>(cb.sum_a ^ 3u)});
                    }

                    // Filter cands[idx+1..] against new_combos (only s=1 needed since new_combos is closed under scaling.)
                    // Wait: CHECK. Is new_combos closed under nonzero scaling?
                    // YES. {c + v, c + 2v, c + 3v} for all c in combos (which is closed under scaling) is closed under scaling:
                    // lam*(c + s*v) = (lam*c) + (lam*s)*v, and lam*c is in combos.
                    // And {v, 2v, 3v} is closed under scaling.
                    // So testing (nc.vec ^ w) with s=1 covers ALL nonzero combinations of (old rows, v, w).
                    nxt_cands.clear();
                    for (size_t j = idx + 1; j < cands.size(); ++j) {
                        uint16_t w = cands[j];
                        // Quick col-zero check
                        uint8_t wzm = zero_mask_tab[w];
                        bool wzok = true;
                        for (int col = 0; col < 7; ++col)
                            if ((wzm & (1u << col)) && ncz[col] + 1 > MAX_Z[col]) { wzok = false; break; }
                        if (!wzok) continue;
                        bool ok = true;
                        for (const auto& nc : new_combos) {
                            uint8_t tw = static_cast<uint8_t>((nc.lw + 1) + ((nc.sum_a ^ 1u) != 0 ? 1 : 0));
                            if (dist_KT[nc.vec ^ w] < 7 - tw) { ok = false; break; }
                        }
                        if (ok) nxt_cands.push_back(w);
                    }
                    if (static_cast<int>(nxt_cands.size()) < rem - 1) continue;

                    // Merge combos + new_combos for next level
                    all_combos = combos;
                    all_combos.insert(all_combos.end(), new_combos.begin(), new_combos.end());
                    self(self, r + 1, 0, nxt_cands, all_combos, ncz);
                }
            };

            bt(bt, 1, 0, cands1, combos0, col_zeros);
        }
    };

    vector<thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    auto t_end = chrono::steady_clock::now();
    auto elapsed_ms = chrono::duration_cast<chrono::milliseconds>(t_end - t_start).count();

    uint64_t total_nodes = 0, total_sols = 0;
    int completed_branches = 0, sol_capped = 0, time_capped = 0;
    map<array<uint32_t, 16>, uint64_t> global_wd;
    map<array<uint32_t, 16>, array<uint16_t, 5>> global_sample;

    cout << "\n=== Per-Orbit Summary ===\n";
    for (const auto& r : results) {
        total_nodes += r.nodes;
        total_sols += r.sols;
        if (!r.hit_sol_cap && !r.hit_time_cap) completed_branches++;
        if (r.hit_sol_cap) sol_capped++;
        if (r.hit_time_cap) time_capped++;
        for (const auto& [wd, cnt] : r.wd_counts) {
            if (global_wd[wd] == 0) global_sample[wd] = r.wd_sample.at(wd);
            global_wd[wd] += cnt;
        }
        cout << "  Orbit " << r.branch_idx << " (sz=" << r.orbit_size << "): nodes=" << r.nodes
             << ", sols=" << r.sols << ", distinct_WD=" << r.wd_counts.size()
             << (r.hit_sol_cap ? " [SOL_CAP]" : (r.hit_time_cap ? " [TIME_CAP]" : " [EXHAUSTED]")) << "\n";
    }
    cout << "\n=== Global Probe Totals ===\n";
    cout << "Elapsed: " << elapsed_ms << " ms\n";
    cout << "Branches: " << completed_branches << " exhausted, " << sol_capped << " hit sol_cap ("
         << per_branch_sol_cap << "), " << time_capped << " hit time_cap (" << max_seconds << "s)\n";
    cout << "Total nodes: " << total_nodes << "\n";
    cout << "Total systematic [15, 7, 7]_4 solutions found: " << total_sols << "\n";
    cout << "Distinct weight distributions found: " << global_wd.size() << "\n";

    // Print up to 30 distinct weight distributions (plus verify d=7 and d_perp=6 on every sample.)
    int shown = 0;
    int bad_verify = 0;
    for (const auto& [wd, cnt] : global_wd) {
        auto dwd = compute_dual_wd(global_sample[wd]);
        int d = 0, dp = 0;
        for (int w = 1; w <= 15; ++w) if (wd[w]) { d = w; break; }
        for (int w = 1; w <= 15; ++w) if (dwd[w]) { dp = w; break; }
        if (d != 7 || dp != 6) bad_verify++;
        if (shown < 30) {
            cout << "  WD #" << (shown + 1) << " (cnt=" << cnt << ", d=" << d << ", d_perp=" << dp
                 << ", B6=" << dwd[6] << "): A7=" << wd[7] << ", A8=" << wd[8] << ", A9=" << wd[9]
                 << ", A10=" << wd[10] << ", A11=" << wd[11] << ", A12=" << wd[12]
                 << ", A13=" << wd[13] << ", A14=" << wd[14] << ", A15=" << wd[15] << "\n";
        }
        shown++;
    }
    if (shown > 30) cout << "  ... (" << (shown - 30) << " more distinct weight distributions)\n";
    cout << "Verification across all " << global_wd.size() << " distinct WDs: bad (d!=7 or d_perp!=6) = " << bad_verify << "\n";
    return 0;
}
