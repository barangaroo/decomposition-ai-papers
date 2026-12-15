// search_x60_cpm.cpp — Deterministic Exact Integer Multi-Seed Adversarial Search for X-60.
//
// Searches centrally symmetric 3D polytopes across |V| = 8..28 (m = 4..14 antipodal pairs)
// using exact 128-bit integer arithmetic (ZERO binary fp) across 6 seeds and 6 adversarial
// families/hill-climbers specifically attempting to construct:
//   (1) a centrally symmetric non-parallelepiped with c_pm(P) >= 8, or
//   (2) a centrally symmetric non-parallelepiped with c(P) >= 7, or
//   (3) minimum-slack boundary witnesses (c_pm = 6 with unique 3-pair cover ncov_pm3 = 1,
//       c = 6 single-cover bodies, and m = 6 nu(G) <= 2 Family II bodies).

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using i128 = __int128_t;
using IVec3 = std::array<int64_t, 3>;

static IVec3 iv_sub(const IVec3& a, const IVec3& b) { return {a[0] - b[0], a[1] - b[1], a[2] - b[2]}; }
static IVec3 iv_neg(const IVec3& a) { return {-a[0], -a[1], -a[2]}; }

static i128 iv_dot128(const IVec3& a, const IVec3& b) {
    return static_cast<i128>(a[0]) * b[0] + static_cast<i128>(a[1]) * b[1] + static_cast<i128>(a[2]) * b[2];
}

static IVec3 iv_cross_prim(const IVec3& a, const IVec3& b) {
    i128 cx = static_cast<i128>(a[1]) * b[2] - static_cast<i128>(a[2]) * b[1];
    i128 cy = static_cast<i128>(a[2]) * b[0] - static_cast<i128>(a[0]) * b[2];
    i128 cz = static_cast<i128>(a[0]) * b[1] - static_cast<i128>(a[1]) * b[0];
    if (cx == 0 && cy == 0 && cz == 0) return {0, 0, 0};
    auto abs128 = [](i128 v) -> i128 { return v < 0 ? -v : v; };
    auto gcd128 = [&](i128 x, i128 y) {
        x = abs128(x);
        y = abs128(y);
        while (y != 0) {
            i128 r = x % y;
            x = y;
            y = r;
        }
        return x;
    };
    i128 g = gcd128(gcd128(cx, cy), cz);
    cx /= g;
    cy /= g;
    cz /= g;
    return {static_cast<int64_t>(cx), static_cast<int64_t>(cy), static_cast<int64_t>(cz)};
}

static bool iv_det_nonzero(const IVec3& a, const IVec3& b, const IVec3& c) {
    i128 cx = static_cast<i128>(b[1]) * c[2] - static_cast<i128>(b[2]) * c[1];
    i128 cy = static_cast<i128>(b[2]) * c[0] - static_cast<i128>(b[0]) * c[2];
    i128 cz = static_cast<i128>(b[0]) * c[1] - static_cast<i128>(b[1]) * c[0];
    return (static_cast<i128>(a[0]) * cx + static_cast<i128>(a[1]) * cy + static_cast<i128>(a[2]) * cz) != 0;
}

struct QuickEval {
    bool valid = false;
    bool is_para = false;
    int m = 0;
    int V = 0;
    int F = 0;
    int c = 0;
    int c_pm = 0;
    int ncov_pm3 = 0;
    int max_cls = 0;
    int nu_g = 0;
    std::vector<IVec3> half;
};

static QuickEval eval_symmetric_fast(const std::vector<IVec3>& raw_half) {
    QuickEval res;
    std::vector<IVec3> uniq;
    uniq.reserve(raw_half.size());
    for (const auto& p : raw_half) {
        if (p[0] == 0 && p[1] == 0 && p[2] == 0) return res;
        bool dup = false;
        IVec3 np = iv_neg(p);
        for (const auto& q : uniq) {
            if (q == p || q == np) { dup = true; break; }
        }
        if (!dup) uniq.push_back(p);
    }
    int m = static_cast<int>(uniq.size());
    if (m < 4 || m > 14) return res;
    int V = 2 * m;
    std::vector<IVec3> pts(V);
    for (int i = 0; i < m; ++i) {
        pts[2 * i] = uniq[i];
        pts[2 * i + 1] = iv_neg(uniq[i]);
    }

    // Facets via supporting-plane enumeration
    std::map<IVec3, std::pair<int64_t, uint32_t>> fmap;
    for (int i = 0; i < V; ++i) {
        for (int j = i + 1; j < V; ++j) {
            IVec3 e1 = iv_sub(pts[j], pts[i]);
            for (int k = j + 1; k < V; ++k) {
                IVec3 nrm = iv_cross_prim(e1, iv_sub(pts[k], pts[i]));
                if (nrm[0] == 0 && nrm[1] == 0 && nrm[2] == 0) continue;
                i128 rhs128 = iv_dot128(nrm, pts[i]);
                if (rhs128 == 0) continue; // central plane through (p, -p, q) is interior, not a facet
                if (rhs128 < 0) {
                    nrm = iv_neg(nrm);
                    rhs128 = -rhs128;
                }
                bool valid_supp = true;
                uint32_t on_mask = 0;
                for (int t = 0; t < V; ++t) {
                    i128 d = iv_dot128(nrm, pts[t]);
                    if (d > rhs128) { valid_supp = false; break; }
                    if (d == rhs128) on_mask |= (1U << t);
                }
                if (!valid_supp) continue;
                if (fmap.find(nrm) == fmap.end()) {
                    fmap[nrm] = {static_cast<int64_t>(rhs128), on_mask};
                }
            }
        }
    }

    int F = static_cast<int>(fmap.size());
    if (F < 6) return res;

    std::vector<std::vector<IVec3>> raw_cone(V);
    for (const auto& [nrm, pr] : fmap) {
        uint32_t on = pr.second;
        while (on) {
            int v = __builtin_ctz(on);
            raw_cone[v].push_back(nrm);
            on &= (on - 1U);
        }
    }

    // Extract true extreme antipodal pairs (cone rank 3) so interior points do not waste trials!
    std::vector<int> ext_classes;
    for (int ci = 0; ci < m; ++ci) {
        const auto& ns = raw_cone[2 * ci];
        if (ns.size() < 3) continue;
        bool r3 = false;
        for (size_t a = 0; a < ns.size() && !r3; ++a) {
            for (size_t b = a + 1; b < ns.size() && !r3; ++b) {
                for (size_t c = b + 1; c < ns.size() && !r3; ++c) {
                    if (iv_det_nonzero(ns[a], ns[b], ns[c])) r3 = true;
                }
            }
        }
        if (r3) ext_classes.push_back(ci);
    }

    int m_ext = static_cast<int>(ext_classes.size());
    if (m_ext < 4 || m_ext > 14) return res;

    std::vector<IVec3> ext_half;
    ext_half.reserve(m_ext);
    std::vector<std::vector<IVec3>> cone(2 * m_ext);
    for (int ni = 0; ni < m_ext; ++ni) {
        int oci = ext_classes[ni];
        ext_half.push_back(uniq[oci]);
        cone[2 * ni] = std::move(raw_cone[2 * oci]);
        cone[2 * ni + 1] = std::move(raw_cone[2 * oci + 1]);
    }
    m = m_ext;
    V = 2 * m_ext;

    res.valid = true;
    res.m = m;
    res.V = V;
    res.F = F;
    res.is_para = (m == 4 && F == 6);
    res.half = std::move(ext_half);
    if (res.is_para) {
        res.c = 8;
        res.c_pm = 8;
        return res;
    }

    // Exact arrangement-sector chamber enumeration on S^2 for maximal feasible masks!
    // Collect one primitive normal from each antipodal facet pair (first nonzero coord > 0).
    std::vector<IVec3> half_fn;
    for (const auto& [nrm, _] : fmap) {
        bool canon = (nrm[0] > 0) || (nrm[0] == 0 && nrm[1] > 0) || (nrm[0] == 0 && nrm[1] == 0 && nrm[2] > 0);
        if (canon) half_fn.push_back(nrm);
    }

    // Also store per-vertex incident normals for fast bitmask scan
    std::vector<uint32_t> cand_vmasks;
    std::vector<uint16_t> cand_cmasks;

    auto add_dir = [&](i128 dx, i128 dy, i128 dz) {
        if (dx == 0 && dy == 0 && dz == 0) return;
        uint32_t vmp = 0, vmn = 0;
        uint16_t cmp = 0;
        for (int v = 0; v < V; ++v) {
            bool ok_p = true, ok_n = true;
            for (const auto& nm : cone[v]) {
                i128 s = nm[0] * dx + nm[1] * dy + nm[2] * dz;
                if (s >= 0) ok_p = false;
                if (s <= 0) ok_n = false;
                if (!ok_p && !ok_n) break;
            }
            if (ok_p) {
                vmp |= (1U << v);
                cmp |= static_cast<uint16_t>(1U << (v / 2));
            }
            if (ok_n) {
                vmn |= (1U << v);
            }
        }
        if (vmp) {
            cand_vmasks.push_back(vmp);
            cand_cmasks.push_back(cmp);
        }
        if (vmn) {
            cand_vmasks.push_back(vmn);
        }
    };

    // Compute strict upper bound M so M*r +- (r x n_a) +- (n_b x r) never crosses any plane n_c^perp not containing r
    int64_t max_n_l1 = 1;
    for (const auto& nm : half_fn) {
        int64_t l1 = std::abs(nm[0]) + std::abs(nm[1]) + std::abs(nm[2]);
        if (l1 > max_n_l1) max_n_l1 = l1;
    }

    size_t nf = half_fn.size();
    for (size_t a = 0; a < nf; ++a) {
        for (size_t b = a + 1; b < nf; ++b) {
            IVec3 r = iv_cross_prim(half_fn[a], half_fn[b]);
            if (r[0] == 0 && r[1] == 0 && r[2] == 0) continue;
            // t_a = r x n_a, t_b = n_b x r (raw cross products, no gcd needed)
            auto raw_cross = [](const IVec3& u, const IVec3& w) -> std::array<i128, 3> {
                return {
                    static_cast<i128>(u[1]) * w[2] - static_cast<i128>(u[2]) * w[1],
                    static_cast<i128>(u[2]) * w[0] - static_cast<i128>(u[0]) * w[2],
                    static_cast<i128>(u[0]) * w[1] - static_cast<i128>(u[1]) * w[0],
                };
            };
            auto ta = raw_cross(r, half_fn[a]);
            auto tb = raw_cross(half_fn[b], r);
            auto abs128 = [](i128 v) -> i128 { return v < 0 ? -v : v; };
            i128 max_t = 1;
            for (int q = 0; q < 3; ++q) {
                max_t = std::max(max_t, abs128(ta[q]) + abs128(tb[q]));
            }
            i128 M = static_cast<i128>(4 * max_n_l1) * max_t + 1;
            for (int s1 : {-1, 1}) {
                for (int s2 : {-1, 1}) {
                    i128 dx = M * r[0] + s1 * ta[0] + s2 * tb[0];
                    i128 dy = M * r[1] + s1 * ta[1] + s2 * tb[1];
                    i128 dz = M * r[2] + s1 * ta[2] + s2 * tb[2];
                    add_dir(dx, dy, dz);
                }
            }
        }
    }

    std::sort(cand_cmasks.begin(), cand_cmasks.end());
    cand_cmasks.erase(std::unique(cand_cmasks.begin(), cand_cmasks.end()), cand_cmasks.end());
    std::vector<uint16_t> max_cm;
    int max_csz = 1;
    for (size_t i = 0; i < cand_cmasks.size(); ++i) {
        uint16_t cm = cand_cmasks[i];
        max_csz = std::max(max_csz, __builtin_popcount(cm));
        bool dom = false;
        for (size_t j = 0; j < cand_cmasks.size(); ++j) {
            if (i != j && (cm & cand_cmasks[j]) == cm) { dom = true; break; }
        }
        if (!dom) max_cm.push_back(cm);
    }
    res.max_cls = max_csz;

    uint16_t full_c = static_cast<uint16_t>((1U << m) - 1U);
    int k_pm = 4;
    for (int k = 1; k <= 4; ++k) {
        if (k == 1) {
            for (uint16_t a : max_cm) if (a == full_c) { k_pm = 1; break; }
        } else if (k == 2) {
            for (size_t i = 0; i < max_cm.size() && k_pm == 4; ++i)
                for (size_t j = i; j < max_cm.size(); ++j)
                    if ((max_cm[i] | max_cm[j]) == full_c) { k_pm = 2; break; }
        } else if (k == 3) {
            int cnt3 = 0;
            for (size_t i = 0; i < max_cm.size(); ++i) {
                for (size_t j = i + 1; j < max_cm.size(); ++j) {
                    uint16_t uij = max_cm[i] | max_cm[j];
                    for (size_t l = j + 1; l < max_cm.size(); ++l) {
                        if ((uij | max_cm[l]) == full_c) {
                            ++cnt3;
                            if (cnt3 >= 150) break;
                        }
                    }
                    if (cnt3 >= 150) break;
                }
                if (cnt3 >= 150) break;
            }
            bool ok3 = (cnt3 > 0);
            if (!ok3) {
                for (uint16_t a : max_cm)
                    for (uint16_t b : max_cm)
                        if ((a | b) == full_c) ok3 = true;
            }
            if (ok3) {
                k_pm = 3;
                res.ncov_pm3 = (cnt3 > 0) ? cnt3 : 1;
            }
        }
        if (k_pm < 4) break;
    }
    res.c_pm = 2 * k_pm;

    // Link graph from max_cm (pair {i, j} is linked iff some maximal class mask contains both i and j!)
    std::vector<uint16_t> adj(m, 0);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            uint16_t pij = static_cast<uint16_t>((1U << i) | (1U << j));
            for (uint16_t cm : max_cm) {
                if ((cm & pij) == pij) {
                    adj[i] |= static_cast<uint16_t>(1U << j);
                    adj[j] |= static_cast<uint16_t>(1U << i);
                    break;
                }
            }
        }
    }
    std::vector<int> dp_nu(1U << m, 0);
    for (uint16_t msk = 1; msk <= full_c; ++msk) {
        int i = __builtin_ctz(msk);
        uint16_t rest = static_cast<uint16_t>(msk ^ (1U << i));
        int best = dp_nu[rest];
        uint16_t nb = rest & adj[i];
        while (nb) {
            uint16_t lb = nb & (~nb + 1U);
            best = std::max(best, 1 + dp_nu[rest ^ lb]);
            nb ^= lb;
        }
        dp_nu[msk] = best;
    }
    res.nu_g = dp_nu[full_c];

    // Exact c(P) via branch-and-bound on maximal vertex masks
    std::sort(cand_vmasks.begin(), cand_vmasks.end());
    cand_vmasks.erase(std::unique(cand_vmasks.begin(), cand_vmasks.end()), cand_vmasks.end());
    std::vector<uint32_t> max_vm;
    int max_vsz = 1;
    for (size_t i = 0; i < cand_vmasks.size(); ++i) {
        uint32_t vm = cand_vmasks[i];
        max_vsz = std::max(max_vsz, __builtin_popcount(vm));
        bool dom = false;
        for (size_t j = 0; j < cand_vmasks.size(); ++j) {
            if (i != j && (vm & cand_vmasks[j]) == vm) { dom = true; break; }
        }
        if (!dom) max_vm.push_back(vm);
    }
    std::sort(max_vm.begin(), max_vm.end(), [](uint32_t a, uint32_t b) {
        int ca = __builtin_popcount(a), cb = __builtin_popcount(b);
        return (ca != cb) ? (ca > cb) : (a < b);
    });
    std::vector<std::vector<uint32_t>> by_v(V);
    for (uint32_t vm : max_vm) {
        uint32_t tmp = vm;
        while (tmp) {
            by_v[__builtin_ctz(tmp)].push_back(vm);
            tmp &= (tmp - 1U);
        }
    }
    uint32_t full_v = (1U << V) - 1U;
    int best_c = std::min(res.c_pm, 8); // since c(P) <= c_pm(P) ALWAYS!
    auto dfs_c = [&](auto& self, uint32_t uncov, int used) -> void {
        if (uncov == 0) {
            if (used < best_c) best_c = used;
            return;
        }
        int rem = __builtin_popcount(uncov);
        if (used + (rem + max_vsz - 1) / max_vsz >= best_c) return;
        int piv = -1, best_d = 1000000000;
        uint32_t tmp = uncov;
        while (tmp) {
            int v = __builtin_ctz(tmp);
            if (static_cast<int>(by_v[v].size()) < best_d) {
                best_d = static_cast<int>(by_v[v].size());
                piv = v;
            }
            tmp &= (tmp - 1U);
        }
        for (uint32_t mv : by_v[piv]) {
            self(self, uncov & ~mv, used + 1);
        }
    };
    dfs_c(dfs_c, full_v, 0);
    res.c = best_c;
    return res;
}

static std::vector<IVec3> gen_seed_cloud(std::mt19937_64& rng, int m, int fam) {
    std::uniform_int_distribution<int> u_coord(-45, 45);
    std::uniform_int_distribution<int> u_jit(-6, 6);
    std::vector<IVec3> half;
    if (fam == 0) {
        // Random integer cloud in [-45, 45]^3
        for (int i = 0; i < m; ++i) half.push_back({u_coord(rng), u_coord(rng), u_coord(rng)});
    } else if (fam == 1) {
        // Near-cube + extra boundary spikes (m = 5..14)
        const IVec3 cube4[4] = {{40, 40, 40}, {40, 40, -40}, {40, -40, 40}, {-40, 40, 40}};
        for (int i = 0; i < 4; ++i) {
            half.push_back({cube4[i][0] + u_jit(rng), cube4[i][1] + u_jit(rng), cube4[i][2] + u_jit(rng)});
        }
        std::uniform_int_distribution<int> u_in(-38, 38);
        std::uniform_int_distribution<int> u_out(41, 52);
        for (int i = 4; i < m; ++i) {
            int ax = static_cast<int>(rng() % 3);
            IVec3 p = {u_in(rng), u_in(rng), u_in(rng)};
            p[ax] = (rng() & 1) ? u_out(rng) : -u_out(rng);
            half.push_back(p);
        }
    } else if (fam == 2) {
        // Spiky near-sphere (integer points with x^2+y^2+z^2 in [2200, 2650], producing high-degree tiny-cone vertices!)
        std::uniform_int_distribution<int> u_sp(-52, 52);
        int tries = 0;
        while (static_cast<int>(half.size()) < m && tries < 600) {
            ++tries;
            IVec3 p = {u_sp(rng), u_sp(rng), u_sp(rng)};
            int64_t r2 = p[0] * p[0] + p[1] * p[1] + p[2] * p[2];
            if (r2 >= 2300 && r2 <= 2620) half.push_back(p);
        }
        while (static_cast<int>(half.size()) < m) half.push_back({u_coord(rng), u_coord(rng), u_coord(rng)});
    } else if (fam == 3) {
        // Twisted bipyramid / crown (+-(0,0,Z) plus m-1 zigzag equator vertices)
        std::uniform_int_distribution<int> u_z(35, 90);
        std::uniform_int_distribution<int> u_ez(-28, 28);
        half.push_back({0, 0, u_z(rng)});
        // Integer rationalizations on circle of radius ~50
        const int64_t cos16[16] = {50,46,35,19,0,-19,-35,-46,-50,-46,-35,-19,0,19,35,46};
        const int64_t sin16[16] = {0,19,35,46,50,46,35,19,0,-19,-35,-46,-50,-46,-35,-19};
        for (int i = 0; i < m - 1; ++i) {
            int idx = (i * 8 / std::max(1, m - 1)) % 16;
            half.push_back({cos16[idx] + u_jit(rng), sin16[idx] + u_jit(rng), u_ez(rng)});
        }
    } else {
        // Perturbed icosahedral / dodecahedral / rhombicuboctahedral shells
        std::vector<IVec3> pool = {
            {0, 25, 40}, {0, -25, 40}, {25, 40, 0}, {-25, 40, 0}, {40, 0, 25}, {-40, 0, 25},
            {28, 28, 28}, {28, 28, -28}, {28, -28, 28}, {-28, 28, 28},
            {48, 0, 0}, {0, 48, 0}, {0, 0, 48}, {34, 34, 0}
        };
        std::shuffle(pool.begin(), pool.end(), rng);
        for (int i = 0; i < m && i < static_cast<int>(pool.size()); ++i) {
            half.push_back({pool[i][0] + u_jit(rng), pool[i][1] + u_jit(rng), pool[i][2] + u_jit(rng)});
        }
        while (static_cast<int>(half.size()) < m) half.push_back({u_coord(rng), u_coord(rng), u_coord(rng)});
    }
    return half;
}

int main(int argc, char** argv) {
    std::string out_json = (argc > 1) ? argv[1] : "search_x60_results.json";
    const std::vector<uint64_t> seeds = {101, 202, 303, 404, 505, 606};
    const int climbs_per_seed = 165;
    const int steps_per_climb = 55;

    int64_t total_valid_non_para = 0;
    int64_t total_para = 0;
    int64_t total_rejected = 0;
    std::map<int, int64_t> by_V_cnt;
    std::map<std::pair<int, int>, int64_t> joint_c_cpm;
    std::map<int, std::map<std::pair<int, int>, int64_t>> by_V_joint;

    std::vector<QuickEval> exceptions;
    std::map<int, std::vector<QuickEval>> edge_cases_by_m; // tightest bodies per m = 4..14

    for (uint64_t sd : seeds) {
        std::mt19937_64 rng(sd);
        for (int cl = 0; cl < climbs_per_seed; ++cl) {
            int m = 4 + (cl % 11); // cycles cleanly over ALL m = 4,5,6,7,8,9,10,11,12,13,14 (|V| = 8..28)!
            int fam = cl % 5;
            bool mode_cpm = ((cl / 11) % 2 == 0); // alternate anti-3-pair climb vs ordinary-c / split climb

            auto cur_half = gen_seed_cloud(rng, m, fam);
            QuickEval cur = eval_symmetric_fast(cur_half);
            int init_tries = 0;
            while ((!cur.valid || cur.is_para) && init_tries < 25) {
                ++init_tries;
                if (cur.valid && cur.is_para) ++total_para;
                else ++total_rejected;
                cur_half = gen_seed_cloud(rng, m, (fam + init_tries) % 5);
                cur = eval_symmetric_fast(cur_half);
            }
            if (!cur.valid || cur.is_para) continue;

            auto record = [&](const QuickEval& r) {
                ++total_valid_non_para;
                by_V_cnt[r.V]++;
                joint_c_cpm[{r.c, r.c_pm}]++;
                by_V_joint[r.V][{r.c, r.c_pm}]++;
                if (r.c_pm >= 8 || r.c >= 7) {
                    exceptions.push_back(r);
                }
                auto& vec = edge_cases_by_m[r.m];
                if (r.ncov_pm3 <= 2 || r.c == 6 || (r.m == 6 && r.nu_g <= 2) || vec.size() < 3) {
                    bool dup = false;
                    for (const auto& ex : vec) if (ex.half == r.half) { dup = true; break; }
                    if (!dup) {
                        vec.push_back(r);
                        std::sort(vec.begin(), vec.end(), [](const QuickEval& a, const QuickEval& b) {
                            auto ka = std::make_tuple(a.c_pm, -a.ncov_pm3, a.c, -a.max_cls, a.m - a.nu_g);
                            auto kb = std::make_tuple(b.c_pm, -b.ncov_pm3, b.c, -b.max_cls, b.m - b.nu_g);
                            return ka > kb;
                        });
                        if (vec.size() > 5) vec.pop_back();
                    }
                }
            };

            record(cur);

            std::uniform_int_distribution<int> u_step(1, 7);
            for (int st = 0; st < steps_per_climb; ++st) {
                auto nxt_half = cur.half;
                // Keep target m by topping up with a spherical/near-cube point if hull shrank below m_target
                while (static_cast<int>(nxt_half.size()) < m) {
                    auto extra = gen_seed_cloud(rng, m, fam);
                    nxt_half.push_back(extra.back());
                }
                int cur_sz = static_cast<int>(nxt_half.size());
                int n_mut = (rng() % 3 == 0) ? 2 : 1;
                for (int q = 0; q < n_mut; ++q) {
                    int idx = static_cast<int>(rng() % cur_sz);
                    int ax = static_cast<int>(rng() % 3);
                    int delta = u_step(rng) * ((rng() & 1) ? 1 : -1);
                    nxt_half[idx][ax] += delta;
                }
                QuickEval nxt = eval_symmetric_fast(nxt_half);
                if (!nxt.valid) { ++total_rejected; continue; }
                if (nxt.is_para) { ++total_para; continue; }
                record(nxt);

                bool accept = false;
                if (mode_cpm) {
                    auto sa = std::make_tuple(nxt.c_pm, -nxt.ncov_pm3, -nxt.max_cls, nxt.m - nxt.nu_g, nxt.c);
                    auto sb = std::make_tuple(cur.c_pm, -cur.ncov_pm3, -cur.max_cls, cur.m - cur.nu_g, cur.c);
                    accept = (sa >= sb);
                } else {
                    auto sa = std::make_tuple(nxt.c, nxt.c_pm - nxt.c, -nxt.ncov_pm3, nxt.m - nxt.nu_g);
                    auto sb = std::make_tuple(cur.c, cur.c_pm - cur.c, -cur.ncov_pm3, cur.m - cur.nu_g);
                    accept = (sa >= sb);
                }
                if (accept) cur = std::move(nxt);
                if (cur.c_pm >= 8 || cur.c >= 7) break;
            }
        }
    }

    // Write summary + top edge cases to JSON
    std::ostringstream oss;
    oss << "{\n";
    oss << "  \"seeds\": [101, 202, 303, 404, 505, 606],\n";
    oss << "  \"total_valid_symmetric_non_parallelepipeds\": " << total_valid_non_para << ",\n";
    oss << "  \"parallelepipeds_filtered\": " << total_para << ",\n";
    oss << "  \"non_extreme_rejected\": " << total_rejected << ",\n";
    oss << "  \"exceptions_cpm_ge_8_or_c_ge_7\": " << exceptions.size() << ",\n";
    oss << "  \"joint_c_cpm_histogram\": {\n";
    size_t j_idx = 0;
    for (const auto& [pr, cnt] : joint_c_cpm) {
        oss << "    \"(" << pr.first << "," << pr.second << ")\": " << cnt
            << (++j_idx < joint_c_cpm.size() ? "," : "") << "\n";
    }
    oss << "  },\n";
    oss << "  \"by_V_histogram\": {\n";
    size_t v_idx = 0;
    for (const auto& [V_val, mp] : by_V_joint) {
        oss << "    \"" << V_val << "\": {";
        size_t k_idx = 0;
        for (const auto& [pr, cnt] : mp) {
            oss << "\"(" << pr.first << "," << pr.second << ")\": " << cnt
                << (++k_idx < mp.size() ? ", " : "");
        }
        oss << "}" << (++v_idx < by_V_joint.size() ? "," : "") << "\n";
    }
    oss << "  },\n";

    std::vector<std::pair<std::string, QuickEval>> saved;
    for (const auto& [m_val, vec] : edge_cases_by_m) {
        for (size_t i = 0; i < vec.size(); ++i) {
            saved.push_back({"climb_m" + std::to_string(m_val) + "_#" + std::to_string(i), vec[i]});
        }
    }
    for (size_t i = 0; i < exceptions.size(); ++i) {
        saved.push_back({"EXCEPTION_#" + std::to_string(i), exceptions[i]});
    }

    oss << "  \"saved_edge_cases\": [\n";
    for (size_t i = 0; i < saved.size(); ++i) {
        const auto& [nm, r] = saved[i];
        oss << "    {\"name\": \"" << nm << "\", \"m\": " << r.m << ", \"V\": " << r.V
            << ", \"F\": " << r.F << ", \"c\": " << r.c << ", \"c_pm\": " << r.c_pm
            << ", \"ncov_pm3\": " << r.ncov_pm3 << ", \"nu_g\": " << r.nu_g
            << ", \"half_vertices\": [";
        for (size_t j = 0; j < r.half.size(); ++j) {
            oss << "[" << r.half[j][0] << "," << r.half[j][1] << "," << r.half[j][2] << "]"
                << (j + 1 < r.half.size() ? "," : "");
        }
        oss << "]}" << (i + 1 < saved.size() ? "," : "") << "\n";
    }
    oss << "  ]\n}\n";

    std::ofstream ofs(out_json);
    ofs << oss.str();

    std::cout << "[search_x60_cpm] Evaluated " << total_valid_non_para
              << " valid symmetric non-parallelepipeds across |V| = 8..28 (exceptions c_pm>=8 or c>=7: "
              << exceptions.size() << ").\n";
    for (const auto& [pr, cnt] : joint_c_cpm) {
        std::cout << "  (c=" << pr.first << ", c_pm=" << pr.second << "): " << cnt << "\n";
    }
    return 0;
}
