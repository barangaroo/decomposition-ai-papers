// [package copy] Edited for the publication bundle (otherwise identical to the search original):
//   * hard-coded absolute input/output paths replaced by pkg_in(name) / pkg_out(name), which resolve to
//     $F47_DATA/name (default ../../data/f4_7/search) and $F47_OUT/name (default build), relative to verify/f4_7;
//   * thread counts read from env JOBS (default as in the original, 4).
//   * optional env F47_PAIRS (e.g. "3,3 1,1 1,0") restricts the run to the listed ordered pairs (sample mode).
#include <cstdlib>
#include <string>
inline std::string pkg_in(const char* n){ const char* e=std::getenv("F47_DATA"); return std::string(e&&*e?e:"../../data/f4_7/search")+"/"+n; }
inline std::string pkg_out(const char* n){ const char* e=std::getenv("F47_OUT"); return std::string(e&&*e?e:"build")+"/"+n; }
inline int pkg_jobs(int def){ const char* e=std::getenv("JOBS"); int j=e?std::atoi(e):0; return j>0?j:def; }
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

struct SuppClass {
    string name;
    vector<uint32_t> S7, S8, S6d;
    vector<array<int, 15>> aut_group; // exact Aut(S7, S6d) == PAut_semi
};

static vector<SuppClass> load_classes(const string& path) {
    ifstream in(path);
    vector<SuppClass> res;
    string line;
    while (getline(in, line)) {
        istringstream iss(line);
        string tag;
        iss >> tag;
        if (tag == "CLASS") {
            SuppClass sc;
            iss >> sc.name;
            res.push_back(std::move(sc));
        } else if (tag == "S7" || tag == "S8" || tag == "S6D") {
            int n; iss >> n;
            vector<uint32_t> v(n);
            for (int i = 0; i < n; ++i) iss >> v[i];
            if (tag == "S7") res.back().S7 = std::move(v);
            else if (tag == "S8") res.back().S8 = std::move(v);
            else res.back().S6d = std::move(v);
        }
    }
    return res;
}

static inline uint32_t apply_perm_mask(uint32_t m, const array<int, 15>& p) {
    uint32_t r = 0;
    while (m) {
        int b = __builtin_ctz(m);
        r |= (1u << p[b]);
        m &= m - 1;
    }
    return r;
}

static vector<array<int, 15>> compute_aut_group(const SuppClass& C) {
    vector<uint8_t> in7(32768, 0), in8(32768, 0), in6(32768, 0);
    for (uint32_t m : C.S7) in7[m] = 1;
    for (uint32_t m : C.S8) in8[m] = 1;
    for (uint32_t m : C.S6d) in6[m] = 1;

    uint8_t p7[15][15]{}, p6[15][15]{};
    uint8_t t7[15][15][15]{}, t6[15][15][15]{};
    array<int, 15> d7{}, d6{};
    for (uint32_t m : C.S7) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d7[i]++;
    for (uint32_t m : C.S6d) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d6[i]++;
    for (int i = 0; i < 15; ++i)
        for (int j = 0; j < 15; ++j) {
            uint32_t m = (1u << i) | (1u << j);
            for (uint32_t b : C.S7) if ((b & m) == m) p7[i][j]++;
            for (uint32_t b : C.S6d) if ((b & m) == m) p6[i][j]++;
        }
    for (int i = 0; i < 15; ++i)
        for (int j = i + 1; j < 15; ++j)
            for (int l = j + 1; l < 15; ++l) {
                uint32_t m = (1u << i) | (1u << j) | (1u << l);
                uint8_t c7 = 0, c6 = 0;
                for (uint32_t b : C.S7) if ((b & m) == m) c7++;
                for (uint32_t b : C.S6d) if ((b & m) == m) c6++;
                t7[i][j][l] = t7[i][l][j] = t7[j][i][l] = t7[j][l][i] = t7[l][i][j] = t7[l][j][i] = c7;
                t6[i][j][l] = t6[i][l][j] = t6[j][i][l] = t6[j][l][i] = t6[l][i][j] = t6[l][j][i] = c6;
            }

    auto vtx_sig = [&](int v) {
        vector<int> sig = {d7[v], d6[v]};
        vector<int> a, b;
        for (int j = 0; j < 15; ++j) if (j != v) { a.push_back(p7[v][j]); b.push_back(p6[v][j]); }
        sort(a.begin(), a.end()); sort(b.begin(), b.end());
        sig.insert(sig.end(), a.begin(), a.end());
        sig.insert(sig.end(), b.begin(), b.end());
        vector<int> ta, tb;
        for (int j = 0; j < 15; ++j) if (j != v)
            for (int l = j + 1; l < 15; ++l) if (l != v) { ta.push_back(t7[v][j][l]); tb.push_back(t6[v][j][l]); }
        sort(ta.begin(), ta.end()); sort(tb.begin(), tb.end());
        sig.insert(sig.end(), ta.begin(), ta.end());
        sig.insert(sig.end(), tb.begin(), tb.end());
        return sig;
    };
    vector<vector<int>> sig(15);
    for (int i = 0; i < 15; ++i) sig[i] = vtx_sig(i);
    vector<vector<int>> cands(15);
    for (int i = 0; i < 15; ++i)
        for (int j = 0; j < 15; ++j) if (sig[i] == sig[j]) cands[i].push_back(j);

    vector<array<int, 15>> auts;
    array<int, 15> p{}; p.fill(-1);
    bool used[15]{};
    auto dfs = [&](auto&& self, int u) -> void {
        if (u == 15) {
            for (uint32_t m : C.S6d) if (!in6[apply_perm_mask(m, p)]) return;
            for (uint32_t m : C.S7) if (!in7[apply_perm_mask(m, p)]) return;
            for (uint32_t m : C.S8) if (!in8[apply_perm_mask(m, p)]) return;
            auts.push_back(p);
            return;
        }
        for (int v : cands[u]) {
            if (used[v]) continue;
            bool ok = true;
            for (int a = 0; a < u && ok; ++a) {
                if (p7[u][a] != p7[v][p[a]] || p6[u][a] != p6[v][p[a]]) { ok = false; break; }
                for (int b = a + 1; b < u; ++b) {
                    if (t7[u][a][b] != t7[v][p[a]][p[b]] || t6[u][a][b] != t6[v][p[a]][p[b]]) {
                        ok = false; break;
                    }
                }
            }
            if (!ok) continue;
            p[u] = v; used[v] = true;
            self(self, u + 1);
            used[v] = false; p[u] = -1;
        }
    };
    dfs(dfs, 0);
    return auts;
}

static array<int, 15> compose(const array<int, 15>& f, const array<int, 15>& g) {
    // (f o g)(i) = f[g[i]]
    array<int, 15> r{};
    for (int i = 0; i < 15; ++i) r[i] = f[g[i]];
    return r;
}

static array<int, 15> invert_perm(const array<int, 15>& p) {
    array<int, 15> inv{};
    for (int i = 0; i < 15; ++i) inv[p[i]] = i;
    return inv;
}

struct PairEnumResult {
    int idx_a, idx_b; // A has larger |Aut|
    uint64_t total_nodes = 0;
    uint64_t raw_found = 0;
    uint64_t total_mi_perms_in_S15 = 0;
    vector<array<int, 15>> double_coset_reps; // modulo Aut(A) on left and Aut(B) on right (+ transpose if a==b)
    int64_t ms = 0;
};

static PairEnumResult enumerate_pair_exact(const SuppClass& A, const SuppClass& B, int idx_a, int idx_b, int num_threads) {
    auto t0 = chrono::steady_clock::now();
    // Build bad6, bad7, bad8 lookup tables for A
    vector<uint8_t> bad6(32768, 0), bad7(32768, 0), bad8(32768, 0);
    for (uint32_t a : A.S7) {
        for (int b = 0; b < 15; ++b)
            if (a & (1u << b)) bad6[a ^ (1u << b)] = 1;
        bad8[(~a) & 0x7FFFu] = 1;
    }
    for (uint32_t m = 0; m < 32768; ++m) {
        if (__builtin_popcount(m) == 7) {
            bool b = false;
            for (uint32_t a : A.S7) if ((a & m) == 0) { b = true; break; }
            if (!b) for (uint32_t a : A.S8) if ((a & m) == 0) { b = true; break; }
            if (b) bad7[m] = 1;
        }
    }

    // Greedy vertex ordering of B
    vector<int> order;
    uint32_t placed_mask = 0;
    for (int i = 0; i < 15; ++i)
        if (B.S6d[0] & (1u << i)) { order.push_back(i); placed_mask |= (1u << i); }
    while (order.size() < 15) {
        int best_v = -1, best_sc = -1;
        for (int v = 0; v < 15; ++v) {
            if (placed_mask & (1u << v)) continue;
            uint32_t nm = placed_mask | (1u << v);
            int sc = 0;
            for (uint32_t t : B.S6d) if ((t & nm) == t && (t & (1u << v))) sc += 10;
            for (uint32_t s : B.S7) if ((s & nm) == s && (s & (1u << v))) sc += 5;
            for (uint32_t s : B.S8) if ((s & nm) == s && (s & (1u << v))) sc += 2;
            if (sc > best_sc) { best_sc = sc; best_v = v; }
        }
        order.push_back(best_v);
        placed_mask |= (1u << best_v);
    }

    vector<vector<array<int, 6>>> chk6(15);
    vector<vector<array<int, 7>>> chk7(15);
    vector<vector<array<int, 8>>> chk8(15);
    int pos_in_ord[15];
    for (int d = 0; d < 15; ++d) pos_in_ord[order[d]] = d;
    for (uint32_t t : B.S6d) {
        array<int, 6> vs{}; int k = 0, mx = 0;
        for (int i = 0; i < 15; ++i) if (t & (1u << i)) { vs[k++] = i; mx = max(mx, pos_in_ord[i]); }
        chk6[mx].push_back(vs);
    }
    for (uint32_t s : B.S7) {
        array<int, 7> vs{}; int k = 0, mx = 0;
        for (int i = 0; i < 15; ++i) if (s & (1u << i)) { vs[k++] = i; mx = max(mx, pos_in_ord[i]); }
        chk7[mx].push_back(vs);
    }
    for (uint32_t s : B.S8) {
        array<int, 8> vs{}; int k = 0, mx = 0;
        for (int i = 0; i < 15; ++i) if (s & (1u << i)) { vs[k++] = i; mx = max(mx, pos_in_ord[i]); }
        chk8[mx].push_back(vs);
    }

    // Partition all 15*14 = 210 ordered pairs (j0, j1) into orbits under A.aut_group.
    // For even better load balancing & symmetry breaking (when |Aut(A)| is large, e.g. 60 or 120),
    // partition ordered triples (j0, j1, j2) (15*14*13 = 2730 triples) into orbits under A.aut_group.
    // Check: |Aut(A)| <= 120, and 2730 / 120 >= 23 jobs — perfect for 4 threads AND captures FULL |Aut(A)| factor.
    struct Job { int j0, j1, j2; uint64_t orb_size; };
    vector<Job> jobs;
    vector<uint8_t> vis(15 * 15 * 15, 0);
    for (int j0 = 0; j0 < 15; ++j0)
        for (int j1 = 0; j1 < 15; ++j1) if (j1 != j0)
            for (int j2 = 0; j2 < 15; ++j2) if (j2 != j0 && j2 != j1) {
                int code = (j0 * 15 + j1) * 15 + j2;
                if (vis[code]) continue;
                uint64_t osz = 0;
                for (const auto& g : A.aut_group) {
                    int c = (g[j0] * 15 + g[j1]) * 15 + g[j2];
                    if (!vis[c]) { vis[c] = 1; osz++; }
                }
                jobs.push_back({j0, j1, j2, osz});
            }

    atomic<size_t> next_job{0};
    mutex mtx;
    PairEnumResult res;
    res.idx_a = idx_a;
    res.idx_b = idx_b;
    vector<array<int, 15>> all_raw_found;

    auto worker = [&]() {
        uint64_t loc_nodes = 0;
        uint64_t loc_total_mi = 0;
        vector<array<int, 15>> loc_found;
        while (true) {
            size_t ji = next_job.fetch_add(1);
            if (ji >= jobs.size()) break;
            const Job& jb = jobs[ji];
            array<int, 15> p{};
            p[order[0]] = jb.j0;
            p[order[1]] = jb.j1;
            p[order[2]] = jb.j2;
            uint32_t used = (1u << jb.j0) | (1u << jb.j1) | (1u << jb.j2);
            uint64_t job_mi = 0;

            auto dfs = [&](auto&& self, int d) -> void {
                loc_nodes++;
                if (d == 15) {
                    job_mi++;
                    loc_found.push_back(p);
                    return;
                }
                int v = order[d];
                for (int j = 0; j < 15; ++j) {
                    if (used & (1u << j)) continue;
                    p[v] = j;
                    bool ok = true;
                    for (const auto& t : chk6[d]) {
                        uint32_t m = (1u << p[t[0]]) | (1u << p[t[1]]) | (1u << p[t[2]]) |
                                     (1u << p[t[3]]) | (1u << p[t[4]]) | (1u << p[t[5]]);
                        if (bad6[m]) { ok = false; break; }
                    }
                    if (ok) {
                        for (const auto& s : chk7[d]) {
                            uint32_t m = (1u << p[s[0]]) | (1u << p[s[1]]) | (1u << p[s[2]]) |
                                         (1u << p[s[3]]) | (1u << p[s[4]]) | (1u << p[s[5]]) | (1u << p[s[6]]);
                            if (bad7[m]) { ok = false; break; }
                        }
                    }
                    if (ok) {
                        for (const auto& s : chk8[d]) {
                            uint32_t m = (1u << p[s[0]]) | (1u << p[s[1]]) | (1u << p[s[2]]) |
                                         (1u << p[s[3]]) | (1u << p[s[4]]) | (1u << p[s[5]]) |
                                         (1u << p[s[6]]) | (1u << p[s[7]]);
                            if (bad8[m]) { ok = false; break; }
                        }
                    }
                    if (ok) {
                        used |= (1u << j);
                        self(self, d + 1);
                        used ^= (1u << j);
                    }
                }
            };
            dfs(dfs, 3);
            loc_total_mi += job_mi * jb.orb_size;
        }
        lock_guard<mutex> lk(mtx);
        res.total_nodes += loc_nodes;
        res.total_mi_perms_in_S15 += loc_total_mi;
        all_raw_found.insert(all_raw_found.end(), loc_found.begin(), loc_found.end());
    };

    vector<thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    res.raw_found = all_raw_found.size();

    // Canonicalize into double-coset orbits under Aut(A) on left and Aut(B) on right (+ inv if idx_a == idx_b).
    // Note: if all_raw_found is large, we canonicalize each p -> min_{g in Aut(A), h in Aut(B)} (g o p o h)
    // (and also g o p^{-1} o h if idx_a == idx_b).
    set<array<int, 15>> canon_set;
    for (const auto& p : all_raw_found) {
        array<int, 15> best = p;
        auto scan = [&](const array<int, 15>& base) {
            for (const auto& h : B.aut_group) {
                auto ph = compose(base, h);
                for (const auto& g : A.aut_group) {
                    auto gph = compose(g, ph);
                    if (gph < best) best = gph;
                }
            }
        };
        scan(p);
        if (idx_a == idx_b) scan(invert_perm(p));
        canon_set.insert(best);
    }
    res.double_coset_reps.assign(canon_set.begin(), canon_set.end());

    // Independent verification on first 10 reps (or all if <= 50)
    for (size_t ri = 0; ri < min(res.double_coset_reps.size(), size_t(50)); ++ri) {
        const auto& p = res.double_coset_reps[ri];
        vector<uint32_t> B7(B.S7.size()), B8(B.S8.size());
        for (size_t i = 0; i < B.S7.size(); ++i) B7[i] = apply_perm_mask(B.S7[i], p);
        for (size_t i = 0; i < B.S8.size(); ++i) B8[i] = apply_perm_mask(B.S8[i], p);
        for (uint32_t a : A.S7) {
            for (uint32_t b : B7) if ((a & b) == 0) { cerr << "VERIFY ERROR 7x7!\n"; exit(1); }
            for (uint32_t b : B8) if ((a & b) == 0) { cerr << "VERIFY ERROR 7x8!\n"; exit(1); }
        }
        for (uint32_t a : A.S8)
            for (uint32_t b : B7) if ((a & b) == 0) { cerr << "VERIFY ERROR 8x7!\n"; exit(1); }
    }

    res.ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    return res;
}

int main() {
    auto t_all = chrono::steady_clock::now();
    auto classes = load_classes(pkg_in("classes_15_7_7.txt"));
    for (auto& C : classes) {
        C.aut_group = compute_aut_group(C);
        cout << C.name << ": |Aut(S7, S8, S6d)| = " << C.aut_group.size() << "\n";
    }
    cout << "\n=== EXACT EXHAUSTIVE 2-MODE MI PAIR ENUMERATION ACROSS ALL 10 UNORDERED PAIRS (4 threads) ===\n" << flush;

    // Order each unordered pair {a, b} with larger |Aut| on the LEFT.
    vector<pair<int, int>> pairs10;
    for (int a = 0; a < 4; ++a)
        for (int b = a; b < 4; ++b) {
            if (classes[a].aut_group.size() >= classes[b].aut_group.size())
                pairs10.push_back({a, b});
            else
                pairs10.push_back({b, a});
        }
    // Sort fastest (largest left |Aut|) first.
    sort(pairs10.begin(), pairs10.end(), [&](auto p1, auto p2) {
        return classes[p1.first].aut_group.size() > classes[p2.first].aut_group.size();
    });

    ofstream rep_out(pkg_out("mi_pair_orbits_15_7_7.txt"));
    uint64_t grand_nodes = 0, grand_orbits = 0, grand_perms = 0;

    const char* sel = std::getenv("F47_PAIRS");
    if (sel && *sel) {
        vector<pair<int, int>> keep;
        for (auto pr : pairs10) {
            string key = to_string(pr.first) + "," + to_string(pr.second);
            if (string(" ") .append(sel).append(" ").find(" " + key + " ") != string::npos) keep.push_back(pr);
        }
        pairs10 = keep;
        cout << "[sample mode] F47_PAIRS=" << sel << " -> " << pairs10.size() << " pair(s)\n";
    }
    for (auto [ia, ib] : pairs10) {
        auto r = enumerate_pair_exact(classes[ia], classes[ib], ia, ib, pkg_jobs(4));
        grand_nodes += r.total_nodes;
        grand_orbits += r.double_coset_reps.size();
        grand_perms += r.total_mi_perms_in_S15;
        cout << "Pair (" << classes[ia].name << ", " << classes[ib].name << "): "
             << "nodes=" << r.total_nodes
             << ", total_MI_in_S15=" << r.total_mi_perms_in_S15
             << ", raw_found=" << r.raw_found
             << ", exact_double_coset_orbits=" << r.double_coset_reps.size()
             << " (" << r.ms << " ms)\n" << flush;
        rep_out << "PAIR " << ia << " " << ib << " " << r.double_coset_reps.size()
                << " " << r.total_mi_perms_in_S15 << "\n";
        for (const auto& p : r.double_coset_reps) {
            for (int i = 0; i < 15; ++i) rep_out << p[i] << (i < 14 ? " " : "\n");
        }
    }
    rep_out.close();

    auto total_ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t_all).count();
    cout << "\n=== GRAND TOTAL ACROSS ALL 10 UNORDERED PAIRS ===\n";
    cout << "Total DFS nodes: " << grand_nodes << "\n";
    cout << "Total 2-mode MI permutations in S_15 (sum over 10 unordered pairs): " << grand_perms << "\n";
    cout << "Total EXACT 2-mode MI double-coset orbits: " << grand_orbits << "\n";
    cout << "Total wall-clock time (4 threads): " << total_ms << " ms\n";
    return 0;
}
