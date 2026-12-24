// [package copy] Edited for the publication bundle (otherwise identical to the search original):
//   * hard-coded absolute input/output paths replaced by pkg_in(name) / pkg_out(name), which resolve to
//     $F47_DATA/name (default ../../data/f4_7/search) and $F47_OUT/name (default build), relative to verify/f4_7;
//   * thread counts read from env JOBS (default as in the original, 4).

#include <cstdlib>
#include <string>
inline std::string pkg_in(const char* n){ const char* e=std::getenv("F47_DATA"); return std::string(e&&*e?e:"../../data/f4_7/search")+"/"+n; }
inline std::string pkg_out(const char* n){ const char* e=std::getenv("F47_OUT"); return std::string(e&&*e?e:"build")+"/"+n; }
inline int pkg_jobs(int def){ const char* e=std::getenv("JOBS"); int j=e?std::atoi(e):0; return j>0?j:def; }
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

struct SuppClass {
    string name;
    vector<uint32_t> S7, S8, S6d;
    vector<array<int, 15>> aut_group;
};

static vector<SuppClass> load_classes(const string& path) {
    ifstream in(path);
    vector<SuppClass> res;
    string line;
    while (getline(in, line)) {
        istringstream iss(line);
        string tag; iss >> tag;
        if (tag == "CLASS") {
            SuppClass sc; iss >> sc.name; res.push_back(std::move(sc));
        } else if (tag == "S7" || tag == "S8" || tag == "S6D") {
            int n; iss >> n; vector<uint32_t> v(n);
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
        vector<int> a, b, ta, tb;
        for (int j = 0; j < 15; ++j) if (j != v) { a.push_back(p7[v][j]); b.push_back(p6[v][j]); }
        sort(a.begin(), a.end()); sort(b.begin(), b.end());
        sig.insert(sig.end(), a.begin(), a.end()); sig.insert(sig.end(), b.begin(), b.end());
        for (int j = 0; j < 15; ++j) if (j != v)
            for (int l = j + 1; l < 15; ++l) if (l != v) { ta.push_back(t7[v][j][l]); tb.push_back(t6[v][j][l]); }
        sort(ta.begin(), ta.end()); sort(tb.begin(), tb.end());
        sig.insert(sig.end(), ta.begin(), ta.end()); sig.insert(sig.end(), tb.begin(), tb.end());
        return sig;
    };
    vector<vector<int>> sig(15), cands(15);
    for (int i = 0; i < 15; ++i) sig[i] = vtx_sig(i);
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
                for (int b = a + 1; b < u; ++b)
                    if (t7[u][a][b] != t7[v][p[a]][p[b]] || t6[u][a][b] != t6[v][p[a]][p[b]]) { ok = false; break; }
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
    array<int, 15> r{};
    for (int i = 0; i < 15; ++i) r[i] = f[g[i]];
    return r;
}
static array<int, 15> invert_perm(const array<int, 15>& p) {
    array<int, 15> inv{};
    for (int i = 0; i < 15; ++i) inv[p[i]] = i;
    return inv;
}

static bool is_mi(const SuppClass& A, const SuppClass& B, const array<int, 15>& p) {
    vector<uint32_t> B7(B.S7.size()), B8(B.S8.size());
    for (size_t i = 0; i < B.S7.size(); ++i) B7[i] = apply_perm_mask(B.S7[i], p);
    for (size_t i = 0; i < B.S8.size(); ++i) B8[i] = apply_perm_mask(B.S8[i], p);
    for (uint32_t a : A.S7) {
        for (uint32_t b : B7) if ((a & b) == 0) return false;
        for (uint32_t b : B8) if ((a & b) == 0) return false;
    }
    for (uint32_t a : A.S8)
        for (uint32_t b : B7) if ((a & b) == 0) return false;
    return true;
}

int main() {
    auto classes = load_classes(pkg_in("classes_15_7_7.txt"));
    for (auto& C : classes) C.aut_group = compute_aut_group(C);

    // Load mi_pair_orbits_15_7_7.txt
    ifstream in(pkg_in("mi_pair_orbits_15_7_7.txt"));
    map<pair<int, int>, vector<array<int, 15>>> reps_by_pair;
    map<pair<int, int>, uint64_t> expected_total;
    string tag;
    while (in >> tag) {
        if (tag == "PAIR") {
            int ia, ib; size_t cnt; uint64_t tot;
            in >> ia >> ib >> cnt >> tot;
            expected_total[{ia, ib}] = tot;
            for (size_t k = 0; k < cnt; ++k) {
                array<int, 15> p{};
                for (int i = 0; i < 15; ++i) in >> p[i];
                reps_by_pair[{ia, ib}].push_back(p);
            }
        }
    }

    cout << "=== EXACT 3-MODE SUPPORT-INTERSECTION ANALYSIS ACROSS ALL [15, 7, >=7]_4 CODES ===\n";
    for (int ci : {0, 1}) {
        const auto& C = classes[ci];
        const auto& reps = reps_by_pair[{ci, ci}];
        // Expand double-coset reps (including inverses) to ALL MI permutations in S_15!
        set<array<int, 15>> all_mi_perms;
        for (const auto& rep : reps) {
            auto expand = [&](const array<int, 15>& base) {
                for (const auto& g : C.aut_group)
                    for (const auto& h : C.aut_group)
                        all_mi_perms.insert(compose(g, compose(base, h)));
            };
            expand(rep);
            expand(invert_perm(rep));
        }
        cout << "\nClass M_" << ci << ":\n";
        cout << "  Double-coset reps loaded: " << reps.size() << "\n";
        cout << "  Expanded full MI set |X| in S_15: " << all_mi_perms.size()
             << " (expected from enum: " << expected_total[{ci, ci}] << ")"
             << (all_mi_perms.size() == expected_total[{ci, ci}] ? " [EXACT MATCH.]" : " [MISMATCH.]") << "\n";

        // Verify every perm in all_mi_perms is genuinely MI.
        int bad = 0;
        for (const auto& p : all_mi_perms) if (!is_mi(C, C, p)) bad++;
        cout << "  Independent MI check on all " << all_mi_perms.size() << " perms: failures = " << bad << "\n";

        // Print each orbit rep and its exact orbit size in S_15 (and coset count mod Aut(C)).
        for (size_t ri = 0; ri < reps.size(); ++ri) {
            set<array<int, 15>> orb_dir, orb_unord;
            for (const auto& g : C.aut_group)
                for (const auto& h : C.aut_group) {
                    auto p1 = compose(g, compose(reps[ri], h));
                    orb_dir.insert(p1);
                    orb_unord.insert(p1);
                    orb_unord.insert(compose(g, compose(invert_perm(reps[ri]), h)));
                }
            cout << "  Orbit #" << ri << ": dir_size=" << orb_dir.size()
                 << ", unord_size=" << orb_unord.size()
                 << ", self-inverse? " << (orb_dir.size() == orb_unord.size() ? "YES" : "NO")
                 << ", rep=[";
            for (int i = 0; i < 15; ++i) cout << reps[ri][i] << (i < 14 ? "," : "]\n");
        }

        // NOW CHECK 3-MODE MI TRIPLES: (C, pi2(C), pi3(C)).
        // Fix pi2 in {rep, rep^{-1}} for each orbit rep (actually checking ALL p2 in reps suffices since Aut(C) + transpose covers all.)
        // Wait: to be 100% thorough, check EVERY p2 in {rep, rep^{-1}} against ALL p3 in all_mi_perms.
        // (p2(C), p3(C)) is MI iff (p2^{-1} o p3) is in all_mi_perms.
        uint64_t triples_from_reps = 0;
        for (size_t ri = 0; ri < reps.size(); ++ri) {
            auto check_p2 = [&](const array<int, 15>& p2, const string& label) {
                auto p2_inv = invert_perm(p2);
                int hits = 0;
                vector<array<int, 15>> p3_hits;
                for (const auto& p3 : all_mi_perms) {
                    if (all_mi_perms.count(compose(p2_inv, p3))) {
                        hits++;
                        if (p3_hits.size() < 3) p3_hits.push_back(p3);
                    }
                }
                cout << "  3-mode check for Orbit #" << ri << " (" << label << "): valid p3 in S_15 = " << hits << "\n";
                triples_from_reps += static_cast<uint64_t>(hits);
            };
            check_p2(reps[ri], "p2");
            check_p2(invert_perm(reps[ri]), "p2^-1");
        }
        cout << "  >>> TOTAL 3-MODE MI TRIPLES FOR M_" << ci << " = " << triples_from_reps << " <<<\n";
    }
    return 0;
}
