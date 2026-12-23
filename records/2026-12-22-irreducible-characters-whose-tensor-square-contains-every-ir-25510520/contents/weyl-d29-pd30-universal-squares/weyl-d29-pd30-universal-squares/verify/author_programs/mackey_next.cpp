// Standalone zero-float C++17 dual-prime exact coupled-Mackey verifier (the author's program; not relied on in the paper).
// Computes M_j(alpha, beta; gamma, delta) * (a-j)!*(b-j)!*(j!)^2 modulo two independent
// primes P1 = 10^9 + 7 and P2 = 10^9 + 9. Because M_j >= 0 is an exact integer multiplicity
// and gcd(denom, P_i) = 1 for all n <= 30, a nonzero residue mod P1 or P2 is a rigorous
// proof that M_j >= 1.
#ifdef NDEBUG
#error "mackey_cpp.cpp refuses to compile with -DNDEBUG (checks must stay active)"
#endif
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128_t;
using Part = std::vector<int>;

static constexpr i64 P1 = 1000000007LL;
static constexpr i64 P2 = 1000000009LL;

static void require(bool cond, const char* msg) {
    if (!cond) {
        std::cerr << "CHECK FAILED: " << msg << "\n";
        std::exit(1);
    }
}

static inline i64 mod_norm(i64 x, i64 P) {
    x %= P;
    return x < 0 ? x + P : x;
}

static inline i64 mod_mul(i64 a, i64 b, i64 P) {
    return (i64)((i128)a * b % P);
}

static void gen_parts_rec(int n, int max_p, Part& cur, std::vector<Part>& out) {
    if (n == 0) {
        out.push_back(cur);
        return;
    }
    for (int f = std::min(n, max_p); f >= 1; --f) {
        cur.push_back(f);
        gen_parts_rec(n - f, f, cur, out);
        cur.pop_back();
    }
}

static std::vector<Part> get_partitions(int n) {
    std::vector<Part> out;
    Part cur;
    gen_parts_rec(n, n, cur, out);
    return out;
}

static std::map<std::pair<Part, Part>, i64> mn_cache;

static i64 chi_sn(const Part& lam, const Part& mu) {
    if (lam.empty() && mu.empty()) return 1;
    if (lam.empty() || mu.empty()) return 0;
    auto key = std::make_pair(lam, mu);
    auto it = mn_cache.find(key);
    if (it != mn_cache.end()) return it->second;

    int k = mu[0];
    Part rest(mu.begin() + 1, mu.end());
    int m = (int)lam.size();
    std::vector<int> betas(m);
    for (int i = 0; i < m; ++i) betas[i] = lam[i] + (m - 1 - i);

    i64 total = 0;
    for (int idx = 0; idx < m; ++idx) {
        int b = betas[idx];
        int nb = b - k;
        if (nb < 0) continue;
        bool clash = false;
        int leg = 0;
        for (int j = 0; j < m; ++j) {
            if (betas[j] == nb) {
                clash = true;
                break;
            }
            if (nb < betas[j] && betas[j] < b) ++leg;
        }
        if (clash) continue;
        std::vector<int> nbetas = betas;
        nbetas[idx] = nb;
        std::sort(nbetas.begin(), nbetas.end(), std::greater<int>());
        Part nshape;
        nshape.reserve(m);
        for (int j = 0; j < m; ++j) {
            int val = nbetas[j] - (m - 1 - j);
            if (val > 0) nshape.push_back(val);
        }
        i64 v = chi_sn(nshape, rest);
        if (v != 0) total += (leg & 1) ? -v : v;
    }
    mn_cache[key] = total;
    return total;
}

struct SnTable {
    int n = 0;
    std::vector<Part> parts;
    std::map<Part, int> idx;
    std::vector<i64> cs1, cs2;  // class sizes mod P1, P2
    std::vector<std::vector<i64>> tbl1, tbl2;
};

static std::map<int, SnTable> sn_cache;

static const SnTable& get_sn_table(int n) {
    auto it = sn_cache.find(n);
    if (it != sn_cache.end()) return it->second;
    SnTable T;
    T.n = n;
    T.parts = get_partitions(n);
    int k = (int)T.parts.size();
    for (int i = 0; i < k; ++i) T.idx[T.parts[i]] = i;
    // Compute class size n! / z(mu) using exact prime factorization or i128 (n <= 15 -> 15! = 1.3e12 fits in i64!)
    // For n > 15 we only need tbl1, tbl2 (never csizes for S_{n-2j} or S_{2j}!)
    T.cs1.assign(k, 0);
    T.cs2.assign(k, 0);
    if (n <= 20) {
        i128 fn = 1;
        for (int i = 2; i <= n; ++i) fn *= i;
        for (int c = 0; c < k; ++c) {
            i128 z = 1;
            const Part& mu = T.parts[c];
            size_t i = 0;
            while (i < mu.size()) {
                size_t j = i;
                while (j < mu.size() && mu[j] == mu[i]) ++j;
                int val = mu[i];
                int mult = (int)(j - i);
                for (int t = 0; t < mult; ++t) z *= val;
                for (int t = 2; t <= mult; ++t) z *= t;
                i = j;
            }
            require(fn % z == 0, "factorial not divisible by z(mu)");
            i128 cs = fn / z;
            T.cs1[c] = (i64)(cs % P1);
            T.cs2[c] = (i64)(cs % P2);
        }
    }
    T.tbl1.assign(k, std::vector<i64>(k, 0));
    T.tbl2.assign(k, std::vector<i64>(k, 0));
    for (int i = 0; i < k; ++i) {
        for (int c = 0; c < k; ++c) {
            i64 v = chi_sn(T.parts[i], T.parts[c]);
            T.tbl1[i][c] = mod_norm(v, P1);
            T.tbl2[i][c] = mod_norm(v, P2);
        }
    }
    return sn_cache.emplace(n, std::move(T)).first->second;
}

static void verify_sn_orthogonality_mod(int max_n) {
    require(max_n <= 20, "max_n exceeds class-size table limit");
    for (int n = 1; n <= max_n; ++n) {
        const SnTable& T = get_sn_table(n);
        int k = (int)T.parts.size();
        i128 fn = 1;
        for (int i = 2; i <= n; ++i) fn *= i;
        i64 f1 = (i64)(fn % P1);
        i64 f2 = (i64)(fn % P2);
        i64 sum_cs1 = 0, sum_cs2 = 0;
        for (int c = 0; c < k; ++c) {
            sum_cs1 = (sum_cs1 + T.cs1[c]) % P1;
            sum_cs2 = (sum_cs2 + T.cs2[c]) % P2;
        }
        require(sum_cs1 == f1 && sum_cs2 == f2, "S_n class sizes sum mismatch");
        for (int i = 0; i < k; ++i) {
            for (int j = i; j < k; ++j) {
                i128 s1 = 0, s2 = 0;
                for (int c = 0; c < k; ++c) {
                    s1 += (i128)T.cs1[c] * mod_mul(T.tbl1[i][c], T.tbl1[j][c], P1);
                    s2 += (i128)T.cs2[c] * mod_mul(T.tbl2[i][c], T.tbl2[j][c], P2);
                }
                i64 exp1 = (i == j) ? f1 : 0;
                i64 exp2 = (i == j) ? f2 : 0;
                require((i64)(s1 % P1) == exp1 && (i64)(s2 % P2) == exp2, "S_n row orthogonality failed");
            }
        }
        for (int c1 = 0; c1 < k; ++c1) {
            for (int c2 = c1; c2 < k; ++c2) {
                i128 s1 = 0, s2 = 0;
                for (int i = 0; i < k; ++i) {
                    s1 += (i128)T.tbl1[i][c1] * T.tbl1[i][c2];
                    s2 += (i128)T.tbl2[i][c1] * T.tbl2[i][c2];
                }
                if (c1 == c2) {
                    require(mod_mul((i64)(s1 % P1), T.cs1[c1], P1) == f1 &&
                            mod_mul((i64)(s2 % P2), T.cs2[c1], P2) == f2,
                            "S_n column norm failed");
                } else {
                    require((i64)(s1 % P1) == 0 && (i64)(s2 % P2) == 0,
                            "S_n column orthogonality failed");
                }
            }
        }
    }
}

static Part merge_parts(const Part& a, const Part& b) {
    Part res;
    res.reserve(a.size() + b.size());
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] >= b[j]) res.push_back(a[i++]);
        else res.push_back(b[j++]);
    }
    while (i < a.size()) res.push_back(a[i++]);
    while (j < b.size()) res.push_back(b[j++]);
    return res;
}

static int sum_part(const Part& p) {
    return std::accumulate(p.begin(), p.end(), 0);
}

struct CheckResult {
    i64 total_pairs = 0;
    i64 zero_both = 0;
    i64 zero_p1_only = 0;
    i64 checksum1 = 0;
    i64 checksum2 = 0;
};

static CheckResult check_coupled_mackey(const Part& alpha, const Part& beta, int max_j) {
    int a = sum_part(alpha);
    int b = sum_part(beta);
    require(a >= 0 && b >= 0 && a <= 20 && b <= 20, "alpha/beta size exceeds class-size table bound 20");
    require(max_j >= 0 && max_j <= std::min(a, b), "max_j out of range");
    int n = a + b;
    CheckResult res;
    for (int j = 0; j <= max_j; ++j) {
        const SnTable& T0 = get_sn_table(a - j);
        const SnTable& T3 = get_sn_table(b - j);
        const SnTable& T1 = get_sn_table(j);
        const SnTable& Tg = get_sn_table(n - 2 * j);
        const SnTable& Td = get_sn_table(2 * j);
        int n0 = (int)T0.parts.size();
        int n1 = (int)T1.parts.size();
        int n3 = (int)T3.parts.size();
        int ng = (int)Tg.parts.size();
        int nd = (int)Td.parts.size();
        res.total_pairs += (i64)ng * nd;

        std::vector<std::vector<i64>> A1(n0, std::vector<i64>(n1, 0)), A2(n0, std::vector<i64>(n1, 0));
        std::vector<std::vector<i64>> B1(n3, std::vector<i64>(n1, 0)), B2(n3, std::vector<i64>(n1, 0));
        for (int c0 = 0; c0 < n0; ++c0) {
            for (int c1 = 0; c1 < n1; ++c1) {
                i64 v = chi_sn(alpha, merge_parts(T0.parts[c0], T1.parts[c1]));
                A1[c0][c1] = mod_norm(v, P1);
                A2[c0][c1] = mod_norm(v, P2);
            }
        }
        for (int c3 = 0; c3 < n3; ++c3) {
            for (int c1 = 0; c1 < n1; ++c1) {
                i64 v = chi_sn(beta, merge_parts(T3.parts[c3], T1.parts[c1]));
                B1[c3][c1] = mod_norm(v, P1);
                B2[c3][c1] = mod_norm(v, P2);
            }
        }

        struct Pair03 { int c0, c3; i64 w1, w2; };
        std::vector<std::vector<Pair03>> by_mu_g(ng);
        for (int c0 = 0; c0 < n0; ++c0) {
            for (int c3 = 0; c3 < n3; ++c3) {
                int mu_i = Tg.idx.at(merge_parts(T0.parts[c0], T3.parts[c3]));
                by_mu_g[mu_i].push_back({c0, c3, mod_mul(T0.cs1[c0], T3.cs1[c3], P1), mod_mul(T0.cs2[c0], T3.cs2[c3], P2)});
            }
        }
        struct Pair12 { int c1, c2; i64 w1, w2; };
        std::vector<std::vector<Pair12>> by_nu_d(nd);
        for (int c1 = 0; c1 < n1; ++c1) {
            for (int c2 = 0; c2 < n1; ++c2) {
                int nu_i = Td.idx.at(merge_parts(T1.parts[c1], T1.parts[c2]));
                by_nu_d[nu_i].push_back({c1, c2, mod_mul(T1.cs1[c1], T1.cs1[c2], P1), mod_mul(T1.cs2[c1], T1.cs2[c2], P2)});
            }
        }

        // Build sparse F1[nu_i], F2[nu_i] indexed by mu_i
        std::vector<std::vector<std::pair<int, i64>>> F1(nd), F2(nd);
        std::vector<int> active_nu;
        std::vector<i64> av1(n0), av2(n0), bv1(n3), bv2(n3);
        std::vector<i64> col1(ng), col2(ng);
        for (int nu_i = 0; nu_i < nd; ++nu_i) {
            std::fill(col1.begin(), col1.end(), 0);
            std::fill(col2.begin(), col2.end(), 0);
            bool any_col = false;
            for (const auto& pr : by_nu_d[nu_i]) {
                bool any_a = false, any_b = false;
                for (int c0 = 0; c0 < n0; ++c0) {
                    av1[c0] = mod_mul(A1[c0][pr.c1], A1[c0][pr.c2], P1);
                    av2[c0] = mod_mul(A2[c0][pr.c1], A2[c0][pr.c2], P2);
                    if (av1[c0] || av2[c0]) any_a = true;
                }
                if (!any_a) continue;
                for (int c3 = 0; c3 < n3; ++c3) {
                    bv1[c3] = mod_mul(B1[c3][pr.c1], B1[c3][pr.c2], P1);
                    bv2[c3] = mod_mul(B2[c3][pr.c1], B2[c3][pr.c2], P2);
                    if (bv1[c3] || bv2[c3]) any_b = true;
                }
                if (!any_b) continue;
                for (int mu_i = 0; mu_i < ng; ++mu_i) {
                    i128 s1 = 0, s2 = 0;
                    for (const auto& q : by_mu_g[mu_i]) {
                        if (av1[q.c0] && bv1[q.c3]) s1 += (i128)q.w1 * mod_mul(av1[q.c0], bv1[q.c3], P1);
                        if (av2[q.c0] && bv2[q.c3]) s2 += (i128)q.w2 * mod_mul(av2[q.c0], bv2[q.c3], P2);
                    }
                    if (s1) {
                        col1[mu_i] = (col1[mu_i] + mod_mul(pr.w1, (i64)(s1 % P1), P1)) % P1;
                        any_col = true;
                    }
                    if (s2) {
                        col2[mu_i] = (col2[mu_i] + mod_mul(pr.w2, (i64)(s2 % P2), P2)) % P2;
                        any_col = true;
                    }
                }
            }
            if (any_col) {
                active_nu.push_back(nu_i);
                for (int mu_i = 0; mu_i < ng; ++mu_i) {
                    if (col1[mu_i]) F1[nu_i].push_back({mu_i, col1[mu_i]});
                    if (col2[mu_i]) F2[nu_i].push_back({mu_i, col2[mu_i]});
                }
            }
        }

        std::vector<std::pair<int, i64>> h1, h2;
        h1.reserve(active_nu.size());
        h2.reserve(active_nu.size());
        for (int g = 0; g < ng; ++g) {
            h1.clear();
            h2.clear();
            const auto& tg1 = Tg.tbl1[g];
            const auto& tg2 = Tg.tbl2[g];
            for (int nu_i : active_nu) {
                i128 s1 = 0, s2 = 0;
                for (const auto& kv : F1[nu_i]) s1 += (i128)tg1[kv.first] * kv.second;
                for (const auto& kv : F2[nu_i]) s2 += (i128)tg2[kv.first] * kv.second;
                i64 v1 = (i64)(s1 % P1);
                i64 v2 = (i64)(s2 % P2);
                if (v1) h1.push_back({nu_i, v1});
                if (v2) h2.push_back({nu_i, v2});
            }
            for (int d = 0; d < nd; ++d) {
                const auto& td1 = Td.tbl1[d];
                const auto& td2 = Td.tbl2[d];
                i128 v1 = 0, v2 = 0;
                for (const auto& kv : h1) v1 += (i128)kv.second * td1[kv.first];
                for (const auto& kv : h2) v2 += (i128)kv.second * td2[kv.first];
                i64 r1 = (i64)(v1 % P1);
                i64 r2 = (i64)(v2 % P2);
                res.checksum1 = (res.checksum1 + r1) % P1;
                res.checksum2 = (res.checksum2 + r2) % P2;
                if (r1 == 0 && r2 == 0) ++res.zero_both;
                else if (r1 == 0) ++res.zero_p1_only;
            }
        }
    }
    return res;
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_sn_orthogonality_mod(7);
    struct Case {
        std::string name;
        Part alpha, beta;
        int max_j;
        bool expect_pass;
    };
    std::vector<Case> cases;
    // control cases from the earlier paper's archive
    cases.push_back({"D_13_fail", {3, 2, 1}, {4, 1, 1, 1}, 6, false});
    cases.push_back({"PD_26", {5, 3, 2, 1, 1}, {5, 4, 2, 2, 1}, 6, true});
    cases.push_back({"D_27", {7, 1, 1, 1, 1, 1, 1}, {7, 2, 1, 1, 1, 1, 1}, 13, true});
    // the new cases; expect_pass is what is being tested, failures are reported not asserted
    if (getenv("NEXT")) {
        std::string w = getenv("NEXT");
        if (w == "D29a") cases = {{"D_29a(11,3)", {6, 3, 2, 1, 1, 1}, {6, 3, 3, 1, 1, 1}, 14, true}};
        if (w == "D29b") cases = {{"D_29b(9,5)", {5, 4, 2, 2, 1}, {5, 4, 3, 2, 1}, 14, true}};
        if (w == "PD30a") cases = {{"PD_30a", {5, 4, 2, 2, 1}, {6, 4, 2, 2, 1, 1}, 7, true}};
        if (w == "PD30b") cases = {{"PD_30b", {5, 4, 2, 2, 1}, {5, 5, 2, 2, 2}, 7, true}};
        if (w == "D31a") cases = {{"D_31a(15)", {8, 1, 1, 1, 1, 1, 1, 1}, {8, 2, 1, 1, 1, 1, 1, 1}, 15, true}};
        if (w == "D31b") cases = {{"D_31b(7,5,3)", {4, 4, 4, 3}, {4, 4, 4, 4}, 15, true}};
        if (w == "PD30c") cases = {{"PD_30c", {6, 3, 2, 1, 1, 1}, {6, 4, 2, 2, 1, 1}, 7, true}};
        // regression case for the failure path: the D_13 control pair run as if it should pass
        if (w == "D13x") cases = {{"D_13x", {3, 2, 1}, {4, 1, 1, 1}, 6, true}};
        require(cases.size() == 1 && cases[0].expect_pass, "unknown NEXT value");
    }
    bool any_fail = false;
    for (const auto& c : cases) {
        auto ct0 = std::chrono::steady_clock::now();
        CheckResult r = check_coupled_mackey(c.alpha, c.beta, c.max_j);
        auto ct1 = std::chrono::steady_clock::now();
        auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(ct1 - ct0).count();
        std::cout << c.name << ": pairs=" << r.total_pairs
                  << " zero_both=" << r.zero_both
                  << " zero_p1_only=" << r.zero_p1_only
                  << " chk1=" << r.checksum1
                  << " chk2=" << r.checksum2
                  << " (" << ms << " ms)\n";
        if (c.expect_pass) {
            if (r.zero_both != 0) { std::cout << "RESULT " << c.name << " FAILS: " << r.zero_both << " target(s) with multiplicity 0 mod both primes\n"; any_fail = true; continue; }
            std::cout << "RESULT " << c.name << " PASSES: every target has a nonzero residue\n";
        } else {
            require(r.zero_both > 0, "expected zero_both > 0 for failing case");
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    auto tot_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
    if (any_fail) { std::cout << "SOME CASES FAILED in " << tot_ms << " ms.\n"; return 1; }
    std::cout << "ALL C++17 DUAL-PRIME CHECKS PASSED in " << tot_ms << " ms.\n";
    return 0;
}
