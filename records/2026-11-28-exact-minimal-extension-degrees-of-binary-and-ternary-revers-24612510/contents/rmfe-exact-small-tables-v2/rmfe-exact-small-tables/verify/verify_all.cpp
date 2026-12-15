// Clean-room independent RMFE verifier (C++20) for X-14 campaign.
// Zero shared code with campaign searchers or Python verifier.
//
// Features:
// - Arbitrary prime base field F_q (q = 2, 3, 5, ...)
// - Arbitrary extension degree m (vector-of-int polynomial arithmetic)
// - Symmetric (phi_1 = phi_2) and asymmetric/bilinear (phi_1 != phi_2) RMFEs
// - Rabin irreducibility test of modulus polynomial f(x)
// - Exact F_q RREF linear solver for psi: F_q^m -> F_q^k
// - Exact basis check + exhaustive q^(2k)-pair check when q^(2k) <= 65536
// - Alternate irreducible polynomial isomorphism (Cantor-Zassenhaus over K[X])
// - Tamper-rejection test suite
// - Built-in lightweight JSON witness loader (--json <file>)

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace rmfe_clean {

using Poly = std::vector<int>; // coeffs low-to-high over F_q

inline int mod_q(long long x, int q) {
    int r = static_cast<int>(x % q);
    return r < 0 ? r + q : r;
}

int pow_mod_int(long long a, long long e, int q) {
    long long r = 1;
    a = mod_q(a, q);
    while (e > 0) {
        if (e & 1) r = (r * a) % q;
        a = (a * a) % q;
        e >>= 1;
    }
    return static_cast<int>(r);
}

int inv_mod_q(int a, int q) {
    a = mod_q(a, q);
    if (a == 0) throw std::runtime_error("Zero inverse in F_q");
    return pow_mod_int(a, q - 2, q);
}

bool is_prime(int q) {
    if (q < 2) return false;
    for (int d = 2; 1LL * d * d <= q; ++d) {
        if (q % d == 0) return false;
    }
    return true;
}

Poly trim(Poly p, int q) {
    for (int &c : p) c = mod_q(c, q);
    while (!p.empty() && p.back() == 0) p.pop_back();
    return p;
}

Poly p_add(const Poly &a, const Poly &b, int q) {
    size_t n = std::max(a.size(), b.size());
    Poly r(n, 0);
    for (size_t i = 0; i < n; ++i) {
        int va = i < a.size() ? a[i] : 0;
        int vb = i < b.size() ? b[i] : 0;
        r[i] = mod_q(va + vb, q);
    }
    return trim(std::move(r), q);
}

Poly p_sub(const Poly &a, const Poly &b, int q) {
    size_t n = std::max(a.size(), b.size());
    Poly r(n, 0);
    for (size_t i = 0; i < n; ++i) {
        int va = i < a.size() ? a[i] : 0;
        int vb = i < b.size() ? b[i] : 0;
        r[i] = mod_q(va - vb, q);
    }
    return trim(std::move(r), q);
}

Poly p_mul(const Poly &a, const Poly &b, int q) {
    if (a.empty() || b.empty()) return {};
    Poly r(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] == 0) continue;
        for (size_t j = 0; j < b.size(); ++j) {
            r[i + j] = mod_q(r[i + j] + 1LL * a[i] * b[j], q);
        }
    }
    return trim(std::move(r), q);
}

std::pair<Poly, Poly> p_divmod(Poly a, Poly b, int q) {
    a = trim(std::move(a), q);
    b = trim(std::move(b), q);
    if (b.empty()) throw std::runtime_error("Polynomial division by zero");
    int db = static_cast<int>(b.size()) - 1;
    int inv_lc = inv_mod_q(b.back(), q);
    Poly rem = a;
    Poly quot(a.size() >= b.size() ? a.size() - b.size() + 1 : 0, 0);
    while (!rem.empty() && static_cast<int>(rem.size()) - 1 >= db) {
        int dd = (static_cast<int>(rem.size()) - 1) - db;
        int coeff = mod_q(1LL * rem.back() * inv_lc, q);
        quot[dd] = coeff;
        for (int i = 0; i <= db; ++i) {
            rem[dd + i] = mod_q(rem[dd + i] - 1LL * coeff * b[i], q);
        }
        rem = trim(std::move(rem), q);
    }
    return {trim(std::move(quot), q), rem};
}

Poly p_mod(const Poly &a, const Poly &f, int q) {
    return p_divmod(a, f, q).second;
}

Poly p_mul_mod(const Poly &a, const Poly &b, const Poly &f, int q) {
    return p_mod(p_mul(a, b, q), f, q);
}

Poly p_pow_mod(Poly base, uint64_t exp, const Poly &f, int q) {
    Poly res = {1};
    base = p_mod(base, f, q);
    while (exp > 0) {
        if (exp & 1ULL) res = p_mul_mod(res, base, f, q);
        base = p_mul_mod(base, base, f, q);
        exp >>= 1ULL;
    }
    return res;
}

Poly p_gcd(Poly a, Poly b, int q) {
    a = trim(std::move(a), q);
    b = trim(std::move(b), q);
    while (!b.empty()) {
        Poly r = p_divmod(a, b, q).second;
        a = std::move(b);
        b = std::move(r);
    }
    if (!a.empty()) {
        int inv_lc = inv_mod_q(a.back(), q);
        for (int &c : a) c = mod_q(1LL * c * inv_lc, q);
    }
    return a;
}

std::vector<int> prime_factors(int n) {
    std::vector<int> fs;
    int x = n;
    for (int d = 2; d * d <= x; ++d) {
        if (x % d == 0) {
            fs.push_back(d);
            while (x % d == 0) x /= d;
        }
    }
    if (x > 1) fs.push_back(x);
    return fs;
}

bool is_irreducible(Poly f, int q) {
    f = trim(std::move(f), q);
    int m = static_cast<int>(f.size()) - 1;
    if (m < 1) return false;
    if (m == 1) return true;
    Poly x_poly = {0, 1};
    Poly xp = x_poly;
    for (int i = 0; i < m; ++i) {
        xp = p_pow_mod(xp, static_cast<uint64_t>(q), f, q);
    }
    if (!p_sub(xp, x_poly, q).empty()) return false;
    for (int p : prime_factors(m)) {
        int steps = m / p;
        Poly xs = x_poly;
        for (int i = 0; i < steps; ++i) {
            xs = p_pow_mod(xs, static_cast<uint64_t>(q), f, q);
        }
        Poly g = p_gcd(p_sub(xs, x_poly, q), f, q);
        if (g.size() != 1) return false;
    }
    return true;
}

Poly int_to_poly(uint64_t val, int q) {
    Poly p;
    while (val > 0) {
        p.push_back(static_cast<int>(val % static_cast<uint64_t>(q)));
        val /= static_cast<uint64_t>(q);
    }
    return trim(std::move(p), q);
}

std::vector<int> pad_vec(const Poly &p, int m) {
    std::vector<int> v(m, 0);
    for (size_t i = 0; i < p.size() && static_cast<int>(i) < m; ++i) v[i] = p[i];
    return v;
}

// ---------------------------------------------------------------------------
// Field isomorphism via Cantor-Zassenhaus over K[X], K = F_q[y]/(g(y))
// ---------------------------------------------------------------------------

Poly find_alt_irreducible(const Poly &f, int q) {
    Poly fm = trim(f, q);
    int inv_lc = inv_mod_q(fm.back(), q);
    for (int &c : fm) c = mod_q(1LL * c * inv_lc, q);
    int m = static_cast<int>(fm.size()) - 1;

    // Try sparse trinomials first, in reverse index order from Python for diversity
    for (int c0 = q - 1; c0 >= 1; --c0) {
        for (int i = m - 1; i >= 1; --i) {
            for (int ci = q - 1; ci >= 1; --ci) {
                Poly cand(m + 1, 0);
                cand[m] = 1;
                cand[i] = ci;
                cand[0] = c0;
                if (cand != fm && is_irreducible(cand, q)) return cand;
            }
        }
    }
    std::mt19937_64 rng(9001ULL + 131ULL * m + q);
    for (int attempt = 0; attempt < 20000; ++attempt) {
        Poly cand(m + 1, 0);
        cand[m] = 1;
        for (int i = 0; i < m; ++i) cand[i] = static_cast<int>(rng() % q);
        if (cand[0] == 0) cand[0] = 1 + static_cast<int>(rng() % (q - 1));
        if (cand != fm && is_irreducible(cand, q)) return cand;
    }
    throw std::runtime_error("Failed to find alternate irreducible polynomial");
}

Poly K_inv(const Poly &a, const Poly &g, int q) {
    Poly r0 = trim(g, q), r1 = trim(a, q);
    Poly t0 = {}, t1 = {1};
    while (!r1.empty()) {
        auto [qu, r2] = p_divmod(r0, r1, q);
        r0 = std::move(r1);
        r1 = std::move(r2);
        Poly t2 = p_sub(t0, p_mul(qu, t1, q), q);
        t0 = std::move(t1);
        t1 = std::move(t2);
    }
    if (r0.size() != 1) throw std::runtime_error("Not invertible in K");
    int inv_c = inv_mod_q(r0[0], q);
    for (int &c : t0) c = mod_q(1LL * c * inv_c, q);
    return p_mod(t0, g, q);
}

using KXPoly = std::vector<Poly>;

KXPoly kx_trim(KXPoly P) {
    while (!P.empty() && P.back().empty()) P.pop_back();
    return P;
}

KXPoly kx_add(const KXPoly &A, const KXPoly &B, int q) {
    size_t n = std::max(A.size(), B.size());
    KXPoly R(n);
    for (size_t i = 0; i < n; ++i) {
        R[i] = p_add(i < A.size() ? A[i] : Poly{}, i < B.size() ? B[i] : Poly{}, q);
    }
    return kx_trim(std::move(R));
}

KXPoly kx_sub(const KXPoly &A, const KXPoly &B, int q) {
    size_t n = std::max(A.size(), B.size());
    KXPoly R(n);
    for (size_t i = 0; i < n; ++i) {
        R[i] = p_sub(i < A.size() ? A[i] : Poly{}, i < B.size() ? B[i] : Poly{}, q);
    }
    return kx_trim(std::move(R));
}

KXPoly kx_mul(const KXPoly &A, const KXPoly &B, const Poly &g, int q) {
    if (A.empty() || B.empty()) return {};
    KXPoly R(A.size() + B.size() - 1);
    for (size_t i = 0; i < A.size(); ++i) {
        if (A[i].empty()) continue;
        for (size_t j = 0; j < B.size(); ++j) {
            if (B[j].empty()) continue;
            R[i + j] = p_add(R[i + j], p_mul_mod(A[i], B[j], g, q), q);
        }
    }
    return kx_trim(std::move(R));
}

std::pair<KXPoly, KXPoly> kx_divmod(KXPoly A, KXPoly B, const Poly &g, int q) {
    A = kx_trim(std::move(A));
    B = kx_trim(std::move(B));
    int db = static_cast<int>(B.size()) - 1;
    Poly inv_lc = K_inv(B.back(), g, q);
    KXPoly rem = A;
    KXPoly quot(A.size() >= B.size() ? A.size() - B.size() + 1 : 0);
    while (!rem.empty() && static_cast<int>(rem.size()) - 1 >= db) {
        int dd = (static_cast<int>(rem.size()) - 1) - db;
        Poly coeff = p_mul_mod(rem.back(), inv_lc, g, q);
        quot[dd] = coeff;
        for (int i = 0; i <= db; ++i) {
            if (!B[i].empty()) {
                rem[dd + i] = p_sub(rem[dd + i], p_mul_mod(coeff, B[i], g, q), q);
            }
        }
        rem = kx_trim(std::move(rem));
    }
    return {kx_trim(std::move(quot)), rem};
}

KXPoly kx_mod(const KXPoly &A, const KXPoly &M, const Poly &g, int q) {
    return kx_divmod(A, M, g, q).second;
}

KXPoly kx_mul_mod(const KXPoly &A, const KXPoly &B, const KXPoly &M, const Poly &g, int q) {
    return kx_mod(kx_mul(A, B, g, q), M, g, q);
}

KXPoly kx_pow_mod(KXPoly base, uint64_t exp, const KXPoly &M, const Poly &g, int q) {
    KXPoly res = {{1}};
    base = kx_mod(base, M, g, q);
    while (exp > 0) {
        if (exp & 1ULL) res = kx_mul_mod(res, base, M, g, q);
        base = kx_mul_mod(base, base, M, g, q);
        exp >>= 1ULL;
    }
    return res;
}

// Compute base^((q^m - 1)/2) mod M for odd prime q using iterative q-th powers:
// (q^m - 1)/2 = ((q - 1)/2) * (1 + q + q^2 + ... + q^(m-1))
KXPoly kx_pow_half_qm_minus_1(KXPoly base, int q, int m, const KXPoly &M, const Poly &g) {
    KXPoly cur = kx_pow_mod(base, static_cast<uint64_t>((q - 1) / 2), M, g, q);
    KXPoly acc = {{1}};
    for (int i = 0; i < m; ++i) {
        acc = kx_mul_mod(acc, cur, M, g, q);
        if (i + 1 < m) {
            cur = kx_pow_mod(cur, static_cast<uint64_t>(q), M, g, q);
        }
    }
    return acc;
}

KXPoly kx_gcd(KXPoly A, KXPoly B, const Poly &g, int q) {
    A = kx_trim(std::move(A));
    B = kx_trim(std::move(B));
    while (!B.empty()) {
        KXPoly R = kx_divmod(A, B, g, q).second;
        A = std::move(B);
        B = std::move(R);
    }
    if (!A.empty()) {
        Poly inv_lc = K_inv(A.back(), g, q);
        for (Poly &c : A) {
            if (!c.empty()) c = p_mul_mod(c, inv_lc, g, q);
        }
    }
    return A;
}

Poly eval_in_K(const Poly &p, const Poly &alpha, const Poly &g, int q) {
    Poly res = {};
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i) {
        res = p_mul_mod(res, alpha, g, q);
        if (p[i] != 0) res = p_add(res, {p[i]}, q);
    }
    return res;
}

Poly find_root_in_K(const Poly &f, const Poly &g, int q) {
    int m = static_cast<int>(g.size()) - 1;
    KXPoly H;
    for (int c : f) H.push_back(c ? Poly{c} : Poly{});
    H = kx_trim(std::move(H));

    std::mt19937_64 rng(777ULL + 53ULL * m + q);
    while (static_cast<int>(H.size()) - 1 > 1) {
        Poly a(m, 0), b(m, 0);
        for (int i = 0; i < m; ++i) {
            a[i] = static_cast<int>(rng() % q);
            b[i] = static_cast<int>(rng() % q);
        }
        a = trim(std::move(a), q);
        if (a.empty()) a = {1};
        b = trim(std::move(b), q);
        KXPoly T = {b, a};

        KXPoly D;
        if (q == 2) {
            KXPoly cur = kx_mod(T, H, g, q);
            KXPoly tr = cur;
            for (int i = 0; i < m - 1; ++i) {
                cur = kx_mul_mod(cur, cur, H, g, q);
                tr = kx_add(tr, cur, q);
            }
            D = kx_gcd(H, tr, g, q);
        } else {
            KXPoly pw = kx_pow_half_qm_minus_1(T, q, m, H, g);
            D = kx_gcd(H, kx_sub(pw, {{1}}, q), g, q);
        }

        int degD = static_cast<int>(D.size()) - 1;
        int degH = static_cast<int>(H.size()) - 1;
        if (degD >= 1 && degD < degH) {
            KXPoly Q = kx_divmod(H, D, g, q).first;
            H = (D.size() <= Q.size()) ? std::move(D) : std::move(Q);
        }
    }

    Poly c0 = H.empty() ? Poly{} : H[0];
    Poly c1 = H[1];
    Poly neg_c0 = p_sub({}, c0, q);
    Poly alpha = p_mul_mod(neg_c0, K_inv(c1, g, q), g, q);
    if (!eval_in_K(f, alpha, g, q).empty()) {
        throw std::runtime_error("Isomorphism root verification failed");
    }
    return alpha;
}

// ---------------------------------------------------------------------------
// Exact F_q linear algebra: solve for psi: F_q^m -> F_q^k
// ---------------------------------------------------------------------------

struct VerifyResult {
    bool ok = false;
    bool irreducible = false;
    bool basis_ok = false;
    uint64_t exhaustive_pairs = 0;
    bool alt_poly_ok = false;
    std::string error;
};

bool solve_psi(
    int q, int m, const Poly &f,
    const std::vector<Poly> &u_polys,
    const std::vector<Poly> &v_polys,
    std::vector<std::vector<int>> &psi_out,
    std::string &err_out
) {
    int k = static_cast<int>(u_polys.size());
    if (static_cast<int>(v_polys.size()) != k) {
        err_out = "Mismatched u and v lengths";
        return false;
    }

    std::map<int, std::pair<std::vector<int>, std::vector<int>>> pivots;

    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            Poly prod = p_mul_mod(u_polys[i], v_polys[j], f, q);
            std::vector<int> vec = pad_vec(prod, m);
            std::vector<int> tgt(k, 0);
            if (i == j) tgt[i] = 1;

            for (auto &[col, pvt] : pivots) {
                int factor = vec[col];
                if (factor != 0) {
                    const auto &pv = pvt.first;
                    const auto &pt = pvt.second;
                    for (int c = col; c < m; ++c) {
                        vec[c] = mod_q(vec[c] - 1LL * factor * pv[c], q);
                    }
                    for (int c = 0; c < k; ++c) {
                        tgt[c] = mod_q(tgt[c] - 1LL * factor * pt[c], q);
                    }
                }
            }

            int pcol = -1;
            for (int c = 0; c < m; ++c) {
                if (vec[c] != 0) {
                    pcol = c;
                    break;
                }
            }
            if (pcol == -1) {
                for (int t : tgt) {
                    if (t != 0) {
                        err_out = "Inconsistent linear system at pair (" + std::to_string(i) + "," + std::to_string(j) + ")";
                        return false;
                    }
                }
            } else {
                int inv = inv_mod_q(vec[pcol], q);
                for (int &x : vec) x = mod_q(1LL * x * inv, q);
                for (int &x : tgt) x = mod_q(1LL * x * inv, q);
                pivots[pcol] = {std::move(vec), std::move(tgt)};
            }
        }
    }

    psi_out.assign(m, std::vector<int>(k, 0));
    for (auto it = pivots.rbegin(); it != pivots.rend(); ++it) {
        int col = it->first;
        const auto &pv = it->second.first;
        const auto &pt = it->second.second;
        std::vector<int> val = pt;
        for (int c = col + 1; c < m; ++c) {
            if (pv[c] != 0) {
                for (int t = 0; t < k; ++t) {
                    val[t] = mod_q(val[t] - 1LL * pv[c] * psi_out[c][t], q);
                }
            }
        }
        psi_out[col] = std::move(val);
    }
    return true;
}

std::vector<int> apply_psi(const std::vector<int> &vec, const std::vector<std::vector<int>> &psi, int q, int k) {
    std::vector<int> out(k, 0);
    for (size_t i = 0; i < vec.size(); ++i) {
        if (vec[i] == 0) continue;
        for (int j = 0; j < k; ++j) {
            out[j] = mod_q(out[j] + 1LL * vec[i] * psi[i][j], q);
        }
    }
    return out;
}

VerifyResult verify_witness(
    int q, int m, const Poly &f_raw,
    const std::vector<Poly> &u_raw,
    const std::optional<std::vector<Poly>> &v_raw_opt,
    bool check_alt_poly = true,
    uint64_t exhaustive_limit = 65536,
    const std::optional<std::vector<std::vector<int>>> &explicit_psi = std::nullopt
) {
    VerifyResult res;
    if (!is_prime(q)) {
        res.error = "Base field q is not prime";
        return res;
    }
    Poly f = trim(f_raw, q);
    if (static_cast<int>(f.size()) - 1 != m) {
        res.error = "Modulus degree != m";
        return res;
    }
    if (!is_irreducible(f, q)) {
        res.error = "Modulus polynomial is NOT irreducible";
        return res;
    }
    res.irreducible = true;

    int k = static_cast<int>(u_raw.size());
    std::vector<Poly> u_norm(k), v_norm(k);
    for (int i = 0; i < k; ++i) u_norm[i] = p_mod(trim(u_raw[i], q), f, q);
    bool symmetric = !v_raw_opt.has_value();
    if (symmetric) {
        v_norm = u_norm;
    } else {
        if (static_cast<int>(v_raw_opt->size()) != k) {
            res.error = "Mismatched u and v lengths";
            return res;
        }
        for (int i = 0; i < k; ++i) v_norm[i] = p_mod(trim((*v_raw_opt)[i], q), f, q);
    }

    std::vector<std::vector<int>> psi;
    if (explicit_psi.has_value()) {
        psi = *explicit_psi;
        if (static_cast<int>(psi.size()) != m) {
            res.error = "Explicit psi wrong row count";
            return res;
        }
    } else {
        if (!solve_psi(q, m, f, u_norm, v_norm, psi, res.error)) {
            return res;
        }
    }

    // 1. Exact basis check
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            auto prod = pad_vec(p_mul_mod(u_norm[i], v_norm[j], f, q), m);
            auto got = apply_psi(prod, psi, q, k);
            for (int t = 0; t < k; ++t) {
                int want = (i == j && t == i) ? 1 : 0;
                if (got[t] != want) {
                    res.error = "Basis check failed at (" + std::to_string(i) + "," + std::to_string(j) + ")";
                    return res;
                }
            }
        }
    }
    res.basis_ok = true;

    // 2. Exhaustive q^(2k)-pair check when feasible
    uint64_t n_vecs = 1;
    bool overflow = false;
    for (int i = 0; i < k; ++i) {
        if (n_vecs > exhaustive_limit) { overflow = true; break; }
        n_vecs *= static_cast<uint64_t>(q);
    }
    if (!overflow && n_vecs <= 256 && n_vecs * n_vecs <= exhaustive_limit) {
        std::vector<std::vector<int>> vecs(n_vecs, std::vector<int>(k, 0));
        std::vector<Poly> phi1(n_vecs), phi2(n_vecs);
        for (uint64_t idx = 0; idx < n_vecs; ++idx) {
            uint64_t tmp = idx;
            for (int i = 0; i < k; ++i) {
                int c = static_cast<int>(tmp % static_cast<uint64_t>(q));
                vecs[idx][i] = c;
                tmp /= static_cast<uint64_t>(q);
                if (c != 0) {
                    Poly s1 = u_norm[i], s2 = v_norm[i];
                    for (int &x : s1) x = mod_q(1LL * x * c, q);
                    for (int &x : s2) x = mod_q(1LL * x * c, q);
                    phi1[idx] = p_add(phi1[idx], s1, q);
                    phi2[idx] = p_add(phi2[idx], s2, q);
                }
            }
        }
        uint64_t checked = 0;
        for (uint64_t ix = 0; ix < n_vecs; ++ix) {
            uint64_t y_start = symmetric ? ix : 0;
            for (uint64_t iy = y_start; iy < n_vecs; ++iy) {
                auto prod = pad_vec(p_mul_mod(phi1[ix], phi2[iy], f, q), m);
                auto got = apply_psi(prod, psi, q, k);
                for (int t = 0; t < k; ++t) {
                    int want = mod_q(1LL * vecs[ix][t] * vecs[iy][t], q);
                    if (got[t] != want) {
                        res.error = "Exhaustive pair check failed";
                        return res;
                    }
                }
                checked += (!symmetric || ix == iy) ? 1 : 2;
            }
        }
        res.exhaustive_pairs = checked;
    }

    // 3. Alternate irreducible polynomial transfer
    if (check_alt_poly) {
        Poly g = find_alt_irreducible(f, q);
        Poly alpha = find_root_in_K(f, g, q);
        std::vector<Poly> u_alt(k);
        for (int i = 0; i < k; ++i) u_alt[i] = eval_in_K(u_norm[i], alpha, g, q);
        std::optional<std::vector<Poly>> v_alt = std::nullopt;
        if (!symmetric) {
            std::vector<Poly> va(k);
            for (int i = 0; i < k; ++i) va[i] = eval_in_K(v_norm[i], alpha, g, q);
            v_alt = std::move(va);
        }
        VerifyResult alt_res = verify_witness(q, m, g, u_alt, v_alt, false, exhaustive_limit);
        if (!alt_res.ok) {
            res.error = "Alt-poly check failed: " + alt_res.error;
            return res;
        }
        res.alt_poly_ok = true;
    }

    res.ok = true;
    return res;
}

// ---------------------------------------------------------------------------
// Minimal recursive-descent JSON parser (for --json <file>)
// ---------------------------------------------------------------------------

struct JVal {
    enum Type { Null, Bool, Int, Str, Arr, Obj } type = Null;
    bool b = false;
    int64_t num = 0;
    std::string str;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;
};

struct JParser {
    const std::string &s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) ++pos;
    }
    char peek() { skip_ws(); return pos < s.size() ? s[pos] : '\0'; }

    std::string parse_str() {
        skip_ws();
        if (s[pos] != '"') throw std::runtime_error("Expected '\"'");
        ++pos;
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\' && pos + 1 < s.size()) {
                ++pos;
                out.push_back(s[pos++]);
            } else {
                out.push_back(s[pos++]);
            }
        }
        if (pos >= s.size() || s[pos] != '"') throw std::runtime_error("Unterminated string");
        ++pos;
        return out;
    }

    JVal parse_val() {
        char c = peek();
        if (c == '"') { JVal v; v.type = JVal::Str; v.str = parse_str(); return v; }
        if (c == '[') {
            ++pos;
            JVal v; v.type = JVal::Arr;
            if (peek() == ']') { ++pos; return v; }
            while (true) {
                v.arr.push_back(parse_val());
                if (peek() == ',') { ++pos; continue; }
                if (peek() == ']') { ++pos; break; }
                throw std::runtime_error("Expected ',' or ']'");
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JVal v; v.type = JVal::Obj;
            if (peek() == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str();
                if (peek() != ':') throw std::runtime_error("Expected ':'");
                ++pos;
                v.obj[k] = parse_val();
                if (peek() == ',') { ++pos; continue; }
                if (peek() == '}') { ++pos; break; }
                throw std::runtime_error("Expected ',' or '}'");
            }
            return v;
        }
        if (s.compare(pos, 4, "true") == 0) { pos += 4; JVal v; v.type = JVal::Bool; v.b = true; return v; }
        if (s.compare(pos, 5, "false") == 0) { pos += 5; JVal v; v.type = JVal::Bool; v.b = false; return v; }
        if (s.compare(pos, 4, "null") == 0) { pos += 4; return JVal{}; }
        // Number (int or float; truncate float if unused metadata)
        size_t start = pos;
        if (s[pos] == '-') ++pos;
        while (pos < s.size() && (std::isdigit(static_cast<unsigned char>(s[pos])) || s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E' || s[pos] == '+' || s[pos] == '-')) {
            if ((s[pos] == '+' || s[pos] == '-') && pos > start && s[pos - 1] != 'e' && s[pos - 1] != 'E') break;
            ++pos;
        }
        std::string tok = s.substr(start, pos - start);
        JVal v; v.type = JVal::Int;
        if (tok.find('.') != std::string::npos || tok.find('e') != std::string::npos || tok.find('E') != std::string::npos) {
            v.num = static_cast<int64_t>(std::stod(tok));
        } else {
            v.num = std::stoll(tok);
        }
        return v;
    }
};

struct WitnessSpec {
    std::string name;
    int q;
    int m;
    Poly f;
    std::vector<Poly> u;
    std::optional<std::vector<Poly>> v;
};

std::vector<Poly> parse_poly_array(const JVal &arr, int q) {
    std::vector<Poly> out;
    for (const auto &el : arr.arr) {
        if (el.type == JVal::Arr) {
            Poly p;
            for (const auto &c : el.arr) p.push_back(mod_q(c.num, q));
            out.push_back(trim(std::move(p), q));
        } else if (el.type == JVal::Int) {
            out.push_back(int_to_poly(static_cast<uint64_t>(el.num), q));
        }
    }
    return out;
}

WitnessSpec from_json_obj(const JVal &obj) {
    WitnessSpec w;
    w.q = obj.obj.count("q") ? static_cast<int>(obj.obj.at("q").num) : 2;
    w.m = static_cast<int>(obj.obj.at("m").num);
    if (obj.obj.count("poly_coeffs")) {
        for (const auto &c : obj.obj.at("poly_coeffs").arr) w.f.push_back(mod_q(c.num, w.q));
    } else if (obj.obj.count("poly") && obj.obj.at("poly").type == JVal::Arr) {
        for (const auto &c : obj.obj.at("poly").arr) w.f.push_back(mod_q(c.num, w.q));
    } else if (obj.obj.count("poly_hex") && obj.obj.at("poly_hex").type == JVal::Str) {
        w.f = int_to_poly(std::stoull(obj.obj.at("poly_hex").str, nullptr, 0), w.q);
    } else if (obj.obj.count("poly_int")) {
        w.f = int_to_poly(static_cast<uint64_t>(obj.obj.at("poly_int").num), w.q);
    } else if (obj.obj.count("poly") && obj.obj.at("poly").type == JVal::Int) {
        w.f = int_to_poly(static_cast<uint64_t>(obj.obj.at("poly").num), w.q);
    } else if (obj.obj.count("poly") && obj.obj.at("poly").type == JVal::Str) {
        w.f = int_to_poly(std::stoull(obj.obj.at("poly").str, nullptr, 0), w.q);
    }
    if (obj.obj.count("u_polys")) w.u = parse_poly_array(obj.obj.at("u_polys"), w.q);
    else if (obj.obj.count("u_vecs")) w.u = parse_poly_array(obj.obj.at("u_vecs"), w.q);
    else if (obj.obj.count("u_ints")) w.u = parse_poly_array(obj.obj.at("u_ints"), w.q);
    else if (obj.obj.count("u_base3_ids")) w.u = parse_poly_array(obj.obj.at("u_base3_ids"), w.q);
    else if (obj.obj.count("u")) w.u = parse_poly_array(obj.obj.at("u"), w.q);

    if (obj.obj.count("v_polys") && obj.obj.at("v_polys").type == JVal::Arr) {
        w.v = parse_poly_array(obj.obj.at("v_polys"), w.q);
    } else if (obj.obj.count("v_vecs") && obj.obj.at("v_vecs").type == JVal::Arr) {
        w.v = parse_poly_array(obj.obj.at("v_vecs"), w.q);
    } else if (obj.obj.count("v_ints") && obj.obj.at("v_ints").type == JVal::Arr) {
        w.v = parse_poly_array(obj.obj.at("v_ints"), w.q);
    } else if (obj.obj.count("v") && obj.obj.at("v").type == JVal::Arr) {
        w.v = parse_poly_array(obj.obj.at("v"), w.q);
    }

    if (obj.obj.count("name") && obj.obj.at("name").type == JVal::Str) {
        w.name = obj.obj.at("name").str;
    } else {
        w.name = "(" + std::to_string(w.u.size()) + "," + std::to_string(w.m) + ")_" + std::to_string(w.q);
    }
    return w;
}

bool run_tamper_tests() {
    std::cout << "\n--- Tamper-Rejection Tests ---\n";
    bool all_rejected = true;

    // 1. Reducible polynomial x^8 + 1
    auto r1 = verify_witness(2, 8, int_to_poly(0x101, 2),
        {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(19,2), int_to_poly(228,2)}, std::nullopt);
    std::cout << "[Tamper 1] Reducible modulus (x^8+1): rejected=" << (!r1.ok) << " (" << r1.error << ")\n";
    all_rejected &= !r1.ok;

    // 2. Perturbed tight (4,8)_2 witness
    auto r2 = verify_witness(2, 8, int_to_poly(0x11B, 2),
        {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(19,2), int_to_poly(229,2)}, std::nullopt);
    std::cout << "[Tamper 2] Perturbed tight (4,8)_2 u[3]^=1: rejected=" << (!r2.ok) << " (" << r2.error << ")\n";
    all_rejected &= !r2.ok;

    // 3. Duplicate element in (5,10)_2
    auto r3 = verify_witness(2, 10, int_to_poly(0x409, 2),
        {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(376,2), int_to_poly(453,2), int_to_poly(453,2)}, std::nullopt);
    std::cout << "[Tamper 3] Duplicate element in (5,10)_2: rejected=" << (!r3.ok) << " (" << r3.error << ")\n";
    all_rejected &= !r3.ok;

    // 4. Corrupted explicit psi on valid (6,13)_2
    Poly f13 = int_to_poly(0x201B, 2);
    std::vector<Poly> u13 = {
        int_to_poly(1,2), int_to_poly(1654,2), int_to_poly(6528,2),
        int_to_poly(1357,2), int_to_poly(5440,2), int_to_poly(2714,2)
    };
    std::vector<std::vector<int>> psi13;
    std::string dummy_err;
    if (!solve_psi(2, 13, f13, u13, u13, psi13, dummy_err)) {
        std::cerr << "Unexpected failure solving valid (6,13)_2!\n";
        return false;
    }
    psi13[0][0] ^= 1;
    auto r4 = verify_witness(2, 13, f13, u13, std::nullopt, false, 65536, psi13);
    std::cout << "[Tamper 4] Corrupted psi (1 bit flip on (6,13)_2): rejected=" << (!r4.ok) << " (" << r4.error << ")\n";
    all_rejected &= !r4.ok;

    // 5. Invalid (4,7)_2 candidate
    auto r5 = verify_witness(2, 7, int_to_poly(0x83, 2),
        {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(4,2), int_to_poly(8,2)}, std::nullopt);
    std::cout << "[Tamper 5] Invalid (4,7)_2 candidate: rejected=" << (!r5.ok) << " (" << r5.error << ")\n";
    all_rejected &= !r5.ok;

    return all_rejected;
}

} // namespace rmfe_clean

int main(int argc, char **argv) {
    using namespace rmfe_clean;
    bool run_gate0 = false;
    bool no_alt = false;
    std::string json_path;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--gate0") run_gate0 = true;
        else if (arg == "--no-alt-poly") no_alt = true;
        else if (arg == "--json" && i + 1 < argc) json_path = argv[++i];
    }
    if (!run_gate0 && json_path.empty()) run_gate0 = true;

    std::vector<WitnessSpec> specs;
    if (run_gate0) {
        specs.push_back({"(2,3)_2", 2, 3, int_to_poly(0xB, 2), {int_to_poly(1,2), int_to_poly(2,2)}, std::nullopt});
        specs.push_back({"(3,5)_2", 2, 5, int_to_poly(0x25, 2), {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(29,2)}, std::nullopt});
        specs.push_back({"(4,8)_2", 2, 8, int_to_poly(0x11B, 2), {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(19,2), int_to_poly(228,2)}, std::nullopt});
        specs.push_back({"(5,10)_2", 2, 10, int_to_poly(0x409, 2), {int_to_poly(1,2), int_to_poly(2,2), int_to_poly(376,2), int_to_poly(453,2), int_to_poly(641,2)}, std::nullopt});
        specs.push_back({"(6,13)_2", 2, 13, int_to_poly(0x201B, 2), {int_to_poly(1,2), int_to_poly(1654,2), int_to_poly(6528,2), int_to_poly(1357,2), int_to_poly(5440,2), int_to_poly(2714,2)}, std::nullopt});
        specs.push_back({"(6,14)_2", 2, 14, int_to_poly(0x402B, 2), {int_to_poly(1,2), int_to_poly(6226,2), int_to_poly(4827,2), int_to_poly(10240,2), int_to_poly(16219,2), int_to_poly(4914,2)}, std::nullopt});
    }

    if (!json_path.empty()) {
        std::ifstream fh(json_path);
        if (!fh) {
            std::cerr << "Cannot open JSON file: " << json_path << "\n";
            return 1;
        }
        std::stringstream buf;
        buf << fh.rdbuf();
        std::string content = buf.str();
        JParser parser{content, 0};
        JVal root = parser.parse_val();
        if (root.type == JVal::Obj && root.obj.count("witnesses")) {
            for (const auto &el : root.obj.at("witnesses").arr) specs.push_back(from_json_obj(el));
        } else if (root.type == JVal::Arr) {
            for (const auto &el : root.arr) specs.push_back(from_json_obj(el));
        } else if (root.type == JVal::Obj) {
            bool found_lists = false;
            for (const auto &[k_grp, v_grp] : root.obj) {
                if (v_grp.type == JVal::Arr && !v_grp.arr.empty() && v_grp.arr[0].type == JVal::Obj) {
                    for (const auto &el : v_grp.arr) specs.push_back(from_json_obj(el));
                    found_lists = true;
                }
            }
            if (!found_lists) specs.push_back(from_json_obj(root));
        }
    }

    bool all_ok = true;
    std::cout << "=== C++20 Clean-Room Verifier (" << specs.size() << " witnesses) ===\n";
    for (const auto &w : specs) {
        auto r = verify_witness(w.q, w.m, w.f, w.u, w.v, !no_alt);
        std::string mode = w.v.has_value() ? "asym" : "sym";
        std::string exh = r.exhaustive_pairs ? (std::to_string(r.exhaustive_pairs) + " pairs") : "basis-exact";
        std::string alt = r.alt_poly_ok ? "alt-poly OK" : (no_alt ? "alt-poly SKIP" : "alt-poly FAIL");
        std::cout << "  " << w.name << " [F_" << w.q << ", k=" << w.u.size() << ", m=" << w.m << ", " << mode << "]"
                  << " | " << exh << " | " << alt << " | " << (r.ok ? "PASS" : ("FAIL (" + r.error + ")")) << "\n";
        all_ok &= r.ok;
    }

    if (run_gate0) {
        all_ok &= run_tamper_tests();
    }

    std::cout << "\nOVERALL C++20 VERIFIER STATUS: " << (all_ok ? "PASS" : "FAIL") << "\n";
    return all_ok ? 0 : 1;
}
