// Verifier 2 (separate C++17 exact integer verifier).
// Constructs finite matrix groups GL_n(O_ell) for higher rank (n = 3)
// and higher levels (ell = 3, 4, 5), verifying in 100% exact integer arithmetic:
// 1. Exhaustive verification of Lemmas 2 and 3 (centralizer = O_r[beta_0]^x <= B(O_r)
//    and g^{-1} beta_0 g upper triangular with ordered diagonal a <=> g in B(O_r)) over:
//      - ALL 86,016 matrices in GL_3(Z/4Z) (8 diagonal patterns + non-regular tamper test),
//      - ALL 86,016 matrices in GL_3(F_2[t]/(t^2)) (equal char 2, 8 diagonal patterns + tamper test).
// 2. Full exact Mackey double-coset verification (including unconditional homomorphism check on H/C
//    via verified generating sets and full completeness over ALL regular companion orbits in M_n(O_r)):
//      - GL_3(Z/4Z) (|G| = 86,016, ALL 8 characters chi of T, ALL 8 regular orbits in M_3(F_2),
//        and ALL nontrivial extensions of psi_{beta_0} to C including cyclic C_4 centralizer at d=1),
//      - GL_2(Z/16Z) (|G| = 24,576, even ell=4, r=2, m=2, ALL 64 chars chi, ALL 16 regular orbits in M_2(Z/4Z)),
//      - GL_2(Z/32Z) (|G| = 393,216, ODD ell=5, r=2, m=3, 25 chars chi covering all 16 (a1,a2) pairs,
//        ALL 16 regular orbits in M_2(Z/4Z)),
//      - GL_2(Z/27Z) (|G| = 314,928, ODD ell=3, p=3, 16 chars chi covering all 9 (a1,a2) pairs,
//        ALL 9 regular orbits in M_2(F_3)).

#include <algorithm>
#include <array>
#ifdef NDEBUG
#error "Compile without -DNDEBUG: every check in this file is an assert."
#endif
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// ---------------------------------------------------------------------------
// Exact ring arithmetic: Z / mod Z OR F_2[t]/(t^2) (4 elements: 0, 1, t=2, 1+t=3)
// ---------------------------------------------------------------------------
struct RingMod {
    int p;
    int ell;
    int mod;  // p^ell

    inline int add(int a, int b) const { int s = a + b; return s >= mod ? s - mod : s; }
    inline int sub(int a, int b) const { int s = a - b; return s < 0 ? s + mod : s; }
    inline int mul(int a, int b) const { return (a * b) % mod; }
    inline bool is_unit(int a) const { return (a % p) != 0; }
    int inv(int a) const {
        // Extended Euclidean algorithm
        int t = 0, newt = 1, r = mod, newr = a;
        while (newr != 0) {
            int q = r / newr;
            int tmp = t - q * newt; t = newt; newt = tmp;
            tmp = r - q * newr; r = newr; newr = tmp;
        }
        assert(r == 1);
        return t < 0 ? t + mod : t;
    }
};

struct RingF2t2 {
    // 0 -> 0, 1 -> 1, 2 -> t, 3 -> 1+t
    static constexpr int mul_tab[4][4] = {
        {0, 0, 0, 0},
        {0, 1, 2, 3},
        {0, 2, 0, 2},
        {0, 3, 2, 1}
    };
    static constexpr int inv_tab[4] = {-1, 1, -1, 3};
    inline int add(int a, int b) const { return a ^ b; }
    inline int sub(int a, int b) const { return a ^ b; }
    inline int mul(int a, int b) const { return mul_tab[a][b]; }
    inline bool is_unit(int a) const { return (a & 1) != 0; }
    inline int inv(int a) const { assert(a & 1); return inv_tab[a]; }
};

// ---------------------------------------------------------------------------
// 2x2 and 3x3 matrix helpers
// ---------------------------------------------------------------------------
struct Mat2 {
    int a, b, c, d;
    bool operator==(const Mat2& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
};

struct Mat2Hash {
    size_t operator()(const Mat2& m) const {
        uint64_t x = (uint64_t)m.a | ((uint64_t)m.b << 8) | ((uint64_t)m.c << 16) | ((uint64_t)m.d << 24);
        return std::hash<uint64_t>{}(x);
    }
};

template <typename R>
Mat2 mul2(const R& r, const Mat2& x, const Mat2& y) {
    return {
        r.add(r.mul(x.a, y.a), r.mul(x.b, y.c)),
        r.add(r.mul(x.a, y.b), r.mul(x.b, y.d)),
        r.add(r.mul(x.c, y.a), r.mul(x.d, y.c)),
        r.add(r.mul(x.c, y.b), r.mul(x.d, y.d))
    };
}

template <typename R>
int det2(const R& r, const Mat2& x) {
    return r.sub(r.mul(x.a, x.d), r.mul(x.b, x.c));
}

template <typename R>
Mat2 inv2(const R& r, const Mat2& x) {
    int id = r.inv(det2(r, x));
    return {r.mul(x.d, id), r.mul(r.sub(0, x.b), id), r.mul(r.sub(0, x.c), id), r.mul(x.a, id)};
}

struct Mat3 {
    uint8_t m[9];
    bool operator==(const Mat3& o) const {
        for (int i = 0; i < 9; ++i) if (m[i] != o.m[i]) return false;
        return true;
    }
};

struct Mat3Hash {
    size_t operator()(const Mat3& x) const {
        uint64_t h = 0;
        for (int i = 0; i < 9; ++i) h = (h << 3) ^ x.m[i] ^ (h >> 5);
        return std::hash<uint64_t>{}(h);
    }
};

template <typename R>
Mat3 mul3(const R& r, const Mat3& x, const Mat3& y) {
    Mat3 z{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            int s = 0;
            for (int k = 0; k < 3; ++k) s = r.add(s, r.mul(x.m[3 * i + k], y.m[3 * k + j]));
            z.m[3 * i + j] = static_cast<uint8_t>(s);
        }
    return z;
}

template <typename R>
int det3(const R& r, const Mat3& x) {
    int t0 = r.mul(x.m[0], r.sub(r.mul(x.m[4], x.m[8]), r.mul(x.m[5], x.m[7])));
    int t1 = r.mul(x.m[1], r.sub(r.mul(x.m[3], x.m[8]), r.mul(x.m[5], x.m[6])));
    int t2 = r.mul(x.m[2], r.sub(r.mul(x.m[3], x.m[7]), r.mul(x.m[4], x.m[6])));
    return r.add(r.sub(t0, t1), t2);
}

template <typename R>
Mat3 inv3(const R& r, const Mat3& x) {
    int id = r.inv(det3(r, x));
    auto c2 = [&](int r1, int r2, int c1, int c2_) {
        return r.sub(r.mul(x.m[3 * r1 + c1], x.m[3 * r2 + c2_]),
                     r.mul(x.m[3 * r1 + c2_], x.m[3 * r2 + c1]));
    };
    Mat3 a{};
    a.m[0] = r.mul(c2(1, 2, 1, 2), id);
    a.m[3] = r.mul(r.sub(0, c2(1, 2, 0, 2)), id);
    a.m[6] = r.mul(c2(1, 2, 0, 1), id);
    a.m[1] = r.mul(r.sub(0, c2(0, 2, 1, 2)), id);
    a.m[4] = r.mul(c2(0, 2, 0, 2), id);
    a.m[7] = r.mul(r.sub(0, c2(0, 2, 0, 1)), id);
    a.m[2] = r.mul(c2(0, 1, 1, 2), id);
    a.m[5] = r.mul(r.sub(0, c2(0, 1, 0, 2)), id);
    a.m[8] = r.mul(c2(0, 1, 0, 1), id);
    return a;
}

// ---------------------------------------------------------------------------
// Part 1: Exhaustive Lemmas 2 & 3 on ALL 86,016 matrices of GL_3(Z/4Z) and GL_3(F_2[t]/(t^2))
// ---------------------------------------------------------------------------
template <typename R>
void verify_lemmas23_GL3_mod4(const R& ring, const char* name, bool is_f2t2) {
    // Generate all 86,016 matrices in GL_3(R) by lifting the 168 matrices of GL_3(F_2)!
    std::vector<Mat3> gl3_f2;
    RingMod f2{2, 1, 2};
    for (int mask = 0; mask < 512; ++mask) {
        Mat3 m{};
        for (int i = 0; i < 9; ++i) m.m[i] = (mask >> i) & 1;
        if (det3(f2, m) == 1) gl3_f2.push_back(m);
    }
    assert(gl3_f2.size() == 168);

    std::vector<Mat3> G;
    G.reserve(86016);
    for (const auto& base : gl3_f2) {
        for (int lift = 0; lift < 512; ++lift) {
            Mat3 m{};
            for (int i = 0; i < 9; ++i) {
                int hi = (lift >> i) & 1;
                m.m[i] = static_cast<uint8_t>(base.m[i] + 2 * hi);  // works for both Z/4Z and F_2[t]/(t^2)!
            }
            G.push_back(m);
        }
    }
    assert(G.size() == 86016);

    // Representative diagonals covering all mod-2 and mod-4 coincidence classes
    std::vector<std::array<int, 3>> diags = {
        {0, 0, 0}, {0, 2, 0}, {0, 0, 2}, {0, 1, 0}, {0, 1, 1}, {1, 0, 3}, {2, 3, 0}, {3, 1, 2}
    };

    for (auto a : diags) {
        Mat3 beta0{{(uint8_t)a[0], 1, 0, 0, (uint8_t)a[1], 1, 0, 0, (uint8_t)a[2]}};
        int d_dist = 1;
        int r0 = a[0] & 1, r1 = a[1] & 1, r2 = a[2] & 1;
        if (r0 != r1 && r0 != r2 && r1 != r2) d_dist = 3; // impossible mod 2
        else if (r0 == r1 && r1 == r2) d_dist = 1;
        else d_dist = 2;
        int expected_cent = (1 << 3) * (1 << (3 - d_dist));  // 2^3 * 2^{3-d} * 1^d

        int cent_cnt = 0;
        int borel_hits = 0;
        for (const auto& g : G) {
            bool in_B = (g.m[3] == 0 && g.m[6] == 0 && g.m[7] == 0);
            Mat3 gb = mul3(ring, g, beta0);
            Mat3 bg = mul3(ring, beta0, g);
            if (gb == bg) {
                ++cent_cnt;
                assert(in_B);  // Lemma 3(2): O_r[beta0]^x subset B(O_r)
            }
            // Check Lemma 3(3): g^{-1} beta0 g upper triangular with diagonal a <=> g in B!
            // Equivalent without computing inv3(g) for every matrix:
            // g^{-1} beta0 g = U with diag a <=> beta0 * g = g * U!
            // Better: compute inv3(g) directly (still < 0.08s for 86,016 matrices!)
            Mat3 gi = inv3(ring, g);
            Mat3 conj = mul3(ring, mul3(ring, gi, beta0), g);
            bool cond = (conj.m[3] == 0 && conj.m[6] == 0 && conj.m[7] == 0 &&
                         conj.m[0] == a[0] && conj.m[4] == a[1] && conj.m[8] == a[2]);
            assert(cond == in_B);
            if (cond) ++borel_hits;
        }
        assert(cent_cnt == expected_cent);
        assert(borel_hits == 8 * 4 * 4 * 4);  // |B(O_2)| = 2^3 * 4^3 = 512
    }

    // Negative tamper test: non-regular beta_bad = 0 MUST fail Lemma 3(3)!
    Mat3 beta_bad{{0, 0, 0, 0, 0, 0, 0, 0, 0}};
    int bad_non_borel = 0;
    for (int i = 0; i < 200; ++i) {
        const auto& g = G[i];
        bool in_B = (g.m[3] == 0 && g.m[6] == 0 && g.m[7] == 0);
        if (!in_B) {
            Mat3 conj = mul3(ring, mul3(ring, inv3(ring, g), beta_bad), g);
            if (conj.m[3] == 0 && conj.m[6] == 0 && conj.m[7] == 0) ++bad_non_borel;
        }
    }
    assert(bad_non_borel > 0);
    std::cout << "Exhaustive Lemmas 2-3 on " << name << " (all 86,016 matrices, " << diags.size()
              << " diagonal patterns + tamper test): matched.\n";
    (void)is_f2t2;
}

// ---------------------------------------------------------------------------
// Part 2: Exact Mackey Intertwining Verification on GL_3(Z/4Z) (|G| = 86,016, ALL 8 chars chi!)
// ---------------------------------------------------------------------------
void verify_mackey_GL3_Z4() {
    RingMod R{2, 2, 4};
    // For GL_3(Z/4Z): O_2^x = {1, 3} = C_2, so every character chi_i is (-1)^{e_i * ((u-1)/2)} for e_i in {0, 1}.
    // There are 2^3 = 8 characters chi = (e_1, e_2, e_3) of T!
    // Every character value is in {+1, -1} (exponent mod 2)!
    // Build all 86,016 elements of G = GL_3(Z/4Z), B (size 512), and K = K_2^1 (size 512).
    std::vector<Mat3> gl3_f2;
    RingMod f2{2, 1, 2};
    for (int mask = 0; mask < 512; ++mask) {
        Mat3 m{};
        for (int i = 0; i < 9; ++i) m.m[i] = (mask >> i) & 1;
        if (det3(f2, m) == 1) gl3_f2.push_back(m);
    }
    std::vector<Mat3> G;
    G.reserve(86016);
    std::vector<Mat3> B;
    B.reserve(512);
    std::vector<Mat3> K1;
    K1.reserve(512);
    for (const auto& base : gl3_f2) {
        bool is_id_f2 = (base.m[0] == 1 && base.m[1] == 0 && base.m[2] == 0 &&
                         base.m[3] == 0 && base.m[4] == 1 && base.m[5] == 0 &&
                         base.m[6] == 0 && base.m[7] == 0 && base.m[8] == 1);
        for (int lift = 0; lift < 512; ++lift) {
            Mat3 m{};
            for (int i = 0; i < 9; ++i) m.m[i] = static_cast<uint8_t>(base.m[i] + 2 * ((lift >> i) & 1));
            G.push_back(m);
            if (m.m[3] == 0 && m.m[6] == 0 && m.m[7] == 0) B.push_back(m);
            if (is_id_f2) K1.push_back(m);
        }
    }
    assert(B.size() == 512);
    assert(K1.size() == 512);

    // Exact Mackey inner product <Ind_{H1}^G(t1), Ind_{H2}^G(t2)>_G for {+1,-1}-valued characters
    // computed DIRECTLY over all double cosets H1 \ G / H2 (zero floats, 100% exact!):
    // Recall: <Ind_{H1}(t1), Ind_{H2}(t2)>_G = (1 / (|H1|*|H2|)) * #{ (g, h1, h2) : h1 g = g h2 ... }
    // Even faster & exact: partition G into double cosets H1 g H2 (using hash set on G? No, |G|=86016 fits in tiny array!).
    // Map each g in G to an index 0..86015 via (f2_idx * 512 + lift)!
    std::vector<int> f2_id(512, -1);
    for (int i = 0; i < 168; ++i) {
        int mask = 0;
        for (int k = 0; k < 9; ++k) mask |= (gl3_f2[i].m[k] << k);
        f2_id[mask] = i;
    }
    auto mat_id_idx = [&](const Mat3& m) -> int {
        int lo = 0, hi = 0;
        for (int k = 0; k < 9; ++k) {
            lo |= ((m.m[k] & 1) << k);
            hi |= (((m.m[k] >> 1) & 1) << k);
        }
        return f2_id[lo] * 512 + hi;
    };

    auto mackey_ip = [&](const std::vector<Mat3>& H1, const std::vector<int>& t1_by_idx,
                         const std::vector<Mat3>& H2, const std::vector<int>& t2_by_idx) -> int {
        std::vector<uint8_t> in_H2(86016, 0);
        for (const auto& h2 : H2) in_H2[mat_id_idx(h2)] = 1;
        std::vector<uint8_t> seen(86016, 0);
        int total = 0;
        for (int idx = 0; idx < 86016; ++idx) {
            if (seen[idx]) continue;
            Mat3 g = G[idx];
            for (const auto& h1 : H1) {
                Mat3 x = mul3(R, h1, g);
                int xi = mat_id_idx(x);
                if (!seen[xi]) {
                    for (const auto& h2 : H2) seen[mat_id_idx(mul3(R, x, h2))] = 1;
                }
            }
            // Check if t1(h1) == t2(g^{-1} h1 g) for all h1 in H1 cap g H2 g^{-1}
            Mat3 gi = inv3(R, g);
            bool match = true;
            for (const auto& h1 : H1) {
                Mat3 conj = mul3(R, mul3(R, gi, h1), g);
                int ci = mat_id_idx(conj);
                if (in_H2[ci]) {
                    if (t1_by_idx[mat_id_idx(h1)] != t2_by_idx[ci]) {
                        match = false;
                        break;
                    }
                }
            }
            if (match) ++total;
        }
        return total;
    };

    // Test ALL 8 characters chi = (e0, e1, e2) in {0,1}^3!
    for (int e0 = 0; e0 <= 1; ++e0) {
        for (int e1 = 0; e1 <= 1; ++e1) {
            for (int e2 = 0; e2 <= 1; ++e2) {
                std::vector<int> chi_tab(86016, 0);
                for (const auto& b : B) {
                    int val = (e0 * ((b.m[0] >> 1) & 1) + e1 * ((b.m[4] >> 1) & 1) + e2 * ((b.m[8] >> 1) & 1)) & 1;
                    chi_tab[mat_id_idx(b)] = val;
                }
                // Compute <I(chi), I(chi)>_G directly on GL_3(Z/4Z) and check Parashar Theorem A!
                int D_chi = mackey_ip(B, chi_tab, B, chi_tab);
                int d_dist = (e0 == e1 && e1 == e2) ? 1 : 2;  // mod 2, max 2 distinct values!
                int expected_D = (d_dist == 1) ? 18 : 3;  // Parashar Theorem A for q=2 (since O_2^x = 1+2O_2, sim <=> equal!)
                assert(D_chi == expected_D);
                assert(D_chi > 1);  // since d_dist <= 2 < 3, Dagar Conj 1.1 predicts ALWAYS reducible over F_2!

                // Construct beta_0 = [[e0, 1, 0], [0, e1, 1], [0, 0, e2]] over F_2, C = I(psi_{beta0})!
                Mat3 b0_f2{{(uint8_t)e0, 1, 0, 0, (uint8_t)e1, 1, 0, 0, (uint8_t)e2}};
                std::vector<Mat3> C;
                std::vector<int> rho_tab(86016, 0);
                for (const auto& g : G) {
                    Mat3 gf2{};
                    for (int k = 0; k < 9; ++k) gf2.m[k] = g.m[k] & 1;
                    if (mul3(f2, gf2, b0_f2) == mul3(f2, b0_f2, gf2)) {
                        C.push_back(g);
                        // Factor g = b * k with b in C cap B (just take b = upper part of g, since gf2 is upper triangular!)
                        // Wait: g = b * (I + 2Y) => b_ij = g_ij for i<=j, 0 for i>j; then b^{-1} g = I + 2Y!
                        Mat3 b_part = g;
                        b_part.m[3] = 0; b_part.m[6] = 0; b_part.m[7] = 0;
                        Mat3 k_part = mul3(R, inv3(R, b_part), g);
                        // Extract Y = (k_part - I) / 2 mod 2
                        int Y[9];
                        for (int k = 0; k < 9; ++k) {
                            int diff = (k_part.m[k] - ((k % 4 == 0) ? 1 : 0) + 4) & 3;
                            assert((diff & 1) == 0);
                            Y[k] = (diff >> 1) & 1;
                        }
                        // tr(b0_f2 * Y) mod 2 = e0*Y00 + Y10 + e1*Y11 + Y21 + e2*Y22
                        int psi_val = (e0 * Y[0] + Y[3] + e1 * Y[4] + Y[7] + e2 * Y[8]) & 1;
                        int chi_b = chi_tab[mat_id_idx(b_part)];
                        rho_tab[mat_id_idx(g)] = (chi_b ^ psi_val);
                    }
                }
                // Unconditional homomorphism check for rho_tab on C via a verified generating set S of C
                {
                    Mat3 I3{{1, 0, 0, 0, 1, 0, 0, 0, 1}};
                    std::vector<uint8_t> in_C(86016, 0), closed(86016, 0);
                    for (const auto& c_el : C) in_C[mat_id_idx(c_el)] = 1;
                    assert(in_C[mat_id_idx(I3)] == 1 && rho_tab[mat_id_idx(I3)] == 0);
                    std::vector<Mat3> gen_S;
                    std::vector<Mat3> reached{I3};
                    closed[mat_id_idx(I3)] = 1;
                    for (const auto& c_el : C) {
                        if (!closed[mat_id_idx(c_el)]) {
                            gen_S.push_back(c_el);
                            size_t qhead = 0;
                            while (qhead < reached.size()) {
                                Mat3 cur = reached[qhead++];
                                for (const auto& s : gen_S) {
                                    Mat3 nxt = mul3(R, cur, s);
                                    int ni = mat_id_idx(nxt);
                                    if (!closed[ni]) {
                                        assert(in_C[ni] == 1);
                                        closed[ni] = 1;
                                        reached.push_back(nxt);
                                    }
                                }
                            }
                            if (reached.size() == C.size()) break;
                        }
                    }
                    assert(reached.size() == C.size());
                    for (const auto& x : C) {
                        int rx = rho_tab[mat_id_idx(x)];
                        for (const auto& s : gen_S) {
                            int rs = rho_tab[mat_id_idx(s)];
                            assert(((rx + rs) & 1) == rho_tab[mat_id_idx(mul3(R, x, s))]);
                        }
                    }
                }

                // Check exact dimension [G : C] == 2^{3 - (3 - d_dist)} * (2-1)^{3-d_dist} * [3]!_2 = 2^d_dist * 21
                int dim_pi = 86016 / static_cast<int>(C.size());
                int expected_dim = (1 << d_dist) * 21;
                assert(dim_pi == expected_dim);

                // Check <pi_reg, pi_reg>_G == 1 and <pi_reg, I(chi)>_G == 1!
                assert(mackey_ip(C, rho_tab, C, rho_tab) == 1);
                assert(mackey_ip(C, rho_tab, B, chi_tab) == 1);

                // Full Frobenius completeness over ALL 8 regular companion orbits in M_3(F_2):
                // charpoly(beta_0) = (t + e0)(t + e1)(t + e2) = t^3 + c2*t^2 + c1*t + c0 over F_2.
                int tc2 = (e0 ^ e1 ^ e2) & 1;
                int tc1 = ((e0 & e1) ^ (e0 & e2) ^ (e1 & e2)) & 1;
                int tc0 = (e0 & e1 & e2) & 1;
                for (int c0 = 0; c0 <= 1; ++c0) {
                    for (int c1 = 0; c1 <= 1; ++c1) {
                        for (int c2 = 0; c2 <= 1; ++c2) {
                            // Companion matrix over F_2: [[0,0,c0],[1,0,c1],[0,1,c2]]
                            std::vector<int> psi_c_tab(86016, 0);
                            for (const auto& k : K1) {
                                int y02 = (k.m[2] >> 1) & 1, y10 = (k.m[3] >> 1) & 1, y12 = (k.m[5] >> 1) & 1;
                                int y20 = (k.m[6] >> 1) & 1, y21 = (k.m[7] >> 1) & 1, y22 = (k.m[8] >> 1) & 1;
                                // tr(beta * Y) = c0*y20 + y01? Wait:
                                // beta = [[0,0,c0],[1,0,c1],[0,1,c2]]:
                                // (beta*Y)_00 = c0*y20, (beta*Y)_11 = y01 + c1*y21, (beta*Y)_22 = y12 + c2*y22
                                int y01 = (k.m[1] >> 1) & 1;
                                (void)y02; (void)y10;
                                psi_c_tab[mat_id_idx(k)] = ((c0 & y20) ^ y01 ^ (c1 & y21) ^ y12 ^ (c2 & y22)) & 1;
                            }
                            int ip_orb = mackey_ip(K1, psi_c_tab, B, chi_tab);
                            bool is_match = (c0 == tc0 && c1 == tc1 && c2 == tc2);
                            assert(ip_orb == (is_match ? 1 : 0));
                        }
                    }
                }

                // Check EVERY OTHER extension of psi_{beta_0} to C has multiplicity 0 in I(chi)!
                // Over F_2, C / K = F_2[b0_f2]^x has order 2^{3 - d_dist} (4 if d=1 [cyclic C_4!], 2 if d=2 [C_2]).
                // Use exponents mod 4 (representing {1, i, -1, -i}) so all characters of C_4 and C_2 are exact!
                std::vector<Mat3> cent_f2;
                for (const auto& gf2 : gl3_f2) {
                    if (mul3(f2, gf2, b0_f2) == mul3(f2, b0_f2, gf2)) cent_f2.push_back(gf2);
                }
                int c_ord = static_cast<int>(cent_f2.size());
                assert(c_ord == (1 << (3 - d_dist)));
                // Scale chi_tab and rho_tab from mod 2 to mod 4 (multiply by 2)
                std::vector<int> chi_mod4(86016, 0), rho_mod4(86016, 0);
                for (int i = 0; i < 86016; ++i) {
                    chi_mod4[i] = chi_tab[i] * 2;
                    rho_mod4[i] = rho_tab[i] * 2;
                }
                // Enumerate ALL group homomorphisms theta: cent_f2 -> Z/4Z
                int nontriv_ext_checked = 0;
                int total_assign = 1;
                for (int i = 0; i < c_ord; ++i) total_assign *= 4;
                for (int tmask = 1; tmask < total_assign; ++tmask) {
                    std::unordered_map<Mat3, int, Mat3Hash> th;
                    int tmp = tmask;
                    for (int i = 0; i < c_ord; ++i) { th[cent_f2[i]] = tmp & 3; tmp >>= 2; }
                    bool is_hom = true;
                    for (int i = 0; i < c_ord && is_hom; ++i)
                        for (int j = 0; j < c_ord && is_hom; ++j)
                            if (((th[cent_f2[i]] + th[cent_f2[j]]) & 3) != th[mul3(f2, cent_f2[i], cent_f2[j])])
                                is_hom = false;
                    if (!is_hom) continue;
                    std::vector<int> tw_tab = rho_mod4;
                    for (const auto& g : C) {
                        Mat3 gf2{};
                        for (int k = 0; k < 9; ++k) gf2.m[k] = g.m[k] & 1;
                        tw_tab[mat_id_idx(g)] = (tw_tab[mat_id_idx(g)] + th[gf2]) & 3;
                    }
                    assert(mackey_ip(C, tw_tab, C, tw_tab) == 1);
                    assert(mackey_ip(C, tw_tab, B, chi_mod4) == 0);  // EVERY other regular irrep has multiplicity 0!
                    ++nontriv_ext_checked;
                }
                assert(nontriv_ext_checked == c_ord - 1);
            }
        }
    }
    std::cout << "Exact Mackey verification on GL_3(Z/4Z) (|G|=86,016, all 8 chars chi, all 8 regular orbits + all extensions): matched.\n";
}

// ---------------------------------------------------------------------------
// Part 3: Exact Mackey Verification on GL_2(Z/16Z) (|G|=24,576), GL_2(Z/32Z) (|G|=393,216), GL_2(Z/27Z) (|G|=314,928)
// ---------------------------------------------------------------------------
void verify_mackey_GL2_high_level(int p, int ell) {
    RingMod R{p, ell, 1};
    for (int i = 0; i < ell; ++i) R.mod *= p;
    int r = ell / 2;
    int m = (ell + 1) / 2;
    RingMod Rr{p, r, 1};
    for (int i = 0; i < r; ++i) Rr.mod *= p;

    // Build G = GL_2(Z/p^ell Z) with O(1) flat index lookup (no hash overhead!)
    std::vector<Mat2> G;
    std::vector<Mat2> B;
    int mod = R.mod;
    int flat_size = mod * mod * mod * mod;
    std::vector<int> g_flat(flat_size, -1);
    auto g_idx_of = [&](const Mat2& x) -> int {
        return g_flat[((x.a * mod + x.b) * mod + x.c) * mod + x.d];
    };
    for (int a = 0; a < mod; ++a)
        for (int b = 0; b < mod; ++b)
            for (int c = 0; c < mod; ++c)
                for (int d = 0; d < mod; ++d) {
                    Mat2 x{a, b, c, d};
                    if (R.is_unit(det2(R, x))) {
                        int id = static_cast<int>(G.size());
                        g_flat[((a * mod + b) * mod + c) * mod + d] = id;
                        G.push_back(x);
                        if (c == 0) B.push_back(x);
                    }
                }
    int ord_G = static_cast<int>(G.size());
    int exp_G = (p * p - 1) * (p * p - p);
    for (int i = 0; i < 4 * (ell - 1); ++i) exp_G *= p;
    assert(ord_G == exp_G);

    // Build all unit characters of (Z/p^ell Z)^x in exact integer exponents mod M!
    // - For p=2, ell=4 (mod=16): U = <-1> x <5> = C_2 x C_4, M = 16.
    // - For p=2, ell=5 (mod=32): U = <-1> x <5> = C_2 x C_8, M = 32.
    // - For p=3, ell=3 (mod=27): U = <2> = C_18, M = 54 (lcm(18, 27)).
    int M = (p == 2 && ell == 4) ? 16 : ((p == 2 && ell == 5) ? 32 : 54);
    std::vector<std::vector<int>> unit_chars;
    if (p == 2 && (ell == 4 || ell == 5)) {
        int ord5 = mod / 4;  // 4 for mod=16, 8 for mod=32
        std::vector<int> s_of(mod, 0), t_of(mod, 0);
        for (int s = 0; s < 2; ++s) {
            int p5 = 1;
            for (int t = 0; t < ord5; ++t) {
                int u = (s ? (mod - p5) : p5) % mod;
                s_of[u] = s;
                t_of[u] = t;
                p5 = (p5 * 5) % mod;
            }
        }
        for (int vs = 0; vs < 2; ++vs)
            for (int vt = 0; vt < ord5; ++vt) {
                std::vector<int> ch(mod, 0);
                for (int u = 1; u < mod; u += 2)
                    ch[u] = (vs * s_of[u] * (M / 2) + vt * t_of[u] * (M / ord5)) % M;
                unit_chars.push_back(ch);
            }
    } else {
        assert(p == 3 && ell == 3);
        int log2[27];
        int cur = 1;
        for (int e = 0; e < 18; ++e) {
            log2[cur] = e;
            cur = (cur * 2) % 27;
        }
        for (int v = 0; v < 18; ++v) {
            std::vector<int> ch(27, 0);
            for (int u = 1; u < 27; ++u) if (u % 3 != 0) ch[u] = (v * log2[u] * 3) % 54;
            unit_chars.push_back(ch);
        }
    }

    int psi_scale = M / mod;
    int pm = 1;
    for (int i = 0; i < m; ++i) pm *= p;
    std::vector<int> char_a(unit_chars.size());
    for (size_t idx = 0; idx < unit_chars.size(); ++idx) {
        int found = -1;
        for (int a = 0; a < Rr.mod; ++a) {
            bool ok = true;
            for (int y = 0; y < Rr.mod; ++y) {
                int u = (1 + pm * y) % mod;
                if (unit_chars[idx][u] != ((pm * a * y) % mod) * psi_scale % M) {
                    ok = false; break;
                }
            }
            if (ok) { assert(found == -1); found = a; }
        }
        assert(found != -1);
        char_a[idx] = found;
    }

    auto mackey_ip = [&](const std::vector<Mat2>& H1, const std::vector<int>& t1,
                         const std::vector<Mat2>& H2, const std::vector<int>& t2) -> int {
        std::vector<uint8_t> in_H2(ord_G, 0);
        for (const auto& h2 : H2) in_H2[g_idx_of(h2)] = 1;
        std::vector<uint8_t> seen(ord_G, 0);
        int total = 0;
        for (int idx = 0; idx < ord_G; ++idx) {
            if (seen[idx]) continue;
            Mat2 g = G[idx];
            for (const auto& h1 : H1) {
                Mat2 x = mul2(R, h1, g);
                int xi = g_idx_of(x);
                if (!seen[xi]) {
                    for (const auto& h2 : H2) seen[g_idx_of(mul2(R, x, h2))] = 1;
                }
            }
            Mat2 gi = inv2(R, g);
            bool match = true;
            for (const auto& h1 : H1) {
                int ci = g_idx_of(mul2(R, mul2(R, gi, h1), g));
                if (in_H2[ci]) {
                    if (t1[g_idx_of(h1)] != t2[ci]) { match = false; break; }
                }
            }
            if (match) ++total;
        }
        return total;
    };

    // Build Km
    std::vector<Mat2> Km;
    for (int y0 = 0; y0 < Rr.mod; ++y0)
        for (int y1 = 0; y1 < Rr.mod; ++y1)
            for (int y2 = 0; y2 < Rr.mod; ++y2)
                for (int y3 = 0; y3 < Rr.mod; ++y3)
                    Km.push_back({(1 + pm * y0) % mod, (pm * y1) % mod, (pm * y2) % mod, (1 + pm * y3) % mod});

    // Test ALL 64 characters for GL_2(Z/16Z); sampled characters for GL_2(Z/32Z) (25) and GL_2(Z/27Z) (16,
    // covering all pairs (a1, a2) in O_r^2; |G| = 314,928 for Z/27Z).
    int tested = 0;
    std::vector<size_t> indices;
    if (unit_chars.size() <= 8) {
        for (size_t i = 0; i < unit_chars.size(); ++i) indices.push_back(i);
    } else if (p == 2 && ell == 5) {
        // unit_chars has size 16 (vs in {0,1}, vt in {0..7}); pick 4 chars hitting ALL 4 distinct a in Z/4Z!
        // (vt = 0,1,2,3 with vs = 0 hit all 4 values of a mod 4!)
        indices = {0, 1, 2, 3, 8};  // 5 chars -> 25 pairs covering all 16 (a1,a2) in (Z/4Z)^2 plus equal-a distinct-chi!
    } else {
        // p=3, ell=3: unit_chars has size 18; pick 4 chars hitting all 3 distinct a in F_3 plus equal-a distinct-chi!
        indices = {0, 1, 2, 3};  // 16 pairs
    }
    for (size_t i1 : indices) {
        for (size_t i2 : indices) {
            int a1 = char_a[i1], a2 = char_a[i2];
            int d_dist = ((a1 % p) == (a2 % p)) ? 1 : 2;

            std::vector<int> chi_tab(ord_G, 0);
            for (const auto& b : B) chi_tab[g_idx_of(b)] = (unit_chars[i1][b.a] + unit_chars[i2][b.d]) % M;

            // Construct H = (C cap B) * Km and tilde_rho
            Mat2 b0{a1, 1 % Rr.mod, 0, a2};
            std::vector<Mat2> C_cap_B;
            for (const auto& b : B) {
                Mat2 br{b.a % Rr.mod, b.b % Rr.mod, 0, b.d % Rr.mod};
                if (mul2(Rr, br, b0) == mul2(Rr, b0, br)) C_cap_B.push_back(b);
            }
            std::vector<Mat2> H;
            std::vector<int> rho_tab(ord_G, -1);
            std::vector<int> psi_tab(ord_G, 0);
            for (const auto& k : Km) {
                int y0 = ((k.a - 1 + mod) % mod) / pm;
                int y1 = k.b / pm;
                int y2 = k.c / pm;
                int y3 = ((k.d - 1 + mod) % mod) / pm;
                int tr = (a1 * y0 + y2 + a2 * y3) % Rr.mod;
                psi_tab[g_idx_of(k)] = ((pm * tr) % mod) * psi_scale % M;
            }
            for (const auto& b : C_cap_B) {
                int cb = chi_tab[g_idx_of(b)];
                for (const auto& k : Km) {
                    Mat2 bk = mul2(R, b, k);
                    int val = (cb + psi_tab[g_idx_of(k)]) % M;
                    int bki = g_idx_of(bk);
                    if (rho_tab[bki] == -1) {
                        rho_tab[bki] = val;
                        H.push_back(bk);
                    } else {
                        assert(rho_tab[bki] == val);
                    }
                }
            }
            // Unconditional homomorphism check for rho_tab on H via a verified generating set S of H
            {
                Mat2 I2{1, 0, 0, 1};
                int id_i = g_idx_of(I2);
                assert(rho_tab[id_i] == 0);
                std::vector<uint8_t> closed(ord_G, 0);
                std::vector<Mat2> gen_S;
                std::vector<Mat2> reached{I2};
                closed[id_i] = 1;
                for (const auto& h_el : H) {
                    if (!closed[g_idx_of(h_el)]) {
                        gen_S.push_back(h_el);
                        size_t qhead = 0;
                        while (qhead < reached.size()) {
                            Mat2 cur = reached[qhead++];
                            for (const auto& s : gen_S) {
                                Mat2 nxt = mul2(R, cur, s);
                                int ni = g_idx_of(nxt);
                                if (!closed[ni]) {
                                    assert(rho_tab[ni] != -1);
                                    closed[ni] = 1;
                                    reached.push_back(nxt);
                                }
                            }
                        }
                        if (reached.size() == H.size()) break;
                    }
                }
                assert(reached.size() == H.size());
                for (const auto& x : H) {
                    int rx = rho_tab[g_idx_of(x)];
                    for (const auto& s : gen_S) {
                        int rs = rho_tab[g_idx_of(s)];
                        assert((rx + rs) % M == rho_tab[g_idx_of(mul2(R, x, s))]);
                    }
                }
            }

            // Exact dimension check
            int dim_pi = ord_G / static_cast<int>(H.size());
            int exp_dim = (p + 1);
            int pw = (ell - 1) - (2 - d_dist);
            for (int i = 0; i < pw; ++i) exp_dim *= p;
            for (int i = 0; i < 2 - d_dist; ++i) exp_dim *= (p - 1);
            assert(dim_pi == exp_dim);

            // Exact irreducibility of pi_reg = Ind_H^G(tilde_rho), exact mult 1 in I(chi),
            // full Frobenius completeness over ALL regular companion orbits in M_2(O_r),
            // and Dagar Conj 1.1 (<I(chi), I(chi)>_G == 1 <=> d == 2)!
            int heis_dim = (ell == 2 * r) ? 1 : p;
            assert(mackey_ip(H, rho_tab, H, rho_tab) == 1);
            assert(mackey_ip(H, rho_tab, B, chi_tab) == 1);
            assert(mackey_ip(Km, psi_tab, H, rho_tab) == heis_dim);
            assert(mackey_ip(Km, psi_tab, B, chi_tab) == heis_dim);
            int tc0 = (a1 * a2) % Rr.mod;
            int tc1 = (Rr.mod - ((a1 + a2) % Rr.mod)) % Rr.mod;
            for (int c0 = 0; c0 < Rr.mod; ++c0) {
                for (int c1 = 0; c1 < Rr.mod; ++c1) {
                    // Companion matrix beta = [[0, -c0], [1, -c1]] in M_2(O_r), charpoly t^2 + c1*t + c0
                    int neg_c0 = (Rr.mod - c0) % Rr.mod;
                    int neg_c1 = (Rr.mod - c1) % Rr.mod;
                    std::vector<int> psi_orb(ord_G, 0);
                    for (const auto& k : Km) {
                        int y1 = k.b / pm;
                        int y2 = k.c / pm;
                        int y3 = ((k.d - 1 + mod) % mod) / pm;
                        // tr([[0, -c0], [1, -c1]] * [[y0, y1], [y2, y3]]) = -c0*y2 + y1 - c1*y3
                        int tr = (neg_c0 * y2 + y1 + neg_c1 * y3) % Rr.mod;
                        psi_orb[g_idx_of(k)] = ((pm * tr) % mod) * psi_scale % M;
                    }
                    int ip_orb = mackey_ip(Km, psi_orb, B, chi_tab);
                    bool is_match = (c0 == tc0 && c1 == tc1);
                    assert(ip_orb == (is_match ? heis_dim : 0));
                }
            }
            int D_chi = mackey_ip(B, chi_tab, B, chi_tab);
            assert((D_chi == 1) == (d_dist == 2));
            ++tested;
        }
    }
    int n_orbits = Rr.mod * Rr.mod;
    std::cout << "Exact Mackey verification on GL_2(Z/" << mod << "Z) (|G|=" << ord_G
              << ", ell=" << ell << ", " << tested << " chars chi, all " << n_orbits
              << " regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.\n";
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_lemmas23_GL3_mod4(RingMod{2, 2, 4}, "GL_3(Z/4Z)", false);
    verify_lemmas23_GL3_mod4(RingF2t2{}, "GL_3(F_2[t]/(t^2))", true);
    verify_mackey_GL3_Z4();
    verify_mackey_GL2_high_level(2, 4);  // even ell=4, r=2, m=2, |G|=24,576, all 64 chars
    verify_mackey_GL2_high_level(2, 5);  // ODD ell=5, r=2, m=3 (BOTH non-field O_2 AND Heisenberg!), |G|=393,216, 25 chars
    verify_mackey_GL2_high_level(3, 3);  // ODD ell=3, r=1, m=2, p=3, |G|=314,928, 16 chars
    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "All C++17 exact assertions succeeded in " << dt << "s.\n";
    return 0;
}
