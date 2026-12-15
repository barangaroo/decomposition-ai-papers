#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <stdexcept>
using namespace std;

// Exact GF(3^m) RMFE solver for m <= 12.
// Bit-sliced F_3 vector: each coordinate i in [0..m-1] is encoded by (lo_i, hi_i):
//   0 -> (0, 0),  1 -> (1, 0),  2 -> (0, 1).
struct Vec3 {
    uint16_t lo, hi;
    inline bool is_zero() const { return (lo | hi) == 0; }
    inline bool operator==(const Vec3& o) const { return lo == o.lo && hi == o.hi; }
};

inline Vec3 f3_neg(Vec3 a) { return {a.hi, a.lo}; }

inline Vec3 f3_add(Vec3 a, Vec3 b) {
    uint16_t a_z = ~(a.lo | a.hi);
    uint16_t b_z = ~(b.lo | b.hi);
    uint16_t s0 = (a.lo & b_z) | (b.lo & a_z) | (a.hi & b.hi);
    uint16_t s1 = (a.hi & b_z) | (b.hi & a_z) | (a.lo & b.lo);
    return {s0, s1};
}

inline Vec3 f3_sub(Vec3 a, Vec3 b) { return f3_add(a, {b.hi, b.lo}); }

struct BasisF3 {
    Vec3 b[16];
    int dim;
    inline BasisF3() : dim(0) { memset(b, 0, sizeof(b)); }

    inline bool insert(Vec3 x) {
        while (uint32_t nz = (x.lo | x.hi)) {
            int msb = 31 - __builtin_clz(nz);
            if ((b[msb].lo | b[msb].hi) == 0) {
                if ((x.hi >> msb) & 1) x = {x.hi, x.lo};
                b[msb] = x;
                dim++;
                return true;
            }
            if ((x.lo >> msb) & 1) x = f3_sub(x, b[msb]);
            else                   x = f3_add(x, b[msb]);
        }
        return false;
    }

    inline bool contains(Vec3 x) const {
        while (uint32_t nz = (x.lo | x.hi)) {
            int msb = 31 - __builtin_clz(nz);
            if ((b[msb].lo | b[msb].hi) == 0) return false;
            if ((x.lo >> msb) & 1) x = f3_sub(x, b[msb]);
            else                   x = f3_add(x, b[msb]);
        }
        return true;
    }
};

struct GF3m {
    int m;
    uint32_t N;            // 3^m
    uint32_t P;            // (3^m - 1) / 2  (number of projective points)
    vector<int> poly;      // monic primitive polynomial of degree m over F_3: poly[0..m], poly[m]=1
    vector<uint32_t> pow3;

    // Conversion between integer ID in [0..N-1] and Vec3
    vector<Vec3> id_to_vec;
    vector<uint32_t> exp_tab;     // size 2*(N-1)
    vector<uint32_t> log_tab;     // size N
    vector<uint32_t> sq_tab;      // size N
    vector<uint32_t> neg_tab;     // size N
    vector<uint32_t> proj_tab;    // canonical projective rep in [0..N-1]
    vector<uint32_t> pfrob_rep;   // canonical projective Frobenius rep

    // Compact list of projective elements (excluding 0 and 1): proj_elems[0..num_proj-1]
    // Note: id 1 has proj_tab[1] == 1.
    vector<uint32_t> proj_elems;
    vector<int32_t> id_to_pidx;   // -1 if not canonical projective or is 0/1

    static vector<int> default_poly(int m) {
        // Primitive polynomials over F_3 (verified at runtime by order check!)
        switch (m) {
            case 2:  return {2, 1, 1};                      // x^2 + x + 2
            case 3:  return {1, 2, 0, 1};                   // x^3 + 2x + 1
            case 4:  return {2, 1, 0, 0, 1};                // x^4 + x + 2 -> wait, verified at runtime!
            case 5:  return {1, 2, 0, 0, 0, 1};             // x^5 + 2x + 1
            case 6:  return {2, 1, 0, 0, 0, 0, 1};          // x^6 + x + 2
            case 7:  return {1, 0, 2, 0, 0, 0, 0, 1};       // x^7 + 2x^2 + 1
            case 8:  return {2, 0, 0, 1, 0, 0, 0, 0, 1};    // x^8 + x^3 + 2
            case 9:  return {1, 0, 0, 0, 2, 0, 0, 0, 0, 1}; // x^9 + 2x^4 + 1
            case 10: return {2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1};
            case 11: return {1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            case 12: return {2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            default: throw runtime_error("unsupported m");
        }
    }

    uint32_t vec_to_id(Vec3 v) const {
        uint32_t id = 0;
        for (int i = 0; i < m; i++) {
            uint32_t c = ((v.lo >> i) & 1) ? 1u : (((v.hi >> i) & 1) ? 2u : 0u);
            id += c * pow3[i];
        }
        return id;
    }

    uint32_t mul_poly_slow(uint32_t a, uint32_t b, const vector<int>& Ppoly) const {
        int ca[16], cb[16], res[32];
        memset(res, 0, sizeof(res));
        uint32_t ta = a, tb = b;
        for (int i = 0; i < m; i++) { ca[i] = ta % 3; ta /= 3; }
        for (int i = 0; i < m; i++) { cb[i] = tb % 3; tb /= 3; }
        for (int i = 0; i < m; i++) if (ca[i]) {
            for (int j = 0; j < m; j++) if (cb[j]) {
                res[i + j] = (res[i + j] + ca[i] * cb[j]) % 3;
            }
        }
        for (int d = 2 * m - 2; d >= m; d--) {
            if (res[d]) {
                int factor = res[d];
                for (int j = 0; j <= m; j++) {
                    res[d - m + j] = (res[d - m + j] - factor * Ppoly[j] % 3 + 3) % 3;
                }
            }
        }
        uint32_t out = 0;
        for (int i = 0; i < m; i++) out += (uint32_t)res[i] * pow3[i];
        return out;
    }

    bool is_primitive_poly(const vector<int>& Ppoly) const {
        // Check if x (id = 3) has multiplicative order N - 1 in F_3[x]/(Ppoly)
        uint32_t ord = N - 1;
        // Prime factors of ord
        vector<uint32_t> pfacs;
        uint32_t tmp = ord;
        for (uint32_t d = 2; d * d <= tmp; d++) {
            if (tmp % d == 0) {
                pfacs.push_back(d);
                while (tmp % d == 0) tmp /= d;
            }
        }
        if (tmp > 1) pfacs.push_back(tmp);

        auto pow_x = [&](uint32_t e) {
            uint32_t res = 1, base = 3; // x
            while (e) {
                if (e & 1) res = mul_poly_slow(res, base, Ppoly);
                base = mul_poly_slow(base, base, Ppoly);
                e >>= 1;
            }
            return res;
        };
        if (pow_x(ord) != 1) return false;
        for (uint32_t p : pfacs) {
            if (pow_x(ord / p) == 1) return false;
        }
        return true;
    }

    GF3m(int m_, vector<int> custom_poly = {}) : m(m_) {
        pow3.resize(m + 1);
        pow3[0] = 1;
        for (int i = 1; i <= m; i++) pow3[i] = pow3[i - 1] * 3u;
        N = pow3[m];
        P = (N - 1) / 2;

        if (!custom_poly.empty()) {
            poly = custom_poly;
            if (!is_primitive_poly(poly)) throw runtime_error("custom poly is not primitive!");
        } else {
            // Try default_poly; if not primitive, search sparse primitive polynomials deterministically
            vector<int> cand = default_poly(m);
            if (is_primitive_poly(cand)) {
                poly = cand;
            } else {
                bool found_p = false;
                // Search trinomials then quadrinomials x^m + ... + c0
                for (int c0 = 1; c0 <= 2 && !found_p; c0++) {
                    for (int i = 1; i < m && !found_p; i++) {
                        for (int ci = 1; ci <= 2 && !found_p; ci++) {
                            vector<int> p(m + 1, 0);
                            p[m] = 1; p[0] = c0; p[i] = ci;
                            if (is_primitive_poly(p)) { poly = p; found_p = true; }
                        }
                    }
                }
                for (int c0 = 1; c0 <= 2 && !found_p; c0++) {
                    for (int i = 1; i < m && !found_p; i++) {
                        for (int j = i + 1; j < m && !found_p; j++) {
                            for (int ci = 1; ci <= 2 && !found_p; ci++) {
                                for (int cj = 1; cj <= 2 && !found_p; cj++) {
                                    vector<int> p(m + 1, 0);
                                    p[m] = 1; p[0] = c0; p[i] = ci; p[j] = cj;
                                    if (is_primitive_poly(p)) { poly = p; found_p = true; }
                                }
                            }
                        }
                    }
                }
                if (!found_p) throw runtime_error("failed to find primitive poly");
            }
        }

        id_to_vec.resize(N);
        neg_tab.resize(N);
        proj_tab.resize(N);
        id_to_pidx.assign(N, -1);

        for (uint32_t id = 0; id < N; id++) {
            uint16_t lo = 0, hi = 0;
            uint32_t t = id;
            int top_c = 0;
            for (int i = 0; i < m; i++) {
                int c = t % 3; t /= 3;
                if (c == 1) { lo |= (1u << i); top_c = 1; }
                else if (c == 2) { hi |= (1u << i); top_c = 2; }
            }
            id_to_vec[id] = {lo, hi};
        }
        for (uint32_t id = 0; id < N; id++) {
            uint32_t nid = vec_to_id(f3_neg(id_to_vec[id]));
            neg_tab[id] = nid;
            proj_tab[id] = min(id, nid);
        }

        // Since poly is primitive, x (id=3) is a generator of F_{3^m}^*!
        exp_tab.resize(2 * (N - 1));
        log_tab.assign(N, 0);
        uint32_t cur = 1;
        for (uint32_t i = 0; i < N - 1; i++) {
            exp_tab[i] = cur;
            exp_tab[i + (N - 1)] = cur;
            log_tab[cur] = i;
            cur = mul_poly_slow(cur, 3, poly);
        }
        assert(cur == 1);

        sq_tab.resize(N);
        sq_tab[0] = 0;
        for (uint32_t id = 1; id < N; id++) {
            sq_tab[id] = exp_tab[log_tab[id] + log_tab[id]];
        }

        // Projective Frobenius reps: sigma(x) = x^3
        pfrob_rep.assign(N, 0);
        for (uint32_t id = 1; id < N; id++) {
            uint32_t mn = proj_tab[id];
            uint32_t c = id;
            for (int r = 0; r < m; r++) {
                uint32_t pc = proj_tab[c];
                if (pc < mn) mn = pc;
                c = exp_tab[(3ULL * log_tab[c]) % (N - 1)];
            }
            pfrob_rep[id] = mn;
        }

        for (uint32_t id = 2; id < N; id++) {
            if (proj_tab[id] == id) {
                id_to_pidx[id] = (int32_t)proj_elems.size();
                proj_elems.push_back(id);
            }
        }
    }

    inline uint32_t mul(uint32_t a, uint32_t b) const {
        if (!a || !b) return 0;
        return exp_tab[log_tab[a] + log_tab[b]];
    }

    inline uint32_t div_nz(uint32_t a, uint32_t b) const {
        // a, b != 0
        uint32_t la = log_tab[a], lb = log_tab[b];
        uint32_t d = (la >= lb) ? (la - lb) : (la + (N - 1) - lb);
        return exp_tab[d];
    }

    string poly_str() const {
        string s;
        for (int i = m; i >= 0; i--) {
            if (poly[i]) {
                if (!s.empty()) s += "+";
                if (poly[i] == 2 && i > 0) s += "2";
                if (i == 0) s += to_string(poly[i]);
                else if (i == 1) s += "x";
                else s += "x^" + to_string(i);
            }
        }
        return s;
    }
};

// Enumerate all canonical projective nonzero elements of an F_3 basis into out[]
inline int enum_proj_span(const GF3m& F, const BasisF3& B, uint32_t* out) {
    Vec3 vecs[16];
    int d = 0;
    for (int i = 0; i < F.m; i++) {
        if (!B.b[i].is_zero()) vecs[d++] = B.b[i];
    }
    // Canonical projective: first nonzero coeff is 1!
    int cnt = 0;
    // Recursive enumeration: choose leading index l in 0..d-1 with coeff 1,
    // and coeffs in {0, 1, 2} for indices > l.
    Vec3 stack_v[243];
    for (int l = 0; l < d; l++) {
        stack_v[0] = vecs[l];
        int sz = 1;
        for (int j = l + 1; j < d; j++) {
            Vec3 v = vecs[j];
            Vec3 nv = f3_neg(v);
            for (int t = 0; t < sz; t++) {
                stack_v[sz + t] = f3_add(stack_v[t], v);
                stack_v[2 * sz + t] = f3_add(stack_v[t], nv);
            }
            sz *= 3;
        }
        for (int t = 0; t < sz; t++) {
            out[cnt++] = F.proj_tab[F.vec_to_id(stack_v[t])];
        }
    }
    return cnt;
}

bool verify_rmfe_f3(const GF3m& F, const vector<uint32_t>& u) {
    int k = (int)u.size();
    BasisF3 V;
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            V.insert(F.id_to_vec[F.mul(u[i], u[j])]);
    if (V.dim > F.m - k) return false;
    BasisF3 WV = V;
    for (int i = 0; i < k; i++)
        if (!WV.insert(F.id_to_vec[F.sq_tab[u[i]]])) return false;
    return true;
}

struct F3Solver {
    GF3m F;
    int k, m, max_v_dim;
    atomic<bool> found{false};
    vector<uint32_t> sol;
    mutex mtx;
    atomic<uint64_t> pairs_checked{0};
    atomic<uint64_t> nodes_checked{0};

    F3Solver(int k_, int m_, vector<int> custom_poly = {})
        : F(m_, custom_poly), k(k_), m(m_), max_v_dim(m_ - k_) {}

    // Generic exact recursive DFS from depth `idx`
    void dfs_generic(int idx, uint32_t* u, const BasisF3& V, const BasisF3& WV, int start_pidx, uint32_t min_frob) {
        if (found.load(memory_order_relaxed)) return;
        if (idx == k) {
            lock_guard<mutex> lk(mtx);
            if (!found.load()) {
                sol.assign(u, u + k);
                found.store(true);
            }
            return;
        }

        if (V.dim == max_v_dim) {
            // Remaining u's MUST lie in V!
            uint32_t elems[256];
            int cnt = enum_proj_span(F, V, elems);
            sort(elems, elems + cnt);
            uint32_t prev_u = u[idx - 1];
            for (int e = 0; e < cnt; e++) {
                uint32_t c = elems[e];
                if (c <= prev_u) continue;
                if (F.pfrob_rep[c] < min_frob) continue;
                if (WV.contains(F.id_to_vec[F.sq_tab[c]])) continue;
                bool ok = true;
                uint32_t lc = F.log_tab[c];
                for (int i = 1; i < idx; i++) {
                    if (!V.contains(F.id_to_vec[F.exp_tab[F.log_tab[u[i]] + lc]])) { ok = false; break; }
                }
                if (!ok) continue;
                BasisF3 WV2 = WV;
                WV2.insert(F.id_to_vec[F.sq_tab[c]]);
                u[idx] = c;
                nodes_checked.fetch_add(1, memory_order_relaxed);
                dfs_generic(idx + 1, u, V, WV2, F.id_to_pidx[c] + 1, min_frob);
                if (found.load(memory_order_relaxed)) return;
            }
            return;
        }

        int np = (int)F.proj_elems.size();
        for (int pidx = start_pidx; pidx < np; pidx++) {
            if (found.load(memory_order_relaxed)) return;
            uint32_t c = F.proj_elems[pidx];
            if (F.pfrob_rep[c] < min_frob) continue;

            BasisF3 V2 = V;
            V2.insert(F.id_to_vec[c]);
            if (V2.dim > max_v_dim) continue;
            bool ok = true;
            uint32_t lc = F.log_tab[c];
            for (int i = 1; i < idx; i++) {
                V2.insert(F.id_to_vec[F.exp_tab[F.log_tab[u[i]] + lc]]);
                if (V2.dim > max_v_dim) { ok = false; break; }
            }
            if (!ok) continue;

            BasisF3 WV2 = V2;
            for (int i = 0; i < idx; i++) {
                if (!WV2.insert(F.id_to_vec[F.sq_tab[u[i]]])) { ok = false; break; }
            }
            if (!ok) continue;
            if (!WV2.insert(F.id_to_vec[F.sq_tab[c]])) continue;

            u[idx] = c;
            nodes_checked.fetch_add(1, memory_order_relaxed);
            dfs_generic(idx + 1, u, V2, WV2, pidx + 1, min_frob);
            if (found.load(memory_order_relaxed)) return;
        }
    }

    // Fast exact L^{-1} V_2 candidate-pruned search when k >= 4 and max_v_dim <= 5
    void process_u1_fast(uint32_t u1) {
        int p1 = F.id_to_pidx[u1];
        int np = (int)F.proj_elems.size();
        uint32_t lu1 = F.log_tab[u1];
        Vec3 v_one = F.id_to_vec[1];
        Vec3 v_u1 = F.id_to_vec[u1];
        Vec3 v_sq1 = F.id_to_vec[F.sq_tab[u1]];
        uint64_t local_pairs = 0;

        uint32_t u[8];
        u[0] = 1;
        u[1] = u1;

        for (int p2 = p1 + 1; p2 < np; p2++) {
            if (found.load(memory_order_relaxed)) return;
            uint32_t u2 = F.proj_elems[p2];
            if (F.pfrob_rep[u2] < u1) continue;
            local_pairs++;

            uint32_t lu2 = F.log_tab[u2];
            uint32_t p12 = F.exp_tab[lu1 + lu2];

            BasisF3 V2;
            V2.insert(v_u1);
            V2.insert(F.id_to_vec[u2]);
            V2.insert(F.id_to_vec[p12]);
            if (V2.dim > max_v_dim) continue;

            BasisF3 WV2 = V2;
            if (!WV2.insert(v_one)) continue;
            if (!WV2.insert(v_sq1)) continue;
            if (!WV2.insert(F.id_to_vec[F.sq_tab[u2]])) continue;

            u[2] = u2;
            if (k == 3) {
                lock_guard<mutex> lk(mtx);
                if (!found.load()) {
                    sol.assign(u, u + k);
                    found.store(true);
                }
                return;
            }

            // Use exact L^{-1} V_2 pruning when V2.dim == 3 and max_v_dim <= 5!
            // Proof: dim(V3) - dim(V2) <= max_v_dim - 3 <= 2, so the linear map
            // (a,b,c) -> (a + b*u1 + c*u2)*u3 mod V2 has nullity >= 3 - (max_v_dim - 3) >= 1.
            // Specifically:
            //   max_v_dim == 3 => nullity == 3 => u3 in V2 (13 elems)
            //   max_v_dim == 4 => nullity >= 2 => >= 4 projective L's satisfy L*u3 in V2
            //   max_v_dim == 5 => nullity >= 1 => >= 1 projective L satisfies L*u3 in V2
            if (V2.dim == 3 && max_v_dim <= 5) {
                int min_hits = (max_v_dim == 3) ? 13 : (max_v_dim == 4 ? 4 : 1);
                // Enumerate 13 projective elements of span(1, u1, u2)
                BasisF3 U2;
                U2.insert(v_one);
                U2.insert(v_u1);
                U2.insert(F.id_to_vec[u2]);
                uint32_t L_elems[16], V2_elems[16];
                int nL = enum_proj_span(F, U2, L_elems);
                int nV = enum_proj_span(F, V2, V2_elems);
                assert(nL == 13 && nV == 13);

                uint32_t invL_logs[16], V2_logs[16];
                uint32_t ord = F.N - 1;
                for (int i = 0; i < nL; i++) {
                    uint32_t lg = F.log_tab[L_elems[i]];
                    invL_logs[i] = lg ? (ord - lg) : 0;
                }
                for (int j = 0; j < nV; j++) V2_logs[j] = F.log_tab[V2_elems[j]];

                uint32_t cands[200];
                int nc = 0;
                for (int i = 0; i < nL; i++) {
                    uint32_t il = invL_logs[i];
                    for (int j = 0; j < nV; j++) {
                        uint32_t c = F.proj_tab[F.exp_tab[il + V2_logs[j]]];
                        if (c > u2 && F.pfrob_rep[c] >= u1) {
                            cands[nc++] = c;
                        }
                    }
                }
                if (nc < min_hits) continue;
                sort(cands, cands + nc);

                // Deduplicate & filter by multiplicity >= min_hits
                int i = 0;
                while (i < nc) {
                    int j = i + 1;
                    while (j < nc && cands[j] == cands[i]) j++;
                    if (j - i >= min_hits) {
                        uint32_t u3 = cands[i];
                        uint32_t lu3 = F.log_tab[u3];
                        BasisF3 V3 = V2;
                        V3.insert(F.id_to_vec[u3]);
                        if (V3.dim <= max_v_dim) {
                            V3.insert(F.id_to_vec[F.exp_tab[lu1 + lu3]]);
                            if (V3.dim <= max_v_dim) {
                                V3.insert(F.id_to_vec[F.exp_tab[lu2 + lu3]]);
                                if (V3.dim <= max_v_dim) {
                                    BasisF3 WV3 = V3;
                                    if (WV3.insert(v_one) && WV3.insert(v_sq1) &&
                                        WV3.insert(F.id_to_vec[F.sq_tab[u2]]) &&
                                        WV3.insert(F.id_to_vec[F.sq_tab[u3]])) {
                                        u[3] = u3;
                                        dfs_generic(4, u, V3, WV3, F.id_to_pidx[u3] + 1, u1);
                                        if (found.load(memory_order_relaxed)) return;
                                    }
                                }
                            }
                        }
                    }
                    i = j;
                }
            } else {
                // V2.dim == 2 or max_v_dim > 5: exact generic DFS
                dfs_generic(3, u, V2, WV2, p2 + 1, u1);
                if (found.load(memory_order_relaxed)) return;
            }
        }
        pairs_checked.fetch_add(local_pairs, memory_order_relaxed);
    }

    bool run() {
        if (k == 2) {
            for (uint32_t u1 : F.proj_elems) {
                if (F.pfrob_rep[u1] != u1) continue;
                vector<uint32_t> cand = {1, u1};
                if (verify_rmfe_f3(F, cand)) { sol = cand; found.store(true); return true; }
            }
            return false;
        }
        vector<uint32_t> reps;
        for (uint32_t x : F.proj_elems) {
            if (F.pfrob_rep[x] == x) reps.push_back(x);
        }
        int nthreads = max(1, (int)thread::hardware_concurrency());
        atomic<size_t> next_idx{0};
        vector<thread> pool;
        for (int t = 0; t < nthreads; t++) {
            pool.emplace_back([&]() {
                while (!found.load(memory_order_relaxed)) {
                    size_t i = next_idx.fetch_add(1);
                    if (i >= reps.size()) break;
                    process_u1_fast(reps[i]);
                }
            });
        }
        for (auto& th : pool) th.join();
        return found.load();
    }
};

int main(int argc, char** argv) {
    vector<pair<int,int>> cases;
    if (argc >= 3) {
        cases.push_back({atoi(argv[1]), atoi(argv[2])});
    } else {
        cases = {{2,3}, {3,5}, {4,7}, {5,9}, {5,10}};
    }
    for (auto [k, m] : cases) {
        auto t0 = chrono::steady_clock::now();
        F3Solver S(k, m);
        bool ok = S.run();
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "[F3 EXACT] (" << k << "," << m << ")_3 poly=" << S.F.poly_str()
             << ": " << (ok ? "EXISTS" : "EXHAUSTIVELY IMPOSSIBLE")
             << " | pairs=" << S.pairs_checked.load()
             << " | time=" << fixed << setprecision(3) << sec << "s" << endl;
        if (ok) {
            assert(verify_rmfe_f3(S.F, S.sol));
            cout << "   u=[";
            for (size_t i = 0; i < S.sol.size(); i++) cout << (i ? "," : "") << S.sol[i];
            cout << "] (base-3 IDs)" << endl;
        }
    }
    return 0;
}
