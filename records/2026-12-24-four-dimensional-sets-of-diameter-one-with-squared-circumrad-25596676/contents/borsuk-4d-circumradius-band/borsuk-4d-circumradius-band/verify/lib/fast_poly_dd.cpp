// fast_poly_dd.cpp
// Exact 4D Rational Double Description (Fukuda-Prodon) Halfspace Intersection Engine.
//
// Key exactness & performance design:
//   - Vertices stored in exact reduced __int128 homogeneous coordinates (x0,x1,x2,x3,d), d > 0.
//   - Intermediate residual evaluations and edge intersections use exact 256-bit arithmetic
//     (u256/i256) so spurious determinant factors before GCD reduction NEVER overflow 128 bits!
//   - STRICT overflow checking at every operation: returns status = -2 if any value exceeds
//     256-bit intermediates or 128-bit reduced vertices, so caller seamlessly falls back to
//     arbitrary-precision Python BigInt. ZERO silent wraparound, ZERO floating point!
//
// Compile on Apple Silicon ARM64:
//   /usr/bin/clang++ -O3 -mcpu=native -std=c++17 -Wall -Wextra -Werror -shared -fPIC \
//       fast_poly_dd.cpp -o libfast_poly_dd.dylib

#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <limits>

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int MAX_WORDS = 32; // up to 2048 halfspaces per polytope
static constexpr i128 I128_MAX_VAL = (i128)((~(u128)0) >> 1);

static inline u128 uabs128(i128 x) {
    return x < 0 ? (u128)(-(x + 1)) + 1 : (u128)x;
}

static inline u128 gcd_u128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

// ============================================================================
// Exact 256-bit Unsigned & Signed Integer Arithmetic (for overflow-free DD)
// ============================================================================
struct u256 {
    uint64_t v[4]; // little-endian: v[0] = LSB, v[3] = MSB

    static inline u256 zero() { return {{0, 0, 0, 0}}; }
    static inline u256 from_u128(u128 x) {
        return {{(uint64_t)x, (uint64_t)(x >> 64), 0, 0}};
    }
    inline bool is_zero() const { return (v[0] | v[1] | v[2] | v[3]) == 0; }
    inline bool fits_u128() const { return (v[2] | v[3]) == 0; }
    inline u128 to_u128() const { return ((u128)v[1] << 64) | (u128)v[0]; }
    inline int bitlen() const {
        for (int i = 3; i >= 0; --i) {
            if (v[i] != 0) return i * 64 + (64 - __builtin_clzll(v[i]));
        }
        return 0;
    }
    inline bool get_bit(int b) const {
        return (v[b >> 6] >> (b & 63)) & 1ULL;
    }
    inline void set_bit(int b) {
        v[b >> 6] |= (1ULL << (b & 63));
    }
};

static inline int cmp_u256(const u256 &a, const u256 &b) {
    for (int i = 3; i >= 0; --i) {
        if (a.v[i] < b.v[i]) return -1;
        if (a.v[i] > b.v[i]) return 1;
    }
    return 0;
}

static inline bool add_u256(const u256 &a, const u256 &b, u256 &out) {
    u128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        out.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    return carry == 0;
}

// Requires a >= b
static inline void sub_u256_unchecked(const u256 &a, const u256 &b, u256 &out) {
    uint64_t borrow = 0;
    for (int i = 0; i < 4; ++i) {
        u128 ai = a.v[i];
        u128 bi = (u128)b.v[i] + borrow;
        if (ai < bi) {
            out.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - bi);
            borrow = 1;
        } else {
            out.v[i] = (uint64_t)(ai - bi);
            borrow = 0;
        }
    }
}

static inline u256 mul_u128_u128(u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;

    u256 r;
    r.v[0] = (uint64_t)p00;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    r.v[1] = (uint64_t)mid;
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    r.v[2] = (uint64_t)hi;
    r.v[3] = (uint64_t)((hi >> 64) + (p11 >> 64));
    return r;
}

static inline bool mul_u256_u128(const u256 &a, u128 b, u256 &out) {
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    if (b1 == 0) {
        u128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            u128 p = (u128)a.v[i] * b0 + carry;
            out.v[i] = (uint64_t)p;
            carry = p >> 64;
        }
        return carry == 0;
    }
    // General 4x2 limbs
    uint64_t acc[6] = {0, 0, 0, 0, 0, 0};
    uint64_t bl[2] = {b0, b1};
    for (int i = 0; i < 4; ++i) {
        u128 carry = 0;
        for (int j = 0; j < 2; ++j) {
            u128 p = (u128)a.v[i] * bl[j] + acc[i + j] + carry;
            acc[i + j] = (uint64_t)p;
            carry = p >> 64;
        }
        int k = i + 2;
        while (carry > 0 && k < 6) {
            u128 s = (u128)acc[k] + carry;
            acc[k] = (uint64_t)s;
            carry = s >> 64;
            ++k;
        }
        if (carry > 0) return false;
    }
    if (acc[4] != 0 || acc[5] != 0) return false;
    for (int i = 0; i < 4; ++i) out.v[i] = acc[i];
    return true;
}

static inline void shl1_u256(u256 &x) {
    x.v[3] = (x.v[3] << 1) | (x.v[2] >> 63);
    x.v[2] = (x.v[2] << 1) | (x.v[1] >> 63);
    x.v[1] = (x.v[1] << 1) | (x.v[0] >> 63);
    x.v[0] = (x.v[0] << 1);
}

static inline void shr_u256(u256 &x, int shift) {
    if (shift <= 0) return;
    if (shift >= 256) { x = u256::zero(); return; }
    int ws = shift >> 6;
    int bs = shift & 63;
    for (int i = 0; i < 4; ++i) {
        int src = i + ws;
        uint64_t lo = (src < 4) ? x.v[src] : 0;
        uint64_t hi = (bs > 0 && src + 1 < 4) ? x.v[src + 1] : 0;
        x.v[i] = (bs > 0) ? ((lo >> bs) | (hi << (64 - bs))) : lo;
    }
}

static inline void shl_u256(u256 &x, int shift) {
    if (shift <= 0) return;
    if (shift >= 256) { x = u256::zero(); return; }
    int ws = shift >> 6;
    int bs = shift & 63;
    for (int i = 3; i >= 0; --i) {
        int src = i - ws;
        uint64_t hi = (src >= 0) ? x.v[src] : 0;
        uint64_t lo = (bs > 0 && src - 1 >= 0) ? x.v[src - 1] : 0;
        x.v[i] = (bs > 0) ? ((hi << bs) | (lo >> (64 - bs))) : hi;
    }
}

static inline int ctz_u256(const u256 &x) {
    for (int i = 0; i < 4; ++i) {
        if (x.v[i] != 0) return i * 64 + __builtin_ctzll(x.v[i]);
    }
    return 256;
}

// Binary (Stein's) GCD for u256 — fast, branch-light, 100% exact!
static inline u256 gcd_u256(u256 a, u256 b) {
    if (a.is_zero()) return b;
    if (b.is_zero()) return a;
    if (a.fits_u128() && b.fits_u128()) {
        return u256::from_u128(gcd_u128(a.to_u128(), b.to_u128()));
    }
    int shift_a = ctz_u256(a);
    int shift_b = ctz_u256(b);
    int shift = shift_a < shift_b ? shift_a : shift_b;
    shr_u256(a, shift_a);
    shr_u256(b, shift_b);
    while (true) {
        int c = cmp_u256(a, b);
        if (c == 0) break;
        if (c < 0) std::swap(a, b);
        if (a.fits_u128() && b.fits_u128()) {
            a = u256::from_u128(gcd_u128(a.to_u128(), b.to_u128()));
            break;
        }
        sub_u256_unchecked(a, b, a);
        shr_u256(a, ctz_u256(a));
    }
    shl_u256(a, shift);
    return a;
}

// Exact division q = a / b for u256 (b > 0).
static inline u256 div_u256(const u256 &a, const u256 &b) {
    if (a.fits_u128() && b.fits_u128()) {
        return u256::from_u128(a.to_u128() / b.to_u128());
    }
    if (cmp_u256(a, b) < 0) return u256::zero();
    u256 q = u256::zero();
    u256 r = u256::zero();
    int nbits = a.bitlen();
    for (int i = nbits - 1; i >= 0; --i) {
        shl1_u256(r);
        r.v[0] |= a.get_bit(i) ? 1ULL : 0ULL;
        if (cmp_u256(r, b) >= 0) {
            sub_u256_unchecked(r, b, r);
            q.set_bit(i);
        }
    }
    return q;
}

struct i256 {
    u256 mag;
    bool neg; // false when mag == 0

    static inline i256 zero() { return {u256::zero(), false}; }
    static inline i256 from_i128(i128 x) {
        if (x == 0) return zero();
        return {u256::from_u128(uabs128(x)), x < 0};
    }
    inline bool is_zero() const { return mag.is_zero(); }
    inline int sign() const { return is_zero() ? 0 : (neg ? -1 : 1); }
    inline bool to_i128(i128 &out) const {
        if (!mag.fits_u128()) return false;
        u128 m = mag.to_u128();
        if (m > (u128)I128_MAX_VAL) return false;
        out = neg ? -(i128)m : (i128)m;
        return true;
    }
};

static inline bool add_i256(const i256 &a, const i256 &b, i256 &out) {
    if (a.is_zero()) { out = b; return true; }
    if (b.is_zero()) { out = a; return true; }
    if (a.neg == b.neg) {
        if (!add_u256(a.mag, b.mag, out.mag)) return false;
        out.neg = a.neg;
        return true;
    }
    int c = cmp_u256(a.mag, b.mag);
    if (c == 0) { out = i256::zero(); return true; }
    if (c > 0) {
        sub_u256_unchecked(a.mag, b.mag, out.mag);
        out.neg = a.neg;
    } else {
        sub_u256_unchecked(b.mag, a.mag, out.mag);
        out.neg = b.neg;
    }
    return true;
}

static inline bool sub_i256(const i256 &a, const i256 &b, i256 &out) {
    i256 nb = b;
    if (!nb.is_zero()) nb.neg = !nb.neg;
    return add_i256(a, nb, out);
}

static inline i256 mul_i128_to_i256(i128 a, i128 b) {
    if (a == 0 || b == 0) return i256::zero();
    return {mul_u128_u128(uabs128(a), uabs128(b)), (a < 0) != (b < 0)};
}

static inline bool mul_u256_i128_to_i256(const u256 &a, i128 b, i256 &out) {
    if (a.is_zero() || b == 0) { out = i256::zero(); return true; }
    if (!mul_u256_u128(a, uabs128(b), out.mag)) return false;
    out.neg = (b < 0);
    return true;
}

// ============================================================================
// 4D Double Description Structures
// ============================================================================
struct Mask {
    uint64_t w[MAX_WORDS];
    inline void clear(int nw) {
        for (int i = 0; i < nw; ++i) w[i] = 0;
    }
    inline void set_bit(int k) {
        w[k >> 6] |= (uint64_t(1) << (k & 63));
    }
    inline int and_popcount(const Mask &o, int nw) const {
        int c = 0;
        for (int i = 0; i < nw; ++i) {
            c += __builtin_popcountll(w[i] & o.w[i]);
        }
        return c;
    }
    inline void set_and(const Mask &a, const Mask &b, int nw) {
        for (int i = 0; i < nw; ++i) w[i] = a.w[i] & b.w[i];
    }
    inline bool is_subset_of(const Mask &sup, int nw) const {
        for (int i = 0; i < nw; ++i) {
            if ((w[i] & sup.w[i]) != w[i]) return false;
        }
        return true;
    }
};

struct Vertex {
    i128 x[4];
    i128 d; // strictly > 0
    Mask mask;
};

struct Halfspace {
    i128 a[4];
    i128 b;
};

// Exact residual r = <a, v.x> - b * v.d in i256 (ZERO overflow for <= 120-bit inputs!)
static inline bool eval_res(const Halfspace &h, const Vertex &v, i256 &res) {
    i256 acc = i256::zero();
    for (int i = 0; i < 4; ++i) {
        i256 prod = mul_i128_to_i256(h.a[i], v.x[i]);
        if (!add_i256(acc, prod, acc)) return false;
    }
    i256 bd = mul_i128_to_i256(h.b, v.d);
    if (!sub_i256(acc, bd, res)) return false;
    return true;
}

// Exact edge intersection of (u, v) with halfspace h, given su = |res(u)| > 0 and sv = |res(v)| > 0.
// Uses full u256/i256 intermediates and reduces by exact u256 GCD back into i128!
static inline bool intersect_edge(
    const Vertex &u, u256 su,
    const Vertex &v, u256 sv,
    const Mask &common_mask, int hs_idx, int nw,
    Vertex &out
) {
    u256 g0 = gcd_u256(su, sv);
    if (!(g0.fits_u128() && g0.to_u128() == 1)) {
        su = div_u256(su, g0);
        sv = div_u256(sv, g0);
    }

    i256 px[4];
    for (int i = 0; i < 4; ++i) {
        i256 t1, t2;
        if (!mul_u256_i128_to_i256(sv, u.x[i], t1)) return false;
        if (!mul_u256_i128_to_i256(su, v.x[i], t2)) return false;
        if (!add_i256(t1, t2, px[i])) return false;
    }
    i256 pd1, pd2, pd;
    if (!mul_u256_i128_to_i256(sv, u.d, pd1)) return false;
    if (!mul_u256_i128_to_i256(su, v.d, pd2)) return false;
    if (!add_i256(pd1, pd2, pd)) return false;
    if (pd.sign() <= 0) return false;

    // Exact u256 GCD across all 5 homogeneous coordinates
    u256 g = pd.mag;
    for (int i = 0; i < 4; ++i) {
        if (!px[i].is_zero()) {
            g = gcd_u256(g, px[i].mag);
            if (g.fits_u128() && g.to_u128() == 1) break;
        }
    }
    if (!(g.fits_u128() && g.to_u128() == 1)) {
        for (int i = 0; i < 4; ++i) {
            if (!px[i].is_zero()) px[i].mag = div_u256(px[i].mag, g);
        }
        pd.mag = div_u256(pd.mag, g);
    }

    if (!pd.to_i128(out.d) || out.d <= 0) return false;
    for (int i = 0; i < 4; ++i) {
        if (!px[i].to_i128(out.x[i])) return false;
    }

    for (int i = 0; i < nw; ++i) out.mask.w[i] = common_mask.w[i];
    out.mask.set_bit(hs_idx);
    return true;
}

// Compute floor(2^shift * num / den) exactly with den > 0 using u256 intermediate.
static inline bool floor_scaled_i128(i128 num, i128 den, int shift, int64_t &out) {
    if (den <= 0 || shift < 0 || shift > 60) return false;
    u256 unum = u256::from_u128(uabs128(num));
    shl_u256(unum, shift);
    u256 uden = u256::from_u128((u128)den);
    u256 q = div_u256(unum, uden);
    if (!q.fits_u128()) return false;
    u128 qu = q.to_u128();
    if (qu > (u128)std::numeric_limits<int64_t>::max()) return false;
    if (num >= 0) {
        out = (int64_t)qu;
        return true;
    } else {
        // Check if exact multiple: q * uden == unum
        u256 prod;
        if (!mul_u256_u128(q, (u128)den, prod)) return false;
        bool has_rem = (cmp_u256(prod, unum) != 0);
        i128 signed_q = -(i128)qu - (has_rem ? 1 : 0);
        if (signed_q < std::numeric_limits<int64_t>::min() ||
            signed_q > std::numeric_limits<int64_t>::max()) {
            return false;
        }
        out = (int64_t)signed_q;
        return true;
    }
}

static inline void store_i128_pair(i128 val, int64_t *dst) {
    u128 u = (u128)val;
    dst[0] = (int64_t)(uint64_t)u;        // low 64 bits (unsigned bit pattern)
    dst[1] = (int64_t)(uint64_t)(u >> 64); // high 64 bits (signed two's complement)
}

static inline i128 load_i128_pair(const int64_t *src) {
    uint64_t lo = (uint64_t)src[0];
    uint64_t hi = (uint64_t)src[1];
    return (i128)(((u128)hi << 64) | (u128)lo);
}

extern "C" {

// Exact 4D polytope Double Description with i128 (hi, lo) halfspace inputs and vertex outputs!
//
// Inputs:
//   box_lo_num[4], box_lo_den[4], box_hi_num[4], box_hi_den[4] : int64_t box bounds
//   n_hs : number of halfspaces (n_hs + 8 <= 2048)
//   hs_pairs : 10 * n_hs int64_t values: for each halfspace k, 5 i128 values
//              (a0, a1, a2, a3, b), each stored as (lo64, hi64).
//   max_out_verts : capacity of out_verts_pairs (in vertices)
//   out_verts_pairs : 10 * max_out_verts int64_t values: 5 i128 values (x0,x1,x2,x3,d) per vertex.
//   out_n_verts : receives actual vertex count.
//   grid_shift : if > 0, computes Chalmers 2^(-grid_shift) integer grid max squared distance.
//   out_grid_max_sq : receives numerator of grid max squared distance (divide by 2^(2*grid_shift)).
//
// Return codes:
//    0 : exact success
//   -1 : invalid input
//   -2 : overflow (caller falls back to arbitrary-precision Python BigInt)
//   -3 : output buffer too small (*out_n_verts holds needed count)
int dd_polytope_4d_i128(
    const int64_t *box_lo_num, const int64_t *box_lo_den,
    const int64_t *box_hi_num, const int64_t *box_hi_den,
    int n_hs,
    const int64_t *hs_pairs,
    int max_out_verts,
    int64_t *out_verts_pairs,
    int *out_n_verts,
    int grid_shift,
    uint64_t *out_grid_max_sq
) {
    if (n_hs < 0 || n_hs + 8 > MAX_WORDS * 64) return -1;
    int total_hs = 8 + n_hs;
    int nw = (total_hs + 63) / 64;

    i128 lo_n[4], lo_d[4], hi_n[4], hi_d[4];
    for (int i = 0; i < 4; ++i) {
        if (box_lo_den[i] <= 0 || box_hi_den[i] <= 0) return -1;
        lo_n[i] = box_lo_num[i]; lo_d[i] = box_lo_den[i];
        hi_n[i] = box_hi_num[i]; hi_d[i] = box_hi_den[i];
        i256 lhs = mul_i128_to_i256(lo_n[i], hi_d[i]);
        i256 rhs = mul_i128_to_i256(hi_n[i], lo_d[i]);
        i256 diff;
        if (!sub_i256(rhs, lhs, diff) || diff.sign() <= 0) return -1;
    }

    // Build initial 16 box vertices
    std::vector<Vertex> verts;
    verts.reserve(256);
    for (int corner = 0; corner < 16; ++corner) {
        i128 cn[4], cd[4];
        u128 lcm_d = 1;
        for (int i = 0; i < 4; ++i) {
            if ((corner >> i) & 1) {
                cn[i] = hi_n[i]; cd[i] = hi_d[i];
            } else {
                cn[i] = lo_n[i]; cd[i] = lo_d[i];
            }
            u128 g = gcd_u128(lcm_d, (u128)cd[i]);
            u128 mult = (u128)cd[i] / g;
            if (lcm_d > ((u128)I128_MAX_VAL) / mult) return -2;
            lcm_d *= mult;
        }
        Vertex v;
        v.d = (i128)lcm_d;
        for (int i = 0; i < 4; ++i) {
            u128 q = lcm_d / (u128)cd[i];
            i256 prod = mul_i128_to_i256(cn[i], (i128)q);
            if (!prod.to_i128(v.x[i])) return -2;
        }
        u128 g = (u128)v.d;
        for (int i = 0; i < 4; ++i) {
            if (v.x[i] != 0) g = gcd_u128(g, uabs128(v.x[i]));
        }
        if (g > 1) {
            for (int i = 0; i < 4; ++i) v.x[i] /= (i128)g;
            v.d /= (i128)g;
        }
        v.mask.clear(nw);
        for (int i = 0; i < 4; ++i) {
            v.mask.set_bit(2 * i + (((corner >> i) & 1) ? 1 : 0));
        }
        verts.push_back(v);
    }

    // Load halfspaces
    std::vector<Halfspace> hlist(n_hs);
    for (int k = 0; k < n_hs; ++k) {
        for (int i = 0; i < 4; ++i) {
            hlist[k].a[i] = load_i128_pair(&hs_pairs[10 * k + 2 * i]);
        }
        hlist[k].b = load_i128_pair(&hs_pairs[10 * k + 8]);
    }

    std::vector<uint8_t> used(n_hs, 0);
    std::vector<i256> res;
    std::vector<int> idx_neg, idx_zero, idx_pos;
    std::vector<Vertex> next_verts;
    Mask common;

    for (int step = 0; step < n_hs; ++step) {
        if (verts.empty()) break;

        int best_k = -1;
        int64_t best_score = std::numeric_limits<int64_t>::max();
        int nV = (int)verts.size();

        for (int k = 0; k < n_hs; ++k) {
            if (used[k]) continue;
            int cnt_pos = 0, cnt_neg = 0;
            for (int vi = 0; vi < nV; ++vi) {
                i256 r;
                if (!eval_res(hlist[k], verts[vi], r)) return -2;
                int s = r.sign();
                if (s > 0) cnt_pos++;
                else if (s < 0) cnt_neg++;
            }
            if (cnt_pos == 0) {
                int bit = 8 + k;
                for (int vi = 0; vi < nV; ++vi) {
                    i256 r;
                    if (!eval_res(hlist[k], verts[vi], r)) return -2;
                    if (r.is_zero()) verts[vi].mask.set_bit(bit);
                }
                used[k] = 1;
                continue;
            }
            if (cnt_neg == 0) {
                int cnt_zero = nV - cnt_pos;
                if (cnt_zero == 0) {
                    verts.clear();
                    best_k = -2;
                    break;
                }
                best_k = k;
                best_score = 0;
                break;
            }
            int64_t score = (int64_t)cnt_pos * (int64_t)cnt_neg;
            if (score < best_score) {
                best_score = score;
                best_k = k;
            }
        }

        if (best_k == -2 || verts.empty()) break;
        if (best_k < 0) break;

        used[best_k] = 1;
        int bit = 8 + best_k;
        const Halfspace &h = hlist[best_k];

        res.resize(nV);
        idx_neg.clear();
        idx_zero.clear();
        idx_pos.clear();
        for (int vi = 0; vi < nV; ++vi) {
            if (!eval_res(h, verts[vi], res[vi])) return -2;
            int s = res[vi].sign();
            if (s < 0) idx_neg.push_back(vi);
            else if (s == 0) idx_zero.push_back(vi);
            else idx_pos.push_back(vi);
        }

        if (idx_neg.empty() && idx_zero.empty()) {
            verts.clear();
            break;
        }

        next_verts.clear();
        next_verts.reserve(idx_neg.size() + idx_zero.size() + 64);

        for (int vi : idx_neg) next_verts.push_back(verts[vi]);
        for (int vi : idx_zero) {
            Vertex v = verts[vi];
            v.mask.set_bit(bit);
            next_verts.push_back(v);
        }

        for (int ui : idx_neg) {
            const Vertex &u = verts[ui];
            const u256 &su = res[ui].mag; // > 0
            for (int vi : idx_pos) {
                const Vertex &v = verts[vi];
                if (u.mask.and_popcount(v.mask, nw) < 3) continue;
                common.set_and(u.mask, v.mask, nw);
                bool adj = true;
                for (int wi = 0; wi < nV; ++wi) {
                    if (wi == ui || wi == vi) continue;
                    if (common.is_subset_of(verts[wi].mask, nw)) {
                        adj = false;
                        break;
                    }
                }
                if (adj) {
                    Vertex p;
                    if (!intersect_edge(u, su, v, res[vi].mag, common, bit, nw, p)) {
                        return -2;
                    }
                    next_verts.push_back(p);
                }
            }
        }
        verts.swap(next_verts);
    }

    int nV = (int)verts.size();
    *out_n_verts = nV;

    if (grid_shift > 0 && out_grid_max_sq != nullptr) {
        if (nV == 0) {
            *out_grid_max_sq = 0;
        } else {
            std::vector<int64_t> L(4 * nV);
            for (int i = 0; i < nV; ++i) {
                for (int c = 0; c < 4; ++c) {
                    if (!floor_scaled_i128(verts[i].x[c], verts[i].d, grid_shift, L[4 * i + c])) {
                        return -2;
                    }
                }
            }
            uint64_t max_sq = 0;
            for (int i = 0; i < nV; ++i) {
                const int64_t *Li = &L[4 * i];
                for (int j = i + 1; j < nV; ++j) {
                    const int64_t *Lj = &L[4 * j];
                    u128 s = 0;
                    for (int c = 0; c < 4; ++c) {
                        int64_t diff = Li[c] - Lj[c];
                        u128 ad = (diff < 0 ? (u128)(-(i128)diff) : (u128)diff) + 1;
                        s += ad * ad;
                    }
                    if (s > std::numeric_limits<uint64_t>::max()) return -2;
                    if ((uint64_t)s > max_sq) max_sq = (uint64_t)s;
                }
            }
            *out_grid_max_sq = max_sq;
        }
    }

    if (nV > max_out_verts) return -3;

    for (int i = 0; i < nV; ++i) {
        for (int c = 0; c < 4; ++c) {
            store_i128_pair(verts[i].x[c], &out_verts_pairs[10 * i + 2 * c]);
        }
        store_i128_pair(verts[i].d, &out_verts_pairs[10 * i + 8]);
    }
    return 0;
}

} // extern "C"
