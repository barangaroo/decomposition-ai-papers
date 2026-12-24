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
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
static constexpr uint8_t GF4_FROB[4] = {0, 1, 3, 2};
using Mat = vector<vector<uint8_t>>;

static Mat rref(Mat A) {
    int m = static_cast<int>(A.size());
    int n = static_cast<int>(A[0].size());
    int r = 0;
    for (int c = 0; c < n && r < m; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i) if (A[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(A[r], A[piv]);
        uint8_t inv = GF4_INV[A[r][c]];
        for (int j = c; j < n; ++j) A[r][j] = GF4_MUL[A[r][j]][inv];
        for (int i = 0; i < m; ++i) {
            if (i != r && A[i][c]) {
                uint8_t f = A[i][c];
                for (int j = c; j < n; ++j) A[i][j] ^= GF4_MUL[f][A[r][j]];
            }
        }
        ++r;
    }
    return A;
}

static Mat gf4_dual(Mat G) {
    G = rref(std::move(G));
    int k = static_cast<int>(G.size());
    int n = static_cast<int>(G[0].size());
    vector<int> piv_cols;
    vector<bool> is_piv(n, false);
    for (int i = 0; i < k; ++i)
        for (int c = 0; c < n; ++c)
            if (G[i][c]) { piv_cols.push_back(c); is_piv[c] = true; break; }
    vector<int> free_cols;
    for (int c = 0; c < n; ++c) if (!is_piv[c]) free_cols.push_back(c);
    Mat H(n - k, vector<uint8_t>(n, 0));
    for (int i = 0; i < n - k; ++i) {
        int fc = free_cols[i];
        H[i][fc] = 1;
        for (int j = 0; j < k; ++j) H[i][piv_cols[j]] = G[j][fc];
    }
    return H;
}

static Mat permute_cols(const Mat& G, const array<int, 15>& p) {
    Mat R(G.size(), vector<uint8_t>(15, 0));
    for (size_t i = 0; i < G.size(); ++i)
        for (int j = 0; j < 15; ++j) R[i][p[j]] = G[i][j];
    return R;
}

static Mat frob_mat(Mat G) {
    for (auto& r : G) for (auto& x : r) x = GF4_FROB[x];
    return G;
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

static inline uint32_t apply_perm_mask(uint32_t m, const array<int, 15>& p) {
    uint32_t r = 0;
    while (m) {
        int b = __builtin_ctz(m);
        r |= (1u << p[b]);
        m &= m - 1;
    }
    return r;
}

// Generate all projective codewords (normalized first nonzero entry == 1) in bit-sliced (lo, hi) form
struct Codewords {
    vector<uint32_t> lo, hi, supp;
    vector<uint8_t> wt;
};

static Codewords gen_projective_codewords(const Mat& M, int max_wt = 15) {
    int k = static_cast<int>(M.size());
    int n = static_cast<int>(M[0].size());
    vector<uint32_t> rlo(k, 0), rhi(k, 0);
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < n; ++j) {
            if (M[i][j] & 1) rlo[i] |= (1u << j);
            if (M[i][j] & 2) rhi[i] |= (1u << j);
        }
    vector<uint32_t> clo = {0}, chi = {0};
    clo.reserve(1u << (2 * k));
    chi.reserve(1u << (2 * k));
    for (int i = 0; i < k; ++i) {
        size_t sz = clo.size();
        uint32_t slo[4] = {0, rlo[i], rhi[i], rlo[i] ^ rhi[i]};
        uint32_t shi[4] = {0, rhi[i], rlo[i] ^ rhi[i], rlo[i]};
        for (int s = 1; s <= 3; ++s)
            for (size_t idx = 0; idx < sz; ++idx) {
                clo.push_back(clo[idx] ^ slo[s]);
                chi.push_back(chi[idx] ^ shi[s]);
            }
    }
    Codewords cw;
    for (size_t idx = 1; idx < clo.size(); ++idx) {
        uint32_t m = clo[idx] | chi[idx];
        int w = __builtin_popcount(m);
        if (w > max_wt) continue;
        // Projective normalization: value at lowest set bit must be 1 (lo bit set, hi bit 0)
        int lb = __builtin_ctz(m);
        uint8_t val = static_cast<uint8_t>(((clo[idx] >> lb) & 1u) | (((chi[idx] >> lb) & 1u) << 1));
        if (val != 1) continue;
        cw.lo.push_back(clo[idx]);
        cw.hi.push_back(chi[idx]);
        cw.supp.push_back(m);
        cw.wt.push_back(static_cast<uint8_t>(w));
    }
    return cw;
}

// Bit-sliced GF(4) Hadamard product:
// 0=00, 1=01 (lo=1,hi=0), 2=10 (lo=0,hi=1), 3=11 (lo=1,hi=1)
// Check exact truth table:
// z_lo = (a_lo & b_lo) ^ (a_hi & b_hi) ? Let's check.
// 1*1=1(01): (1&1)^(0&0)=1. 1*2=2(10): (1&0)^(0&1)=0. 2*2=3(11): (0&0)^(1&1)=1. 3*3=2(10): (1&1)^(1&1)=0.
// 1*3=3(11): (1&1)^(0&1)=1. 2*3=1(01): (0&1)^(1&1)=1. EXACT.
// z_hi = (a_lo & b_hi) ^ (a_hi & b_lo) ^ (a_hi & b_hi) ? Check.
// 1*1: 0^0^0=0. 1*2: 1^0^0=1. 2*2: 0^0^1=1. 3*3: 1^1^1=1. 1*3: 1^0^0=1. 2*3: 0^1^1=0. EXACT.
static inline void gf4_hadamard(uint32_t alo, uint32_t ahi, uint32_t blo, uint32_t bhi,
                                uint32_t& zlo, uint32_t& zhi) {
    uint32_t hh = ahi & bhi;
    zlo = (alo & blo) ^ hh;
    zhi = (alo & bhi) ^ (ahi & blo) ^ hh;
}

// General determinant nonzero check for k x k matrix over GF(4)
static bool det_nz(vector<vector<uint8_t>> A) {
    int k = static_cast<int>(A.size());
    for (int c = 0; c < k; ++c) {
        int piv = -1;
        for (int i = c; i < k; ++i) if (A[i][c]) { piv = i; break; }
        if (piv == -1) return false;
        if (piv != c) swap(A[c], A[piv]);
        uint8_t inv = GF4_INV[A[c][c]];
        for (int i = c + 1; i < k; ++i) {
            if (A[i][c]) {
                uint8_t f = GF4_MUL[A[i][c]][inv];
                for (int j = c + 1; j < k; ++j) A[i][j] ^= GF4_MUL[f][A[c][j]];
            }
        }
    }
    return true;
}

// Exhaustive exact trilinear Schur-product exclusion for ANY (G1, G2, G3_base) of parameters [n, k]_4!
// Tests ALL 3^{n-1} diagonal scalings D3 (with D3[0] = 1).
// Returns exact number of surviving scalings D3 that define a division algebra.
static uint64_t test_triple_exact(const Mat& G1, const Mat& G2, const Mat& G3_base,
                                  int d_dual_min, int max_dual_wt_sieve,
                                  uint64_t& killed_by_sieve, uint64_t& det_checked) {
    int k = static_cast<int>(G1.size());
    int n = static_cast<int>(G1[0].size());
    uint64_t total_scalings = 1;
    uint64_t pow3[16];
    pow3[0] = 1;
    for (int i = 1; i <= n; ++i) pow3[i] = pow3[i - 1] * 3ULL;
    total_scalings = pow3[n - 1];

    Mat H3 = gf4_dual(G3_base);
    // Index all projective codewords of H3 up to weight max_dual_wt_sieve by their support.
    auto H3_cw = gen_projective_codewords(H3, max_dual_wt_sieve);
    // Group by support (there may be multiple projective dual codewords on the same support if wt > d_dual_min.)
    map<uint32_t, vector<pair<uint32_t, uint32_t>>> h3_by_supp;
    for (size_t i = 0; i < H3_cw.supp.size(); ++i) {
        h3_by_supp[H3_cw.supp[i]].push_back({H3_cw.lo[i], H3_cw.hi[i]});
    }
    // Fast bitset/array of active dual supports
    vector<uint8_t> has_h3(1u << n, 0);
    for (const auto& [m, _] : h3_by_supp) has_h3[m] = 1;

    // Bitset of alive scalings (1 = alive, 0 = killed.)
    vector<uint8_t> alive(total_scalings, 1);
    uint64_t alive_cnt = total_scalings;

    // Generate all projective codewords of G1 and G2
    auto cw1 = gen_projective_codewords(G1, n);
    auto cw2 = gen_projective_codewords(G2, n);

    // Helper to kill all scalings D3 (D3[0]=1, D3[j] in {1,2,3} encoded as digit 0,1,2 -> val=digit+1)
    // such that D3|_S is proportional to req|_S (where S = support of collision, |S| = w).
    // Specifically: req[j] = h[j] * inv(z[j]) for j in S.
    // D3|_S == lam * req|_S for lam in {1, 2, 3}.
    // If 0 in S: lam is uniquely fixed by lam * req[0] = 1 -> lam = inv(req[0]), fixing the other w-1 coords.
    // If 0 not in S: all 3 values of lam in {1, 2, 3} fix all w coords in S.
    auto kill_pattern = [&](uint32_t supp, uint32_t zlo, uint32_t zhi, uint32_t hlo, uint32_t hhi) {
        int coords[16], nc = 0;
        uint8_t req[16];
        bool has0 = (supp & 1u) != 0;
        for (int j = 0; j < n; ++j) {
            if (supp & (1u << j)) {
                uint8_t zv = static_cast<uint8_t>(((zlo >> j) & 1u) | (((zhi >> j) & 1u) << 1));
                uint8_t hv = static_cast<uint8_t>(((hlo >> j) & 1u) | (((hhi >> j) & 1u) << 1));
                coords[nc] = j;
                req[nc] = GF4_MUL[hv][GF4_INV[zv]];
                nc++;
            }
        }
        // Free coordinates in {1..n-1} \ S
        int free_c[16], nf = 0;
        for (int j = 1; j < n; ++j) if (!(supp & (1u << j))) free_c[nf++] = j;

        // Enumerate lam in {1,2,3} (or single lam if 0 in S)
        uint8_t lam_list[3];
        int nlam = 0;
        if (has0) {
            lam_list[0] = GF4_INV[req[0]];
            nlam = 1;
        } else {
            lam_list[0] = 1; lam_list[1] = 2; lam_list[2] = 3;
            nlam = 3;
        }

        // Precompute strides of free coordinates in base-3 index (coord j in 1..n-1 has digit at pow3[j-1])
        uint64_t f_stride[16];
        for (int i = 0; i < nf; ++i) f_stride[i] = pow3[free_c[i] - 1];

        for (int li = 0; li < nlam; ++li) {
            uint8_t lam = lam_list[li];
            uint64_t base_idx = 0;
            for (int i = 0; i < nc; ++i) {
                if (coords[i] == 0) continue;
                uint8_t d = GF4_MUL[lam][req[i]]; // in {1,2,3}
                base_idx += static_cast<uint64_t>(d - 1) * pow3[coords[i] - 1];
            }
            // Recursive/iterative loop over 3^nf free coordinates
            uint64_t tot_free = pow3[nf];
            // Fast Gray/odometer walk over free coords.
            uint8_t dig[16]{};
            uint64_t cur = base_idx;
            for (uint64_t step = 0; step < tot_free; ++step) {
                if (alive[cur]) { alive[cur] = 0; alive_cnt--; }
                // Increment base-3 odometer
                for (int i = 0; i < nf; ++i) {
                    if (dig[i] < 2) { dig[i]++; cur += f_stride[i]; break; }
                    else { dig[i] = 0; cur -= 2 * f_stride[i]; }
                }
            }
        }
    };

    // Sort codewords by weight so lightest pairs (most likely to hit wt 6, 7, 8!) are tested FIRST.
    vector<size_t> ord1(cw1.supp.size()), ord2(cw2.supp.size());
    for (size_t i = 0; i < ord1.size(); ++i) ord1[i] = i;
    for (size_t i = 0; i < ord2.size(); ++i) ord2[i] = i;
    sort(ord1.begin(), ord1.end(), [&](size_t a, size_t b){ return cw1.wt[a] < cw1.wt[b]; });
    sort(ord2.begin(), ord2.end(), [&](size_t a, size_t b){ return cw2.wt[a] < cw2.wt[b]; });

    // Sieve pass: find collisions u * v with supp(u * v) in h3_by_supp.
    // Stop immediately as soon as alive_cnt == 0!
    // Deduplicate (supp, normalized z) so we don't kill the same pattern twice.
    set<tuple<uint32_t, uint32_t, uint32_t>> seen_z;
    for (size_t ii = 0; ii < ord1.size() && alive_cnt > 0; ++ii) {
        size_t i = ord1[ii];
        uint32_t alo = cw1.lo[i], ahi = cw1.hi[i], as = cw1.supp[i];
        for (size_t jj = 0; jj < ord2.size() && alive_cnt > 0; ++jj) {
            size_t j = ord2[jj];
            uint32_t s = as & cw2.supp[j];
            int w = __builtin_popcount(s);
            if (w < d_dual_min || w > max_dual_wt_sieve) continue;
            if (!has_h3[s]) continue;
            uint32_t zlo, zhi;
            gf4_hadamard(alo, ahi, cw2.lo[j], cw2.hi[j], zlo, zhi);
            // Normalize z so lowest set bit is 1
            int lb = __builtin_ctz(s);
            uint8_t v0 = static_cast<uint8_t>(((zlo >> lb) & 1u) | (((zhi >> lb) & 1u) << 1));
            if (v0 == 2) { uint32_t t = zlo; zlo = t ^ zhi; zhi = t; }      // mul by inv(2)=3
            else if (v0 == 3) { uint32_t t = zlo; zlo = zhi; zhi = t ^ zhi; } // mul by inv(3)=2
            if (!seen_z.insert({s, zlo, zhi}).second) continue;
            for (const auto& [hlo, hhi] : h3_by_supp[s]) {
                kill_pattern(s, zlo, zhi, hlo, hhi);
                if (alive_cnt == 0) break;
            }
        }
    }
    killed_by_sieve = total_scalings - alive_cnt;
    det_checked = alive_cnt;

    if (alive_cnt == 0) return 0;

    // Exact spread-set determinant check on ALL remaining alive scalings D3!
    // (Note: C3 = D3 * G3_base defines a division algebra iff det(G1 * diag(D3 * w) * G2^T) != 0 for ALL projective w in G3_base.)
    auto cw3 = gen_projective_codewords(G3_base, n);
    uint64_t survivors = 0;
    for (uint64_t idx = 0; idx < total_scalings; ++idx) {
        if (!alive[idx]) continue;
        array<uint8_t, 16> D{};
        D[0] = 1;
        uint64_t tmp = idx;
        for (int j = 1; j < n; ++j) { D[j] = static_cast<uint8_t>((tmp % 3) + 1); tmp /= 3; }
        bool all_inv = true;
        for (size_t wi = 0; wi < cw3.supp.size(); ++wi) {
            uint32_t lo = cw3.lo[wi], hi = cw3.hi[wi], m = cw3.supp[wi];
            vector<vector<uint8_t>> M(k, vector<uint8_t>(k, 0));
            for (int r = 0; r < n; ++r) {
                if (!(m & (1u << r))) continue;
                uint8_t wv = static_cast<uint8_t>(((lo >> r) & 1u) | (((hi >> r) & 1u) << 1));
                uint8_t dw = GF4_MUL[D[r]][wv];
                for (int a = 0; a < k; ++a) {
                    uint8_t g1a = GF4_MUL[G1[a][r]][dw];
                    if (!g1a) continue;
                    for (int b = 0; b < k; ++b) M[a][b] ^= GF4_MUL[g1a][G2[b][r]];
                }
            }
            if (!det_nz(std::move(M))) { all_inv = false; break; }
        }
        if (all_inv) survivors++;
    }
    return survivors;
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // === POSITIVE CONTROL #1: [6, 3, 4]_4 Hexacode (known rank-6 F_{4^3}/F_4!) ===
    {
        Mat GH = {
            {1,0,0,1,1,1},
            {0,1,0,1,2,3},
            {0,0,1,1,3,2}
        };
        // From f4-5-rank-lower-bound REPORT.md positive control: G1=G2=GH, G3=G3_base
        // Actually check with G3_base = GH (wait: GH is self-dual? Check. We know rank-6 uses G3 = hexacode with perm.)
        // Take G3_witness from REPORT.md: rows [0,1,0,0,1,1], [0,0,1,0,2,1], [0,0,0,1,1,2]
        Mat G3_w = {
            {0,1,0,0,1,1},
            {0,0,1,0,2,1},
            {0,0,0,1,1,2}
        };
        uint64_t ks = 0, dc = 0;
        uint64_t surv = test_triple_exact(GH, GH, G3_w, 4, 4, ks, dc);
        cout << "POSITIVE CONTROL ([6,3,4]_4 F_{4^3}/F_4): 3^5=243 scalings, sieve_killed="
             << ks << ", det_checked=" << dc << ", SURVIVORS=" << surv << " (expected >= 1!)\n";
        if (surv == 0) { cerr << "POSITIVE CONTROL FAILED.\n"; return 1; }
    }

    // === POSITIVE CONTROL #2: [8, 4, 4]_4 Elliptic code (known rank-8 F_{4^4}/F_4!) ===
    {
        Mat G1 = {
            {1,1,1,1,1,1,1,0},
            {0,1,1,2,2,3,3,0},
            {1,2,3,2,3,2,3,0},
            {0,1,1,3,3,2,2,1}
        };
        Mat G3 = {
            {1,0,0,2,0,1,0,1},
            {0,1,0,3,0,3,1,1},
            {0,0,1,3,0,0,3,2},
            {0,0,0,0,1,2,1,1}
        };
        uint64_t ks = 0, dc = 0;
        uint64_t surv = test_triple_exact(G1, G1, G3, 4, 5, ks, dc);
        cout << "POSITIVE CONTROL ([8,4,4]_4 F_{4^4}/F_4): 3^7=2187 scalings, sieve_killed="
             << ks << ", det_checked=" << dc << ", SURVIVORS=" << surv << " (expected >= 1!)\n\n";
        if (surv == 0) { cerr << "POSITIVE CONTROL #2 FAILED.\n"; return 1; }
    }

    // === NOW RUN EXHAUSTIVE TRILINEAR SCHUR-PRODUCT EXCLUSION ON ALL 32 CANDIDATE TRIPLES OF [15, 7, 7]_4! ===
    vector<Mat> Gs = {
        { // M_0
            {1,0,0,0,0,0,0,1,2,1,1,1,1,0,0},
            {0,1,0,0,0,0,0,1,1,2,1,0,2,1,0},
            {0,0,1,0,0,0,0,1,2,3,1,2,0,2,1},
            {0,0,0,1,0,0,0,1,0,1,2,0,1,2,1},
            {0,0,0,0,1,0,0,1,3,2,0,1,1,1,2},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        },
        { // M_1
            {1,0,0,0,0,0,0,1,2,2,1,1,1,0,0},
            {0,1,0,0,0,0,0,1,3,1,2,1,0,2,0},
            {0,0,1,0,0,0,0,1,0,2,1,3,2,1,1},
            {0,0,0,1,0,0,0,1,1,3,3,1,0,0,2},
            {0,0,0,0,1,0,0,1,3,1,3,0,3,1,2},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        }
    };

    // Load classes_15_7_7.txt and mi_pair_orbits_15_7_7.txt to reconstruct the exact 8 support-triple coset reps.
    struct SuppClass { vector<uint32_t> S7, S8, S6d; vector<array<int, 15>> aut; };
    vector<SuppClass> sc(2);
    {
        ifstream in(pkg_in("classes_15_7_7.txt"));
        string line; int cur = -1;
        while (getline(in, line)) {
            istringstream iss(line); string tag; iss >> tag;
            if (tag == "CLASS") { string nm; iss >> nm; cur = (nm == "M_0") ? 0 : (nm == "M_1" ? 1 : -1); }
            else if (cur >= 0) {
                int n; iss >> n; vector<uint32_t> v(n);
                for (int i = 0; i < n; ++i) iss >> v[i];
                if (tag == "S7") sc[cur].S7 = std::move(v);
                else if (tag == "S8") sc[cur].S8 = std::move(v);
                else if (tag == "S6D") sc[cur].S6d = std::move(v);
            }
        }
    }
    // Compute Aut(S7, S8, S6d) for M_0 and M_1
    for (int ci = 0; ci < 2; ++ci) {
        auto& C = sc[ci];
        vector<uint8_t> in7(32768, 0), in8(32768, 0), in6(32768, 0);
        for (uint32_t m : C.S7) in7[m] = 1;
        for (uint32_t m : C.S8) in8[m] = 1;
        for (uint32_t m : C.S6d) in6[m] = 1;
        uint8_t p7[15][15]{}, p6[15][15]{}, t7[15][15][15]{}, t6[15][15][15]{};
        array<int, 15> d7{}, d6{};
        for (uint32_t m : C.S7) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d7[i]++;
        for (uint32_t m : C.S6d) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d6[i]++;
        for (int i = 0; i < 15; ++i) for (int j = 0; j < 15; ++j) {
            uint32_t m = (1u << i) | (1u << j);
            for (uint32_t b : C.S7) if ((b & m) == m) p7[i][j]++;
            for (uint32_t b : C.S6d) if ((b & m) == m) p6[i][j]++;
        }
        for (int i = 0; i < 15; ++i) for (int j = i + 1; j < 15; ++j) for (int l = j + 1; l < 15; ++l) {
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
        for (int i = 0; i < 15; ++i) for (int j = 0; j < 15; ++j) if (sig[i] == sig[j]) cands[i].push_back(j);
        array<int, 15> p{}; p.fill(-1); bool used[15]{};
        auto dfs = [&](auto&& self, int u) -> void {
            if (u == 15) {
                for (uint32_t m : C.S6d) if (!in6[apply_perm_mask(m, p)]) return;
                for (uint32_t m : C.S7) if (!in7[apply_perm_mask(m, p)]) return;
                for (uint32_t m : C.S8) if (!in8[apply_perm_mask(m, p)]) return;
                C.aut.push_back(p); return;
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
                p[u] = v; used[v] = true; self(self, u + 1); used[v] = false; p[u] = -1;
            }
        };
        dfs(dfs, 0);
    }

    // Load pair reps and build all exact 3-mode candidate triples (ci, orbit_id, p2, p3_coset_rep, f2, f3)
    struct TripleJob {
        int ci, orb_id, coset_id, f2, f3;
        array<int, 15> p2, p3;
    };
    vector<TripleJob> jobs;
    {
        ifstream in(pkg_in("mi_pair_orbits_15_7_7.txt"));
        map<pair<int, int>, vector<array<int, 15>>> reps;
        string tag;
        while (in >> tag) {
            if (tag == "PAIR") {
                int ia, ib; size_t cnt; uint64_t tot;
                in >> ia >> ib >> cnt >> tot;
                for (size_t k = 0; k < cnt; ++k) {
                    array<int, 15> p{};
                    for (int i = 0; i < 15; ++i) in >> p[i];
                    reps[{ia, ib}].push_back(p);
                }
            }
        }
        for (int ci : {0, 1}) {
            const auto& C = sc[ci];
            set<array<int, 15>> all_mi;
            for (const auto& r : reps[{ci, ci}]) {
                for (const auto& g : C.aut)
                    for (const auto& h : C.aut) {
                        all_mi.insert(compose(g, compose(r, h)));
                        all_mi.insert(compose(g, compose(invert_perm(r), h)));
                    }
            }
            for (size_t oi = 0; oi < reps[{ci, ci}].size(); ++oi) {
                const auto& p2 = reps[{ci, ci}][oi];
                auto p2_inv = invert_perm(p2);
                // Find all distinct right-cosets p3 * Aut(C) with p3 in all_mi and p2^{-1} o p3 in all_mi
                set<array<int, 15>> p3_cosets;
                for (const auto& p3 : all_mi) {
                    if (all_mi.count(compose(p2_inv, p3))) {
                        array<int, 15> canon = p3;
                        for (const auto& h : C.aut) {
                            auto q = compose(p3, h);
                            if (q < canon) canon = q;
                        }
                        p3_cosets.insert(canon);
                    }
                }
                int cid = 0;
                for (const auto& p3 : p3_cosets) {
                    for (int f2 = 0; f2 < 2; ++f2)
                        for (int f3 = 0; f3 < 2; ++f3)
                            jobs.push_back({ci, static_cast<int>(oi), cid, f2, f3, p2, p3});
                    cid++;
                }
            }
        }
    }

    cout << "=== EXHAUSTIVE TRILINEAR SCHUR-PRODUCT EXCLUSION OVER ALL " << jobs.size()
         << " CANDIDATE TRIPLES x 3^14 = " << (jobs.size() * 4782969ULL) << " CONFIGURATIONS (4 threads) ===\n" << flush;

    struct JobOut {
        TripleJob job;
        uint64_t killed_sieve = 0, det_checked = 0, survivors = 0;
        int64_t ms = 0;
    };
    vector<JobOut> outs(jobs.size());
    atomic<size_t> next_j{0};
    mutex mtx;

    auto worker = [&]() {
        while (true) {
            size_t ji = next_j.fetch_add(1);
            if (ji >= jobs.size()) break;
            auto jt0 = chrono::steady_clock::now();
            const auto& jb = jobs[ji];
            Mat G1 = Gs[jb.ci];
            Mat G2 = permute_cols(jb.f2 ? frob_mat(G1) : G1, jb.p2);
            Mat G3 = permute_cols(jb.f3 ? frob_mat(G1) : G1, jb.p3);
            uint64_t ks = 0, dc = 0;
            // Start with wt 6+7 sieve (very fast and hits 100% of 3^14!)
            uint64_t surv = test_triple_exact(G1, G2, G3, 6, 7, ks, dc);
            auto jms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - jt0).count();
            outs[ji] = {jb, ks, dc, surv, jms};
            lock_guard<mutex> lk(mtx);
            cout << "  Triple #" << ji << " (M_" << jb.ci << " orb=" << jb.orb_id
                 << " coset=" << jb.coset_id << " f2=" << jb.f2 << " f3=" << jb.f3
                 << "): sieve_killed=" << ks << "/4782969, det_checked=" << dc
                 << ", SURVIVORS=" << surv << " (" << jms << " ms)\n" << flush;
        }
    };

    vector<thread> pool;
    for (int t = 0; t < pkg_jobs(4); ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    uint64_t total_surv = 0, total_sieve_killed = 0, total_det_checked = 0;
    for (const auto& o : outs) {
        total_surv += o.survivors;
        total_sieve_killed += o.killed_sieve;
        total_det_checked += o.det_checked;
    }
    auto total_ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    cout << "\n=== FINAL EXHAUSTIVE TRILINEAR RESULT FOR [15, 7, >=7]_4 ===\n";
    cout << "Total candidate triples checked: " << jobs.size() << "\n";
    cout << "Total (triple, D_3) configurations tested: " << (jobs.size() * 4782969ULL) << "\n";
    cout << "Killed by weight-{6,7} dual Schur collisions alone: " << total_sieve_killed << "\n";
    cout << "Remaining checked by exact 7x7 determinant: " << total_det_checked << "\n";
    cout << ">>> GRAND TOTAL SURVIVORS = " << total_surv << " <<<\n";
    cout << "Total wall-clock time (4 threads): " << total_ms << " ms\n";
    return 0;
}
