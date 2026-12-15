// Independent Verifier 2 (standalone C++17, exact __int128 integer arithmetic).
// Shares no code with verify_python.py.
// Verifies:
//   1. Concrete L-level S_k-type sets (L=2,3,4,5) and closed-form size bound (Theorem 3(b)).
//   2. Exact __int128 threshold inequalities for Theorem 2(a) (k=1..40) and Theorem 2(b) (k=1..5000).
//   3. Direct finite group-ring non-vanishing for Theorem 1 (p=7,11) and vanishing for p=3 tetracode.
//   4. Theorem 4 checks: p=3 tetracode d_min(K^perp)=3 and all 8 nonempty multiplicities equal 2;
//      characteristic-2 parity equivalence over F_3 and F_5; exact MacWilliams energy identity (41/32).
//   5. Exhaustive check that S_1(5)>2, S_1(17)>4, S_1(37)>6.
//   6. Mutation tests (corrupted S_k-set and p=3 tetracode must fail).
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;
using i128 = __int128_t;

static uint64_t ceil_nth_root_u128(i128 val, int n) {
    if (val <= 1) return (uint64_t)val;
    uint64_t lo = 1, hi = 1;
    while (true) {
        i128 pw = 1;
        bool over = false;
        for (int i = 0; i < n; i++) {
            if (pw > val / hi + 1) { over = true; break; }
            pw *= hi;
        }
        if (over || pw >= val) break;
        hi <<= 1;
    }
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo) / 2;
        i128 pw = 1;
        bool over = false;
        for (int i = 0; i < n; i++) {
            if (pw > val / mid + 1) { over = true; break; }
            pw *= mid;
        }
        if (over || pw >= val) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

static bool verify_sk_exact(int p, int k, const vector<uint8_t>& inA, const vector<int>& steps) {
    bool nonempty = false;
    for (int v = 0; v < p; v++) {
        if (!inA[v]) continue;
        nonempty = true;
        bool ok = false;
        for (int s : steps) {
            int d = ((s % p) + p) % p;
            if (d == 0) continue;
            bool all_in = true;
            for (int i = -k; i <= k; i++) {
                int u = (int)(((int64_t)v + (int64_t)i * d) % p);
                if (u < 0) u += p;
                if (!inA[u]) { all_in = false; break; }
            }
            if (all_in) { ok = true; break; }
        }
        if (!ok) return false;
    }
    return nonempty;
}

static int build_and_verify_L_level(int p, int k, const vector<int>& xs, vector<uint8_t>& outA, vector<int>& outD) {
    int L = (int)xs.size() + 1;
    assert(L >= 2);
    outD.clear();
    outD.push_back(1);
    for (int x : xs) {
        assert(x >= k + 1);
        int64_t nxt = (int64_t)outD.back() * x;
        assert(nxt < p);
        outD.push_back((int)nxt);
    }
    int x1 = xs[0];
    int M1 = (k * x1 + k) / 2;
    while (2 * M1 < k * x1 + k - 1) M1++;
    assert(2 * M1 + 1 + x1 <= p);

    vector<uint8_t> Apos(p, 0);
    for (int j = -M1; j <= M1; j++) Apos[(j % p + p) % p] = 1;

    vector<pair<int, int>> reqs;
    for (int a = M1 - k + 1; a <= M1; a++) {
        int m = 1;
        while (!Apos[(int)(((int64_t)a + (int64_t)m * x1) % p)]) m++;
        assert((int64_t)(m - 1) * x1 < p);
        reqs.push_back({(a % p + p) % p, m});
    }

    for (int r = 1; r < L - 1; r++) {
        int Dr = outD[r];
        int xr1 = xs[r];
        int Mr1 = (k + 1) * xr1;
        vector<pair<int, int>> nxt_reqs;
        for (auto [a, m] : reqs) {
            if (m <= 2 * Mr1 + 1) {
                for (int j = 1; j < m; j++)
                    Apos[(int)(((int64_t)a + (int64_t)j * Dr) % p)] = 1;
            } else {
                for (int j = 1; j <= Mr1; j++)
                    Apos[(int)(((int64_t)a + (int64_t)j * Dr) % p)] = 1;
                for (int t = 1; t <= Mr1; t++)
                    Apos[(int)(((int64_t)a + (int64_t)(m - t) * Dr) % p)] = 1;
                for (int j = Mr1 - k + 1; j <= Mr1; j++) {
                    int sj = (m - Mr1 - j + xr1 - 1) / xr1;
                    assert(sj >= 1 && (int64_t)(sj - 1) * outD[r + 1] < p);
                    int a_new = (int)(((int64_t)a + (int64_t)j * Dr) % p);
                    nxt_reqs.push_back({a_new, sj});
                }
                for (int t = Mr1 - k + 1; t <= Mr1; t++) {
                    int idx = m - t;
                    int st = (idx - Mr1 + xr1 - 1) / xr1;
                    assert(st >= 1 && (int64_t)(st - 1) * outD[r + 1] < p);
                    int a_new = (int)(((int64_t)a + (int64_t)(idx - st * xr1) * Dr) % p);
                    if (a_new < 0) a_new += p;
                    nxt_reqs.push_back({a_new, st});
                }
            }
        }
        reqs = std::move(nxt_reqs);
    }

    int Dlast = outD.back();
    for (auto [a, m] : reqs) {
        for (int j = 1; j < m; j++)
            Apos[(int)(((int64_t)a + (int64_t)j * Dlast) % p)] = 1;
    }

    outA.assign(p, 0);
    int sz = 0;
    for (int v = 0; v < p; v++) {
        if (Apos[v] || Apos[(p - v) % p]) { outA[v] = 1; sz++; }
    }
    assert(verify_sk_exact(p, k, outA, outD));

    i128 fixed_terms = 2 * M1 + 1;
    i128 pow2k = 1;
    for (int r = 1; r < L - 1; r++) {
        pow2k *= (2 * k);
        fixed_terms += 2 * pow2k * (k + 1) * xs[r];
    }
    pow2k *= (2 * k);
    assert((i128)sz * Dlast <= fixed_terms * Dlast + pow2k * p);
    return sz;
}

static bool group_ring_nonzero_2x2(int p, int m00, int m01, int m10, int m11, int k1, int k2) {
    vector<int> poly(p * p, 0);
    poly[0] = 1;
    auto mul = [&](int v0, int v1, int pw) {
        for (int r = 0; r < pw; r++) {
            vector<int> nxt(p * p, 0);
            for (int x = 0; x < p; x++) {
                for (int y = 0; y < p; y++) {
                    int c = poly[x * p + y];
                    if (!c) continue;
                    int idx0 = x * p + y;
                    int idx1 = ((x + v0) % p) * p + ((y + v1) % p);
                    nxt[idx0] = (nxt[idx0] + c) % p;
                    nxt[idx1] = (nxt[idx1] - c + p) % p;
                }
            }
            poly = std::move(nxt);
        }
    };
    mul(1, 0, k1);
    mul(0, 1, k1);
    mul((m00 % p + p) % p, (m01 % p + p) % p, k2);
    mul((m10 % p + p) % p, (m11 % p + p) % p, k2);
    for (int c : poly) if (c != 0) return true;
    return false;
}

static bool exists_s1_of_size(int p, int s) {
    if (s < 3) return false;
    vector<uint8_t> inA(p, 0);
    inA[0] = inA[1] = inA[p - 1] = 1;
    vector<int> elems = {0, 1, p - 1};
    auto check = [&]() {
        for (int a : elems) {
            bool ok = false;
            for (int b : elems) {
                if (b == a) continue;
                int c = (2 * a - b) % p;
                if (c < 0) c += p;
                if (inA[c]) { ok = true; break; }
            }
            if (!ok) return false;
        }
        return true;
    };
    auto dfs = [&](auto&& self, int start, int need) -> bool {
        if (need == 0) return check();
        for (int x = start; x <= p - 1 - need; x++) {
            inA[x] = 1;
            elems.push_back(x);
            if (self(self, x + 1, need - 1)) return true;
            elems.pop_back();
            inA[x] = 0;
        }
        return false;
    };
    return dfs(dfs, 2, s - 3);
}

int main() {
    auto t0 = chrono::steady_clock::now();

    // 1. Concrete S_k constructions
    vector<tuple<int, int, vector<int>>> cases = {
        {1009, 2, {45}},
        {5003, 2, {100}},
        {5003, 3, {100}},
        {10007, 2, {25, 10}},
        {10007, 3, {35, 10}},
        {50021, 2, {20, 12, 8}},
        {100003, 2, {24, 14, 9}},
        {100003, 3, {30, 15, 10}},
        {500009, 2, {35, 18, 12}},
        {500009, 2, {22, 12, 7, 5}},
    };
    for (auto& [p, k, xs] : cases) {
        vector<uint8_t> A;
        vector<int> D;
        int sz = build_and_verify_L_level(p, k, xs, A, D);
        cout << "Concrete L=" << (xs.size() + 1) << " p=" << setw(6) << p << " k=" << k << ": |A|=" << sz << endl;
    }

    // Mutation test 1: deleting an element from A must fail S_k check
    {
        vector<uint8_t> A; vector<int> D;
        build_and_verify_L_level(10007, 2, {25, 10}, A, D);
        bool caught = false;
        int tried = 0;
        for (int v = 0; v < 10007 && tried < 40; v++) {
            if (!A[v]) continue;
            tried++;
            A[v] = 0;
            if (!verify_sk_exact(10007, 2, A, D)) { caught = true; break; }
            A[v] = 1;
        }
        assert(caught);
        cout << "Mutation test 1 (corrupted S_k set): rejected as expected." << endl;
    }

    // 2. Exact __int128 check of Theorem 2(a) for k = 1..40: p = 85000 * k^7 * (k+1)^2
    double worst4 = 0.0;
    for (int k = 1; k <= 40; k++) {
        i128 k128 = k;
        i128 k7 = k128*k128*k128*k128*k128*k128*k128;
        i128 kp1_2 = (k128 + 1) * (k128 + 1);
        i128 p = (i128)85000 * k7 * kp1_2;
        i128 k14 = k7 * k7;
        i128 kp1_4 = kp1_2 * kp1_2;
        uint64_t A0 = ceil_nth_root_u128((i128)21760000 * k14 * kp1_4, 4);
        i128 x1 = (A0 + k - 1) / k;
        i128 x2 = (A0 + 4 * k128 * (k128 + 1) - 1) / (4 * k128 * (k128 + 1));
        i128 x3 = (A0 + 8 * k128 * k128 * (k128 + 1) - 1) / (8 * k128 * k128 * (k128 + 1));
        assert(x1 >= k + 1 && x2 >= k + 1 && x3 >= k + 1);
        i128 M1 = (k128 * x1 + k128) / 2;
        while (2 * M1 < k128 * x1 + k128 - 1) M1++;
        i128 D3 = x1 * x2 * x3;
        assert(2 * M1 + 1 + x1 <= p && D3 < p);
        i128 term4_ceil = (8 * k128 * k128 * k128 * p + D3 - 1) / D3;
        i128 ub_int = (2 * M1 + 1) + 4 * k128 * (k128 + 1) * x2 + 8 * k128 * k128 * (k128 + 1) * x3 + term4_ceil;
        assert(ub_int * ub_int < p);
        double ratio = (double)(ub_int * ub_int) / (double)p;
        if (ratio > worst4) worst4 = ratio;
    }
    cout << "Theorem 2(a) exact __int128 check (k=1..40): max ub^2/p = " << fixed << setprecision(6) << worst4 << " < 1" << endl;

    // 3. Exact __int128 check of Theorem 2(b) for k = 1..5000
    double worst2 = 0.0;
    for (int k = 1; k <= 5000; k++) {
        int fl = 0;
        int tmp = k + 1;
        while (tmp > 1) { tmp >>= 1; fl++; }
        i128 b = fl + 4;
        i128 p = (i128)1000 * k * k * b * b;
        int log2p = 0;
        i128 tp = p;
        while (tp > 1) { tp >>= 1; log2p++; }
        assert(p >= 500 && p >= (i128)36 * k * k * log2p * log2p);
        i128 x1 = ceil_nth_root_u128(2 * p, 2);
        assert(x1 >= k + 1);
        i128 M1 = ((i128)k * x1 + k) / 2;
        while (2 * M1 < (i128)k * x1 + k - 1) M1++;
        assert(2 * M1 + 1 + x1 <= p);
        i128 ub_sk_num = (2 * M1 + 1) * x1 + (i128)2 * k * p;
        i128 lhs = (i128)(2 * log2p) * ub_sk_num;
        i128 rhs = p * x1;
        assert(lhs < rhs);
        double ratio = (double)lhs / (double)rhs;
        if (ratio > worst2) worst2 = ratio;
    }
    cout << "Theorem 2(b) exact __int128 check (k=1..5000): max S1*Sk/p = " << fixed << setprecision(6) << worst2 << " < 1" << endl;

    // 4. Direct finite group-ring check + mutation test 2
    assert(group_ring_nonzero_2x2(7, 1, 2, 3, 5, 1, 2));
    assert(group_ring_nonzero_2x2(7, 1, 1, 1, 6, 2, 2));
    assert(group_ring_nonzero_2x2(11, 1, 2, 3, 4, 2, 2));
    assert(!group_ring_nonzero_2x2(3, 1, 1, 1, 2, 1, 1));
    cout << "Group-ring direct checks & tetracode mutation test: OK." << endl;

    // 5. Theorem 4 checks: tetracode d_min=3 & 8 multiplicities == 2; F_3/F_5 parity; MacWilliams 41/32
    {
        int dmin = 10;
        for (int x0 = 0; x0 < 3; x0++) {
            for (int x1 = 0; x1 < 3; x1++) {
                if (!x0 && !x1) continue;
                int y0 = (x0 + x1) % 3, y1 = (x0 + 2 * x1) % 3;
                int w = (x0 != 0) + (x1 != 0) + (y0 != 0) + (y1 != 0);
                dmin = min(dmin, w);
            }
        }
        assert(dmin == 3);
        int cnt3[9] = {0};
        for (int a0 = 0; a0 < 2; a0++)
            for (int a1 = 0; a1 < 2; a1++)
                for (int b0 = 0; b0 < 2; b0++)
                    for (int b1 = 0; b1 < 2; b1++) {
                        int w0 = (a0 + b0 + b1) % 3;
                        int w1 = (a1 + b0 + 2 * b1) % 3;
                        cnt3[w0 * 3 + w1]++;
                    }
        int nonz = 0;
        for (int i = 0; i < 9; i++) {
            if (cnt3[i] > 0) { assert(cnt3[i] == 2); nonz++; }
        }
        assert(nonz == 8);

        // Parity equivalence checks on F_3 and F_5
        struct MatCase { int p, m00, m01, m10, m11; };
        vector<MatCase> mcases = {
            {3, 1, 1, 1, 2}, {5, 1, 2, 3, 4}, {5, 1, 1, 1, 4}, {5, 1, 0, 0, 1}
        };
        for (auto mc : mcases) {
            bool has_nz = false;
            for (int x0 = 1; x0 < mc.p && !has_nz; x0++)
                for (int x1 = 1; x1 < mc.p && !has_nz; x1++)
                    if ((mc.m00 * x0 + mc.m01 * x1) % mc.p != 0 &&
                        (mc.m10 * x0 + mc.m11 * x1) % mc.p != 0) has_nz = true;
            vector<int> c(mc.p * mc.p, 0);
            for (int a0 = 0; a0 < 2; a0++)
                for (int a1 = 0; a1 < 2; a1++)
                    for (int b0 = 0; b0 < 2; b0++)
                        for (int b1 = 0; b1 < 2; b1++) {
                            int w0 = (a0 + b0 * mc.m00 + b1 * mc.m10) % mc.p;
                            int w1 = (a1 + b0 * mc.m01 + b1 * mc.m11) % mc.p;
                            c[w0 * mc.p + w1]++;
                        }
            bool has_odd = false;
            for (int v : c) if (v & 1) { has_odd = true; break; }
            assert(has_nz == has_odd);
        }

        // Exact MacWilliams energy identity at p=5, n=2, M=[[1,2],[3,4]]
        // Scale by common denominator 4^4 * 4^2 = 4096 for LHS, 4^4 = 256 for W_K, 25*8^4 = 102400 for RHS
        int64_t tot_E = 0;
        for (int l0 = 1; l0 < 5; l0++)
            for (int l1 = 1; l1 < 5; l1++)
                for (int m0 = 1; m0 < 5; m0++)
                    for (int m1 = 1; m1 < 5; m1++) {
                        int c[25] = {0};
                        for (int a0 = 0; a0 < 2; a0++)
                            for (int a1 = 0; a1 < 2; a1++)
                                for (int b0 = 0; b0 < 2; b0++)
                                    for (int b1 = 0; b1 < 2; b1++) {
                                        int w0 = (a0 * l0 + b0 * m0 * 1 + b1 * m1 * 3) % 5;
                                        int w1 = (a1 * l1 + b0 * m0 * 2 + b1 * m1 * 4) % 5;
                                        c[w0 * 5 + w1]++;
                                    }
                        for (int i = 0; i < 25; i++) tot_E += (int64_t)c[i] * c[i];
                    }
        // Check tot_E / (256 * 16) == 41 / 32 => tot_E * 32 == 41 * 4096
        assert(tot_E * 32 == 41LL * 4096LL);

        int64_t wk_num = 0; // W_K(1/4) * 256
        int64_t p4[5] = {256, 64, 16, 4, 1};
        for (int v0 = 0; v0 < 5; v0++)
            for (int v1 = 0; v1 < 5; v1++) {
                int u0 = (50 - v0 - 3 * v1) % 5;
                int u1 = (50 - 2 * v0 - 4 * v1) % 5;
                int w = (u0 != 0) + (u1 != 0) + (v0 != 0) + (v1 != 0);
                wk_num += p4[w];
            }
        assert(wk_num * 32 == 41LL * 256LL);

        // (4/5)^2 * W_{K^perp}(3/8) = (16/25) * (sum 3^w * 8^(4-w)) / 4096
        int64_t wkp_num = 0;
        int64_t pow3[5] = {1, 3, 9, 27, 81};
        int64_t pow8[5] = {1, 8, 64, 512, 4096};
        for (int x0 = 0; x0 < 5; x0++)
            for (int x1 = 0; x1 < 5; x1++) {
                int y0 = (x0 + 2 * x1) % 5;
                int y1 = (3 * x0 + 4 * x1) % 5;
                int w = (x0 != 0) + (x1 != 0) + (y0 != 0) + (y1 != 0);
                wkp_num += pow3[w] * pow8[4 - w];
            }
        // (16 * wkp_num) / (25 * 4096) == 41 / 32
        assert(16LL * wkp_num * 32LL == 41LL * 25LL * 4096LL);
        cout << "Theorem 4 algebraic checks (tetracode d_min=3, 8 counts == 2; F_3/F_5 parity; MacWilliams=41/32): OK." << endl;
    }

    // 6. Square-plus-one prime checks: S_1(5) > 2, S_1(17) > 4, S_1(37) > 6 (all sizes 1..m)
    for (auto [p_sq, m_sq] : vector<pair<int, int>>{{5, 2}, {17, 4}, {37, 6}}) {
        for (int s = 1; s <= m_sq; s++) {
            assert(!exists_s1_of_size(p_sq, s));
        }
    }
    cout << "Square-plus-one prime checks (S_1(5)>2, S_1(17)>4, S_1(37)>6): OK." << endl;

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "\nAll C++17 assertions succeeded in " << fixed << setprecision(2) << dt << "s." << endl;
    return 0;
}
