// Verifier 2 (Independent C++20, no code shared with Verifier 1, Pure Exact int64_t)
// Works in scaled coordinates X = 4*x in Z^n, so:
//   - D_n points are 4*z (z in Z^n, sum(z) even)
//   - D_n + (1/2)^n points are 4*z + 2 (z in Z^n, sum(z) even)
//   - Squared norms are scaled by 16x (pure int64_t, zero floating point!)
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

struct MinResult {
    int64_t min_d2_16;
    int64_t count;
};

static void dfs_dist(int idx, int n, const std::vector<int64_t>& h4, int64_t shift4,
                     int64_t ub16, int64_t acc16, int parity, MinResult& res) {
    if (acc16 > res.min_d2_16 || acc16 > ub16) return;
    if (idx == n) {
        if ((parity & 1) != 0) return;
        if (acc16 < res.min_d2_16) {
            res.min_d2_16 = acc16;
            res.count = 1;
        } else if (acc16 == res.min_d2_16) {
            res.count++;
        }
        return;
    }
    int64_t c = h4[idx] - shift4;
    for (int64_t z = -3; z <= 3; ++z) {
        int64_t diff = 4 * z - c;
        int64_t step = diff * diff;
        if (acc16 + step <= res.min_d2_16 && acc16 + step <= ub16) {
            dfs_dist(idx + 1, n, h4, shift4, ub16, acc16 + step, parity ^ (int)(z & 1), res);
        }
    }
}

static void dfs_norm(int idx, int n, int64_t shift4, int64_t ub16, int64_t acc16,
                     int parity, bool nonzero, MinResult& res) {
    if (acc16 > res.min_d2_16 || acc16 > ub16) return;
    if (idx == n) {
        if ((parity & 1) != 0 || !nonzero) return;
        if (acc16 < res.min_d2_16) {
            res.min_d2_16 = acc16;
            res.count = 1;
        } else if (acc16 == res.min_d2_16) {
            res.count++;
        }
        return;
    }
    for (int64_t z = -2; z <= 2; ++z) {
        int64_t coord = 4 * z + shift4;
        int64_t step = coord * coord;
        if (acc16 + step <= res.min_d2_16 && acc16 + step <= ub16) {
            dfs_norm(idx + 1, n, shift4, ub16, acc16 + step, parity ^ (int)(z & 1),
                     nonzero || (coord != 0), res);
        }
    }
}

int main() {
    struct Case { int n; int64_t exp_r2_16; int64_t bench_num; int64_t bench_den; const char* bname; };
    std::vector<Case> cases = {
        {8,  16,  2, 1, "E_8"},
        {9,  17,  7, 3, "lattice of zenodo.24527166"},
        {10, 20, 12, 5, "lattice of zenodo.24527166"},
        {11, 21, 19, 8, "A_11^4"},
        {12, 24,  8, 3, "K_12"},
    };
    for (const auto& cs : cases) {
        int n = cs.n;
        MinResult l0{1000000, 0}, l1{1000000, 0};
        dfs_norm(0, n, 0, 32, 0, 0, false, l0);
        dfs_norm(0, n, 2, 32, 0, 0, false, l1);
        int64_t l1_16 = std::min(l0.min_d2_16, l1.min_d2_16);
        int64_t kiss = (l0.min_d2_16 == l1_16 ? l0.count : 0) + (l1.min_d2_16 == l1_16 ? l1.count : 0);
        assert(l1_16 == 32); // lambda_1^2 = 32/16 = 2

        std::vector<int64_t> h4(n, 0);
        if (n % 2 == 0) {
            for (int i = 0; i < n / 2; ++i) h4[i] = 2;
        } else {
            h4[0] = 1;
            for (int i = 1; i <= (n - 1) / 2; ++i) h4[i] = 2;
        }
        MinResult d0{1000000, 0}, d1{1000000, 0};
        dfs_dist(0, n, h4, 0, 40, 0, 0, d0);
        dfs_dist(0, n, h4, 2, 40, 0, 0, d1);
        int64_t r2_16 = std::min(d0.min_d2_16, d1.min_d2_16);
        assert(r2_16 == cs.exp_r2_16);
        int64_t c0 = (d0.min_d2_16 == r2_16) ? d0.count : 0;
        int64_t c1 = (d1.min_d2_16 == r2_16) ? d1.count : 0;

        // gamma^2 >= 4 * (r2_16/16) / (32/16) = r2_16 / 8
        bool beats = (r2_16 * cs.bench_den < 8 * cs.bench_num);
        if (n == 9) assert(beats);
        if (n >= 10) assert(!beats);
        std::cout << "[checked] n=" << n << ": 16*l1^2=" << l1_16 << ", kiss=" << kiss
                  << ", 16*R^2(h)=" << r2_16 << " (cosets " << c0 << "+" << c1 << ")"
                  << ", gamma^2 >= " << r2_16 << "/8 vs " << cs.bname
                  << " (" << cs.bench_num << "/" << cs.bench_den << ") => "
                  << (n == 8 ? "equals E8 value" : (beats ? "below lattice value" : "above lattice value"))
                  << "\n";
    }
    // Tamper test on n=11
    std::vector<int64_t> h11_t(11, 0);
    for (int i = 0; i < 6; ++i) h11_t[i] = 2;
    MinResult t0{1000000, 0}, t1{1000000, 0};
    dfs_dist(0, 11, h11_t, 0, 40, 0, 0, t0);
    dfs_dist(0, 11, h11_t, 2, 40, 0, 0, t1);
    int64_t rt = std::min(t0.min_d2_16, t1.min_d2_16);
    assert(rt < 21);
    std::cout << "[checked] C++20 Tamper test (h_11[0]=1/2): 16*R^2 dropped to " << rt << " < 21 (caught)\n";
    std::cout << "ALL ASSERTIONS HELD (Independent C++20 Verifier #2)\n";
    return 0;
}
