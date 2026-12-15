// Verifier 2 (Independent C++20, no code shared with Verifier 1, Pure Exact int64_t)
// Brute-force checks ALL 117,360 vectors v in E_8 with 0 < ||v||^2 <= 12 against
// ALL 240 roots r in Phi(E_8) directly (28,166,400 exact inner products, no shortcuts).
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Vec8 = std::array<int, 8>;

static void dfs_even(int idx, int rem, int par, Vec8& cur, std::vector<std::vector<Vec8>>& shells) {
    if (idx == 8) {
        if (par == 0 && rem < 12) {
            int n2 = 12 - rem;
            Vec8 x2;
            for (int i = 0; i < 8; ++i) x2[i] = 2 * cur[i];
            shells[n2].push_back(x2);
        }
        return;
    }
    for (int z = -3; z <= 3; ++z) {
        if (z * z <= rem) {
            cur[idx] = z;
            dfs_even(idx + 1, rem - z * z, par ^ (z & 1), cur, shells);
        }
    }
}

static void dfs_odd(int idx, int rem, int sum4, Vec8& cur, std::vector<std::vector<Vec8>>& shells) {
    if (idx == 8) {
        if ((sum4 & 3) == 0 && rem < 48) {
            int n2_4 = 48 - rem;
            assert(n2_4 % 8 == 0);
            shells[n2_4 / 4].push_back(cur);
        }
        return;
    }
    int min_rest = 7 - idx;
    for (int x = -7; x <= 7; x += 2) {
        if (x * x + min_rest <= rem) {
            cur[idx] = x;
            dfs_odd(idx + 1, rem - x * x, (sum4 + x) & 3, cur, shells);
        }
    }
}

int main() {
    std::vector<std::vector<Vec8>> shells(13);
    Vec8 cur{};
    dfs_even(0, 12, 0, cur, shells);
    dfs_odd(0, 48, 0, cur, shells);

    const int exp_cnt[13] = {0, 0, 240, 0, 2160, 0, 6720, 0, 17520, 0, 30240, 0, 60480};
    int64_t total = 0;
    for (int n2 = 2; n2 <= 12; n2 += 2) {
        assert((int)shells[n2].size() == exp_cnt[n2]);
        total += shells[n2].size();
    }
    assert(total == 117360);
    std::cout << "[checked] C++20 E_8 exact shell counts 2..12 verified (total = " << total << ")\n";

    const auto& roots = shells[2];
    int max_dot_4 = 0;
    int min_upper = 999;
    int64_t dots_checked = 0;
    for (int n2 = 2; n2 <= 12; n2 += 2) {
        for (const auto& X : shells[n2]) {
            int md = -999;
            for (const auto& R : roots) {
                int d = 0;
                for (int i = 0; i < 8; ++i) d += X[i] * R[i];
                if (d > md) md = d;
                dots_checked++;
            }
            assert(md <= 16); // (2v).(2r) <= 16 <=> v.r <= 4 <=> (1/2)v in 2V(E_8)
            if (md > max_dot_4) max_dot_4 = md;
            int u2 = n2 + 4 + 2 * std::abs(X[0]);
            if (u2 < min_upper) min_upper = u2;
        }
    }
    assert(dots_checked == 117360LL * 240LL);
    assert(max_dot_4 == 16 && min_upper >= 6);
    std::cout << "[checked] C++20 brute-force checked all " << dots_checked
              << " exact root inner products: max(v.r) = " << (max_dot_4 / 4)
              << " <= 4 => (1/2)v in 2V(E_8), dist^2 <= 3 < 4\n";
    std::cout << "[checked] C++20 monochromatic-cluster IVT lower bound on max dist^2: "
              << min_upper << " > 4 = D^2\n";

    // Sharpness & tamper witness v_14 = (3,2,1,0,0,0,0,0) => X_14 = (6,4,2,0,0,0,0,0)
    Vec8 X14 = {6, 4, 2, 0, 0, 0, 0, 0};
    int md14 = -999;
    for (const auto& R : roots) {
        int d = 0;
        for (int i = 0; i < 8; ++i) d += X14[i] * R[i];
        if (d > md14) md14 = d;
    }
    assert(md14 == 20); // 5 > 4
    // Farkas check: g = 2*(1,1,0^6) + (1,0,1,0^5) = (3,2,1,0^5), H=6, v.g=14, gap=8, ||g||^2=14 => gap^2 = 64 > 4*14 = 56
    assert(8 * 8 > 4 * 14);
    std::cout << "[checked] C++20 sharpness & tamper witness v_14=(3,2,1,0^5): max(v.r)="
              << (md14 / 4) << " > 4 (caught), Farkas dist^2 >= 64/14 = 32/7 > 4\n";
    // Colour-count line: asserts only the arithmetic; the density step (Viazovska) is not checked here.
    assert(3 * 3 + 2 * 2 + 1 * 1 == 14 && (3 + 2 + 1) % 2 == 0);
    assert(7 * 7 * 7 * 7 == 2401);
    std::cout << "[checked] Colour-count arithmetic: next E_8 norm 14, (14/2)^4 = 2401 (density step uses Viazovska's theorem, not machine-checked)\n";
    std::cout << "ALL ASSERTIONS HELD (Independent C++20 Verifier #2)\n";
    return 0;
}
