#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using namespace std;

using Mat = vector<vector<uint8_t>>;

int main() {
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
        },
        { // M_2
            {1,0,0,0,0,0,0,1,2,2,1,1,1,0,0},
            {0,1,0,0,0,0,0,1,3,1,2,1,0,2,0},
            {0,0,1,0,0,0,0,1,0,2,1,3,2,1,1},
            {0,0,0,1,0,0,0,1,1,3,3,1,0,0,2},
            {0,0,0,0,1,0,0,1,1,0,1,0,2,3,2},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        },
        { // M_3
            {1,0,0,0,0,0,0,1,1,1,2,1,1,0,0},
            {0,1,0,0,0,0,0,1,0,3,2,3,2,2,0},
            {0,0,1,0,0,0,0,1,3,2,2,0,2,0,1},
            {0,0,0,1,0,0,0,1,2,0,3,3,2,1,1},
            {0,0,0,0,1,0,0,1,1,2,1,3,3,2,1},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        }
    };

    const uint64_t paut_mon[4] = {7, 30, 4, 60};
    const uint64_t paut_semi[4] = {14, 60, 8, 120};
    // Exact 15! * 3^14 using __uint128_t
    __uint128_t fact15 = 1;
    for (int i = 2; i <= 15; ++i) fact15 *= i;
    __uint128_t pow3_14 = 1;
    for (int i = 0; i < 14; ++i) pow3_14 *= 3;
    __uint128_t pmon15 = fact15 * pow3_14;

    auto print_u128 = [](__uint128_t x) {
        string s;
        if (x == 0) return string("0");
        while (x > 0) { s.push_back(static_cast<char>('0' + (x % 10))); x /= 10; }
        reverse(s.begin(), s.end());
        return s;
    };

    cout << "15! = " << print_u128(fact15) << "\n";
    cout << "3^14 = " << print_u128(pow3_14) << "\n";
    cout << "|PMon_15(F_4)| = 15! * 3^14 = " << print_u128(pmon15) << "\n\n";

    __uint128_t total_codes = 0;
    for (int ci = 0; ci < 4; ++ci) {
        __uint128_t cnt = pmon15 / paut_mon[ci];
        total_codes += cnt;
        cout << "M_" << ci << ": |PAut_mon|=" << paut_mon[ci] << ", |PAut_semi|=" << paut_semi[ci]
             << ", distinct codes on [15] = " << print_u128(cnt) << "\n";
    }
    cout << "TOTAL distinct [15, 7, 7]_4 codes on [15] = " << print_u128(total_codes) << "\n\n";

    // Pair double-coset counts: |S_15| / (|PAut_semi(M_a)| * |PAut_mon(M_b)|) approximate lower bound
    cout << "Approximate pair double-coset counts 15! / (|PAut_semi(a)| * |PAut_mon(b)|):\n";
    for (int a = 0; a < 4; ++a) {
        for (int b = a; b < 4; ++b) {
            uint64_t denom = paut_semi[a] * paut_mon[b];
            if (a == b) denom *= 2; // unordered transpose
            cout << "  (M_" << a << ", M_" << b << "): ~" << print_u128(fact15 / denom) << "\n";
        }
    }

    // Check S7(M_1) union S7(p2(M_1)) 6-subset coverage
    auto get_S7 = [](const Mat& G) {
        uint32_t rlo[7]{}, rhi[7]{};
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 15; ++j) {
                if (G[i][j] & 1) rlo[i] |= (1u << j);
                if (G[i][j] & 2) rhi[i] |= (1u << j);
            }
        vector<uint32_t> clo = {0}, chi = {0};
        for (int i = 0; i < 7; ++i) {
            size_t sz = clo.size();
            uint32_t slo[4] = {0, rlo[i], rhi[i], rlo[i] ^ rhi[i]};
            uint32_t shi[4] = {0, rhi[i], rlo[i] ^ rhi[i], rlo[i]};
            for (int s = 1; s <= 3; ++s)
                for (size_t idx = 0; idx < sz; ++idx) {
                    clo.push_back(clo[idx] ^ slo[s]);
                    chi.push_back(chi[idx] ^ shi[s]);
                }
        }
        set<uint32_t> s7;
        for (size_t idx = 1; idx < clo.size(); ++idx) {
            uint32_t m = clo[idx] | chi[idx];
            if (__builtin_popcount(m) == 7) s7.insert(m);
        }
        return s7;
    };
    auto S7_1 = get_S7(Gs[1]);
    array<int, 15> p2 = {1,12,5,11,13,8,10,0,7,2,9,4,14,6,3};
    set<uint32_t> cov6;
    for (uint32_t m : S7_1) {
        for (int b = 0; b < 15; ++b) if (m & (1u << b)) cov6.insert(m ^ (1u << b));
        uint32_t mp = 0;
        for (int b = 0; b < 15; ++b) if (m & (1u << b)) mp |= (1u << p2[b]);
        for (int b = 0; b < 15; ++b) if (mp & (1u << b)) cov6.insert(mp ^ (1u << b));
    }
    cout << "\n6-subsets covered by S_7(M_1) U S_7(p2(M_1)): " << cov6.size()
         << " / 5005 (uncovered: " << (5005 - cov6.size()) << ")\n";
    return 0;
}
