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
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;

static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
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

// Check if a [15,7,7]_4 code extends by 1 column to [16,7,8]_4!
// That happens iff there exists v in GF(4)^7 (the new column of G) such that for every weight-7 codeword c = u*G, u*v != 0!
// Since GF(4)^7 has only 16384 vectors, test all 16384 directly.
static int count_extensions_to_16_7_8(const Mat& G) {
    // Generate all projective weight-7 codewords as coefficient vectors u in GF(4)^7
    vector<array<uint8_t, 7>> wt7_u;
    uint32_t rlo[7]{}, rhi[7]{};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 15; ++j) {
            if (G[i][j] & 1) rlo[i] |= (1u << j);
            if (G[i][j] & 2) rhi[i] |= (1u << j);
        }
    for (uint32_t m = 1; m < 16384; ++m) {
        // Normalize projective: first nonzero coeff == 1
        uint32_t lo = 0, hi = 0;
        uint8_t first = 0;
        array<uint8_t, 7> u{};
        for (int i = 0; i < 7; ++i) {
            uint8_t c = static_cast<uint8_t>((m >> (2 * i)) & 3u);
            u[i] = c;
            if (!first && c) first = c;
            if (c == 1) { lo ^= rlo[i]; hi ^= rhi[i]; }
            else if (c == 2) { lo ^= rhi[i]; hi ^= (rlo[i] ^ rhi[i]); }
            else if (c == 3) { lo ^= (rlo[i] ^ rhi[i]); hi ^= rlo[i]; }
        }
        if (first != 1) continue;
        if (__builtin_popcount(lo | hi) == 7) wt7_u.push_back(u);
    }
    int ext_cnt = 0;
    for (uint32_t vm = 1; vm < 16384; ++vm) {
        uint8_t v[7];
        for (int i = 0; i < 7; ++i) v[i] = static_cast<uint8_t>((vm >> (2 * i)) & 3u);
        bool ok = true;
        for (const auto& u : wt7_u) {
            uint8_t dot = 0;
            for (int i = 0; i < 7; ++i) dot ^= GF4_MUL[u[i]][v[i]];
            if (dot == 0) { ok = false; break; }
        }
        if (ok) ext_cnt++;
    }
    return ext_cnt;
}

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

    ofstream out(pkg_out("classes_15_7_7.txt"));
    for (int ci = 0; ci < 4; ++ci) {
        int ext = count_extensions_to_16_7_8(Gs[ci]);
        cout << "M_" << ci << ": extensions to [16, 7, 8]_4 = " << ext << " (projective: " << ext / 3 << ")\n";
        Mat H = gf4_dual(Gs[ci]);
        auto gen = [](const Mat& M, vector<uint32_t>& Sa, int wa, vector<uint32_t>* Sb, int wb) {
            int k = static_cast<int>(M.size());
            vector<uint32_t> rlo(k, 0), rhi(k, 0);
            for (int i = 0; i < k; ++i)
                for (int j = 0; j < 15; ++j) {
                    if (M[i][j] & 1) rlo[i] |= (1u << j);
                    if (M[i][j] & 2) rhi[i] |= (1u << j);
                }
            vector<uint32_t> clo = {0}, chi = {0};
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
            set<uint32_t> sa, sb;
            for (size_t idx = 0; idx < clo.size(); ++idx) {
                uint32_t m = clo[idx] | chi[idx];
                int w = __builtin_popcount(m);
                if (w == wa) sa.insert(m);
                if (Sb && w == wb) sb.insert(m);
            }
            Sa.assign(sa.begin(), sa.end());
            if (Sb) Sb->assign(sb.begin(), sb.end());
        };
        vector<uint32_t> S7, S8, S6d;
        gen(Gs[ci], S7, 7, &S8, 8);
        gen(H, S6d, 6, nullptr, -1);
        out << "CLASS M_" << ci << "\n";
        out << "S7 " << S7.size(); for (auto x : S7) out << " " << x; out << "\n";
        out << "S8 " << S8.size(); for (auto x : S8) out << " " << x; out << "\n";
        out << "S6D " << S6d.size(); for (auto x : S6d) out << " " << x; out << "\n";
    }
    out.close();
    cout << "Exported classes_15_7_7.txt.\n";
    return 0;
}
