// Phase 2D: Independent Zero-Shared-Code C++20 Exact Integer Verifier #2 for:
//   THEOREM (2-adic Non-Integrality of AlphaEvolve's <2,4,5>:32 de Groote Orbit)
// Uses pure exact int64 arithmetic on scaled integer matrices (2*U, 2*V, 2*W in Z):
//   - Sum_{r=0}^{31} (2U_r) otimes (2V_r) otimes (2W_r) == 8 * T_{<2,4,5>}
//   - Exact balanced invariant: 64 * I(r,s) = tr((2U_r)(2V_r)(2W_s)(2U_s)(2V_s)(2W_r)) in Z
//     I(r,s) is NOT in Z_2 iff 64 * I(r,s) is NOT divisible by 64 (i.e. v_2(64*I) < 6)!
// Zero floating point. Compiled with -O3 -std=c++20 -Wall -Wextra -Werror.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

static int parse_half_int(const string& s) {
    // Parse exact rational string "num/den" where den in {1, 2}, returning 2 * (num/den)
    auto slash = s.find('/');
    if (slash == string::npos) return stoi(s) * 2;
    int num = stoi(s.substr(0, slash));
    int den = stoi(s.substr(slash + 1));
    assert(den == 1 || den == 2);
    return (den == 1) ? (num * 2) : num;
}

static vector<vector<int>> parse_matrix_from_json(const string& json_text, const string& key, int rows, int cols) {
    string needle = "\"" + key + "\"";
    auto pos = json_text.find(needle);
    assert(pos != string::npos);
    pos = json_text.find('[', pos);
    assert(pos != string::npos);
    vector<vector<int>> M(rows, vector<int>(cols, 0));
    int r = 0, c = 0;
    size_t i = pos + 1;
    while (r < rows && i < json_text.size()) {
        if (json_text[i] == '"') {
            size_t j = json_text.find('"', i + 1);
            assert(j != string::npos);
            M[r][c] = parse_half_int(json_text.substr(i + 1, j - i - 1));
            c++;
            if (c == cols) { c = 0; r++; }
            i = j + 1;
        } else {
            i++;
        }
    }
    assert(r == rows && c == 0);
    return M;
}

static int v2_int64(int64_t x) {
    if (x == 0) return 999;
    if (x < 0) x = -x;
    int v = 0;
    while ((x & 1LL) == 0) { x >>= 1; v++; }
    return v;
}

int main(int argc, char** argv) {
    assert(argc >= 2);
    ifstream ifs(argv[1]);
    assert(ifs.good());
    stringstream ss;
    ss << ifs.rdbuf();
    string txt = ss.str();

    // U2 = 2*U (8 x 32), V2 = 2*V (20 x 32), W2 = 2*W (10 x 32)
    auto U2 = parse_matrix_from_json(txt, "U", 8, 32);
    auto V2 = parse_matrix_from_json(txt, "V", 20, 32);
    auto W2 = parse_matrix_from_json(txt, "W", 10, 32);

    // 1. Verify exact Brent identity: sum_r U2[a][r] * V2[b][r] * W2[c][r] == 8 * T[a,b,c]
    int errs = 0;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 4; ++j)
            for (int jp = 0; jp < 4; ++jp)
                for (int k = 0; k < 5; ++k)
                    for (int kp = 0; kp < 5; ++kp)
                        for (int ip = 0; ip < 2; ++ip) {
                            int a = i * 4 + j;
                            int b = jp * 5 + k;
                            int c = kp * 2 + ip;
                            int64_t s = 0;
                            for (int r = 0; r < 32; ++r)
                                s += int64_t(U2[a][r]) * int64_t(V2[b][r]) * int64_t(W2[c][r]);
                            int64_t exp = (i == ip && j == jp && k == kp) ? 8 : 0;
                            if (s != exp) errs++;
                        }
    assert(errs == 0);
    cout << "[PASS] C++20 Exact Integer Brent check (2U, 2V, 2W == 8*T_<2,4,5>): 0 / 1600 errors\n";

    // 2. Compute 64 * I(r, s) = tr(U2_r V2_r W2_s U2_s V2_s W2_r)
    // Precompute P[r][i][k] = (U2_r * V2_r)[i][k] (2 x 5)
    int64_t P[32][2][5] = {};
    for (int r = 0; r < 32; ++r)
        for (int i = 0; i < 2; ++i)
            for (int k = 0; k < 5; ++k)
                for (int j = 0; j < 4; ++j)
                    P[r][i][k] += int64_t(U2[i * 4 + j][r]) * int64_t(V2[j * 5 + k][r]);

    int cnt_nonint = 0, cnt_v2_m2 = 0, cnt_v2_m1 = 0;
    int min_v2 = 0;
    int first_r = -1, first_s = -1;
    int64_t first_val64 = 0;

    for (int r = 0; r < 32; ++r) {
        for (int s = r + 1; s < 32; ++s) {
            // A = P[r] * W2[s] (2 x 2), B = P[s] * W2[r] (2 x 2)
            int64_t A[2][2] = {}, B[2][2] = {};
            for (int i = 0; i < 2; ++i)
                for (int l = 0; l < 2; ++l)
                    for (int k = 0; k < 5; ++k) {
                        A[i][l] += P[r][i][k] * int64_t(W2[k * 2 + l][s]);
                        B[i][l] += P[s][i][k] * int64_t(W2[k * 2 + l][r]);
                    }
            int64_t val64 = A[0][0]*B[0][0] + A[0][1]*B[1][0] + A[1][0]*B[0][1] + A[1][1]*B[1][1];
            int v = v2_int64(val64) - 6; // since val64 = 64 * I(r, s)
            if (val64 != 0 && v < 0) {
                cnt_nonint++;
                if (v == -2) cnt_v2_m2++;
                if (v == -1) cnt_v2_m1++;
                if (v < min_v2) min_v2 = v;
                if (first_r == -1) { first_r = r; first_s = s; first_val64 = val64; }
            }
        }
    }
    cout << "[PASS] C++20 Non-2-adic-integer pairs: " << cnt_nonint
         << " (v2=-2: " << cnt_v2_m2 << ", v2=-1: " << cnt_v2_m1 << "), min v2 = " << min_v2 << "\n";
    cout << "       First witness: (" << first_r << ", " << first_s << ") => 64*I = " << first_val64
         << " => I = " << first_val64 << "/64\n";
    assert(cnt_nonint == 80 && min_v2 == -2);

    // 3. Tamper test: flip U2[0][0] by +1 -> must detect errors
    U2[0][0] += 1;
    int tamp_errs = 0;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 4; ++j)
            for (int jp = 0; jp < 4; ++jp)
                for (int k = 0; k < 5; ++k)
                    for (int kp = 0; kp < 5; ++kp)
                        for (int ip = 0; ip < 2; ++ip) {
                            int a = i * 4 + j, b = jp * 5 + k, c = kp * 2 + ip;
                            int64_t s = 0;
                            for (int r = 0; r < 32; ++r)
                                s += int64_t(U2[a][r]) * int64_t(V2[b][r]) * int64_t(W2[c][r]);
                            int64_t exp = (i == ip && j == jp && k == kp) ? 8 : 0;
                            if (s != exp) tamp_errs++;
                        }
    assert(tamp_errs > 0);
    cout << "[PASS] C++20 Tamper test caught " << tamp_errs << " tensor errors\n";
    cout << "ALL CHECKS PASSED (Independent C++20 Verifier #2)\n";
    return 0;
}
