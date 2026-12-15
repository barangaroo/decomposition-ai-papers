// Exact verifier V1 (pair decomposition + verified linear symmetry) for the monochromatic
// K_7 homomorphism density of a Cayley XOR step graphon on F_2^n.  Written separately from V2.
//
// Input (text): n D ; N integers A[z] ; g ; g lines of n integers (images of e_0..e_{n-1}).
// The verifier checks every generator is an invertible linear map with A(sigma z) = A(z) for
// all z, computes the orbits itself, and uses
//   S = sum_z a(z) H5(z),  H5(z) = sum_{(x3..x7) in V^5} prod_i a(x_i) a(x_i^z) prod_{i<j} a(x_i^x_j),
// with H5 constant on orbits (sigma is an automorphism of the weighted Cayley graph fixing 0).
// H5 is enumerated over non-decreasing 5-tuples in sorted candidate lists with weight
// 120/prod(m!).  Each tuple's 21 factors are classified by value; the output is the exact
// tally "e_1 .. e_m count" per colour (128-bit counts).  No floating point.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <thread>

typedef unsigned __int128 U;
typedef uint64_t u64;
static int n, N;
static const int SH = 7;

struct HU { size_t operator()(const U& k) const { u64 lo = (u64)k, hi = (u64)(k >> 64); lo ^= hi * 0xC2B2AE3D27D4EB4FULL; lo ^= lo >> 29; return (size_t)(lo * 0x165667B19E3779F9ULL); } };

struct Job {
    const std::vector<u64>* a; const std::vector<U>* cd; std::vector<int> zs; std::vector<u64> mult;
    std::unordered_map<U, U, HU> T;
    void put(U k, U c) { T[k] += c; }
    void go() {
        const std::vector<u64>& w = *a; const std::vector<U>& code = *cd;
        static const u64 F[7] = {1, 1, 2, 6, 24, 120, 720};
        for (size_t zi = 0; zi < zs.size(); ++zi) {
            int z = zs[zi]; u64 om = mult[zi];
            if (w[z] == 0) continue;            // a(z) = 0 kills the x1-x2 edge
            U cz = code[z];
            std::vector<int> P;                  // candidates: a(s) a(s^z) > 0
            for (int s = 0; s < N; ++s) if (w[s] && w[s ^ z]) P.push_back(s);
            std::vector<U> vc(N, 0);
            for (int s : P) vc[s] = code[s] + code[s ^ z];
            std::vector<int> L4, L5, L6, L7;
            std::map<U, U> loc;                  // local tally for this z
            for (size_t i3 = 0; i3 < P.size(); ++i3) {
                int s3 = P[i3];
                L4.clear();
                for (size_t k = i3; k < P.size(); ++k) if (w[s3 ^ P[k]]) L4.push_back(P[k]);
                U k3 = cz + vc[s3];
                for (size_t i4 = 0; i4 < L4.size(); ++i4) {
                    int s4 = L4[i4];
                    U k4 = k3 + vc[s4] + code[s3 ^ s4];
                    int r4 = (s4 == s3) ? 2 : 1; u64 P4 = 1;
                    L5.clear();
                    for (size_t k = i4; k < L4.size(); ++k) if (w[s4 ^ L4[k]]) L5.push_back(L4[k]);
                    for (size_t i5 = 0; i5 < L5.size(); ++i5) {
                        int s5 = L5[i5];
                        U k5 = k4 + vc[s5] + code[s3 ^ s5] + code[s4 ^ s5];
                        int r5; u64 P5; if (s5 == s4) { r5 = r4 + 1; P5 = P4; } else { r5 = 1; P5 = P4 * F[r4]; }
                        L6.clear();
                        for (size_t k = i5; k < L5.size(); ++k) if (w[s5 ^ L5[k]]) L6.push_back(L5[k]);
                        for (size_t i6 = 0; i6 < L6.size(); ++i6) {
                            int s6 = L6[i6];
                            U k6 = k5 + vc[s6] + code[s3 ^ s6] + code[s4 ^ s6] + code[s5 ^ s6];
                            int r6; u64 P6; if (s6 == s5) { r6 = r5 + 1; P6 = P5; } else { r6 = 1; P6 = P5 * F[r5]; }
                            u64 cNe = 120 / (P6 * F[r6]), cEq = 120 / (P6 * F[r6 + 1]);
                            for (size_t k = i6; k < L6.size(); ++k) {
                                int s7 = L6[k];
                                if (!w[s6 ^ s7]) continue;
                                U k7 = k6 + vc[s7] + code[s3 ^ s7] + code[s4 ^ s7] + code[s5 ^ s7] + code[s6 ^ s7];
                                loc[k7] += (s7 == s6) ? cEq : cNe;
                            }
                        }
                    }
                }
            }
            for (auto& kv : loc) put(kv.first, kv.second * (U)om);
        }
    }
};

static void pr(U v) { char b[50]; int i = 49; b[i] = 0; if (!v) { printf("0"); return; } while (v) { b[--i] = '0' + (int)(v % 10); v /= 10; } printf("%s", b + i); }

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: v1_pair input.txt [threads]\n"); return 1; }
    int nth = argc > 2 ? atoi(argv[2]) : 2;
    FILE* f = fopen(argv[1], "r"); if (!f) return 1;
    unsigned long long D;
    if (fscanf(f, "%d %llu", &n, &D) != 2) return 1;
    N = 1 << n;
    std::vector<u64> A(N);
    for (int i = 0; i < N; ++i) { unsigned long long v; if (fscanf(f, "%llu", &v) != 1 || v > D) { fprintf(stderr, "bad A\n"); return 1; } A[i] = v; }
    int g = 0; if (fscanf(f, "%d", &g) != 1) g = 0;
    std::vector<std::vector<int>> gens(g, std::vector<int>(n));
    for (int k = 0; k < g; ++k) for (int b = 0; b < n; ++b) if (fscanf(f, "%d", &gens[k][b]) != 1) { fprintf(stderr, "bad gen\n"); return 1; }
    fclose(f);
    // apply / check generators
    std::vector<std::vector<int>> img(g, std::vector<int>(N));
    for (int k = 0; k < g; ++k) {
        for (int z = 0; z < N; ++z) { int y = 0; for (int b = 0; b < n; ++b) if ((z >> b) & 1) y ^= gens[k][b]; img[k][z] = y; }
        std::vector<char> hit(N, 0);
        for (int z = 0; z < N; ++z) { if (img[k][z] < 0 || img[k][z] >= N || hit[img[k][z]]) { fprintf(stderr, "generator %d not bijective\n", k); return 3; } hit[img[k][z]] = 1; }
        for (int z = 0; z < N; ++z) if (A[img[k][z]] != A[z]) { fprintf(stderr, "generator %d does not preserve A at z=%d\n", k, z); return 3; }
    }
    // orbits
    std::vector<int> orb(N, -1); std::vector<int> reps; std::vector<u64> osz;
    for (int z = 0; z < N; ++z) if (orb[z] < 0) {
        int id = (int)reps.size(); reps.push_back(z); u64 cnt = 0;
        std::vector<int> st{z}; orb[z] = id;
        while (!st.empty()) { int u = st.back(); st.pop_back(); ++cnt; for (int k = 0; k < g; ++k) { int v = img[k][u]; if (orb[v] < 0) { orb[v] = id; st.push_back(v); } } }
        osz.push_back(cnt);
    }
    printf("n %d D %llu orbits %zu\n", n, D, reps.size());
    for (int col = 0; col < 2; ++col) {
        std::vector<u64> a(N);
        for (int z = 0; z < N; ++z) a[z] = col == 0 ? A[z] : D - A[z];
        std::map<u64, int> cls;
        for (int z = 0; z < N; ++z) if (a[z] && a[z] != D) cls[a[z]] = 0;
        int m = 0; std::vector<u64> vals; for (auto& kv : cls) { kv.second = m++; vals.push_back(kv.first); }
        if (m * SH > 128) { fprintf(stderr, "too many classes\n"); return 2; }
        std::vector<U> code(N, 0);
        for (int z = 0; z < N; ++z) if (a[z] && a[z] != D) code[z] = ((U)1) << (SH * cls[a[z]]);
        // distribute orbit representatives over threads (largest work first, round robin)
        std::vector<Job> jobs(nth);
        for (int t = 0; t < nth; ++t) { jobs[t].a = &a; jobs[t].cd = &code; }
        for (size_t i = 0; i < reps.size(); ++i) { jobs[i % nth].zs.push_back(reps[i]); jobs[i % nth].mult.push_back(osz[i]); }
        std::vector<std::thread> th;
        for (int t = 0; t < nth; ++t) th.emplace_back([&jobs, t]() { jobs[t].go(); });
        for (auto& x : th) x.join();
        std::map<std::vector<int>, U> rows;
        for (auto& j : jobs) for (auto& kv : j.T) {
            std::vector<int> e(m); for (int i = 0; i < m; ++i) e[i] = (int)((kv.first >> (SH * i)) & 127);
            rows[e] += kv.second;
        }
        printf("colour %s classes %d terms %zu\nvalues", col == 0 ? "red" : "blue", m, rows.size());
        for (auto v : vals) printf(" %llu", (unsigned long long)v);
        printf("\n");
        for (auto& kv : rows) { for (int e : kv.first) printf("%d ", e); pr(kv.second); printf("\n"); }
        printf("end\n"); fflush(stdout);
    }
    return 0;
}
