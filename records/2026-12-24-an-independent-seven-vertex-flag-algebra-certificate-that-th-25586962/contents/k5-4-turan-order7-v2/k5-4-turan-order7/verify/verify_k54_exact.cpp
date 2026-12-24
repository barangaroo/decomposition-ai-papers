// verify_k54_exact.cpp: Standalone ZERO-FLOAT C++17 (__int128) exact verifier
// for Order-7 flag-algebra upper bounds on the 4-uniform Turan density pi(K_5^(4)).
//
// Zero floating-point types, literals, operations, or libm symbols.
// From scratch enumerates:
//   - All 122 canonical K_5^(4)-free 6-graphs (verifying sum 720/|Aut| == direct 27,449 raw 6-graphs)
//   - All 3,908,438 canonical K_5^(4)-free 7-graphs (verifying sum 5040/|Aut| == direct 19,199,206,747 raw 7-graphs)
// Reconstructs all 7 Order-7 PSD matrices Q_b^Z = sum_r u_{b,r} u_{b,r}^T >= 0 BY CONSTRUCTION,
// and certifies exact integer inequality:
//   bound_den * Phi_int(H) <= 2520 * S^2 * bound_num
// for every single H in F_7(K_5^(4)), plus exact 2-part (1/2) & Turan-family lower-bound consistency.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;

namespace {

static constexpr int N_BLOCKS = 7;
static constexpr i128 SAFE_LIMIT = ((i128)100000000000000000ULL) * ((i128)100000000000000000ULL); // 1e34 << 1.7e38

static inline void check_i128_abs(i128 x, const char* ctx) {
    i128 ax = (x < 0) ? -x : x;
    if (ax > SAFE_LIMIT) {
        std::cerr << "FAIL: __int128 overflow guard triggered in " << ctx << "\n";
        std::exit(2);
    }
}

static std::string i128_to_str(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    u128 u = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
    std::string s;
    while (u > 0) { s.push_back(char('0' + (int)(u % 10))); u /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

// Strict integer-only JSON parser (rejects any '.' or 'e'/'E' in numeric tokens!)
struct StrictIntJSON {
    const std::string& src;
    size_t pos = 0;

    explicit StrictIntJSON(const std::string& s) : src(s) {}

    void skip_ws() {
        while (pos < src.size() && (src[pos] == ' ' || src[pos] == '\n' || src[pos] == '\r' || src[pos] == '\t')) ++pos;
    }
    char peek() { skip_ws(); return pos < src.size() ? src[pos] : '\0'; }
    void expect(char c) {
        skip_ws();
        if (pos >= src.size() || src[pos] != c) {
            std::cerr << "JSON parse error at pos " << pos << ": expected '" << c << "'\n";
            std::exit(1);
        }
        ++pos;
    }
    std::string parse_string() {
        expect('"');
        std::string out;
        while (pos < src.size()) {
            char c = src[pos++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos >= src.size()) { std::cerr << "JSON EOF in escape\n"; std::exit(1); }
                char e = src[pos++];
                if (e == '"' || e == '\\' || e == '/') out.push_back(e);
                else if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else { std::cerr << "Unsupported JSON escape\n"; std::exit(1); }
            } else {
                out.push_back(c);
            }
        }
        std::cerr << "Unterminated JSON string\n";
        std::exit(1);
    }
    int64_t parse_int64() {
        skip_ws();
        if (pos >= src.size()) { std::cerr << "JSON EOF in int\n"; std::exit(1); }
        bool neg = false;
        if (src[pos] == '-') { neg = true; ++pos; }
        if (pos >= src.size() || src[pos] < '0' || src[pos] > '9') {
            std::cerr << "JSON expected integer at pos " << pos << "\n";
            std::exit(1);
        }
        u128 val = 0;
        while (pos < src.size() && src[pos] >= '0' && src[pos] <= '9') {
            val = val * 10 + (u128)(src[pos] - '0');
            if (val > (u128)9000000000000000000ULL) {
                std::cerr << "JSON int64 overflow at pos " << pos << "\n";
                std::exit(1);
            }
            ++pos;
        }
        if (pos < src.size() && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')) {
            std::cerr << "FAIL: floating-point literal forbidden in exact certificate at pos " << pos << "\n";
            std::exit(1);
        }
        return neg ? -(int64_t)val : (int64_t)val;
    }
    void skip_value() {
        char c = peek();
        if (c == '"') { parse_string(); return; }
        if (c == '{') {
            expect('{');
            if (peek() == '}') { expect('}'); return; }
            while (true) {
                parse_string(); expect(':'); skip_value();
                if (peek() == ',') { expect(','); continue; }
                expect('}'); return;
            }
        }
        if (c == '[') {
            expect('[');
            if (peek() == ']') { expect(']'); return; }
            while (true) {
                skip_value();
                if (peek() == ',') { expect(','); continue; }
                expect(']'); return;
            }
        }
        if (c == '-' || (c >= '0' && c <= '9')) { parse_int64(); return; }
        if (src.compare(pos, 4, "true") == 0) { pos += 4; return; }
        if (src.compare(pos, 5, "false") == 0) { pos += 5; return; }
        if (src.compare(pos, 4, "null") == 0) { pos += 4; return; }
        std::cerr << "JSON unexpected char at pos " << pos << "\n";
        std::exit(1);
    }
};

struct Certificate {
    int64_t order = 0;
    int64_t bound_num = 0;
    int64_t bound_den = 0;
    int64_t factor_scale = 0;
    int64_t comb_denom = 0;
    std::vector<std::pair<int, std::vector<int64_t>>> psd_factors;
};

static Certificate load_certificate(const std::string& path) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Cannot open certificate: " << path << "\n"; std::exit(1); }
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string content = ss.str();
    StrictIntJSON p(content);
    Certificate cert;
    bool got_num = false, got_den = false, got_scale = false, got_comb = false, got_fac = false;
    p.expect('{');
    if (p.peek() != '}') {
        while (true) {
            std::string key = p.parse_string();
            p.expect(':');
            if (key == "order") cert.order = p.parse_int64();
            else if (key == "bound_num") { cert.bound_num = p.parse_int64(); got_num = true; }
            else if (key == "bound_den") { cert.bound_den = p.parse_int64(); got_den = true; }
            else if (key == "factor_scale") { cert.factor_scale = p.parse_int64(); got_scale = true; }
            else if (key == "comb_denom") { cert.comb_denom = p.parse_int64(); got_comb = true; }
            else if (key == "psd_factors") {
                got_fac = true;
                p.expect('[');
                if (p.peek() != ']') {
                    while (true) {
                        p.expect('{');
                        int blk = -1;
                        std::vector<int64_t> vec;
                        bool has_b = false, has_v = false;
                        while (true) {
                            std::string fk = p.parse_string();
                            p.expect(':');
                            if (fk == "block") { blk = (int)p.parse_int64(); has_b = true; }
                            else if (fk == "vec") {
                                has_v = true;
                                p.expect('[');
                                if (p.peek() != ']') {
                                    while (true) {
                                        vec.push_back(p.parse_int64());
                                        if (p.peek() == ',') { p.expect(','); continue; }
                                        break;
                                    }
                                }
                                p.expect(']');
                            } else {
                                p.skip_value();
                            }
                            if (p.peek() == ',') { p.expect(','); continue; }
                            break;
                        }
                        p.expect('}');
                        if (!has_b || !has_v) { std::cerr << "Malformed psd_factors entry\n"; std::exit(1); }
                        cert.psd_factors.push_back({blk, std::move(vec)});
                        if (p.peek() == ',') { p.expect(','); continue; }
                        break;
                    }
                }
                p.expect(']');
            } else {
                p.skip_value();
            }
            if (p.peek() == ',') { p.expect(','); continue; }
            break;
        }
    }
    p.expect('}');
    if (p.peek() != '\0') { std::cerr << "Trailing characters in JSON\n"; std::exit(1); }
    if (!got_num || !got_den || !got_scale || !got_comb || !got_fac) {
        std::cerr << "Missing required certificate fields\n"; std::exit(1);
    }
    if (cert.order != 7 || cert.comb_denom != 2520 || cert.bound_den <= 0 || cert.bound_num <= 0 || cert.factor_scale <= 0) {
        std::cerr << "Invalid certificate header parameters\n"; std::exit(1);
    }
    return cert;
}

struct ExactK54Verifier {
    int e5[5][5][5][5]; int edges5[5][4];
    int e6[6][6][6][6]; int edges6[15][4];
    int e7[7][7][7][7]; int edges7[35][4];
    int tri5[5][5][5];  int tris5[10][3];
    int tris6[20][3];
    int forb_tri6[15];
    int k5_6[6];
    uint64_t k5_7[21];

    int canon5_type[32];
    std::array<int, 5> canon5_perm[32];
    int canon5_rep[5];

    int dims[N_BLOCKS];
    int f35_idx[32];
    std::vector<std::array<int, 23>> aut_f35;
    int f56_idx[5][1024];
    std::vector<std::vector<int>> aut_f56[5];

    struct Split133 { int v; int a[3], b[3]; };
    std::vector<Split133> splits133;
    struct Split322 { int r[3]; int rem[4]; };
    std::vector<Split322> splits34;
    struct Split52 { int r[5]; int x, y; };
    std::vector<Split52> splits52;

    std::vector<int> canon6, aut6;
    uint64_t raw6_count = 0;
    std::vector<uint64_t> canon7;
    uint64_t raw7_count = 0;
    uint64_t orbit_sum7 = 0;

    std::vector<i128> Qraw[N_BLOCKS];
    std::vector<i128> Qtilde[N_BLOCKS];
    bool q_nz[N_BLOCKS];
    bool any56 = false;
    i128 S2 = 0;

    void init_tables() {
        std::memset(e5, -1, sizeof(e5));
        int c = 0;
        for (int a=0;a<5;++a) for (int b=a+1;b<5;++b) for (int d=b+1;d<5;++d) for (int f=d+1;f<5;++f) {
            edges5[c][0]=a; edges5[c][1]=b; edges5[c][2]=d; edges5[c][3]=f;
            int v[4]={a,b,d,f};
            do { e5[v[0]][v[1]][v[2]][v[3]] = c; } while (std::next_permutation(v, v+4));
            ++c;
        }
        std::memset(e6, -1, sizeof(e6)); c = 0;
        for (int a=0;a<6;++a) for (int b=a+1;b<6;++b) for (int d=b+1;d<6;++d) for (int f=d+1;f<6;++f) {
            edges6[c][0]=a; edges6[c][1]=b; edges6[c][2]=d; edges6[c][3]=f;
            int v[4]={a,b,d,f};
            do { e6[v[0]][v[1]][v[2]][v[3]] = c; } while (std::next_permutation(v, v+4));
            ++c;
        }
        std::memset(e7, -1, sizeof(e7)); c = 0;
        for (int a=0;a<7;++a) for (int b=a+1;b<7;++b) for (int d=b+1;d<7;++d) for (int f=d+1;f<7;++f) {
            edges7[c][0]=a; edges7[c][1]=b; edges7[c][2]=d; edges7[c][3]=f;
            int v[4]={a,b,d,f};
            do { e7[v[0]][v[1]][v[2]][v[3]] = c; } while (std::next_permutation(v, v+4));
            ++c;
        }
        std::memset(tri5, -1, sizeof(tri5)); c = 0;
        for (int a=0;a<5;++a) for (int b=a+1;b<5;++b) for (int d=b+1;d<5;++d) {
            tris5[c][0]=a; tris5[c][1]=b; tris5[c][2]=d;
            int v[3]={a,b,d};
            do { tri5[v[0]][v[1]][v[2]] = c; } while (std::next_permutation(v, v+3));
            ++c;
        }
        c = 0;
        for (int a=0;a<6;++a) for (int b=a+1;b<6;++b) for (int d=b+1;d<6;++d) {
            tris6[c][0]=a; tris6[c][1]=b; tris6[c][2]=d; ++c;
        }
        for (int i=0;i<15;++i) {
            int fm = 0;
            for (int j=0;j<20;++j) {
                bool in = true;
                for (int r=0;r<3;++r) {
                    int v = tris6[j][r];
                    if (v!=edges6[i][0] && v!=edges6[i][1] && v!=edges6[i][2] && v!=edges6[i][3]) in = false;
                }
                if (in) fm |= 1 << j;
            }
            forb_tri6[i] = fm;
        }
        for (int omit=0;omit<6;++omit) {
            int m = 0;
            for (int i=0;i<15;++i)
                if (edges6[i][0]!=omit && edges6[i][1]!=omit && edges6[i][2]!=omit && edges6[i][3]!=omit)
                    m |= 1 << i;
            k5_6[omit] = m;
        }
        c = 0;
        for (int o1=0;o1<7;++o1) for (int o2=o1+1;o2<7;++o2) {
            uint64_t m = 0;
            for (int i=0;i<35;++i) {
                bool ok = true;
                for (int r=0;r<4;++r) if (edges7[i][r]==o1 || edges7[i][r]==o2) ok = false;
                if (ok) m |= 1ULL << i;
            }
            k5_7[c++] = m;
        }

        // 5-vertex types
        for (int t=0;t<5;++t) canon5_rep[t] = (1 << t) - 1;
        std::vector<std::array<int,5>> p5s;
        std::array<int,5> p5 = {0,1,2,3,4};
        do { p5s.push_back(p5); } while (std::next_permutation(p5.begin(), p5.end()));
        for (int m=0;m<31;++m) {
            int best = 999; std::array<int,5> best_p{};
            for (const auto& p : p5s) {
                int pm = 0;
                for (int i=0;i<5;++i) if ((m>>i)&1)
                    pm |= 1 << e5[p[edges5[i][0]]][p[edges5[i][1]]][p[edges5[i][2]]][p[edges5[i][3]]];
                if (pm < best) { best = pm; best_p = p; }
            }
            int t = __builtin_popcount(m);
            if (best != canon5_rep[t]) { std::cerr << "canon5 internal error\n"; std::exit(1); }
            canon5_type[m] = t;
            canon5_perm[m] = best_p;
        }
        canon5_type[31] = -1;

        dims[0] = 2;
        int f35_reps[23], fc = 0;
        std::memset(f35_idx, -1, sizeof(f35_idx));
        for (int m=0;m<31;++m) {
            int sw = (m & 0x1C) | ((m & 1) << 1) | ((m >> 1) & 1);
            int cm = std::min(m, sw);
            if (f35_idx[cm] == -1) { f35_idx[cm] = fc; f35_reps[fc] = cm; ++fc; }
            f35_idx[m] = f35_idx[cm];
        }
        if (fc != 23) { std::cerr << "f35 dim mismatch\n"; std::exit(1); }
        dims[1] = 23;
        int rp[3] = {0,1,2};
        do {
            std::array<int, 23> act{};
            for (int fi=0;fi<23;++fi) {
                int m = f35_reps[fi], pm = 0;
                int v5[5] = {rp[0], rp[1], rp[2], 3, 4};
                for (int i=0;i<5;++i) if ((m>>i)&1)
                    pm |= 1 << e5[v5[edges5[i][0]]][v5[edges5[i][1]]][v5[edges5[i][2]]][v5[edges5[i][3]]];
                act[fi] = f35_idx[pm];
            }
            aut_f35.push_back(act);
        } while (std::next_permutation(rp, rp+3));

        for (int t=0;t<5;++t) {
            int rm = canon5_rep[t];
            std::vector<int> flist;
            for (int i=0;i<5;++i) if ((rm>>i)&1) {
                int fm = 0;
                for (int j=0;j<10;++j) {
                    bool in = true;
                    for (int r=0;r<3;++r) {
                        int v = tris5[j][r];
                        if (v!=edges5[i][0] && v!=edges5[i][1] && v!=edges5[i][2] && v!=edges5[i][3]) in = false;
                    }
                    if (in) fm |= 1 << j;
                }
                flist.push_back(fm);
            }
            std::vector<int> reps;
            for (int x=0;x<1024;++x) {
                bool bad = false;
                for (int fm : flist) if ((x & fm) == fm) { bad = true; break; }
                if (!bad) { f56_idx[t][x] = (int)reps.size(); reps.push_back(x); }
                else f56_idx[t][x] = -1;
            }
            dims[2+t] = (int)reps.size();
            for (const auto& p : p5s) {
                int pm = 0;
                for (int i=0;i<5;++i) if ((rm>>i)&1)
                    pm |= 1 << e5[p[edges5[i][0]]][p[edges5[i][1]]][p[edges5[i][2]]][p[edges5[i][3]]];
                if (pm != rm) continue;
                int tmap[10];
                for (int j=0;j<10;++j) tmap[j] = tri5[p[tris5[j][0]]][p[tris5[j][1]]][p[tris5[j][2]]];
                std::vector<int> act(reps.size());
                for (size_t fi=0; fi<reps.size(); ++fi) {
                    int x = reps[fi], px = 0;
                    for (int j=0;j<10;++j) if ((x>>j)&1) px |= 1 << tmap[j];
                    act[fi] = f56_idx[t][px];
                }
                aut_f56[t].push_back(std::move(act));
            }
        }

        for (int v=0;v<7;++v) {
            int rem[6], k=0;
            for (int u=0;u<7;++u) if (u!=v) rem[k++]=u;
            for (int a=1;a<6;++a) for (int b=a+1;b<6;++b) {
                Split133 s; s.v = v;
                s.a[0]=rem[0]; s.a[1]=rem[a]; s.a[2]=rem[b];
                int q=0;
                for (int u=1;u<6;++u) if (u!=a && u!=b) s.b[q++]=rem[u];
                splits133.push_back(s);
            }
        }
        for (int a=0;a<7;++a) for (int b=a+1;b<7;++b) for (int d=b+1;d<7;++d) {
            Split322 s; s.r[0]=a; s.r[1]=b; s.r[2]=d;
            int q=0;
            for (int u=0;u<7;++u) if (u!=a && u!=b && u!=d) s.rem[q++]=u;
            splits34.push_back(s);
        }
        for (int x=0;x<7;++x) for (int y=x+1;y<7;++y) {
            Split52 s; s.x=x; s.y=y;
            int q=0;
            for (int u=0;u<7;++u) if (u!=x && u!=y) s.r[q++]=u;
            splits52.push_back(s);
        }
    }

    inline uint64_t permute7(uint64_t m, const int p[7]) const {
        uint64_t pm = 0, tmp = m;
        while (tmp) {
            int idx = __builtin_ctzll(tmp); tmp &= tmp - 1;
            const int* e = edges7[idx];
            pm |= 1ULL << e7[p[e[0]]][p[e[1]]][p[e[2]]][p[e[3]]];
        }
        return pm;
    }

    // Returns (canonical min mask under tie-group orbit, exact |Aut(m)|)
    std::pair<uint64_t, int> canonize7_and_aut(uint64_t m) const {
        if (m == 0) return {0ULL, 5040};
        int deg[7] = {};
        int cdeg[7][7] = {};
        uint64_t tmp = m;
        while (tmp) {
            int idx = __builtin_ctzll(tmp); tmp &= tmp - 1;
            const int* e = edges7[idx];
            for (int i=0;i<4;++i) {
                ++deg[e[i]];
                for (int j=i+1;j<4;++j) { ++cdeg[e[i]][e[j]]; ++cdeg[e[j]][e[i]]; }
            }
        }
        uint64_t key[7];
        for (int v=0;v<7;++v) {
            int sc[6], k=0;
            for (int u=0;u<7;++u) if (u!=v) sc[k++] = cdeg[v][u];
            std::sort(sc, sc+6);
            uint64_t kv = (uint64_t)deg[v];
            for (int i=0;i<6;++i) kv = (kv << 4) | (uint64_t)sc[i];
            key[v] = kv;
        }
        int ord[7] = {0,1,2,3,4,5,6};
        std::sort(ord, ord+7, [&](int a, int b) { return key[a] < key[b]; });
        int g_start[7], g_end[7], ng = 0;
        for (int i=0;i<7;) {
            int j = i + 1;
            while (j < 7 && key[ord[j]] == key[ord[i]]) ++j;
            g_start[ng] = i; g_end[ng] = j; ++ng;
            i = j;
        }
        uint64_t best = ~0ULL;
        int best_cnt = 0;
        int p[7];
        auto rec = [&](auto&& self, int g) -> void {
            if (g == ng) {
                for (int pos=0;pos<7;++pos) p[ord[pos]] = pos;
                uint64_t pm = permute7(m, p);
                if (pm < best) { best = pm; best_cnt = 1; }
                else if (pm == best) { ++best_cnt; }
                return;
            }
            int s = g_start[g], e = g_end[g];
            std::sort(ord + s, ord + e);
            do { self(self, g + 1); } while (std::next_permutation(ord + s, ord + e));
        };
        rec(rec, 0);
        return {best, best_cnt};
    }

    void enumerate_and_verify_completeness(int nthreads) {
        std::vector<std::array<int, 15>> perms6_e;
        int p6[6] = {0,1,2,3,4,5};
        do {
            std::array<int, 15> arr;
            for (int i=0;i<15;++i) arr[i] = e6[p6[edges6[i][0]]][p6[edges6[i][1]]][p6[edges6[i][2]]][p6[edges6[i][3]]];
            perms6_e.push_back(arr);
        } while (std::next_permutation(p6, p6+6));

        std::vector<uint8_t> vis6(1<<15, 0);
        uint64_t direct_free6 = 0;
        uint64_t orbit_sum6 = 0;
        for (int m=0;m<(1<<15);++m) {
            bool bad = false;
            for (int k=0;k<6;++k) if ((m & k5_6[k]) == k5_6[k]) { bad = true; break; }
            if (bad) continue;
            ++direct_free6;
            if (vis6[m]) continue;
            canon6.push_back(m);
            int aut = 0;
            for (const auto& arr : perms6_e) {
                int pm = 0;
                for (int i=0;i<15;++i) if ((m>>i)&1) pm |= 1 << arr[i];
                vis6[pm] = 1;
                if (pm == m) ++aut;
            }
            aut6.push_back(aut);
            orbit_sum6 += (uint64_t)(720 / aut);
        }
        raw6_count = direct_free6;
        if (canon6.size() != 122 || orbit_sum6 != direct_free6 || direct_free6 != 27449ULL) {
            std::cerr << "FAIL: 6-graph completeness mismatch!\n"; std::exit(1);
        }

        int map6_to_7[15], mapext_to_7[20];
        for (int i=0;i<15;++i) map6_to_7[i] = e7[edges6[i][0]][edges6[i][1]][edges6[i][2]][edges6[i][3]];
        for (int j=0;j<20;++j) mapext_to_7[j] = e7[tris6[j][0]][tris6[j][1]][tris6[j][2]][6];

        std::vector<std::vector<uint64_t>> shard_c7(canon6.size());
        std::vector<uint64_t> shard_raw7(canon6.size(), 0);
        std::atomic<size_t> next_c{0};
        std::vector<std::thread> ths;
        for (int th=0; th<nthreads; ++th) {
            ths.emplace_back([&]() {
                while (true) {
                    size_t ci = next_c.fetch_add(1);
                    if (ci >= canon6.size()) break;
                    int m6 = canon6[ci];
                    int deg6[6] = {};
                    uint64_t base7 = 0;
                    for (int i=0;i<15;++i) if ((m6>>i)&1) {
                        base7 |= 1ULL << map6_to_7[i];
                        for (int r=0;r<4;++r) ++deg6[edges6[i][r]];
                    }
                    std::vector<int> flist;
                    for (int i=0;i<15;++i) if ((m6>>i)&1) flist.push_back(forb_tri6[i]);
                    int v_tri_mask[6] = {};
                    for (int j=0;j<20;++j) for (int r=0;r<3;++r) v_tri_mask[tris6[j][r]] |= 1 << j;

                    uint64_t ext_cnt = 0;
                    std::vector<uint64_t> loc;
                    loc.reserve(250000);
                    for (int x=0; x<(1<<20); ++x) {
                        bool bad = false;
                        for (int fm : flist) if ((x & fm) == fm) { bad = true; break; }
                        if (bad) continue;
                        ++ext_cnt;
                        int d6 = __builtin_popcount(x);
                        bool is_min = true;
                        for (int v=0;v<6;++v) {
                            if (deg6[v] + __builtin_popcount(x & v_tri_mask[v]) < d6) { is_min = false; break; }
                        }
                        if (!is_min) continue;
                        uint64_t m7 = base7;
                        int tmp = x;
                        while (tmp) {
                            int j = __builtin_ctz(tmp); tmp &= tmp - 1;
                            m7 |= 1ULL << mapext_to_7[j];
                        }
                        loc.push_back(canonize7_and_aut(m7).first);
                    }
                    std::sort(loc.begin(), loc.end());
                    loc.erase(std::unique(loc.begin(), loc.end()), loc.end());
                    shard_c7[ci] = std::move(loc);
                    shard_raw7[ci] = ext_cnt * (uint64_t)(720 / aut6[ci]);
                }
            });
        }
        for (auto& t : ths) t.join();

        raw7_count = 0;
        size_t tot_sz = 0;
        for (size_t ci=0; ci<canon6.size(); ++ci) {
            raw7_count += shard_raw7[ci];
            tot_sz += shard_c7[ci].size();
        }
        canon7.reserve(tot_sz);
        for (auto& v : shard_c7) {
            canon7.insert(canon7.end(), v.begin(), v.end());
            v.clear(); v.shrink_to_fit();
        }
        std::sort(canon7.begin(), canon7.end());
        canon7.erase(std::unique(canon7.begin(), canon7.end()), canon7.end());

        // Exact completeness proof: verify sum_{H in canon7} 5040 / |Aut(H)| == raw7_count!
        std::atomic<size_t> next_chk{0};
        std::atomic<uint64_t> tot_orb{0};
        std::vector<std::thread> ths2;
        for (int th=0; th<nthreads; ++th) {
            ths2.emplace_back([&]() {
                uint64_t loc_orb = 0;
                while (true) {
                    size_t s0 = next_chk.fetch_add(8192);
                    if (s0 >= canon7.size()) break;
                    size_t s1 = std::min(s0 + 8192, canon7.size());
                    for (size_t i=s0; i<s1; ++i) {
                        uint64_t m7 = canon7[i];
                        for (int k=0;k<21;++k) if ((m7 & k5_7[k]) == k5_7[k]) {
                            std::cerr << "FAIL: non-K5-free graph in canon7!\n"; std::exit(1);
                        }
                        auto [cm, aut] = canonize7_and_aut(m7);
                        if (cm != m7 || 5040 % aut != 0) {
                            std::cerr << "FAIL: canonical/aut invariant broken!\n"; std::exit(1);
                        }
                        loc_orb += (uint64_t)(5040 / aut);
                    }
                }
                tot_orb.fetch_add(loc_orb);
            });
        }
        for (auto& t : ths2) t.join();
        orbit_sum7 = tot_orb.load();
        if (orbit_sum7 != raw7_count) {
            std::cerr << "FAIL: 7-graph orbit-sum completeness failed: orbit_sum=" << orbit_sum7
                      << " vs raw7=" << raw7_count << "\n";
            std::exit(1);
        }
    }

    void build_matrices(const Certificate& cert) {
        S2 = (i128)cert.factor_scale * (i128)cert.factor_scale;
        check_i128_abs(S2, "S2");
        for (int b=0; b<N_BLOCKS; ++b) {
            int d = dims[b];
            Qraw[b].assign((size_t)d * d, 0);
            Qtilde[b].assign((size_t)d * d, 0);
        }
        // Accumulate exact integer Gram matrices Q_b^Z = sum_r u_r u_r^T >= 0 BY CONSTRUCTION!
        for (const auto& [b, u] : cert.psd_factors) {
            if (b < 0 || b >= N_BLOCKS) { std::cerr << "Invalid block id " << b << "\n"; std::exit(1); }
            int d = dims[b];
            if ((int)u.size() != d) {
                std::cerr << "Factor length mismatch on block " << b << ": got " << u.size() << " expected " << d << "\n";
                std::exit(1);
            }
            for (int i=0;i<d;++i) {
                i128 ui = (i128)u[i];
                if (ui == 0) continue;
                i128* row = &Qraw[b][(size_t)i * d];
                for (int j=0;j<d;++j) row[j] += ui * (i128)u[j];
            }
        }
        // Exact integer orbit-sums Qtilde[b] = sum_{g in G_b} g Qraw[b] g^T
        Qtilde[0] = Qraw[0];
        for (const auto& act : aut_f35)
            for (int i=0;i<23;++i) for (int j=0;j<23;++j)
                Qtilde[1][i*23 + j] += Qraw[1][act[i]*23 + act[j]];
        for (int t=0;t<5;++t) {
            int dt = dims[2+t];
            for (const auto& act : aut_f56[t]) {
                for (int i=0;i<dt;++i) {
                    const i128* Mrow = &Qraw[2+t][(size_t)act[i]*dt];
                    i128* Orow = &Qtilde[2+t][(size_t)i*dt];
                    for (int j=0;j<dt;++j) Orow[j] += Mrow[act[j]];
                }
            }
        }
        any56 = false;
        for (int b=0; b<N_BLOCKS; ++b) {
            q_nz[b] = false;
            for (i128 v : Qtilde[b]) {
                check_i128_abs(v, "Qtilde");
                if (v != 0) q_nz[b] = true;
            }
            if (b >= 2 && q_nz[b]) any56 = true;
        }
    }

    inline uint8_t ind5(uint64_t m7, const int v[5]) const {
        uint8_t r = 0;
        for (int i=0;i<5;++i)
            if ((m7 >> e7[v[edges5[i][0]]][v[edges5[i][1]]][v[edges5[i][2]]][v[edges5[i][3]]]) & 1)
                r |= (1u << i);
        return r;
    }

    // Exact integer evaluation of Phi_int(m7) = 2520 * S^2 * (rho(m7) + sum_{b=0..6} <Q_b, M_b(m7)>)
    inline i128 eval_exact_m7(uint64_t m7) const {
        static constexpr int p3_splits[3][4] = {{0,1,2,3}, {0,2,1,3}, {0,3,1,2}};
        i128 val = (i128)72 * S2 * (i128)__builtin_popcountll(m7);

        if (q_nz[0]) {
            const i128* Q0 = Qtilde[0].data();
            i128 acc = 0;
            for (int s=0;s<70;++s) {
                int fa = (m7 >> e7[splits133[s].v][splits133[s].a[0]][splits133[s].a[1]][splits133[s].a[2]]) & 1;
                int fb = (m7 >> e7[splits133[s].v][splits133[s].b[0]][splits133[s].b[1]][splits133[s].b[2]]) & 1;
                acc += Q0[fa * 2 + fb];
            }
            val += (i128)36 * acc;
        }
        if (q_nz[1]) {
            const i128* Q1 = Qtilde[1].data();
            i128 acc = 0;
            for (int s=0;s<35;++s) {
                const int* R = splits34[s].r;
                const int* rem = splits34[s].rem;
                for (int sp=0; sp<3; ++sp) {
                    int vA[5] = {R[0], R[1], R[2], rem[p3_splits[sp][0]], rem[p3_splits[sp][1]]};
                    int vB[5] = {R[0], R[1], R[2], rem[p3_splits[sp][2]], rem[p3_splits[sp][3]]};
                    acc += Q1[f35_idx[ind5(m7, vA)] * 23 + f35_idx[ind5(m7, vB)]];
                }
            }
            val += (i128)4 * acc;
        }
        if (any56) {
            i128 acc = 0;
            for (int s=0;s<21;++s) {
                const int* R = splits52[s].r;
                uint8_t m5 = ind5(m7, R);
                int t = canon5_type[m5];
                if (!q_nz[2+t]) continue;
                const auto& perm = canon5_perm[m5];
                int inv[5]; for (int i=0;i<5;++i) inv[perm[i]] = R[i];
                int ex = 0, ey = 0;
                int x = splits52[s].x, y = splits52[s].y;
                for (int j=0;j<10;++j) {
                    int a=inv[tris5[j][0]], b=inv[tris5[j][1]], d=inv[tris5[j][2]];
                    if ((m7 >> e7[a][b][d][x]) & 1) ex |= 1 << j;
                    if ((m7 >> e7[a][b][d][y]) & 1) ey |= 1 << j;
                }
                acc += Qtilde[2+t][(size_t)f56_idx[t][ex] * dims[2+t] + f56_idx[t][ey]];
            }
            val += acc;
        }
        check_i128_abs(val, "eval_exact_m7");
        return val;
    }

    // Exact consistency check on the 2-part parity {1,3} K_5^(4)-free blowup (density = 1/2, exact 2^7 = 128 assignments):
    // Since Q_b >= 0, E[Phi(H)] >= 1/2 MUST hold -> sum_{assign in 2^7} (2 * Phi_int(H) - 2520 * S^2) >= 0!
    i128 check_parity_half() const {
        i128 tot = 0;
        i128 base = (i128)2520 * S2;
        for (int assign=0; assign<128; ++assign) {
            uint64_t m7 = 0;
            for (int idx=0; idx<35; ++idx) {
                int cnt = ((assign >> edges7[idx][0]) & 1) + ((assign >> edges7[idx][1]) & 1)
                        + ((assign >> edges7[idx][2]) & 1) + ((assign >> edges7[idx][3]) & 1);
                if (cnt == 1 || cnt == 3) m7 |= 1ULL << idx;
            }
            for (int k=0;k<21;++k) if ((m7 & k5_7[k]) == k5_7[k]) {
                std::cerr << "Internal error: parity blowup has K_5^(4)!\n"; std::exit(1);
            }
            tot += (i128)2 * eval_exact_m7(m7) - base;
        }
        return tot;
    }
};

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <cert.json> [--threads N] [--spot MASK ...]\n";
        return 1;
    }
    std::string cert_path = argv[1];
    int nthreads = 12;
    std::vector<uint64_t> spots;
    for (int i=2; i<argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i+1 < argc) nthreads = std::atoi(argv[++i]);
        else if (arg == "--spot" && i+1 < argc) spots.push_back(std::strtoull(argv[++i], nullptr, 10));
    }

    Certificate cert = load_certificate(cert_path);
    ExactK54Verifier V;
    V.init_tables();
    V.build_matrices(cert);

    if (!spots.empty()) {
        for (uint64_t m7 : spots) {
            for (int k=0;k<21;++k) if ((m7 & V.k5_7[k]) == V.k5_7[k]) {
                std::cerr << "FAIL: spot mask " << m7 << " contains K_5^(4)\n"; return 1;
            }
            i128 phi = V.eval_exact_m7(m7);
            std::cout << "SPOT mask=" << m7 << " phi_int=" << i128_to_str(phi)
                      << " edges=" << __builtin_popcountll(m7) << "\n";
        }
        return 0;
    }

    auto t0 = std::chrono::steady_clock::now();
    V.enumerate_and_verify_completeness(nthreads);
    auto t1 = std::chrono::steady_clock::now();
    int64_t enum_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();

    i128 b_num = (i128)cert.bound_num;
    i128 b_den = (i128)cert.bound_den;
    i128 rhs_limit = (i128)2520 * V.S2 * b_num;
    check_i128_abs(rhs_limit, "rhs_limit");

    struct ThreadRes {
        uint64_t n_viol = 0;
        bool has_any = false;
        i128 max_phi = 0;
        uint64_t worst_mask = 0;
        i128 min_phi = 0;
    };
    std::vector<ThreadRes> tres(nthreads);
    std::atomic<size_t> next_chunk{0};
    std::vector<std::thread> ths;
    for (int th=0; th<nthreads; ++th) {
        ths.emplace_back([&, th]() {
            ThreadRes r;
            while (true) {
                size_t s0 = next_chunk.fetch_add(8192);
                if (s0 >= V.canon7.size()) break;
                size_t s1 = std::min(s0 + 8192, V.canon7.size());
                for (size_t gi=s0; gi<s1; ++gi) {
                    uint64_t m7 = V.canon7[gi];
                    i128 phi = V.eval_exact_m7(m7);
                    i128 lhs = b_den * phi;
                    check_i128_abs(lhs, "lhs");
                    if (lhs > rhs_limit) ++r.n_viol;
                    if (!r.has_any || phi > r.max_phi) { r.max_phi = phi; r.worst_mask = m7; }
                    if (!r.has_any || phi < r.min_phi) { r.min_phi = phi; }
                    r.has_any = true;
                }
            }
            tres[th] = r;
        });
    }
    for (auto& t : ths) t.join();

    uint64_t tot_viol = 0;
    bool has = false;
    i128 max_phi = 0, min_phi = 0;
    uint64_t worst_mask = 0;
    for (const auto& r : tres) {
        tot_viol += r.n_viol;
        if (r.has_any && (!has || r.max_phi > max_phi)) { max_phi = r.max_phi; worst_mask = r.worst_mask; }
        if (r.has_any && (!has || r.min_phi < min_phi)) { min_phi = r.min_phi; }
        if (r.has_any) has = true;
    }

    auto t2 = std::chrono::steady_clock::now();
    int64_t scan_ms = std::chrono::duration_cast<std::chrono::milliseconds>(t2 - t1).count();
    i128 parity_sum = V.check_parity_half();

    i128 max_slack = rhs_limit - b_den * max_phi; // >= 0 iff PASS!

    std::cout << "EXACT_K54_VERIFIER_REPORT\n";
    std::cout << "bound_num=" << cert.bound_num << "\n";
    std::cout << "bound_den=" << cert.bound_den << "\n";
    std::cout << "factor_scale=" << cert.factor_scale << "\n";
    std::cout << "comb_denom=" << cert.comb_denom << "\n";
    std::cout << "n_factors=" << cert.psd_factors.size() << "\n";
    std::cout << "canon6_count=" << V.canon6.size() << "\n";
    std::cout << "raw6_count=" << V.raw6_count << "\n";
    std::cout << "canon7_count=" << V.canon7.size() << "\n";
    std::cout << "raw7_count=" << V.raw7_count << "\n";
    std::cout << "orbit_sum7=" << V.orbit_sum7 << "\n";
    std::cout << "n_violators=" << tot_viol << "\n";
    std::cout << "max_phi_int=" << i128_to_str(max_phi) << "\n";
    std::cout << "min_phi_int=" << i128_to_str(min_phi) << "\n";
    std::cout << "worst_mask=" << worst_mask << "\n";
    std::cout << "max_slack_int=" << i128_to_str(max_slack) << "\n";
    std::cout << "parity_half_sum_128=" << i128_to_str(parity_sum) << "\n";
    std::cout << "enum_ms=" << enum_ms << "\n";
    std::cout << "scan_ms=" << scan_ms << "\n";

    if (tot_viol == 0 && max_slack >= 0 && parity_sum >= 0) {
        std::cout << "STATUS=PASS\n";
        return 0;
    } else {
        std::cout << "STATUS=FAIL\n";
        return 1;
    }
}
