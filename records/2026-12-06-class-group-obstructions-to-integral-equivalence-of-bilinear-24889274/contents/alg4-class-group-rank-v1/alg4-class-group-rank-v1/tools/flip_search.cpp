// Fast standalone C++17 seeded flip-graph pruner for Z[D4], Z[Q8], F_2[D4], F_2[Q8]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <vector>

using Vec8 = std::array<int, 8>;

struct TermF2 { uint8_t u, v, w; };
struct SchemeF2 {
    std::vector<TermF2> terms;
    int rank() const { return (int)terms.size(); }
    void simplify() {
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i < terms.size(); ) {
                if (terms[i].u == 0 || terms[i].v == 0 || terms[i].w == 0) {
                    terms[i] = terms.back(); terms.pop_back(); changed = true;
                } else ++i;
            }
            for (size_t i = 0; i < terms.size() && !changed; ++i) {
                for (size_t j = i + 1; j < terms.size(); ++j) {
                    if (terms[i].u == terms[j].u && terms[i].v == terms[j].v) {
                        terms[i].w ^= terms[j].w; terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                    if (terms[i].u == terms[j].u && terms[i].w == terms[j].w) {
                        terms[i].v ^= terms[j].v; terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                    if (terms[i].v == terms[j].v && terms[i].w == terms[j].w) {
                        terms[i].u ^= terms[j].u; terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                }
            }
        }
    }
    bool verify(const uint8_t mul[8][8]) const {
        uint8_t acc[8][8] = {};
        for (const auto& t : terms)
            for (int i=0;i<8;++i) if ((t.u>>i)&1)
                for (int j=0;j<8;++j) if ((t.v>>j)&1) acc[i][j] ^= t.w;
        for (int i=0;i<8;++i) for (int j=0;j<8;++j)
            if (acc[i][j] != (uint8_t)(1u << mul[i][j])) return false;
        return true;
    }
};

struct TermZ { Vec8 u, v, w; };
bool is_zero_v(const Vec8& a) { for (int x : a) if (x) return false; return true; }
bool neg_v(const Vec8& a, const Vec8& b) { for (int i=0;i<8;++i) if (a[i] != -b[i]) return false; return true; }
int maxabs_v(const Vec8& a) { int m=0; for (int x:a) m=std::max(m, std::abs(x)); return m; }
Vec8 add_v(const Vec8& a, const Vec8& b, int s) { Vec8 c; for (int i=0;i<8;++i) c[i]=a[i]+s*b[i]; return c; }

struct SchemeZ {
    std::vector<TermZ> terms;
    int rank() const { return (int)terms.size(); }
    void canonicalize_signs() {
        for (auto& t : terms) {
            auto norm = [](Vec8& v) -> int {
                for (int x : v) if (x != 0) { if (x < 0) { for (int& y : v) y = -y; return -1; } return 1; }
                return 1;
            };
            int s = norm(t.u) * norm(t.v);
            if (s < 0) for (int& y : t.w) y = -y;
        }
    }
    void simplify() {
        canonicalize_signs();
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i < terms.size(); ) {
                if (is_zero_v(terms[i].u) || is_zero_v(terms[i].v) || is_zero_v(terms[i].w)) {
                    terms[i] = terms.back(); terms.pop_back(); changed = true;
                } else ++i;
            }
            for (size_t i = 0; i < terms.size() && !changed; ++i) {
                for (size_t j = i + 1; j < terms.size(); ++j) {
                    if (terms[i].u == terms[j].u && terms[i].v == terms[j].v) {
                        terms[i].w = add_v(terms[i].w, terms[j].w, 1);
                        terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                    if (terms[i].u == terms[j].u && (terms[i].w == terms[j].w || neg_v(terms[i].w, terms[j].w))) {
                        int s = (terms[i].w == terms[j].w) ? 1 : -1;
                        terms[i].v = add_v(terms[i].v, terms[j].v, s);
                        terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                    if (terms[i].v == terms[j].v && (terms[i].w == terms[j].w || neg_v(terms[i].w, terms[j].w))) {
                        int s = (terms[i].w == terms[j].w) ? 1 : -1;
                        terms[i].u = add_v(terms[i].u, terms[j].u, s);
                        terms[j] = terms.back(); terms.pop_back(); changed = true; break;
                    }
                }
            }
            if (changed) canonicalize_signs();
        }
    }
    bool verify(const uint8_t mul[8][8]) const {
        int acc[8][8][8] = {};
        for (const auto& t : terms)
            for (int i=0;i<8;++i) if (t.u[i])
                for (int j=0;j<8;++j) if (t.v[j]) {
                    int p = t.u[i]*t.v[j];
                    for (int k=0;k<8;++k) if (t.w[k]) acc[i][j][k] += p*t.w[k];
                }
        for (int i=0;i<8;++i) for (int j=0;j<8;++j) for (int k=0;k<8;++k)
            if (acc[i][j][k] != (mul[i][j] == k ? 1 : 0)) return false;
        return true;
    }
};

SchemeZ load_seed(const std::string& path) {
    std::ifstream fin(path);
    int r; fin >> r;
    SchemeZ s; s.terms.resize(r);
    for (int t = 0; t < r; ++t) {
        for (int i=0;i<8;++i) fin >> s.terms[t].u[i];
        for (int i=0;i<8;++i) fin >> s.terms[t].v[i];
        for (int i=0;i<8;++i) fin >> s.terms[t].w[i];
    }
    s.simplify();
    return s;
}

SchemeF2 to_f2(const SchemeZ& sz) {
    SchemeF2 sf;
    for (const auto& t : sz.terms) {
        uint8_t u=0, v=0, w=0;
        for (int i=0;i<8;++i) {
            if (t.u[i] & 1) u |= (1u << i);
            if (t.v[i] & 1) v |= (1u << i);
            if (t.w[i] & 1) w |= (1u << i);
        }
        sf.terms.push_back({u, v, w});
    }
    sf.simplify();
    return sf;
}

SchemeF2 search_f2(const SchemeF2& init, const uint8_t mul[8][8], int num_walks, int steps_per_walk, uint64_t seed) {
    std::mt19937_64 rng(seed);
    SchemeF2 best = init;
    for (int walk = 0; walk < num_walks; ++walk) {
        SchemeF2 cur = best;
        // 1 to 2 plus moves on some walks to bridge basins
        int n_plus = (walk % 3 == 0) ? 0 : ((walk % 3 == 1) ? 1 : 2);
        for (int pm = 0; pm < n_plus && cur.rank() < best.rank() + 3; ++pm) {
            int i = rng() % cur.rank(), j = rng() % cur.rank();
            if (i == j) continue;
            int mode = rng() % 3;
            TermF2 a = cur.terms[i], b = cur.terms[j];
            if (mode == 0 && a.u != b.u) {
                cur.terms[i] = {a.u, a.v, (uint8_t)(a.w ^ b.w)};
                cur.terms[j] = {(uint8_t)(a.u ^ b.u), b.v, b.w};
                cur.terms.push_back({a.u, (uint8_t)(a.v ^ b.v), b.w});
                cur.simplify();
            } else if (mode == 1 && a.v != b.v) {
                cur.terms[i] = {a.u, a.v, (uint8_t)(a.w ^ b.w)};
                cur.terms[j] = {b.u, (uint8_t)(a.v ^ b.v), b.w};
                cur.terms.push_back({(uint8_t)(a.u ^ b.u), a.v, b.w});
                cur.simplify();
            } else if (mode == 2 && a.w != b.w) {
                cur.terms[i] = {a.u, (uint8_t)(a.v ^ b.v), a.w};
                cur.terms[j] = {b.u, b.v, (uint8_t)(a.w ^ b.w)};
                cur.terms.push_back({(uint8_t)(a.u ^ b.u), b.v, a.w});
                cur.simplify();
            }
        }
        std::vector<std::tuple<int,int,int>> flips;
        flips.reserve(256);
        for (int step = 0; step < steps_per_walk; ++step) {
            flips.clear();
            int r = cur.rank();
            for (int i = 0; i < r; ++i)
                for (int j = i + 1; j < r; ++j) {
                    if (cur.terms[i].u == cur.terms[j].u) flips.emplace_back(i, j, 0);
                    if (cur.terms[i].v == cur.terms[j].v) flips.emplace_back(i, j, 1);
                    if (cur.terms[i].w == cur.terms[j].w) flips.emplace_back(i, j, 2);
                }
            if (flips.empty()) break;
            auto [i, j, mode] = flips[rng() % flips.size()];
            if (rng() & 1) std::swap(i, j);
            if (mode == 0) { cur.terms[i].w ^= cur.terms[j].w; cur.terms[j].v ^= cur.terms[i].v; }
            else if (mode == 1) { cur.terms[i].w ^= cur.terms[j].w; cur.terms[j].u ^= cur.terms[i].u; }
            else { cur.terms[i].v ^= cur.terms[j].v; cur.terms[j].u ^= cur.terms[i].u; }
            cur.simplify();
            if (cur.rank() < best.rank()) best = cur;
        }
    }
    if (!best.verify(mul)) { std::cerr << "F2 FAIL\n"; std::exit(1); }
    return best;
}

SchemeZ search_z(const SchemeZ& init, const uint8_t mul[8][8], int num_walks, int steps_per_walk, uint64_t seed, int coeff_lim = 2) {
    std::mt19937_64 rng(seed);
    SchemeZ best = init;
    for (int walk = 0; walk < num_walks; ++walk) {
        SchemeZ cur = best;
        int n_plus = (walk % 3 == 0) ? 0 : 1;
        for (int pm = 0; pm < n_plus && cur.rank() < best.rank() + 2; ++pm) {
            int i = rng() % cur.rank(), j = rng() % cur.rank();
            if (i == j) continue;
            int s = (rng() & 1) ? 1 : -1;
            int mode = rng() % 3;
            TermZ a = cur.terms[i], b = cur.terms[j];
            if (mode == 0) {
                Vec8 nw = add_v(a.w, b.w, -s), nu = add_v(b.u, a.u, s), nv = add_v(a.v, b.v, -1), sa = a.u;
                if (s < 0) for (int& x : sa) x = -x;
                if (maxabs_v(nw)<=coeff_lim && maxabs_v(nu)<=coeff_lim && maxabs_v(nv)<=coeff_lim) {
                    cur.terms[i] = {a.u, a.v, nw}; cur.terms[j] = {nu, b.v, b.w}; cur.terms.push_back({sa, nv, b.w}); cur.simplify();
                }
            } else if (mode == 1) {
                Vec8 nw = add_v(a.w, b.w, -s), nv = add_v(b.v, a.v, s), nu = add_v(a.u, b.u, -1), sv = a.v;
                if (s < 0) for (int& x : sv) x = -x;
                if (maxabs_v(nw)<=coeff_lim && maxabs_v(nv)<=coeff_lim && maxabs_v(nu)<=coeff_lim) {
                    cur.terms[i] = {a.u, a.v, nw}; cur.terms[j] = {b.u, nv, b.w}; cur.terms.push_back({nu, sv, b.w}); cur.simplify();
                }
            } else {
                Vec8 nv = add_v(a.v, b.v, -s), nw = add_v(b.w, a.w, s), nu = add_v(a.u, b.u, -1), sw = a.w;
                if (s < 0) for (int& x : sw) x = -x;
                if (maxabs_v(nv)<=coeff_lim && maxabs_v(nw)<=coeff_lim && maxabs_v(nu)<=coeff_lim) {
                    cur.terms[i] = {a.u, nv, a.w}; cur.terms[j] = {b.u, b.v, nw}; cur.terms.push_back({nu, b.v, sw}); cur.simplify();
                }
            }
        }
        std::vector<std::tuple<int,int,int,int>> flips;
        flips.reserve(512);
        for (int step = 0; step < steps_per_walk; ++step) {
            flips.clear();
            int r = cur.rank();
            for (int i = 0; i < r; ++i)
                for (int j = i + 1; j < r; ++j) {
                    if (cur.terms[i].u == cur.terms[j].u) {
                        for (int s : {-1, 1}) {
                            if (maxabs_v(add_v(cur.terms[i].w, cur.terms[j].w, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[j].v, cur.terms[i].v, -s)) <= coeff_lim)
                                flips.emplace_back(i, j, 0, s);
                            if (maxabs_v(add_v(cur.terms[j].w, cur.terms[i].w, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[i].v, cur.terms[j].v, -s)) <= coeff_lim)
                                flips.emplace_back(j, i, 0, s);
                        }
                    }
                    if (cur.terms[i].v == cur.terms[j].v) {
                        for (int s : {-1, 1}) {
                            if (maxabs_v(add_v(cur.terms[i].w, cur.terms[j].w, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[j].u, cur.terms[i].u, -s)) <= coeff_lim)
                                flips.emplace_back(i, j, 1, s);
                            if (maxabs_v(add_v(cur.terms[j].w, cur.terms[i].w, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[i].u, cur.terms[j].u, -s)) <= coeff_lim)
                                flips.emplace_back(j, i, 1, s);
                        }
                    }
                    if (cur.terms[i].w == cur.terms[j].w || neg_v(cur.terms[i].w, cur.terms[j].w)) {
                        int wsgn = (cur.terms[i].w == cur.terms[j].w) ? 1 : -1;
                        for (int s : {-1, 1}) {
                            if (maxabs_v(add_v(cur.terms[i].v, cur.terms[j].v, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[j].u, cur.terms[i].u, -s*wsgn)) <= coeff_lim)
                                flips.emplace_back(i, j, 2, s);
                            if (maxabs_v(add_v(cur.terms[j].v, cur.terms[i].v, s)) <= coeff_lim &&
                                maxabs_v(add_v(cur.terms[i].u, cur.terms[j].u, -s*wsgn)) <= coeff_lim)
                                flips.emplace_back(j, i, 2, s);
                        }
                    }
                }
            if (flips.empty()) break;
            auto [i, j, mode, s] = flips[rng() % flips.size()];
            if (mode == 0) { cur.terms[i].w = add_v(cur.terms[i].w, cur.terms[j].w, s); cur.terms[j].v = add_v(cur.terms[j].v, cur.terms[i].v, -s); }
            else if (mode == 1) { cur.terms[i].w = add_v(cur.terms[i].w, cur.terms[j].w, s); cur.terms[j].u = add_v(cur.terms[j].u, cur.terms[i].u, -s); }
            else { int wsgn = (cur.terms[i].w == cur.terms[j].w) ? 1 : -1; cur.terms[i].v = add_v(cur.terms[i].v, cur.terms[j].v, s); cur.terms[j].u = add_v(cur.terms[j].u, cur.terms[i].u, -s*wsgn); }
            cur.simplify();
            if (cur.rank() < best.rank()) best = cur;
        }
    }
    if (!best.verify(mul)) { std::cerr << "Z FAIL\n"; std::exit(1); }
    return best;
}

int main() {
    auto build_mul = [](const std::vector<std::tuple<int,int,int>>& carries, uint8_t mul[8][8]) {
        bool c[4][4] = {};
        for (auto [i,j,k] : carries) c[i][j] = true;
        for (int a=0;a<8;++a) for (int b=0;b<8;++b) {
            int ia=a&3, za=a>>2, ib=b&3, zb=b>>2;
            int k = ia ^ ib;
            int zc = za ^ zb ^ (c[ia][ib] ? 1 : 0);
            mul[a][b] = (zc << 2) | k;
        }
    };
    uint8_t mul_d4[8][8], mul_q8[8][8];
    build_mul({{1,1,0},{1,3,2},{2,1,3},{2,3,1}}, mul_d4);
    build_mul({{1,1,0},{2,2,0},{3,3,0},{2,1,3},{1,3,2},{3,2,1}}, mul_q8);

    std::string dir = "data/";
    for (auto [name, mul] : std::vector<std::pair<std::string, const uint8_t (*)[8]>>{{"D4", mul_d4}, {"Q8", mul_q8}}) {
        auto sz0 = load_seed(dir + "seed_" + name + ".txt");
        if (!sz0.verify(mul)) { std::cerr << "SEED VERIFY FAIL " << name << "\n"; return 1; }
        auto sf0 = to_f2(sz0);
        std::cout << name << " seed: Z rank=" << sz0.rank() << ", F2 rank=" << sf0.rank() << "\n";
        auto bf2 = search_f2(sf0, mul, 500, 6000, 2026);
        std::cout << name << " BEST F_2 rank = " << bf2.rank() << " (verified!)\n";
        auto bz = search_z(sz0, mul, 300, 5000, 2026, 2);
        std::cout << name << " BEST Z rank (|c|<=2) = " << bz.rank() << " (verified!)\n";
        std::ofstream fout(dir + "best_" + name + "_Z.txt");
        fout << bz.rank() << "\n";
        for (const auto& t : bz.terms) {
            for (int x : t.u) fout << x << " ";
            for (int x : t.v) fout << x << " ";
            for (int x : t.w) fout << x << " ";
            fout << "\n";
        }
        std::ofstream ff2(dir + "best_" + name + "_F2.txt");
        ff2 << bf2.rank() << "\n";
        for (const auto& t : bf2.terms) ff2 << (int)t.u << " " << (int)t.v << " " << (int)t.w << "\n";
    }
    return 0;
}
