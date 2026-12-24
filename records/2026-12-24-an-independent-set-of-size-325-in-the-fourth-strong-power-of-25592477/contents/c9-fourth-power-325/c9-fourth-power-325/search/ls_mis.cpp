// General (m, k) maximum-independent-set local search on the strong power C_m^{box k}.
// Iterated local search in the style of Andrade-Resende-Werneck (2012):
// greedy fill + (1,2)-swaps + forced-insertion perturbations with undo log.
// Search only: nothing here is trusted. Results are checked by the programs in verify/.
// Runs use wall-clock budgets, so they are not reproducible step by step.
//
// Build: g++ -O3 -march=native -std=c++17 -Wall -Wextra -o ls_mis ls_mis.cpp
// Usage: ./ls_mis --m 9 --k 4 [--seconds 10] [--seed-file words.txt] [--out best.txt]
//                 [--rng 1] [--target N]
// seed/out files: one word per line, k integers in [0, m).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

struct Graph {
    int m, k; int64_t n; int deg;
    std::vector<int64_t> pw;            // m^i
    std::vector<std::vector<int>> offs; // nonzero {-1,0,1}^k
    std::vector<int32_t> table;         // n*deg neighbours if small enough
    bool tabled = false;
    Graph(int m_, int k_) : m(m_), k(k_) {
        pw.assign(k + 1, 1);
        for (int i = 1; i <= k; ++i) pw[i] = pw[i - 1] * m;
        n = pw[k];
        std::vector<int> d(k, -1);
        while (true) {
            bool nz = false; for (int x : d) nz |= (x != 0);
            if (nz) offs.push_back(d);
            int i = 0; while (i < k && d[i] == 1) { d[i] = -1; ++i; }
            if (i == k) break; ++d[i];
        }
        deg = (int)offs.size();
        if ((double)n * deg <= 6e7) {
            table.resize((size_t)n * deg);
            for (int64_t v = 0; v < n; ++v) {
                int j = 0; for (auto& o : offs) table[(size_t)v * deg + j++] = (int32_t)nb(v, o);
            }
            tabled = true;
        }
    }
    int64_t nb(int64_t v, const std::vector<int>& o) const {
        int64_t u = 0;
        for (int i = 0; i < k; ++i) { int dgt = (int)((v / pw[i]) % m); dgt = (dgt + o[i] + m) % m; u += dgt * pw[i]; }
        return u;
    }
    template <class F> void for_nb(int64_t v, F f) const {
        if (tabled) { const int32_t* p = &table[(size_t)v * deg]; for (int j = 0; j < deg; ++j) f((int64_t)p[j]); return; }
        // incremental: per coordinate the three deltas (-1, 0, +1 with wrap), summed over coordinates
        int64_t dl[16][3]; int64_t x = v;
        for (int i = 0; i < k; ++i) {
            int dg = (int)(x % m); x /= m;
            dl[i][0] = (int64_t)(((dg + m - 1) % m) - dg) * pw[i]; dl[i][1] = 0; dl[i][2] = (int64_t)(((dg + 1) % m) - dg) * pw[i];
        }
        int idx[16]; int64_t part[17]; part[0] = 0;
        for (int i = 0; i < k; ++i) idx[i] = 0;
        // odometer over {0,1,2}^k keeping prefix sums
        for (int i = 0; i < k; ++i) part[i + 1] = part[i] + dl[i][0];
        while (true) {
            int64_t u = v + part[k];
            if (u != v) f(u);
            int i = k - 1;
            while (i >= 0 && idx[i] == 2) { idx[i] = 0; --i; }
            if (i < 0) break;
            ++idx[i];
            for (int j = i; j < k; ++j) part[j + 1] = part[j] + dl[j][idx[j]];
        }
    }
    bool adj(int64_t a, int64_t b) const {
        if (a == b) return false;
        for (int i = 0; i < k; ++i) {
            int d = (int)(((a / pw[i]) % m - (b / pw[i]) % m + m) % m);
            if (!(d == 0 || d == 1 || d == m - 1)) return false;
        }
        return true;
    }
};

struct ILS {
    const Graph& G; std::mt19937_64 rng;
    std::vector<uint8_t> in; std::vector<int32_t> tight;
    std::vector<int64_t> sol; std::vector<int64_t> pos; // sol list with positions
    std::vector<std::pair<int64_t, bool>> log; bool logging = false;
    int64_t steps = 0;
    ILS(const Graph& g, uint64_t s) : G(g), rng(s), in(g.n, 0), tight(g.n, 0), pos(g.n, -1) {}
    void ins(int64_t v) {
        in[v] = 1; pos[v] = (int64_t)sol.size(); sol.push_back(v);
        G.for_nb(v, [&](int64_t u) { ++tight[u]; });
        if (logging) log.push_back({v, true}); ++steps;
    }
    void rem(int64_t v) {
        in[v] = 0; int64_t p = pos[v]; int64_t last = sol.back(); sol[p] = last; pos[last] = p; sol.pop_back(); pos[v] = -1;
        G.for_nb(v, [&](int64_t u) { --tight[u]; });
        if (logging) log.push_back({v, false}); ++steps;
    }
    void undo() {
        logging = false;
        for (auto it = log.rbegin(); it != log.rend(); ++it) { if (it->second) rem(it->first); else ins(it->first); }
        log.clear();
    }
    void fill_free_random() {
        // add all free vertices in random order
        std::vector<int64_t> cand;
        for (int64_t v = 0; v < G.n; ++v) if (!in[v] && tight[v] == 0) cand.push_back(v);
        std::shuffle(cand.begin(), cand.end(), rng);
        for (int64_t v : cand) if (!in[v] && tight[v] == 0) ins(v);
    }
    void fill_local(const std::vector<int64_t>& around) {
        // add free vertices among neighbours of the touched vertices (cheap)
        for (int64_t x : around) {
            G.for_nb(x, [&](int64_t u) { if (!in[u] && tight[u] == 0) ins(u); });
            if (!in[x] && tight[x] == 0) ins(x);
        }
    }
    bool two_improve_at(int64_t x) {
        // x in sol: look for two non-adjacent 1-tight neighbours of x
        std::vector<int64_t> L;
        G.for_nb(x, [&](int64_t u) { if (!in[u] && tight[u] == 1) L.push_back(u); });
        if (L.size() < 2) return false;
        std::shuffle(L.begin(), L.end(), rng);
        for (size_t i = 0; i < L.size(); ++i)
            for (size_t j = i + 1; j < L.size(); ++j)
                if (!G.adj(L[i], L[j])) {
                    rem(x); ins(L[i]); ins(L[j]);
                    fill_local({L[i], L[j], x});
                    return true;
                }
        return false;
    }
    void local_search() {
        bool any = true;
        while (any) {
            any = false;
            std::vector<int64_t> S = sol; std::shuffle(S.begin(), S.end(), rng);
            for (int64_t x : S) if (in[x] && two_improve_at(x)) any = true;
        }
    }
    void perturb(int force) {
        std::uniform_int_distribution<int64_t> U(0, G.n - 1);
        std::vector<int64_t> touched;
        for (int f = 0; f < force; ++f) {
            int64_t v; int tries = 0;
            do { v = U(rng); } while (in[v] && ++tries < 64);
            if (in[v]) continue;
            std::vector<int64_t> kill;
            G.for_nb(v, [&](int64_t u) { if (in[u]) kill.push_back(u); });
            for (int64_t u : kill) { rem(u); touched.push_back(u); }
            ins(v); touched.push_back(v);
        }
        fill_local(touched);
        // localized 2-improvements around the perturbation
        bool any = true;
        while (any) {
            any = false;
            std::vector<int64_t> near;
            for (int64_t t : touched) { G.for_nb(t, [&](int64_t u) { if (in[u]) near.push_back(u); }); if (in[t]) near.push_back(t); }
            for (int64_t x : near) if (in[x] && two_improve_at(x)) { any = true; touched.push_back(x); }
            if (touched.size() > 4096) break;
        }
    }
};

static std::vector<int64_t> read_words(const std::string& f, const Graph& G) {
    std::ifstream in(f); std::string line; std::vector<int64_t> out;
    while (std::getline(in, line)) {
        std::istringstream ss(line); int64_t v = 0; int x;
        for (int i = 0; i < G.k; ++i) { if (!(ss >> x)) { v = -1; break; } v += (int64_t)x * G.pw[i]; }
        if (v >= 0) out.push_back(v);
    }
    return out;
}
static void write_words(const std::string& f, const Graph& G, const std::vector<int64_t>& S) {
    std::ofstream o(f);
    for (int64_t v : S) { for (int i = 0; i < G.k; ++i) o << (v / G.pw[i]) % G.m << (i + 1 < G.k ? ' ' : '\n'); }
}

int main(int argc, char** argv) {
    int m = 9, k = 4; double secs = 10; std::string seedf, outf; uint64_t rs = 1; int64_t target = -1;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto nx = [&]() { return std::string(argv[++i]); };
        if (a == "--m") m = std::stoi(nx()); else if (a == "--k") k = std::stoi(nx());
        else if (a == "--seconds") secs = std::stod(nx()); else if (a == "--seed-file") seedf = nx();
        else if (a == "--out") outf = nx(); else if (a == "--rng") rs = std::stoull(nx());
        else if (a == "--target") target = std::stoll(nx());
    }
    Graph G(m, k);
    ILS S(G, rs);
    if (!seedf.empty()) { for (int64_t v : read_words(seedf, G)) if (!S.in[v] && S.tight[v] == 0) S.ins(v); }
    S.fill_free_random(); S.local_search();
    std::vector<int64_t> best = S.sol; size_t bestN = best.size();
    auto t0 = std::chrono::steady_clock::now(); int64_t it = 0;
    std::printf("m=%d k=%d n=%lld deg=%d tabled=%d start=%zu\n", m, k, (long long)G.n, G.deg, (int)G.tabled, bestN);
    std::uniform_real_distribution<double> R(0, 1);
    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el > secs || (target > 0 && (int64_t)bestN >= target)) break;
        size_t cur = S.sol.size();
        S.logging = true; S.log.clear();
        int force = (R(S.rng) < 0.5) ? 1 : 1 + (int)(R(S.rng) * 3);
        S.perturb(force);
        size_t now = S.sol.size();
        bool accept = now > cur || (now == cur) || (now + 1 == cur && R(S.rng) < 0.02);
        if (!accept) S.undo(); else { S.logging = false; S.log.clear(); }
        if (S.sol.size() > bestN) {
            best = S.sol; bestN = best.size();
            std::printf("  t=%.2fs it=%lld best=%zu\n", el, (long long)it, bestN); std::fflush(stdout);
        }
        ++it;
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("RESULT m=%d k=%d best=%zu iters=%lld iters_per_s=%.0f steps_per_s=%.0f\n", m, k, bestN,
                (long long)it, it / el, S.steps / el);
    if (!outf.empty()) write_words(outf, G, best);
    return 0;
}
