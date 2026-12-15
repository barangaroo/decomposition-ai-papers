// Generates exact pure-integer Weak-Bruhat cover-edge flow certificates for all 38
// pairs (r, m) with r in {3, 4, 5, 6, 7, 8} and 2 <= m < m_0(r), where m_0(r) is the
// exact Taylor-positivity threshold (3, 5, 7, 9, 12, 14).
//
// Each certificate proves: for every upper order ideal U subseteq (S_r, <=_w) containing w_0,
//   A * M(m; U) - B * M(m-1; U) - E * M(m+1; U) >= 0,
// with 4 * B * E > A^2, hence by AM-GM:
//   M(m; x)^2 >= (4*B*E / A^2) * M(m-1; x) * M(m+1; x) > M(m-1; x) * M(m+1; x)
// for all x in Q_r (and therefore for every loopless matroid of rank r).

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <string>
#include <vector>

using i64 = long long;
using i128 = __int128_t;

struct Dinic {
    struct Edge {
        int to, rev;
        i64 cap;
        int orig_edge_id; // >= 0 for Bruhat cover edges, -1 otherwise
    };
    int N;
    std::vector<std::vector<Edge>> G;
    std::vector<int> level, it;

    Dinic(int n) : N(n), G(n), level(n), it(n) {}

    void add_edge(int u, int v, i64 cap, int orig_id = -1) {
        G[u].push_back({v, (int)G[v].size(), cap, orig_id});
        G[v].push_back({u, (int)G[u].size() - 1, 0, -1});
    }

    bool bfs(int s, int t) {
        std::fill(level.begin(), level.end(), -1);
        std::queue<int> q;
        level[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto& e : G[u]) {
                if (e.cap > 0 && level[e.to] < 0) {
                    level[e.to] = level[u] + 1;
                    q.push(e.to);
                }
            }
        }
        return level[t] >= 0;
    }

    i64 dfs(int u, int t, i64 pushed) {
        if (pushed == 0 || u == t) return pushed;
        for (int& i = it[u]; i < (int)G[u].size(); ++i) {
            Edge& e = G[u][i];
            if (e.cap > 0 && level[e.to] == level[u] + 1) {
                i64 tr = dfs(e.to, t, std::min(pushed, e.cap));
                if (tr > 0) {
                    e.cap -= tr;
                    G[e.to][e.rev].cap += tr;
                    return tr;
                }
            }
        }
        return 0;
    }

    i64 max_flow(int s, int t) {
        i64 flow = 0;
        const i64 INF = (1LL << 60);
        while (bfs(s, t)) {
            std::fill(it.begin(), it.end(), 0);
            while (i64 pushed = dfs(s, t, INF)) {
                flow += pushed;
            }
        }
        return flow;
    }
};

i64 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i64 res = 1;
    for (int i = 1; i <= k; ++i) res = res * (n - k + i) / i;
    return res;
}

struct BruhatGraph {
    int r, N;
    std::vector<int> des_cnt;
    std::vector<std::pair<int, int>> edges;

    BruhatGraph(int r_) : r(r_) {
        std::vector<int> fact(r + 1, 1);
        for (int i = 1; i <= r; ++i) fact[i] = fact[i - 1] * i;
        N = fact[r];
        des_cnt.resize(N);

        auto perm_to_idx = [&](const std::vector<int>& p) {
            int idx = 0;
            for (int i = 0; i < r; ++i) {
                int smaller = 0;
                for (int j = i + 1; j < r; ++j) if (p[j] < p[i]) ++smaller;
                idx += smaller * fact[r - 1 - i];
            }
            return idx;
        };

        std::vector<int> p(r);
        std::iota(p.begin(), p.end(), 0);
        int cur = 0;
        do {
            int d = 0;
            for (int i = 0; i < r - 1; ++i) if (p[i] > p[i + 1]) ++d;
            des_cnt[cur] = d;
            for (int i = 0; i < r - 1; ++i) {
                if (p[i] < p[i + 1]) {
                    std::swap(p[i], p[i + 1]);
                    int nxt = perm_to_idx(p);
                    edges.push_back({cur, nxt});
                    std::swap(p[i], p[i + 1]);
                }
            }
            ++cur;
        } while (std::next_permutation(p.begin(), p.end()));
    }
};

struct CertSpec {
    int r, m;
    i64 A, B, E;
};

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1)
        ? argv[1]
        : "data/certs";
    std::filesystem::create_directories(out_dir);

    const std::vector<CertSpec> specs = {
        // r = 3 (m_0 = 3)
        {3,  2, 2000000,  3999649, 400032},
        // r = 4 (m_0 = 5)
        {4,  2, 2000000,  5001708, 333217},
        {4,  3, 2000000,  3000353, 428518},
        {4,  4, 2000000,  2334609, 499724},
        // r = 5 (m_0 = 7)
        {5,  2, 2000000,  7081111, 234230},
        {5,  3, 2000000,  3628675, 361211},
        {5,  4, 2000000,  2666642, 444446},
        {5,  5, 2000000,  2251231, 499724},
        {5,  6, 2000000,  1999705, 545532},
        // r = 6 (m_0 = 9)
        {6,  2, 2000000,  9446495, 162622},
        {6,  3, 2000000,  4588969, 284250},
        {6,  4, 2000000,  3180905, 375877},
        {6,  5, 2000000,  2545061, 446350},
        {6,  6, 2000000,  2201203, 499724},
        {6,  7, 2000000,  1998943, 538743},
        {6,  8, 2000000,  1856834, 571521},
        // r = 7 (m_0 = 12)
        {7,  2, 2000000, 11983236, 111573},
        {7,  3, 2000000,  5658597, 222757},
        {7,  4, 2000000,  3795950, 313166},
        {7,  5, 2000000,  2959242, 384961},
        {7,  6, 2000000,  2496281, 443020},
        {7,  7, 2000000,  2205995, 490922},
        {7,  8, 2000000,  2008210, 531141},
        {7,  9, 2000000,  1874983, 562503},
        {7, 10, 2000000,  1777728, 588249},
        {7, 11, 2000000,  1700016, 611103},
        // r = 8 (m_0 = 14)
        {8,  2, 2000000, 14588315,  75811},
        {8,  3, 2000000,  6817428, 173592},
        {8,  4, 2000000,  4467809, 260500},
        {8,  5, 2000000,  3409646, 332094},
        {8,  6, 2000000,  2826981, 391154},
        {8,  7, 2000000,  2463931, 440544},
        {8,  8, 2000000,  2218117, 482437},
        {8,  9, 2000000,  2041523, 518418},
        {8, 10, 2000000,  1908830, 549688},
        {8, 11, 2000000,  1805736, 577100},
        {8, 12, 2000000,  1727289, 599992},
        {8, 13, 2000000,  1666651, 619051},
    };

    std::ofstream manifest(out_dir + "/manifest.txt");
    manifest << "# r m A B E nonzero_edges cert_file\n";

    int cur_r = -1;
    std::unique_ptr<BruhatGraph> G;
    const i64 INF = (1LL << 55);
    size_t total_nz = 0;

    for (const auto& sp : specs) {
        if (sp.r != cur_r) {
            cur_r = sp.r;
            G = std::make_unique<BruhatGraph>(cur_r);
        }
        assert((i128)4 * sp.B * sp.E > (i128)sp.A * sp.A);

        std::vector<i64> wd(sp.r);
        for (int d = 0; d < sp.r; ++d) {
            i128 w = (i128)sp.A * binom(sp.m + d, sp.r)
                   - (i128)sp.B * binom(sp.m - 1 + d, sp.r)
                   - (i128)sp.E * binom(sp.m + 1 + d, sp.r);
            wd[d] = (i64)w;
        }

        int S = G->N, T = G->N + 1;
        Dinic dinic(G->N + 2);
        i64 total_neg = 0;
        for (int u = 0; u < G->N; ++u) {
            i64 w = wd[G->des_cnt[u]];
            if (w < 0) {
                dinic.add_edge(S, u, -w);
                total_neg += -w;
            } else if (w > 0) {
                dinic.add_edge(u, T, w);
            }
        }
        for (int eid = 0; eid < (int)G->edges.size(); ++eid) {
            dinic.add_edge(G->edges[eid].first, G->edges[eid].second, INF, eid);
        }
        i64 flow = dinic.max_flow(S, T);
        if (flow != total_neg) {
            std::cerr << "ERROR: flow failed for r=" << sp.r << " m=" << sp.m << "\n";
            return 1;
        }

        // Extract nonzero cover-edge flows!
        std::vector<std::tuple<int, int, i64>> nz_flows;
        for (int u = 0; u < G->N; ++u) {
            for (const auto& e : dinic.G[u]) {
                if (e.orig_edge_id >= 0) {
                    i64 f = INF - e.cap;
                    assert(f >= 0);
                    if (f > 0) {
                        nz_flows.emplace_back(u, e.to, f);
                    }
                }
            }
        }

        // Quick self-check of local conservation before writing
        std::vector<i128> res(G->N);
        for (int u = 0; u < G->N; ++u) res[u] = wd[G->des_cnt[u]];
        for (const auto& [u, v, f] : nz_flows) {
            res[u] += f;
            res[v] -= f;
        }
        for (int u = 0; u < G->N; ++u) {
            assert(res[u] >= 0);
        }

        std::string fname = "flow_r" + std::to_string(sp.r) + "_m" + std::to_string(sp.m) + ".txt";
        std::ofstream fout(out_dir + "/" + fname);
        fout << sp.r << " " << sp.m << " " << sp.A << " " << sp.B << " " << sp.E << " " << nz_flows.size() << "\n";
        for (const auto& [u, v, f] : nz_flows) {
            fout << u << " " << v << " " << f << "\n";
        }
        fout.close();

        manifest << sp.r << " " << sp.m << " " << sp.A << " " << sp.B << " " << sp.E << " "
                 << nz_flows.size() << " " << fname << "\n";
        total_nz += nz_flows.size();
        double c_cert = 4.0 * (double)sp.B * (double)sp.E / ((double)sp.A * (double)sp.A);
        std::cout << "  Wrote " << std::setw(17) << fname
                  << ": c_cert = " << std::fixed << std::setprecision(8) << c_cert
                  << ", nz_edges = " << std::setw(6) << nz_flows.size()
                  << " / " << G->edges.size() << "\n";
    }
    manifest.close();
    std::cout << "DONE: generated all 38 exact flow certificates (total nonzero edges = "
              << total_nz << ").\n";
    return 0;
}
