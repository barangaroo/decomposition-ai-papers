/*
 * gen_cert_c15.cpp — Offline certificate generator for the exact 15-circle packing
 * in a circle theorem (R_15 = 1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5)))).
 *
 * Generates a pure-integer dyadic binary split-tree certificate (Q_R = 65536) with
 * explicit simple negative-cycle / pair-sum / symmetry / analytic-cube leaf witnesses.
 * The standalone zero-float C99 certifier (certify_c15.c) replays and verifies every
 * single inequality, domain hypervolume, and composition exhaustively in pure __int128/u256.
 */
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <set>
#include <chrono>

static const double PI = 3.1415926535897932384626433832795;
static const double TWO_PI = 2.0 * PI;

static const int QR = 65536;
static const int D15_HI_G = 156332;   /* 156332 / 65536 = 2.3854370117 > D15 = 2.3854312292 */
static const int CUT_3_16 = 12288;    /* 3/16 = 0.1875 */
static const int CUT_1_4  = 16384;    /* 1/4  = 0.25   */
static const int CUT_ONE  = 65536;    /* 1.0           */
static const int TWO_QR   = 131072;   /* 2.0           */
static const int ANAL_LO  = 109449;   /* 109449 / 65536 = 1.670059204 > rho5 - 1/32 */
static const int ANAL_HI  = 113544;   /* 113544 / 65536 = 1.732543945 < rho5 + 1/32 */

static double R15, D15, TH0, AMIN, RHO5;
static int AMIN_G;

static inline double theta_pt(double a, double b) {
    if (a + b <= 2.0) return PI;
    if (std::fabs(a - b) >= 2.0) return 0.0;
    double c = (a*a + b*b - 4.0) / (2.0 * a * b);
    if (c >= 1.0) return 0.0;
    if (c <= -1.0) return PI;
    return std::acos(c);
}

static inline double theta_box_lo(int a0, int a1, int b0, int b1) {
    double da0 = (double)a0 / QR, da1 = (double)a1 / QR;
    double db0 = (double)b0 / QR, db1 = (double)b1 / QR;
    double t1 = theta_pt(da0, db0);
    double t2 = theta_pt(da0, db1);
    double t3 = theta_pt(da1, db0);
    double t4 = theta_pt(da1, db1);
    return std::min(std::min(t1, t2), std::min(t3, t4));
}

static inline double psi_pt(int a_g) {
    double a = (double)a_g / QR;
    if (a <= AMIN) return 0.0;
    double c = (a*a + R15*R15 - 4.0) / (2.0 * a * R15);
    if (c >= 1.0) return 0.0;
    if (c <= -1.0) return PI;
    return std::acos(c);
}

struct CompInfo {
    int n_in, n_out, M;
    int comp[8];
    int in_pos[8];
    int out_pos[10];
    int node_type[16]; /* 0 = inner, 1 = outer */
    int node_idx[16];  /* inner idx or outer idx */
};

static CompInfo make_comp(const std::vector<int>& c, int n_out) {
    CompInfo ci;
    ci.n_in = (int)c.size();
    ci.n_out = n_out;
    ci.M = ci.n_in + n_out;
    int pos = 0, oi = 0;
    for (int k = 0; k < ci.n_in; ++k) {
        ci.comp[k] = c[k];
        ci.in_pos[k] = pos;
        ci.node_type[pos] = 0;
        ci.node_idx[pos] = k;
        ++pos;
        for (int s = 0; s < c[k]; ++s) {
            ci.out_pos[oi] = pos;
            ci.node_type[pos] = 1;
            ci.node_idx[pos] = oi;
            ++oi;
            ++pos;
        }
    }
    return ci;
}

/* Edge lower bound on forward arc u -> v, given propagated integer box l[..], h[..] */
static inline double edge_lb(const CompInfo& ci, const int *l, const int *h, int u, int v, int &etype_out) {
    double best = 0.0;
    etype_out = 0; /* cyclic order >= 0 */
    int tu = ci.node_type[u], tv = ci.node_type[v];
    int iu = ci.node_idx[u],  iv = ci.node_idx[v];
    if (tu == 0 && tv == 0 && iu != iv) {
        double th = theta_box_lo(l[iu], h[iu], l[iv], h[iv]);
        if (th > best) { best = th; etype_out = 1; }
    } else if (tu == 1 && tv == 1 && iu != iv) {
        /* Exact cyclic outer count forward from iu to iv */
        int cnt = (iv - iu + ci.n_out) % ci.n_out;
        double w = (double)cnt * TH0;
        if (w > best) { best = w; etype_out = 2; }
    } else if (tu == 0 && tv == 1) {
        double p = psi_pt(l[iu]);
        if (p > best) { best = p; etype_out = 3; }
    } else if (tu == 1 && tv == 0) {
        double p = psi_pt(l[iv]);
        if (p > best) { best = p; etype_out = 3; }
    }
    return best;
}

struct Witness {
    char kind; /* 'A' analytic, 'Y' sym, 'P' pair sum, 'C' cycle */
    int pi, pj;
    int clen;
    int cnodes[16];
    int ctypes[16];
    double margin;
};

static bool propagate_box(int n_in, const int *lo, const int *hi, int *l, int *h, int &pi, int &pj) {
    for (int i = 0; i < n_in; ++i) { l[i] = lo[i]; h[i] = hi[i]; }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < n_in; ++i) {
            for (int j = i + 1; j < n_in; ++j) {
                if (h[i] + h[j] <= TWO_QR) { pi = i; pj = j; return false; }
                int nl_j = TWO_QR - h[i];
                if (nl_j > l[j]) { l[j] = nl_j; changed = true; }
                int nl_i = TWO_QR - h[j];
                if (nl_i > l[i]) { l[i] = nl_i; changed = true; }
                if (l[i] > h[i] || l[j] > h[j]) { pi = i; pj = j; return false; }
            }
        }
    }
    return true;
}

/* Extract a SIMPLE negative cycle (u_0 -> u_1 -> ... -> u_{L-1} -> u_0) in the forward arc graph
 * such that sum L(u_s -> u_{s+1}) - 2*pi*w > margin_req.
 * Recall: forward arc u -> v has weight W_fwd = L(u->v) - (u > v ? 2*pi : 0),
 * so we want a cycle with POSITIVE sum of W_fwd! Equivalently NEGATIVE sum of (-W_fwd)! */
static bool find_cycle_witness(const CompInfo& ci, const int *lo, const int *hi,
                               double margin_req, Witness &wit) {
    int l[8], h[8];
    int pi = -1, pj = -1;
    if (!propagate_box(ci.n_in, lo, hi, l, h, pi, pj)) {
        wit.kind = 'P'; wit.pi = pi; wit.pj = pj; wit.margin = 10.0;
        return true;
    }

    int M = ci.M;
    double W[16][16];
    int ET[16][16];
    double dist[16][16];
    int nxt[16][16];
    for (int u = 0; u < M; ++u) {
        for (int v = 0; v < M; ++v) {
            if (u == v) {
                W[u][v] = 1e9; ET[u][v] = 0;
                dist[u][v] = 1e9; nxt[u][v] = -1;
            } else {
                int et = 0;
                double lb = edge_lb(ci, l, h, u, v, et);
                /* Cost = (u > v ? 2*pi : 0) - lb; negative cycle <=> sum lb > 2*pi*w! */
                double cost = ((u > v) ? TWO_PI : 0.0) - lb;
                W[u][v] = cost;
                ET[u][v] = et;
                dist[u][v] = cost;
                nxt[u][v] = v;
            }
        }
    }

    /* Bellman-Ford / DP over exact simple cycle lengths L = 2 .. M to guarantee a SIMPLE cycle!
     * Actually standard Floyd-Warshall + path reconstruction finds a negative cycle, then decompose
     * any repeated vertex into a strictly negative simple sub-cycle! */
    for (int k = 0; k < M; ++k) {
        for (int i = 0; i < M; ++i) {
            for (int j = 0; j < M; ++j) {
                double nv = dist[i][k] + dist[k][j];
                if (nv < dist[i][j]) {
                    dist[i][j] = nv;
                    nxt[i][j] = nxt[i][k];
                }
            }
        }
    }

    int best_u = -1;
    double best_d = -margin_req;
    for (int u = 0; u < M; ++u) {
        if (dist[u][u] < best_d) { best_d = dist[u][u]; best_u = u; }
    }
    if (best_u < 0) return false;

    /* Better yet: run Bellman-Ford from scratch to extract a clean SIMPLE negative cycle directly!
     * With a tiny M <= 15, Bellman-Ford takes M iterations, then walk parent pointers backward M steps
     * to land guaranteed inside a simple negative cycle! */
    double d[16];
    int par[16];
    for (int i = 0; i < M; ++i) { d[i] = 0.0; par[i] = -1; }
    int last_upd = -1;
    for (int it = 0; it < M; ++it) {
        last_upd = -1;
        for (int u = 0; u < M; ++u) {
            for (int v = 0; v < M; ++v) {
                if (u == v) continue;
                /* Use a tiny bias +margin_req/M? No, we already know a negative cycle of cost < -margin_req exists;
                 * search specifically with shift eps = (-best_d) / (2 * M) so ANY cycle found has cost < -eps*L! */
                double eps = (-best_d) / (2.0 * M);
                if (d[u] + W[u][v] + eps < d[v] - 1e-13) {
                    d[v] = d[u] + W[u][v] + eps;
                    par[v] = u;
                    last_upd = v;
                }
            }
        }
    }
    if (last_upd < 0) {
        /* Fallback: shift = margin_req / (2*M) */
        for (int i = 0; i < M; ++i) { d[i] = 0.0; par[i] = -1; }
        double eps = margin_req / (2.0 * M);
        for (int it = 0; it < M; ++it) {
            last_upd = -1;
            for (int u = 0; u < M; ++u) {
                for (int v = 0; v < M; ++v) {
                    if (u == v) continue;
                    if (d[u] + W[u][v] + eps < d[v] - 1e-14) {
                        d[v] = d[u] + W[u][v] + eps;
                        par[v] = u;
                        last_upd = v;
                    }
                }
            }
        }
    }
    if (last_upd < 0) return false;

    int cur = last_upd;
    for (int i = 0; i < M; ++i) cur = par[cur];
    std::vector<int> cyc;
    int v = cur;
    do {
        cyc.push_back(v);
        v = par[v];
    } while (v != cur && (int)cyc.size() <= M);
    std::reverse(cyc.begin(), cyc.end());

    /* Verify exact simple cycle margin */
    int L = (int)cyc.size();
    if (L < 2 || L > M) return false;
    double sum_cost = 0.0;
    int wind = 0;
    for (int s = 0; s < L; ++s) {
        int a = cyc[s], b = cyc[(s + 1) % L];
        sum_cost += W[a][b];
        if (b < a) ++wind;
    }
    if (wind < 1 || -sum_cost <= margin_req) return false;

    wit.kind = 'C';
    wit.clen = L;
    wit.margin = -sum_cost;
    for (int s = 0; s < L; ++s) {
        int a = cyc[s], b = cyc[(s + 1) % L];
        wit.cnodes[s] = a;
        wit.ctypes[s] = ET[a][b];
    }
    return true;
}

static bool sym_pruned_22222(const int *lo, const int *hi) {
    for (int i = 1; i < 5; ++i) if (hi[0] < lo[i]) return true;
    if (lo[1] > hi[4]) return true;
    return false;
}

static bool in_analytic(const int *lo, const int *hi) {
    for (int i = 0; i < 5; ++i)
        if (lo[i] < ANAL_LO || hi[i] > ANAL_HI) return false;
    return true;
}

struct Node {
    bool is_leaf;
    int split_dim;
    int split_cut;
    int left_idx, right_idx;
    Witness wit;
};

static std::vector<Node> tree_nodes;
static const double MARGIN_REQ = 1e-4; /* Generous 1e-4 rad margin -> 100% immune to Q56/table rounding! */

static int build_tree(const CompInfo& ci, int *lo, int *hi, bool is_22222, int depth) {
    Witness wit;
    if (is_22222) {
        if (sym_pruned_22222(lo, hi)) {
            wit.kind = 'Y';
            int id = (int)tree_nodes.size();
            tree_nodes.push_back({true, -1, 0, -1, -1, wit});
            return id;
        }
        if (in_analytic(lo, hi)) {
            wit.kind = 'A';
            int id = (int)tree_nodes.size();
            tree_nodes.push_back({true, -1, 0, -1, -1, wit});
            return id;
        }
    }
    if (find_cycle_witness(ci, lo, hi, MARGIN_REQ, wit)) {
        int id = (int)tree_nodes.size();
        tree_nodes.push_back({true, -1, 0, -1, -1, wit});
        return id;
    }
    if (depth > 80) {
        fprintf(stderr, "ERROR: depth exceeded!\n");
        exit(1);
    }

    /* Choose best (dim, cut) with smart cut-planes (ANAL_LO, ANAL_HI, CUT_ONE, AMIN_G, midpoint) */
    int max_w = 0, widest_d = 0;
    for (int d = 0; d < ci.n_in; ++d) {
        int w = hi[d] - lo[d];
        if (w > max_w) { max_w = w; widest_d = d; }
    }
    int best_d = widest_d;
    int best_cut = (lo[widest_d] + hi[widest_d]) / 2;
    int best_kills = -1;
    int best_tie = -1;

    /* For (2,2,2,2,2): if box strictly straddles ANAL_LO or ANAL_HI, prefer exact cut right on the analytic boundary! */
    int special_cuts[5];
    int n_spec = 0;
    if (is_22222) {
        special_cuts[n_spec++] = ANAL_LO;
        special_cuts[n_spec++] = ANAL_HI;
    }
    special_cuts[n_spec++] = AMIN_G;
    special_cuts[n_spec++] = CUT_ONE;

    auto eval_child_dead = [&](const int *l, const int *h) -> bool {
        if (is_22222 && (sym_pruned_22222(l, h) || in_analytic(l, h))) return true;
        Witness tmpw;
        return find_cycle_witness(ci, l, h, MARGIN_REQ, tmpw);
    };

    for (int d = 0; d < ci.n_in; ++d) {
        int w = hi[d] - lo[d];
        if (w < 2) continue;
        if (w < max_w / 4 && !is_22222) continue;

        /* Build candidate cuts for dim d */
        int cands[6];
        int nc = 0;
        int mid = (lo[d] + hi[d]) / 2;
        if (mid > lo[d] && mid < hi[d]) cands[nc++] = mid;
        for (int s = 0; s < n_spec; ++s) {
            int sc = special_cuts[s];
            if (sc > lo[d] && sc < hi[d] && sc != mid) {
                /* Only use special cut if it doesn't make an ultra-tiny sliver unless it's ANAL boundary */
                if (is_22222 && (sc == ANAL_LO || sc == ANAL_HI)) {
                    cands[nc++] = sc;
                } else if (sc - lo[d] >= w / 8 && hi[d] - sc >= w / 8) {
                    cands[nc++] = sc;
                }
            }
        }

        for (int ci_idx = 0; ci_idx < nc; ++ci_idx) {
            int cut = cands[ci_idx];
            int old_hi = hi[d], old_lo = lo[d];
            hi[d] = cut;
            bool k1 = eval_child_dead(lo, hi);
            hi[d] = old_hi;
            lo[d] = cut;
            bool k2 = eval_child_dead(lo, hi);
            lo[d] = old_lo;
            int kills = (k1 ? 1 : 0) + (k2 ? 1 : 0);
            /* Slight bonus for exact analytic boundary cut when it kills a child */
            int tie = w;
            if (is_22222 && (cut == ANAL_LO || cut == ANAL_HI) && kills >= 1) kills += 1;
            if (kills > best_kills || (kills == best_kills && tie > best_tie)) {
                best_kills = kills; best_tie = tie; best_d = d; best_cut = cut;
            }
        }
    }

    int id = (int)tree_nodes.size();
    tree_nodes.push_back({false, best_d, best_cut, -1, -1, wit});

    int old_hi = hi[best_d];
    hi[best_d] = best_cut;
    int lid = build_tree(ci, lo, hi, is_22222, depth + 1);
    hi[best_d] = old_hi;

    int old_lo = lo[best_d];
    lo[best_d] = best_cut;
    int rid = build_tree(ci, lo, hi, is_22222, depth + 1);
    lo[best_d] = old_lo;

    tree_nodes[id].left_idx = lid;
    tree_nodes[id].right_idx = rid;
    return id;
}

static void emit_tree(FILE *fp, int id, long long &leaf_counter) {
    const Node &nd = tree_nodes[id];
    if (!nd.is_leaf) {
        fprintf(fp, "S %d %d\n", nd.split_dim, nd.split_cut);
        emit_tree(fp, nd.left_idx, leaf_counter);
        emit_tree(fp, nd.right_idx, leaf_counter);
    } else {
        ++leaf_counter;
        const Witness &w = nd.wit;
        if (w.kind == 'A') {
            fprintf(fp, "L A\n");
        } else if (w.kind == 'Y') {
            fprintf(fp, "L Y\n");
        } else if (w.kind == 'P') {
            fprintf(fp, "L P %d %d\n", w.pi, w.pj);
        } else {
            fprintf(fp, "L C %d", w.clen);
            for (int s = 0; s < w.clen; ++s) fprintf(fp, " %d %d", w.cnodes[s], w.ctypes[s]);
            fprintf(fp, "\n");
        }
    }
}

static std::vector<int> canon(const std::vector<int>& v) {
    int m = (int)v.size();
    std::vector<int> best = v;
    for (int r = 0; r < m; ++r) {
        std::vector<int> a(m), b(m);
        for (int i = 0; i < m; ++i) {
            a[i] = v[(i + r) % m];
            b[i] = v[(m - 1 - i + r) % m];
        }
        if (a < best) best = a;
        if (b < best) best = b;
    }
    return best;
}

static void gen_comps(int rem, int left, std::vector<int>& cur, std::set<std::vector<int>>& out) {
    if (left == 1) { cur.push_back(rem); out.insert(canon(cur)); cur.pop_back(); return; }
    for (int v = 0; v <= rem; ++v) { cur.push_back(v); gen_comps(rem - v, left - 1, cur, out); cur.pop_back(); }
}

static void gen_all_ordered(int rem, int left, std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (left == 1) { cur.push_back(rem); out.push_back(cur); cur.pop_back(); return; }
    for (int v = 0; v <= rem; ++v) { cur.push_back(v); gen_all_ordered(rem - v, left - 1, cur, out); cur.pop_back(); }
}

int main(int argc, char **argv) {
    const char *out_path = (argc > 1) ? argv[1] : "certs/c15_proof.cert";
    double s5 = std::sqrt(5.0);
    double h5 = std::sqrt(1.0 + 2.0 / s5);
    RHO5 = std::sqrt(2.0 + 2.0 / s5);
    R15 = std::sqrt((h5 + 2.0)*(h5 + 2.0) + 1.0);
    D15 = R15 - 4.0 / R15;
    TH0 = 2.0 * std::asin(1.0 / R15);
    AMIN = R15 - 2.0;
    AMIN_G = (int)std::ceil(AMIN * QR);

    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); return 1; }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> tmp;

    std::set<std::vector<int>> comps5, comps6;
    gen_comps(10, 5, tmp, comps5);
    gen_comps(9, 6, tmp, comps6);

    std::vector<std::vector<int>> all7;
    gen_all_ordered(8, 7, tmp, all7);
    std::set<std::vector<int>> rooted7;
    for (const auto& c : all7) {
        std::vector<int> rev(c.rbegin(), c.rend());
        rooted7.insert(std::min(c, rev));
    }

    fprintf(fp, "C15_CERT_V1 %d %d %d %d %d %d %d %zu %zu %zu\n",
            QR, D15_HI_G, CUT_3_16, CUT_1_4, CUT_ONE, ANAL_LO, ANAL_HI,
            comps5.size(), comps6.size(), rooted7.size());

    long long leaves5 = 0, leaves6 = 0, leaves7 = 0;
    long long l22222 = 0, l11323 = 0;

    /* Case (5, 10) on [CUT_3_16, D15_HI_G]^5 */
    for (const auto& c : comps5) {
        CompInfo ci = make_comp(c, 10);
        int lo[5] = {CUT_3_16, CUT_3_16, CUT_3_16, CUT_3_16, CUT_3_16};
        int hi[5] = {D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G};
        bool is22 = (c == std::vector<int>{2,2,2,2,2});
        tree_nodes.clear();
        int root = build_tree(ci, lo, hi, is22, 0);
        fprintf(fp, "CASE 5 10");
        for (int k = 0; k < 5; ++k) fprintf(fp, " %d", c[k]);
        fprintf(fp, "\n");
        long long lc = 0;
        emit_tree(fp, root, lc);
        leaves5 += lc;
        if (is22) l22222 = lc;
        if (c == std::vector<int>{1,1,3,2,3}) l11323 = lc;
    }

    /* Case (6, 9) on [CUT_3_16, D15_HI_G]^6 */
    for (const auto& c : comps6) {
        CompInfo ci = make_comp(c, 9);
        int lo[6] = {CUT_3_16, CUT_3_16, CUT_3_16, CUT_3_16, CUT_3_16, CUT_3_16};
        int hi[6] = {D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G};
        tree_nodes.clear();
        int root = build_tree(ci, lo, hi, false, 0);
        fprintf(fp, "CASE 6 9");
        for (int k = 0; k < 6; ++k) fprintf(fp, " %d", c[k]);
        fprintf(fp, "\n");
        long long lc = 0;
        emit_tree(fp, root, lc);
        leaves6 += lc;
    }

    /* Case (7, 8) with a0 in [CUT_1_4, CUT_ONE], a1..a6 in [CUT_ONE, D15_HI_G] */
    for (const auto& c : rooted7) {
        CompInfo ci = make_comp(c, 8);
        int lo[7] = {CUT_1_4, CUT_ONE, CUT_ONE, CUT_ONE, CUT_ONE, CUT_ONE, CUT_ONE};
        int hi[7] = {CUT_ONE, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G, D15_HI_G};
        tree_nodes.clear();
        int root = build_tree(ci, lo, hi, false, 0);
        fprintf(fp, "CASE 7 8");
        for (int k = 0; k < 7; ++k) fprintf(fp, " %d", c[k]);
        fprintf(fp, "\n");
        long long lc = 0;
        emit_tree(fp, root, lc);
        leaves7 += lc;
    }

    fclose(fp);
    auto t1 = std::chrono::steady_clock::now();
    printf("Generated %s in %.1f ms:\n", out_path, std::chrono::duration<double, std::milli>(t1-t0).count());
    printf("  (5, 10): %zu comps, %lld leaves [(2,2,2,2,2)=%lld, (1,1,3,2,3)=%lld]\n",
           comps5.size(), leaves5, l22222, l11323);
    printf("  (6,  9): %zu comps, %lld leaves\n", comps6.size(), leaves6);
    printf("  (7,  8): %zu rooted comps (a0 in [1/4, 1]), %lld leaves\n", rooted7.size(), leaves7);
    printf("  TOTAL LEAVES = %lld\n", leaves5 + leaves6 + leaves7);
    return 0;
}
