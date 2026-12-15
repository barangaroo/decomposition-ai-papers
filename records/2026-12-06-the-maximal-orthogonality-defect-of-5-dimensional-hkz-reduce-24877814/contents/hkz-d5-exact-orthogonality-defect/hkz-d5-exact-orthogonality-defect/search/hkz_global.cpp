#include "hkz_svp.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace hkz;

struct Box {
    int dim = 0;
    int nv = 0;
    std::vector<double> lo;
    std::vector<double> hi;
    std::vector<int> free_idx; // indices where hi[i] > lo[i] + 1e-15

    void finalize() {
        free_idx.clear();
        for (int i = 0; i < nv; ++i) {
            if (hi[i] > lo[i] + 1e-15) free_idx.push_back(i);
        }
    }

    void clamp(double* p) const {
        for (int i = 0; i < nv; ++i) {
            if (p[i] < lo[i]) p[i] = lo[i];
            else if (p[i] > hi[i]) p[i] = hi[i];
        }
    }
};

struct Candidate {
    int dim = 0;
    std::vector<double> p;
    double defect = 0.0;
    double min_ratio = 0.0;
    double max_viol = 1.0;
    int tag = -1; // corner/orthant/seed id
};

static Box make_default_box(int dim) {
    Box B;
    B.dim = dim;
    B.nv = Param::num_vars(dim);
    B.lo.resize(B.nv);
    B.hi.resize(B.nv);
    // Generous lower bounds strictly below known KZ bounds so infeasible approach is smooth
    static const double r_lows[MAX_N] = {0.60, 0.52, 0.40, 0.30, 0.22, 0.16, 0.12, 0.08};
    for (int i = 0; i < dim - 1; ++i) {
        B.lo[i] = r_lows[i];
        B.hi[i] = 3.5;
    }
    for (int i = dim - 1; i < B.nv; ++i) {
        B.lo[i] = -0.5;
        B.hi[i] = 0.5;
    }
    B.finalize();
    return B;
}

inline double eval_penalized(int dim, const double* p, double lambda, EvalResult* out_res = nullptr) {
    Param P;
    P.unpack(dim, p);
    EvalResult res = evaluate(P);
    if (out_res) *out_res = res;
    if (!res.valid_r) return -1e30;
    return res.log_defect - lambda * (res.sum_violation + res.max_violation);
}

// Adaptive Nelder-Mead (Gao-Han 2012) operating ONLY on B.free_idx
static double nelder_mead(
    const Box& B,
    std::vector<double>& x_best,
    double init_step,
    double lambda,
    int max_iters,
    double tol = 1e-11)
{
    const int d = static_cast<int>(B.free_idx.size());
    if (d == 0) return eval_penalized(B.dim, x_best.data(), lambda);

    const double alpha = 1.0;
    const double gamma = 1.0 + 2.0 / std::max(2, d);
    const double rho   = 0.75 - 1.0 / (2.0 * std::max(2, d));
    const double sigma = 1.0 - 1.0 / std::max(2, d);

    std::vector<std::vector<double>> simp(d + 1, x_best);
    std::vector<double> fval(d + 1);
    B.clamp(simp[0].data());
    fval[0] = eval_penalized(B.dim, simp[0].data(), lambda);

    for (int k = 0; k < d; ++k) {
        int idx = B.free_idx[k];
        double span = B.hi[idx] - B.lo[idx];
        double step = std::min(init_step, 0.25 * span);
        if (simp[k + 1][idx] + step <= B.hi[idx]) {
            simp[k + 1][idx] += step;
        } else {
            simp[k + 1][idx] -= step;
        }
        B.clamp(simp[k + 1].data());
        fval[k + 1] = eval_penalized(B.dim, simp[k + 1].data(), lambda);
    }

    std::vector<int> order(d + 1);
    std::iota(order.begin(), order.end(), 0);
    std::vector<double> centroid(B.nv), xr(B.nv), xe(B.nv), xc(B.nv);

    for (int iter = 0; iter < max_iters; ++iter) {
        // Sort descending (maximizing!)
        std::sort(order.begin(), order.end(), [&](int a, int b) {
            return fval[a] > fval[b];
        });
        int i_best = order[0];
        int i_worst = order[d];
        int i_2nd = order[d - 1];

        if (fval[i_best] - fval[i_worst] < tol && iter > 20) {
            // Also check simplex diameter
            double diam = 0.0;
            for (int k = 1; k <= d; ++k) {
                for (int j : B.free_idx) {
                    diam = std::max(diam, std::abs(simp[order[k]][j] - simp[i_best][j]));
                }
            }
            if (diam < tol) break;
        }

        // Centroid of best d points
        centroid = simp[i_best];
        for (int j : B.free_idx) centroid[j] = 0.0;
        for (int k = 0; k < d; ++k) {
            const auto& sk = simp[order[k]];
            for (int j : B.free_idx) centroid[j] += sk[j];
        }
        double inv_d = 1.0 / static_cast<double>(d);
        for (int j : B.free_idx) centroid[j] *= inv_d;

        // Reflection
        xr = centroid;
        for (int j : B.free_idx) {
            xr[j] = centroid[j] + alpha * (centroid[j] - simp[i_worst][j]);
        }
        B.clamp(xr.data());
        double fr = eval_penalized(B.dim, xr.data(), lambda);

        if (fr > fval[i_best]) {
            // Expansion
            xe = centroid;
            for (int j : B.free_idx) {
                xe[j] = centroid[j] + gamma * (xr[j] - centroid[j]);
            }
            B.clamp(xe.data());
            double fe = eval_penalized(B.dim, xe.data(), lambda);
            if (fe > fr) {
                simp[i_worst] = xe;
                fval[i_worst] = fe;
            } else {
                simp[i_worst] = xr;
                fval[i_worst] = fr;
            }
        } else if (fr > fval[i_2nd]) {
            simp[i_worst] = xr;
            fval[i_worst] = fr;
        } else {
            // Contraction
            bool outside = (fr > fval[i_worst]);
            xc = centroid;
            for (int j : B.free_idx) {
                if (outside) xc[j] = centroid[j] + rho * (xr[j] - centroid[j]);
                else         xc[j] = centroid[j] + rho * (simp[i_worst][j] - centroid[j]);
            }
            B.clamp(xc.data());
            double fc = eval_penalized(B.dim, xc.data(), lambda);
            if (fc > (outside ? fr : fval[i_worst])) {
                simp[i_worst] = xc;
                fval[i_worst] = fc;
            } else {
                // Shrink toward best
                const auto& sb = simp[i_best];
                for (int k = 1; k <= d; ++k) {
                    auto& sk = simp[order[k]];
                    for (int j : B.free_idx) {
                        sk[j] = sb[j] + sigma * (sk[j] - sb[j]);
                    }
                    B.clamp(sk.data());
                    fval[order[k]] = eval_penalized(B.dim, sk.data(), lambda);
                }
            }
        }
    }

    int best_k = static_cast<int>(std::max_element(fval.begin(), fval.end()) - fval.begin());
    x_best = simp[best_k];
    return fval[best_k];
}

// Multi-scale pattern search (axes + pairwise diagonals to follow ridges!)
static double pattern_search(
    const Box& B,
    std::vector<double>& x,
    double lambda,
    double step_init = 0.05,
    double step_min = 1e-9,
    int max_outer = 180)
{
    B.clamp(x.data());
    double fx = eval_penalized(B.dim, x.data(), lambda);
    double step = step_init;
    const int d = static_cast<int>(B.free_idx.size());

    for (int outer = 0; outer < max_outer && step >= step_min; ++outer) {
        bool improved = false;
        // Single coordinate moves
        for (int k = 0; k < d; ++k) {
            int j = B.free_idx[k];
            double orig = x[j];
            for (double dir : {1.0, -1.0}) {
                double nv = std::min(B.hi[j], std::max(B.lo[j], orig + dir * step));
                if (nv == orig) continue;
                x[j] = nv;
                double f = eval_penalized(B.dim, x.data(), lambda);
                if (f > fx + 1e-13) {
                    fx = f;
                    orig = nv;
                    improved = true;
                    break;
                } else {
                    x[j] = orig;
                }
            }
        }
        // Pairwise diagonal moves when step is moderate/small (slides along active edges)
        if (!improved && step <= 0.02 && d <= 14) {
            for (int a = 0; a < d; ++a) {
                int ja = B.free_idx[a];
                for (int b = a + 1; b < d; ++b) {
                    int jb = B.free_idx[b];
                    double oa = x[ja], ob = x[jb];
                    static const double dirs[4][2] = {{1,1},{1,-1},{-1,1},{-1,-1}};
                    for (int t = 0; t < 4; ++t) {
                        x[ja] = std::min(B.hi[ja], std::max(B.lo[ja], oa + dirs[t][0] * step));
                        x[jb] = std::min(B.hi[jb], std::max(B.lo[jb], ob + dirs[t][1] * step));
                        double f = eval_penalized(B.dim, x.data(), lambda);
                        if (f > fx + 1e-13) {
                            fx = f;
                            oa = x[ja];
                            ob = x[jb];
                            improved = true;
                            break;
                        } else {
                            x[ja] = oa;
                            x[jb] = ob;
                        }
                    }
                }
            }
        }
        if (!improved) step *= 0.4;
        else step = std::min(step * 1.25, step_init);
    }
    return fx;
}

// Escalating exact-penalty local polish from x
static Candidate local_polish(const Box& B, std::vector<double> x, int tag, bool thorough = true) {
    B.clamp(x.data());
    nelder_mead(B, x, 0.08, 30.0, thorough ? 900 : 450, 1e-8);
    nelder_mead(B, x, 0.02, 250.0, thorough ? 1100 : 550, 1e-10);
    if (thorough) {
        pattern_search(B, x, 1000.0, 0.015, 1e-8, 120);
    }
    nelder_mead(B, x, 0.004, 4000.0, thorough ? 1200 : 600, 1e-11);
    if (thorough) {
        pattern_search(B, x, 15000.0, 0.002, 1e-9, 120);
        nelder_mead(B, x, 5e-4, 25000.0, 800, 1e-12);
    }

    EvalResult res;
    eval_penalized(B.dim, x.data(), 1000.0, &res);
    Candidate c;
    c.dim = B.dim;
    c.p = std::move(x);
    c.defect = res.defect;
    c.min_ratio = res.min_ratio;
    c.max_viol = res.max_violation;
    c.tag = tag;
    return c;
}

// Sample random point in Box. If bias_boundary is true, mix uniform & U-shaped (Beta-like) on mu.
static std::vector<double> sample_point(const Box& B, std::mt19937_64& rng, bool bias_boundary) {
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::vector<double> x(B.nv);
    // Reasonable r range for sampling: [max(lo, 0.45), min(hi, 1.6)] mostly, occasionally wider
    bool wide = (u01(rng) < 0.15);
    for (int i = 0; i < B.dim - 1; ++i) {
        double lo = B.lo[i];
        double hi = wide ? B.hi[i] : std::min(B.hi[i], 1.65);
        if (hi <= lo) x[i] = lo;
        else x[i] = lo + (hi - lo) * u01(rng);
    }
    for (int i = B.dim - 1; i < B.nv; ++i) {
        double lo = B.lo[i], hi = B.hi[i];
        if (hi <= lo + 1e-15) {
            x[i] = lo;
        } else if (!bias_boundary) {
            x[i] = lo + (hi - lo) * u01(rng);
        } else {
            double t = u01(rng);
            if (t < 0.5) {
                x[i] = lo + (hi - lo) * u01(rng);
            } else if (t < 0.8) {
                // Arcsine / U-shaped toward boundaries
                double a = std::sin(0.5 * M_PI * u01(rng));
                x[i] = lo + (hi - lo) * (a * a);
            } else {
                // Directly on boundary endpoint
                x[i] = (u01(rng) < 0.5) ? lo : hi;
            }
        }
    }
    B.clamp(x.data());
    return x;
}

// Memetic Differential Evolution island inside Box B
static std::vector<Candidate> run_de_island(
    const Box& B,
    uint64_t seed,
    int pop_size,
    int gens,
    bool bias_boundary,
    bool allow_sign_flip,
    int tag,
    const std::vector<std::vector<double>>& init_seeds = {})
{
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    const int d = static_cast<int>(B.free_idx.size());

    std::vector<std::vector<double>> pop(pop_size);
    std::vector<double> fit(pop_size);

    for (int i = 0; i < pop_size; ++i) {
        if (i < static_cast<int>(init_seeds.size())) {
            pop[i] = init_seeds[i];
            B.clamp(pop[i].data());
        } else {
            pop[i] = sample_point(B, rng, bias_boundary);
        }
    }

    double lambda = 40.0;
    for (int i = 0; i < pop_size; ++i) {
        fit[i] = eval_penalized(B.dim, pop[i].data(), lambda);
    }

    std::vector<int> ord(pop_size);
    std::iota(ord.begin(), ord.end(), 0);
    std::vector<double> trial(B.nv);

    for (int g = 0; g < gens; ++g) {
        double new_lambda = (g < gens / 3) ? 40.0 : ((g < 2 * gens / 3) ? 400.0 : 4000.0);
        if (new_lambda != lambda) {
            lambda = new_lambda;
            for (int i = 0; i < pop_size; ++i) {
                fit[i] = eval_penalized(B.dim, pop[i].data(), lambda);
            }
        }

        std::sort(ord.begin(), ord.end(), [&](int a, int b) { return fit[a] > fit[b]; });
        int pbest_cnt = std::max(2, pop_size / 5);

        for (int i = 0; i < pop_size; ++i) {
            int pbest = ord[rng() % pbest_cnt];
            int r1, r2;
            do { r1 = rng() % pop_size; } while (r1 == i);
            do { r2 = rng() % pop_size; } while (r2 == i || r2 == r1);

            double F = 0.4 + 0.55 * u01(rng);
            double CR = 0.5 + 0.45 * u01(rng);
            int jrand = (d > 0) ? B.free_idx[rng() % d] : 0;

            trial = pop[i];
            for (int j : B.free_idx) {
                if (u01(rng) < CR || j == jrand) {
                    trial[j] = pop[i][j] + F * (pop[pbest][j] - pop[i][j]) + F * (pop[r1][j] - pop[r2][j]);
                }
            }
            // Occasional sign-flip jump on a free mu coordinate (crucial for jumping orthants!)
            if (allow_sign_flip && u01(rng) < 0.14) {
                int nflips = 1 + (rng() % 2);
                for (int f = 0; f < nflips; ++f) {
                    int m_idx = (B.dim - 1) + (rng() % (B.nv - (B.dim - 1)));
                    if (B.lo[m_idx] < 0.0 && B.hi[m_idx] > 0.0) {
                        trial[m_idx] = -trial[m_idx];
                    }
                }
            }
            B.clamp(trial.data());
            double ft = eval_penalized(B.dim, trial.data(), lambda);
            if (ft >= fit[i]) {
                pop[i] = trial;
                fit[i] = ft;
            }
        }

        // Memetic local polish on best individual every 60 gens
        if ((g + 1) % 60 == 0 && g + 1 < gens) {
            int bi = static_cast<int>(std::max_element(fit.begin(), fit.end()) - fit.begin());
            fit[bi] = nelder_mead(B, pop[bi], 0.03, lambda, 350, 1e-8);
        }
    }

    // Polish top 4 distinct individuals from the final population
    std::sort(ord.begin(), ord.end(), [&](int a, int b) { return fit[a] > fit[b]; });
    std::vector<Candidate> out;
    std::vector<std::vector<double>> chosen;
    for (int idx : ord) {
        bool dup = false;
        for (const auto& ch : chosen) {
            double dist = 0.0;
            for (int j = 0; j < B.nv; ++j) dist = std::max(dist, std::abs(pop[idx][j] - ch[j]));
            if (dist < 1e-3) { dup = true; break; }
        }
        if (dup) continue;
        chosen.push_back(pop[idx]);
        out.push_back(local_polish(B, pop[idx], tag, true));
        if (chosen.size() >= 4) break;
    }
    return out;
}

// Basin-hopping restart from a random (or given) starting point
static Candidate run_basin_hop(
    const Box& B,
    uint64_t seed,
    int hops,
    bool bias_boundary,
    bool allow_sign_flip,
    int tag,
    const std::vector<double>* start_pt = nullptr,
    double pert_scale = 0.12)
{
    std::mt19937_64 rng(seed);
    std::uniform_real_distribution<double> u01(0.0, 1.0);
    std::normal_distribution<double> n01(0.0, 1.0);

    std::vector<double> cur = start_pt ? *start_pt : sample_point(B, rng, bias_boundary);
    B.clamp(cur.data());
    double cur_f = nelder_mead(B, cur, 0.08, 150.0, 600, 1e-8);
    std::vector<double> best_x = cur;
    double best_f = cur_f;

    for (int h = 0; h < hops; ++h) {
        std::vector<double> prop = cur;
        double sc = pert_scale * (0.4 + 1.2 * u01(rng));
        for (int j : B.free_idx) {
            prop[j] += sc * n01(rng);
        }
        if (allow_sign_flip && u01(rng) < 0.45) {
            int nflips = 1 + (rng() % 3);
            for (int f = 0; f < nflips; ++f) {
                int m_idx = (B.dim - 1) + (rng() % (B.nv - (B.dim - 1)));
                if (B.lo[m_idx] < 0.0 && B.hi[m_idx] > 0.0) {
                    prop[m_idx] = -prop[m_idx];
                }
            }
        }
        B.clamp(prop.data());
        double pf = nelder_mead(B, prop, 0.05, 150.0, 500, 1e-8);
        if (pf > cur_f || u01(rng) < std::exp((pf - cur_f) / 0.03)) {
            cur = prop;
            cur_f = pf;
        }
        if (pf > best_f) {
            best_f = pf;
            best_x = prop;
        }
    }

    return local_polish(B, best_x, tag, true);
}

// Keep top K candidates (roughly deduplicated by sign-canonicalized p within 1e-3)
static void write_candidates_tsv(const std::string& path, const std::vector<Candidate>& cands) {
    std::ofstream ofs(path);
    ofs << std::setprecision(17);
    for (const auto& c : cands) {
        ofs << c.dim << "\t" << c.tag << "\t" << c.defect << "\t" << c.min_ratio << "\t" << c.max_viol;
        for (double v : c.p) ofs << "\t" << v;
        ofs << "\n";
    }
}

static std::vector<Candidate> dedup_and_sort(std::vector<Candidate> all, double tol = 1e-3, size_t max_keep = 500) {
    // Filter out grossly infeasible points (keep anything with max_viol < 1e-4 so SLSQP can still polish)
    std::vector<Candidate> good;
    good.reserve(all.size());
    for (auto& c : all) {
        if (c.max_viol < 2e-3 && std::isfinite(c.defect)) {
            // Sign-canonicalize for clean dedup (only if unconstrained/not violating tags)
            Param P;
            P.unpack(c.dim, c.p.data());
            P.canonicalize_signs();
            P.pack(c.p.data());
            good.push_back(std::move(c));
        }
    }
    // Score slightly penalizing any tiny residual violation for sorting
    auto rank_val = [](const Candidate& c) {
        return c.defect - 100.0 * c.max_viol;
    };
    std::sort(good.begin(), good.end(), [&](const Candidate& a, const Candidate& b) {
        return rank_val(a) > rank_val(b);
    });
    std::vector<Candidate> out;
    for (const auto& c : good) {
        bool dup = false;
        for (const auto& e : out) {
            if (std::abs(c.defect - e.defect) < 1e-4) {
                double maxd = 0.0;
                for (size_t j = 0; j < c.p.size(); ++j) {
                    maxd = std::max(maxd, std::abs(c.p[j] - e.p[j]));
                }
                if (maxd < tol) { dup = true; break; }
            }
        }
        if (!dup) {
            out.push_back(c);
            if (out.size() >= max_keep) break;
        }
    }
    return out;
}

static std::vector<std::vector<double>> load_seeds_tsv(const std::string& path, int expected_nv) {
    std::vector<std::vector<double>> seeds;
    std::ifstream ifs(path);
    std::string line;
    while (std::getline(ifs, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream iss(line);
        std::vector<double> row;
        double v;
        while (iss >> v) row.push_back(v);
        if (static_cast<int>(row.size()) == expected_nv) {
            seeds.push_back(std::move(row));
        }
    }
    return seeds;
}

int main(int argc, char** argv) {
    std::string mode = "blind";
    int dim = 4;
    int restarts = 200;
    int de_islands = 16;
    int threads = static_cast<int>(std::thread::hardware_concurrency());
    if (threads <= 0) threads = 8;
    uint64_t base_seed = 20261203ULL;
    std::string out_path = "out_candidates.tsv";
    std::string seeds_path = "";

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto next = [&]() -> std::string {
            if (i + 1 >= argc) { std::cerr << "Missing arg for " << arg << "\n"; exit(1); }
            return argv[++i];
        };
        if (arg == "--mode") mode = next();
        else if (arg == "--dim") dim = std::stoi(next());
        else if (arg == "--restarts") restarts = std::stoi(next());
        else if (arg == "--de") de_islands = std::stoi(next());
        else if (arg == "--threads") threads = std::stoi(next());
        else if (arg == "--seed") base_seed = std::stoull(next());
        else if (arg == "--out") out_path = next();
        else if (arg == "--seeds") seeds_path = next();
    }

    auto t0 = std::chrono::steady_clock::now();
    std::mutex mtx;
    std::vector<Candidate> all_cands;

    std::cout << "[hkz_global] mode=" << mode << " dim=" << dim
              << " restarts=" << restarts << " de=" << de_islands
              << " threads=" << threads << " seed=" << base_seed << "\n";

    if (mode == "blind") {
        // Strictly BLIND global search: pure uniform random starts, NO hints, NO boundary bias!
        Box B = make_default_box(dim);
        std::atomic<int> next_job{0};
        const int total_jobs = restarts + de_islands;

        auto worker = [&](int tid) {
            std::vector<Candidate> local;
            while (true) {
                int j = next_job.fetch_add(1);
                if (j >= total_jobs) break;
                uint64_t s = base_seed ^ (0x9E3779B97F4A7C15ULL * static_cast<uint64_t>(j + 1 + tid * 1000003));
                if (j < de_islands) {
                    int pop = std::max(45, 7 * B.nv);
                    int gens = (dim <= 4) ? 260 : 420;
                    auto res = run_de_island(B, s, pop, gens, false, true, j);
                    for (auto& c : res) local.push_back(std::move(c));
                } else {
                    int hops = (dim <= 4) ? 5 : 7;
                    local.push_back(run_basin_hop(B, s, hops, false, true, j));
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (auto& c : local) all_cands.push_back(std::move(c));
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();

        auto top = dedup_and_sort(all_cands, 1e-3, 400);
        write_candidates_tsv(out_path, top);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[blind] dim=" << dim << " elapsed=" << std::fixed << std::setprecision(2) << sec
                  << "s total_runs=" << all_cands.size() << " kept=" << top.size() << "\n";
        for (size_t i = 0; i < std::min<size_t>(10, top.size()); ++i) {
            std::cout << "  #" << (i + 1) << " Delta=" << std::setprecision(12) << top[i].defect
                      << " min_ratio=" << top[i].min_ratio << " viol=" << std::setprecision(3) << top[i].max_viol << "\n";
        }
    }
    else if (mode == "corners64" || mode == "orthants64") {
        // Enumerate all 2^(n(n-1)/2 - (n-1)) sign patterns with subdiagonal mu[i][i-1] <= 0
        // For n=5: 4 subdiagonal entries, 6 free-sign entries -> 64 patterns!
        // For n=4: 3 subdiagonal entries, 3 free-sign entries -> 8 patterns!
        std::vector<int> subdiag_idx;
        std::vector<int> other_idx;
        int idx = dim - 1;
        for (int i = 1; i < dim; ++i) {
            for (int j = 0; j < i; ++j) {
                if (j == i - 1) subdiag_idx.push_back(idx);
                else other_idx.push_back(idx);
                ++idx;
            }
        }
        const int n_masks = 1 << static_cast<int>(other_idx.size());
        const bool is_corner = (mode == "corners64");
        std::vector<Candidate> per_mask_best(n_masks);
        std::atomic<int> next_mask{0};

        auto worker = [&](int tid) {
            (void)tid;
            std::vector<Candidate> local;
            while (true) {
                int mask = next_mask.fetch_add(1);
                if (mask >= n_masks) break;
                Box B = make_default_box(dim);
                for (int si : subdiag_idx) {
                    if (is_corner) { B.lo[si] = -0.5; B.hi[si] = -0.5; }
                    else           { B.lo[si] = -0.5; B.hi[si] =  0.0; }
                }
                for (size_t b = 0; b < other_idx.size(); ++b) {
                    int oi = other_idx[b];
                    bool pos = ((mask >> b) & 1) != 0;
                    if (is_corner) {
                        B.lo[oi] = pos ? 0.5 : -0.5;
                        B.hi[oi] = pos ? 0.5 : -0.5;
                    } else {
                        B.lo[oi] = pos ? 0.0 : -0.5;
                        B.hi[oi] = pos ? 0.5 :  0.0;
                    }
                }
                B.finalize();

                std::vector<Candidate> mask_cands;
                // DE islands
                for (int d_i = 0; d_i < de_islands; ++d_i) {
                    uint64_t s = base_seed ^ (0x517CC1B727220A95ULL * static_cast<uint64_t>(mask * 1009 + d_i + 1));
                    int pop = is_corner ? 40 : 75;
                    int gens = is_corner ? 200 : 380;
                    auto res = run_de_island(B, s, pop, gens, !is_corner, false, mask);
                    for (auto& c : res) mask_cands.push_back(std::move(c));
                }
                // Multi-start basin-hopping restarts
                for (int r_i = 0; r_i < restarts; ++r_i) {
                    uint64_t s = base_seed ^ (0x9E3779B97F4A7C15ULL * static_cast<uint64_t>(mask * 10007 + r_i + 1));
                    int hops = is_corner ? 2 : 5;
                    mask_cands.push_back(run_basin_hop(B, s, hops, !is_corner, false, mask));
                }

                auto ded = dedup_and_sort(mask_cands, 1e-3, is_corner ? 5 : 15);
                if (!ded.empty()) per_mask_best[mask] = ded[0];
                for (auto& c : ded) local.push_back(std::move(c));
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (auto& c : local) all_cands.push_back(std::move(c));
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();

        // Write per-mask bests separately if corners64, plus global top deduped
        if (is_corner) {
            write_candidates_tsv(out_path + ".per_mask", per_mask_best);
        }
        auto top = dedup_and_sort(all_cands, 1e-3, 500);
        write_candidates_tsv(out_path, top);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[" << mode << "] masks=" << n_masks << " elapsed=" << std::fixed << std::setprecision(2)
                  << sec << "s kept=" << top.size() << "\n";
        for (size_t i = 0; i < std::min<size_t>(12, top.size()); ++i) {
            std::cout << "  #" << (i + 1) << " mask=" << top[i].tag
                      << " Delta=" << std::setprecision(12) << top[i].defect
                      << " min_ratio=" << top[i].min_ratio << " viol=" << std::setprecision(3) << top[i].max_viol << "\n";
        }
    }
    else if (mode == "partial") {
        // Systematic partial-boundary sweeps in 5D (fixing subset of mu to +/-0.5, leaving others free)
        // Includes: all 10 single-free-mu, all 45 two-free-mu, and random k-free-mu (k=3..8) subsets!
        const int n_mu = (dim * (dim - 1)) / 2;
        std::vector<int> subdiag_mu;
        for (int i = 1; i < dim; ++i) {
            subdiag_mu.push_back((i * (i - 1)) / 2 + (i - 1));
        }
        auto is_subdiag = [&](int m) {
            return std::find(subdiag_mu.begin(), subdiag_mu.end(), m) != subdiag_mu.end();
        };

        struct Task {
            std::vector<int> fixed_mask; // 0 = free, -1 = -0.5, +1 = +0.5
            int tag;
        };
        std::vector<Task> tasks;
        std::mt19937_64 trng(base_seed + 777);

        // 1. All 1-free-mu subsets (n_mu choices) x random sign patterns (12 each)
        for (int f1 = 0; f1 < n_mu; ++f1) {
            for (int rep = 0; rep < 12; ++rep) {
                Task tk;
                tk.fixed_mask.assign(n_mu, 0);
                for (int m = 0; m < n_mu; ++m) {
                    if (m == f1) tk.fixed_mask[m] = 0;
                    else if (is_subdiag(m)) tk.fixed_mask[m] = -1;
                    else tk.fixed_mask[m] = (trng() & 1) ? 1 : -1;
                }
                tk.tag = 1000 + f1;
                tasks.push_back(std::move(tk));
            }
        }
        // 2. All 2-free-mu subsets (45 choices in 5D) x 16 random sign patterns each = 720 tasks!
        for (int f1 = 0; f1 < n_mu; ++f1) {
            for (int f2 = f1 + 1; f2 < n_mu; ++f2) {
                for (int rep = 0; rep < 16; ++rep) {
                    Task tk;
                    tk.fixed_mask.assign(n_mu, 0);
                    for (int m = 0; m < n_mu; ++m) {
                        if (m == f1 || m == f2) tk.fixed_mask[m] = 0;
                        else if (is_subdiag(m)) tk.fixed_mask[m] = -1;
                        else tk.fixed_mask[m] = (trng() & 1) ? 1 : -1;
                    }
                    tk.tag = 2000 + f1 * 16 + f2;
                    tasks.push_back(std::move(tk));
                }
            }
        }
        // 3. Random k-free-mu subsets for k in {3, 4, 5, 6, 7, 8} (total `restarts` tasks)
        for (int r = 0; r < restarts; ++r) {
            int kfree = 3 + (r % 6);
            std::vector<int> perm(n_mu);
            std::iota(perm.begin(), perm.end(), 0);
            std::shuffle(perm.begin(), perm.end(), trng);
            Task tk;
            tk.fixed_mask.assign(n_mu, 0);
            for (int i = kfree; i < n_mu; ++i) {
                int m = perm[i];
                if (is_subdiag(m)) tk.fixed_mask[m] = -1;
                else tk.fixed_mask[m] = (trng() & 1) ? 1 : -1;
            }
            tk.tag = 3000 + kfree;
            tasks.push_back(std::move(tk));
        }

        std::atomic<size_t> next_t{0};
        auto worker = [&](int tid) {
            (void)tid;
            std::vector<Candidate> local;
            while (true) {
                size_t ti = next_t.fetch_add(1);
                if (ti >= tasks.size()) break;
                const auto& tk = tasks[ti];
                Box B = make_default_box(dim);
                for (int m = 0; m < n_mu; ++m) {
                    int idx = (dim - 1) + m;
                    if (tk.fixed_mask[m] == -1) { B.lo[idx] = -0.5; B.hi[idx] = -0.5; }
                    else if (tk.fixed_mask[m] == 1) { B.lo[idx] = 0.5; B.hi[idx] = 0.5; }
                    else if (is_subdiag(m)) { B.lo[idx] = -0.5; B.hi[idx] = 0.0; }
                }
                B.finalize();
                // 4 restarts per fixed-face task
                for (int rep = 0; rep < 4; ++rep) {
                    uint64_t s = base_seed ^ (0x9E3779B97F4A7C15ULL * static_cast<uint64_t>(ti * 31 + rep + 1));
                    local.push_back(run_basin_hop(B, s, 4, true, true, tk.tag));
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (auto& c : local) all_cands.push_back(std::move(c));
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();

        auto top = dedup_and_sort(all_cands, 1e-3, 500);
        write_candidates_tsv(out_path, top);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[partial] tasks=" << tasks.size() << " total_runs=" << all_cands.size()
                  << " elapsed=" << std::fixed << std::setprecision(2) << sec
                  << "s kept=" << top.size() << "\n";
        for (size_t i = 0; i < std::min<size_t>(12, top.size()); ++i) {
            std::cout << "  #" << (i + 1) << " tag=" << top[i].tag
                      << " Delta=" << std::setprecision(12) << top[i].defect
                      << " min_ratio=" << top[i].min_ratio << " viol=" << std::setprecision(3) << top[i].max_viol << "\n";
        }
    }
    else if (mode == "warm") {
        Box B = make_default_box(dim);
        auto seeds = load_seeds_tsv(seeds_path, B.nv);
        std::cout << "[warm] loaded " << seeds.size() << " seeds from " << seeds_path << "\n";
        if (seeds.empty()) return 1;

        std::atomic<int> next_job{0};
        const int n_seeds = static_cast<int>(seeds.size());
        const int total_jobs = n_seeds * restarts + de_islands;

        auto worker = [&](int tid) {
            (void)tid;
            std::vector<Candidate> local;
            while (true) {
                int j = next_job.fetch_add(1);
                if (j >= total_jobs) break;
                uint64_t s = base_seed ^ (0x9E3779B97F4A7C15ULL * static_cast<uint64_t>(j + 1));
                if (j < de_islands) {
                    auto res = run_de_island(B, s, 90, 450, true, true, 9000 + j, seeds);
                    for (auto& c : res) local.push_back(std::move(c));
                } else {
                    int jj = j - de_islands;
                    int si = jj % n_seeds;
                    int rep = jj / n_seeds;
                    // Multi-scale perturbations: 0.005, 0.02, 0.06, 0.15, 0.30
                    static const double scales[5] = {0.005, 0.02, 0.06, 0.15, 0.30};
                    double sc = scales[rep % 5];
                    local.push_back(run_basin_hop(B, s, 8, true, true, si, &seeds[si], sc));
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (auto& c : local) all_cands.push_back(std::move(c));
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();

        auto top = dedup_and_sort(all_cands, 1e-3, 500);
        write_candidates_tsv(out_path, top);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "[warm] elapsed=" << std::fixed << std::setprecision(2) << sec
                  << "s total_runs=" << all_cands.size() << " kept=" << top.size() << "\n";
        for (size_t i = 0; i < std::min<size_t>(12, top.size()); ++i) {
            std::cout << "  #" << (i + 1) << " tag=" << top[i].tag
                      << " Delta=" << std::setprecision(12) << top[i].defect
                      << " min_ratio=" << top[i].min_ratio << " viol=" << std::setprecision(3) << top[i].max_viol << "\n";
        }
    }
    return 0;
}
