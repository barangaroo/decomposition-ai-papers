#include <iostream>
#include <vector>
#include <cmath>
#include <random>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <chrono>

using namespace std;

// Jacobi eigenvalues of small N x N symmetric matrix G = M^T M (N = 11)
static void sym_eigs_11(double G[11][11], double eigs[11]) {
    double A[11][11];
    for (int i = 0; i < 11; i++)
        for (int j = 0; j < 11; j++) A[i][j] = G[i][j];
    for (int sweep = 0; sweep < 18; sweep++) {
        double off = 0.0;
        for (int p = 0; p < 11; p++)
            for (int q = p + 1; q < 11; q++) off += A[p][q] * A[p][q];
        if (off < 1e-18) break;
        for (int p = 0; p < 11; p++) {
            for (int q = p + 1; q < 11; q++) {
                double apq = A[p][q];
                if (fabs(apq) < 1e-12) continue;
                double tau = (A[q][q] - A[p][p]) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                double app = A[p][p] - t * apq;
                double aqq = A[q][q] + t * apq;
                A[p][p] = app; A[q][q] = aqq; A[p][q] = A[q][p] = 0.0;
                for (int r = 0; r < 11; r++) {
                    if (r == p || r == q) continue;
                    double arp = A[r][p], arq = A[r][q];
                    A[r][p] = A[p][r] = c * arp - s * arq;
                    A[r][q] = A[q][r] = s * arp + c * arq;
                }
            }
        }
    }
    for (int i = 0; i < 11; i++) eigs[i] = A[i][i];
    sort(eigs, eigs + 11);
}

static double tail_energy_11(const int M[11][11], int& rank_out) {
    double G[11][11];
    for (int i = 0; i < 11; i++) {
        for (int j = i; j < 11; j++) {
            int s = 0;
            for (int k = 0; k < 11; k++) s += M[k][i] * M[k][j];
            G[i][j] = G[j][i] = (double)s;
        }
    }
    double eigs[11];
    sym_eigs_11(G, eigs);
    rank_out = 0;
    for (int i = 0; i < 11; i++) if (eigs[i] > 1e-7) rank_out++;
    // Tail = 5 smallest eigenvalues (want rank <= 6 => eigs[0..4] == 0)
    double E = 0.0;
    for (int i = 0; i < 5; i++) {
        double v = max(0.0, eigs[i]);
        E += sqrt(v) + 0.1 * v;
    }
    return E;
}

int main() {
    const int n_threads = 14;
    const int restarts_per_thread = 1500;
    atomic<int> best_rank{11};
    atomic<bool> found{false};
    mutex mtx;
    double global_best_E = 1e9;
    int best_M[11][11];

    auto t0 = chrono::steady_clock::now();
    vector<thread> ths;
    for (int tid = 0; tid < n_threads; tid++) {
        ths.emplace_back([&, tid]() {
            mt19937_64 rng(1234567ULL * (tid + 1) + 42);
            uniform_real_distribution<double> uni(0.0, 1.0);
            int choices[3][2] = {{0,0}, {1,0}, {0,1}};
            vector<pair<int,int>> pairs;
            for (int i = 0; i < 11; i++)
                for (int j = i + 1; j < 11; j++) pairs.push_back({i, j});

            int M[11][11];
            for (int rep = 0; rep < restarts_per_thread && !found.load(); rep++) {
                double p0 = 0.1 + 0.6 * uni(rng);
                for (int i = 0; i < 11; i++) M[i][i] = 1;
                for (auto [i, j] : pairs) {
                    double u = uni(rng);
                    if (u < p0) { M[i][j] = 0; M[j][i] = 0; }
                    else if (u < p0 + (1.0 - p0) * 0.5) { M[i][j] = 1; M[j][i] = 0; }
                    else { M[i][j] = 0; M[j][i] = 1; }
                }
                int cur_r = 11;
                double cur_E = tail_energy_11(M, cur_r);
                // Simulated annealing for 1200 steps
                double T0 = 0.25, T1 = 0.002;
                for (int step = 0; step < 1200; step++) {
                    double T = T0 * pow(T1 / T0, (double)step / 1200.0);
                    auto [i, j] = pairs[rng() % pairs.size()];
                    int old_a = M[i][j], old_b = M[j][i];
                    int c = rng() % 3;
                    int na = choices[c][0], nb = choices[c][1];
                    if (na == old_a && nb == old_b) continue;
                    M[i][j] = na; M[j][i] = nb;
                    int nr = 11;
                    double nE = tail_energy_11(M, nr);
                    if (nE < cur_E || uni(rng) < exp((cur_E - nE) / T)) {
                        cur_E = nE; cur_r = nr;
                        if (cur_r <= 6) {
                            found.store(true);
                            lock_guard<mutex> lk(mtx);
                            best_rank.store(cur_r);
                            global_best_E = cur_E;
                            for (int a = 0; a < 11; a++)
                                for (int b = 0; b < 11; b++) best_M[a][b] = M[a][b];
                            cout << "*** JACKPOT!! FOUND 11x11 ORIENTED MATRIX OF RANK " << cur_r << "!! ***" << endl;
                            return;
                        }
                    } else {
                        M[i][j] = old_a; M[j][i] = old_b;
                    }
                }
                // Greedy polish
                bool imp = true;
                while (imp) {
                    imp = false;
                    for (auto [i, j] : pairs) {
                        int oa = M[i][j], ob = M[j][i], ba = oa, bb = ob;
                        for (int c = 0; c < 3; c++) {
                            int na = choices[c][0], nb = choices[c][1];
                            if (na == oa && nb == ob) continue;
                            M[i][j] = na; M[j][i] = nb;
                            int nr = 11;
                            double nE = tail_energy_11(M, nr);
                            if (nE < cur_E - 1e-10) {
                                cur_E = nE; cur_r = nr; ba = na; bb = nb; imp = true;
                            }
                        }
                        M[i][j] = ba; M[j][i] = bb;
                    }
                }
                if (cur_r < best_rank.load() || (cur_r == best_rank.load() && cur_E < global_best_E)) {
                    lock_guard<mutex> lk(mtx);
                    if (cur_r < best_rank.load() || (cur_r == best_rank.load() && cur_E < global_best_E)) {
                        best_rank.store(cur_r);
                        global_best_E = cur_E;
                        for (int a = 0; a < 11; a++)
                            for (int b = 0; b < 11; b++) best_M[a][b] = M[a][b];
                    }
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "SA 11x11 (21,000 restarts, 1200 steps each) done in " << sec << "s: best_rank="
         << best_rank.load() << ", best_tail_E=" << global_best_E << endl;
    if (best_rank.load() <= 6) {
        for (int i = 0; i < 11; i++) {
            for (int j = 0; j < 11; j++) cout << best_M[i][j] << " ";
            cout << "\n";
        }
    }
    return 0;
}
