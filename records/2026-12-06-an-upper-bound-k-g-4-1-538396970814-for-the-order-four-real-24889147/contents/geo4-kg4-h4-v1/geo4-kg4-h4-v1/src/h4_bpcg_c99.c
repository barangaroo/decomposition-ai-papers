/*
 * High-performance C99 + Apple Accelerate AMX (cblas_sgemm) engine for 4D H_4 K_G(4):
 *   1. Exact H_4 x Z_2^swap signed orbit collapse via BFS over the 4 Coxeter generators
 *   2. AMX-accelerated batched LMO (256-512 simultaneous restarts + batched ILS kicks!)
 *   3. Exact int64-accumulated orbit projection (multithreaded)
 *   4. Gram-cached BPCG (using AMX LMO!)
 */
#include <Accelerate/Accelerate.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    r->s[0] = splitmix64(&x); r->s[1] = splitmix64(&x);
    r->s[2] = splitmix64(&x); r->s[3] = splitmix64(&x);
}
static inline uint64_t rng_next(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return result;
}
static inline double rng_uniform(rng_t *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_normal(rng_t *r) {
    double u1 = rng_uniform(r); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rng_uniform(r);
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

/* ---- 1. Exact H_4 x Z_2^swap signed orbit collapse ---- */
int build_orbits_c99(
    int m, int n_gens,
    const int32_t *gen_perm, const int8_t *gen_sign,
    int32_t *orbit_id, int8_t *orbit_sign,
    int64_t *orbit_weight, int32_t *orbit_reps
) {
    size_t N = (size_t)m * (size_t)m;
    for (size_t idx = 0; idx < N; ++idx) { orbit_id[idx] = -2; orbit_sign[idx] = 0; }
    int32_t *q_a = (int32_t *)malloc(N * sizeof(int32_t));
    int32_t *q_b = (int32_t *)malloc(N * sizeof(int32_t));
    int8_t  *q_s = (int8_t *)malloc(N * sizeof(int8_t));
    int8_t  *vis = (int8_t *)calloc(N, sizeof(int8_t));
    int cur_id = 0;
    for (int i0 = 0; i0 < m; ++i0) {
        for (int j0 = 0; j0 < m; ++j0) {
            size_t idx0 = (size_t)i0 * m + j0;
            if (orbit_id[idx0] != -2) continue;
            size_t head = 0, tail = 0;
            q_a[tail] = i0; q_b[tail] = j0; q_s[tail] = 1; tail++;
            vis[idx0] = 1;
            int ok = 1;
            while (head < tail) {
                int a = q_a[head], b = q_b[head]; int8_t s = q_s[head]; head++;
                size_t idx_sw = (size_t)b * m + a;
                if (vis[idx_sw] == 0) { vis[idx_sw] = s; q_a[tail] = b; q_b[tail] = a; q_s[tail] = s; tail++; }
                else if (vis[idx_sw] != s) ok = 0;
                for (int g = 0; g < n_gens; ++g) {
                    const int32_t *gp = gen_perm + (size_t)g * m;
                    const int8_t  *gs = gen_sign + (size_t)g * m;
                    int na = gp[a], nb = gp[b];
                    int8_t ns = (int8_t)(s * gs[a] * gs[b]);
                    size_t idx_n = (size_t)na * m + nb;
                    if (vis[idx_n] == 0) { vis[idx_n] = ns; q_a[tail] = na; q_b[tail] = nb; q_s[tail] = ns; tail++; }
                    else if (vis[idx_n] != ns) ok = 0;
                }
            }
            if (ok) {
                for (size_t k = 0; k < tail; ++k) {
                    size_t idx = (size_t)q_a[k] * m + q_b[k];
                    orbit_id[idx] = cur_id; orbit_sign[idx] = q_s[k]; vis[idx] = 0;
                }
                orbit_weight[cur_id] = (int64_t)tail;
                orbit_reps[2 * cur_id] = i0; orbit_reps[2 * cur_id + 1] = j0;
                cur_id++;
            } else {
                for (size_t k = 0; k < tail; ++k) {
                    size_t idx = (size_t)q_a[k] * m + q_b[k];
                    orbit_id[idx] = -1; orbit_sign[idx] = 0; vis[idx] = 0;
                }
            }
        }
    }
    free(q_a); free(q_b); free(q_s); free(vis);
    return cur_id;
}

static uint64_t hash_strategy_f(int m, int B, const float *A_mat, const float *B_mat, int col) {
    float s = (A_mat[col] >= 0.0f) ? 1.0f : -1.0f;
    uint64_t h1 = 14695981039346656037ULL;
    for (int i = 0; i < m; ++i) {
        h1 ^= (uint8_t)((A_mat[(size_t)i * B + col] * s > 0.0f) ? 1 : 0);
        h1 *= 1099511628211ULL;
    }
    for (int i = 0; i < m; ++i) {
        h1 ^= (uint8_t)((B_mat[(size_t)i * B + col] * s > 0.0f) ? 1 : 0);
        h1 *= 1099511628211ULL;
    }
    return h1;
}

/*
 * Batched AMX cblas_sgemm LMO: runs B simultaneous restarts (e.g., B=256 or 512)
 * using Y_f (m x m float32, symmetric), followed by batched ILS kicks on top candidates!
 * Evaluates final exact double-precision score a^T Y b (and optionally tries -Y too via |score|).
 */
int lmo_search_blas(
    int m,
    const double *Y_dbl,
    const double *pairs_f, /* m x 4 or NULL */
    int B,                 /* batch size, e.g. 256 */
    int n_ils_rounds,      /* e.g. 2 */
    uint64_t seed,
    int n_seeds,
    const int8_t *seed_a,  /* n_seeds x m */
    int k_out,
    double *out_vals,
    int8_t *out_a,
    int8_t *out_b
) {
    if (B < 16) B = 16;
    rng_t rng;
    rng_seed(&rng, seed);

    size_t mm = (size_t)m * (size_t)m;
    float *Yf = (float *)malloc(mm * sizeof(float));
    /* Scale Yf to avoid float32 overflow/underflow */
    double max_y = 0.0;
    for (size_t i = 0; i < mm; ++i) {
        double a = fabs(Y_dbl[i]);
        if (a > max_y) max_y = a;
    }
    float inv_scale = (max_y > 1e-30) ? (float)(1.0 / max_y) : 1.0f;
    for (size_t i = 0; i < mm; ++i) Yf[i] = (float)(Y_dbl[i] * inv_scale);

    size_t mB = (size_t)m * (size_t)B;
    float *A = (float *)malloc(mB * sizeof(float));
    float *Bm = (float *)malloc(mB * sizeof(float));
    float *H = (float *)malloc(mB * sizeof(float));
    float *vals = (float *)malloc((size_t)B * sizeof(float));
    float *prev_vals = (float *)malloc((size_t)B * sizeof(float));

    /* Initialize B starting vectors in A (stored row-major: row i, col r) */
    for (int r = 0; r < B; ++r) {
        if (r < n_seeds && seed_a != NULL) {
            const int8_t *sa = seed_a + (size_t)r * m;
            for (int i = 0; i < m; ++i) A[(size_t)i * B + r] = (float)sa[i];
        } else if (pairs_f != NULL && (r % 4 == 0)) {
            /* 4D hemisphere cut */
            double g0 = rng_normal(&rng), g1 = rng_normal(&rng), g2 = rng_normal(&rng), g3 = rng_normal(&rng);
            for (int i = 0; i < m; ++i) {
                const double *v = pairs_f + (size_t)i * 4;
                double d = g0 * v[0] + g1 * v[1] + g2 * v[2] + g3 * v[3];
                A[(size_t)i * B + r] = (d >= 0.0) ? 1.0f : -1.0f;
            }
        } else if (pairs_f != NULL && (r % 4 == 1)) {
            /* 4D cubic/zonal harmonic cut */
            double g0 = rng_normal(&rng), g1 = rng_normal(&rng), g2 = rng_normal(&rng), g3 = rng_normal(&rng);
            double h0 = rng_normal(&rng), h1 = rng_normal(&rng), h2 = rng_normal(&rng), h3 = rng_normal(&rng);
            double alpha = (rng_uniform(&rng) - 0.5) * 6.0;
            for (int i = 0; i < m; ++i) {
                const double *v = pairs_f + (size_t)i * 4;
                double d1 = g0 * v[0] + g1 * v[1] + g2 * v[2] + g3 * v[3];
                double d2 = h0 * v[0] + h1 * v[1] + h2 * v[2] + h3 * v[3];
                A[(size_t)i * B + r] = (d1 + alpha * d2 * d2 * d2 >= 0.0) ? 1.0f : -1.0f;
            }
        } else if (pairs_f != NULL && (r % 4 == 2)) {
            /* 4D 3-plane intersection / degree-3 sign */
            double g[3][4];
            for (int t = 0; t < 3; ++t)
                for (int c = 0; c < 4; ++c) g[t][c] = rng_normal(&rng);
            for (int i = 0; i < m; ++i) {
                const double *v = pairs_f + (size_t)i * 4;
                double p = 1.0;
                for (int t = 0; t < 3; ++t) p *= (g[t][0]*v[0] + g[t][1]*v[1] + g[t][2]*v[2] + g[t][3]*v[3]);
                A[(size_t)i * B + r] = (p >= 0.0) ? 1.0f : -1.0f;
            }
        } else {
            uint64_t bits = 0;
            for (int i = 0; i < m; ++i) {
                if ((i & 63) == 0) bits = rng_next(&rng);
                A[(size_t)i * B + r] = (bits & 1ULL) ? 1.0f : -1.0f;
                bits >>= 1;
            }
        }
    }

    /* Run batched alternating maximization via cblas_sgemm */
    for (int r = 0; r < B; ++r) prev_vals[r] = -1e30f;
    for (int sweep = 0; sweep < 25; ++sweep) {
        /* H = Yf * A  (m x B) */
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, m, B, m, 1.0f, Yf, m, A, B, 0.0f, H, B);
        for (size_t idx = 0; idx < mB; ++idx) Bm[idx] = (H[idx] >= 0.0f) ? 1.0f : -1.0f;

        /* H = Yf * Bm (m x B) */
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, m, B, m, 1.0f, Yf, m, Bm, B, 0.0f, H, B);
        memset(vals, 0, (size_t)B * sizeof(float));
        int changed = 0;
        for (int i = 0; i < m; ++i) {
            const float *hrow = H + (size_t)i * B;
            float *arow = A + (size_t)i * B;
            for (int r = 0; r < B; ++r) {
                float hr = hrow[r];
                float na = (hr >= 0.0f) ? 1.0f : -1.0f;
                if (na != arow[r]) { arow[r] = na; changed++; }
                vals[r] += fabsf(hr);
            }
        }
        if (changed == 0) break;
        if (sweep >= 6) {
            int improved = 0;
            for (int r = 0; r < B; ++r) {
                if (vals[r] > prev_vals[r] + 1e-5f * (fabsf(vals[r]) + 1.0f)) improved++;
                prev_vals[r] = vals[r];
            }
            if (improved == 0) break;
        } else {
            memcpy(prev_vals, vals, (size_t)B * sizeof(float));
        }
    }

    /* Optional batched ILS rounds: keep top B/4 columns, kick copies into remaining 3B/4! */
    int *ord = (int *)malloc((size_t)B * sizeof(int));
    float *A_copy = (float *)malloc(mB * sizeof(float));
    float *B_copy = (float *)malloc(mB * sizeof(float));

    for (int ils = 0; ils < n_ils_rounds; ++ils) {
        for (int r = 0; r < B; ++r) ord[r] = r;
        int n_keep = B / 4;
        if (n_keep < k_out) n_keep = k_out < B ? k_out : B;
        /* Partial selection sort of top n_keep */
        for (int s = 0; s < n_keep; ++s) {
            int best = s;
            for (int j = s + 1; j < B; ++j) if (vals[ord[j]] > vals[ord[best]]) best = j;
            int tmp = ord[s]; ord[s] = ord[best]; ord[best] = tmp;
        }
        /* Copy top n_keep into first n_keep cols of A_copy/B_copy, and kicked versions into rest */
        int kick_max = m / 18;
        if (kick_max < 6) kick_max = 6;
        if (kick_max > 60) kick_max = 60;
        for (int r = 0; r < B; ++r) {
            int src = ord[r % n_keep];
            for (int i = 0; i < m; ++i) {
                A_copy[(size_t)i * B + r] = A[(size_t)i * B + src];
                B_copy[(size_t)i * B + r] = Bm[(size_t)i * B + src];
            }
            if (r >= n_keep) {
                int nk = 3 + (int)(rng_next(&rng) % (uint64_t)(kick_max - 2));
                for (int j = 0; j < nk; ++j) {
                    int idx = (int)(rng_next(&rng) % (uint64_t)m);
                    A_copy[(size_t)idx * B + r] = -A_copy[(size_t)idx * B + r];
                }
            }
        }
        memcpy(A, A_copy, mB * sizeof(float));
        /* Sweep only kicked columns? Doing full B is same AMX cost and preserves elites too */
        for (int sweep = 0; sweep < 18; ++sweep) {
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, m, B, m, 1.0f, Yf, m, A, B, 0.0f, H, B);
            for (size_t idx = 0; idx < mB; ++idx) Bm[idx] = (H[idx] >= 0.0f) ? 1.0f : -1.0f;
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, m, B, m, 1.0f, Yf, m, Bm, B, 0.0f, H, B);
            memset(vals, 0, (size_t)B * sizeof(float));
            int changed = 0;
            for (int i = 0; i < m; ++i) {
                const float *hrow = H + (size_t)i * B;
                float *arow = A + (size_t)i * B;
                for (int r = 0; r < B; ++r) {
                    float hr = hrow[r];
                    float na = (hr >= 0.0f) ? 1.0f : -1.0f;
                    if (na != arow[r]) { arow[r] = na; changed++; }
                    vals[r] += fabsf(hr);
                }
            }
            if (changed == 0) break;
        }
    }

    /* Sort all B results descending and extract top k_out distinct strategies */
    for (int r = 0; r < B; ++r) ord[r] = r;
    uint64_t *kept_h = (uint64_t *)malloc((size_t)k_out * sizeof(uint64_t));
    int count = 0;
    for (int step = 0; step < B && count < k_out; ++step) {
        int best = step;
        for (int j = step + 1; j < B; ++j) if (vals[ord[j]] > vals[ord[best]]) best = j;
        int tmp = ord[step]; ord[step] = ord[best]; ord[best] = tmp;

        int col = ord[step];
        uint64_t h = hash_strategy_f(m, B, A, Bm, col);
        int dup = 0;
        for (int j = 0; j < count; ++j) if (kept_h[j] == h) { dup = 1; break; }
        if (!dup) {
            kept_h[count] = h;
            int8_t *oa = out_a + (size_t)count * m;
            int8_t *ob = out_b + (size_t)count * m;
            for (int i = 0; i < m; ++i) {
                oa[i] = (A[(size_t)i * B + col] >= 0.0f) ? 1 : -1;
                ob[i] = (Bm[(size_t)i * B + col] >= 0.0f) ? 1 : -1;
            }
            /* Compute exact double-precision score a^T Y b */
            double sc = 0.0;
            for (int i = 0; i < m; ++i) {
                double ai = (double)oa[i];
                const double *row = Y_dbl + (size_t)i * m;
                double s = 0.0;
                for (int j = 0; j < m; ++j) s += row[j] * (double)ob[j];
                sc += ai * s;
            }
            out_vals[count] = sc;
            count++;
        }
    }

    free(Yf); free(A); free(Bm); free(H); free(vals); free(prev_vals);
    free(ord); free(A_copy); free(B_copy); free(kept_h);
    return count;
}

/* ---- 3. Exact integer-accumulated orbit projection ---- */
typedef struct {
    int k_start, k_end, m, D;
    const int32_t *orbit_id;
    const int8_t *orbit_sign;
    const double *inv_sqrt_w;
    const int8_t *A_strat;
    const int8_t *B_strat;
    double *out_cols;
} proj_task_t;

static void *proj_worker(void *arg) {
    proj_task_t *t = (proj_task_t *)arg;
    int m = t->m, D = t->D;
    int64_t *acc = (int64_t *)malloc((size_t)D * sizeof(int64_t));
    for (int k = t->k_start; k < t->k_end; ++k) {
        memset(acc, 0, (size_t)D * sizeof(int64_t));
        const int8_t *a = t->A_strat + (size_t)k * m;
        const int8_t *b = t->B_strat + (size_t)k * m;
        for (int i = 0; i < m; ++i) {
            int32_t ai = (int32_t)a[i];
            const int32_t *oid_row = t->orbit_id + (size_t)i * m;
            const int8_t *osg_row = t->orbit_sign + (size_t)i * m;
            for (int j = 0; j < m; ++j) {
                int32_t oid = oid_row[j];
                if (oid >= 0) acc[oid] += (int64_t)(ai * (int32_t)b[j] * (int32_t)osg_row[j]);
            }
        }
        double *out = t->out_cols + (size_t)k * D;
        for (int o = 0; o < D; ++o) out[o] = (double)acc[o] * t->inv_sqrt_w[o];
    }
    free(acc);
    return NULL;
}

void project_strategies_batch(
    int K, int m, int D,
    const int32_t *orbit_id, const int8_t *orbit_sign, const double *inv_sqrt_w,
    const int8_t *A_strat, const int8_t *B_strat, double *out_cols, int n_threads
) {
    if (K <= 0) return;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > K) n_threads = K;
    if (n_threads == 1) {
        proj_task_t task = {0, K, m, D, orbit_id, orbit_sign, inv_sqrt_w, A_strat, B_strat, out_cols};
        proj_worker(&task);
        return;
    }
    pthread_t *threads = (pthread_t *)malloc((size_t)n_threads * sizeof(pthread_t));
    proj_task_t *tasks = (proj_task_t *)malloc((size_t)n_threads * sizeof(proj_task_t));
    for (int t = 0; t < n_threads; ++t) {
        tasks[t].k_start = (K * t) / n_threads;
        tasks[t].k_end = (K * (t + 1)) / n_threads;
        tasks[t].m = m; tasks[t].D = D;
        tasks[t].orbit_id = orbit_id; tasks[t].orbit_sign = orbit_sign;
        tasks[t].inv_sqrt_w = inv_sqrt_w;
        tasks[t].A_strat = A_strat; tasks[t].B_strat = B_strat;
        tasks[t].out_cols = out_cols;
        pthread_create(&threads[t], NULL, proj_worker, &tasks[t]);
    }
    for (int t = 0; t < n_threads; ++t) pthread_join(threads[t], NULL);
    free(threads); free(tasks);
}

void expand_dual_to_matrix(
    int m, int D,
    const int32_t *orbit_id, const int8_t *orbit_sign, const double *inv_sqrt_w,
    const double *y_vec, double *Y_out
) {
    double *y_scaled = (double *)malloc((size_t)D * sizeof(double));
    for (int o = 0; o < D; ++o) y_scaled[o] = y_vec[o] * inv_sqrt_w[o];
    size_t N = (size_t)m * (size_t)m;
    for (size_t idx = 0; idx < N; ++idx) {
        int32_t oid = orbit_id[idx];
        Y_out[idx] = (oid >= 0) ? ((double)orbit_sign[idx] * y_scaled[oid]) : 0.0;
    }
    free(y_scaled);
}

static inline double dot_vec(int D, const double *a, const double *b) {
    double s = 0.0;
    for (int i = 0; i < D; ++i) s += a[i] * b[i];
    return s;
}

/* ---- 4. AMX-accelerated Gram-Cached BPCG ---- */
int run_c99_bpcg(
    int m, int D,
    const int32_t *orbit_id, const int8_t *orbit_sign, const double *inv_sqrt_w,
    const double *p_vec, const double *pairs_f,
    double v0, int max_lmo_calls, double target_dist,
    int B_lmo, int n_ils_rounds, int n_threads, int max_act, uint64_t init_seed,
    double *out_w, int8_t *out_a, int8_t *out_b, double *out_x, double *out_dist, int verbose
) {
    double *target = (double *)malloc((size_t)D * sizeof(double));
    double *x = (double *)malloc((size_t)D * sizeof(double));
    double *grad = (double *)malloc((size_t)D * sizeof(double));
    double *neg_grad = (double *)malloc((size_t)D * sizeof(double));
    double *Y = (double *)malloc((size_t)m * (size_t)m * sizeof(double));
    double *C_act = (double *)malloc((size_t)max_act * (size_t)D * sizeof(double));
    double *act_w = (double *)malloc((size_t)max_act * sizeof(double));
    int8_t *act_a = (int8_t *)malloc((size_t)max_act * (size_t)m);
    int8_t *act_b = (int8_t *)malloc((size_t)max_act * (size_t)m);
    double *G_mat = (double *)malloc((size_t)max_act * (size_t)max_act * sizeof(double));
    double *g_tgt = (double *)malloc((size_t)max_act * sizeof(double));
    double *dots = (double *)malloc((size_t)max_act * sizeof(double));
    double lmo_vals[4];
    int8_t *lmo_a = (int8_t *)malloc(4 * (size_t)m);
    int8_t *lmo_b = (int8_t *)malloc(4 * (size_t)m);
    double *lmo_col = (double *)malloc((size_t)D * sizeof(double));

    for (int i = 0; i < D; ++i) target[i] = v0 * p_vec[i];
    double tgt_norm2 = dot_vec(D, target, target);

    expand_dual_to_matrix(m, D, orbit_id, orbit_sign, inv_sqrt_w, target, Y);
    uint64_t rng_seed = init_seed ? init_seed : 987654321ULL;
    lmo_search_blas(m, Y, pairs_f, B_lmo, n_ils_rounds, rng_seed, 0, NULL, 1, lmo_vals, lmo_a, lmo_b);
    project_strategies_batch(1, m, D, orbit_id, orbit_sign, inv_sqrt_w, lmo_a, lmo_b, lmo_col, 1);

    int K_act = 1;
    memcpy(C_act, lmo_col, (size_t)D * sizeof(double));
    memcpy(act_a, lmo_a, (size_t)m);
    memcpy(act_b, lmo_b, (size_t)m);
    act_w[0] = 1.0;
    G_mat[0] = dot_vec(D, lmo_col, lmo_col);
    g_tgt[0] = dot_vec(D, lmo_col, target);
    dots[0] = G_mat[0] - g_tgt[0];
    double dist2 = G_mat[0] - 2.0 * g_tgt[0] + tgt_norm2;
    if (dist2 < 0.0) dist2 = 0.0;
    double Phi = 0.5 * dist2;
    double K_lazy = 1.5;

    long long total_pw = 0;
    int n_lmo = 1, drops = 0;

    for (int outer = 0; outer < max_lmo_calls; ++outer) {
        int pw_this = 0;
        while (pw_this < 25000) {
            if (dist2 <= target_dist * target_dist) break;
            int ai = 0, li = 0;
            double max_d = dots[0], min_d = dots[0];
            for (int k = 1; k < K_act; ++k) {
                double dk = dots[k];
                if (dk > max_d) { max_d = dk; ai = k; }
                if (dk < min_d) { min_d = dk; li = k; }
            }
            double pw_gap = max_d - min_d;
            if (pw_gap < Phi) break;
            const double *Ga = G_mat + (size_t)ai * max_act;
            const double *Gl = G_mat + (size_t)li * max_act;
            double dd = Ga[ai] + Gl[li] - 2.0 * Ga[li];
            double gmax = act_w[ai];
            double gamma = (dd > 1e-30) ? (pw_gap / dd) : 0.0;
            if (gamma > gmax) gamma = gmax;
            if (gamma <= 0.0) { Phi *= 0.5; break; }
            for (int k = 0; k < K_act; ++k) dots[k] -= gamma * (Ga[k] - Gl[k]);
            dist2 -= gamma * (2.0 * pw_gap - gamma * dd);
            if (dist2 < 0.0) dist2 = 0.0;
            act_w[ai] -= gamma; act_w[li] += gamma;
            total_pw++; pw_this++;
            if (act_w[ai] <= 1e-15) {
                K_act--; drops++;
                if (ai < K_act) {
                    memcpy(C_act + (size_t)ai * D, C_act + (size_t)K_act * D, (size_t)D * sizeof(double));
                    memcpy(act_a + (size_t)ai * m, act_a + (size_t)K_act * m, (size_t)m);
                    memcpy(act_b + (size_t)ai * m, act_b + (size_t)K_act * m, (size_t)m);
                    act_w[ai] = act_w[K_act]; g_tgt[ai] = g_tgt[K_act]; dots[ai] = dots[K_act];
                    double g_kk = G_mat[(size_t)K_act * max_act + K_act];
                    for (int k = 0; k < K_act; ++k) {
                        double v = G_mat[(size_t)K_act * max_act + k];
                        G_mat[(size_t)ai * max_act + k] = v;
                        G_mat[(size_t)k * max_act + ai] = v;
                    }
                    G_mat[(size_t)ai * max_act + ai] = g_kk;
                }
            }
        }
        memset(x, 0, (size_t)D * sizeof(double));
        double ws = 0.0;
        for (int k = 0; k < K_act; ++k) ws += act_w[k];
        double inv_ws = 1.0 / ws;
        for (int k = 0; k < K_act; ++k) {
            act_w[k] *= inv_ws;
            double w = act_w[k];
            const double *ck = C_act + (size_t)k * D;
            for (int i = 0; i < D; ++i) x[i] += w * ck[i];
        }
        for (int i = 0; i < D; ++i) grad[i] = x[i] - target[i];
        dist2 = dot_vec(D, grad, grad);
        if (sqrt(dist2) <= target_dist) break;
        if (n_lmo % 25 == 0) {
            for (int k = 0; k < K_act; ++k) dots[k] = dot_vec(D, C_act + (size_t)k * D, grad);
        }
        for (int i = 0; i < D; ++i) neg_grad[i] = -grad[i];
        expand_dual_to_matrix(m, D, orbit_id, orbit_sign, inv_sqrt_w, neg_grad, Y);
        rng_seed += 987654321ULL;
        int cnt = lmo_search_blas(m, Y, pairs_f, B_lmo, n_ils_rounds, rng_seed, 0, NULL, 1, lmo_vals, lmo_a, lmo_b);
        n_lmo++;
        if (cnt <= 0) break;
        project_strategies_batch(1, m, D, orbit_id, orbit_sign, inv_sqrt_w, lmo_a, lmo_b, lmo_col, n_threads);
        double fw_gap = 0.0, dd = 0.0;
        for (int i = 0; i < D; ++i) {
            double di = x[i] - lmo_col[i];
            fw_gap += grad[i] * di; dd += di * di;
        }
        if (fw_gap >= Phi / K_lazy && fw_gap > 1e-15) {
            double gamma = (dd > 1e-30) ? (fw_gap / dd) : 0.0;
            if (gamma > 1.0) gamma = 1.0;
            if (K_act < max_act) {
                int idx = K_act;
                memcpy(C_act + (size_t)idx * D, lmo_col, (size_t)D * sizeof(double));
                memcpy(act_a + (size_t)idx * m, lmo_a, (size_t)m);
                memcpy(act_b + (size_t)idx * m, lmo_b, (size_t)m);
                g_tgt[idx] = dot_vec(D, lmo_col, target);
                for (int k = 0; k < K_act; ++k) {
                    double gv = dot_vec(D, C_act + (size_t)k * D, lmo_col);
                    G_mat[(size_t)idx * max_act + k] = gv;
                    G_mat[(size_t)k * max_act + idx] = gv;
                }
                double g_nn = dot_vec(D, lmo_col, lmo_col);
                G_mat[(size_t)idx * max_act + idx] = g_nn;
                double d_new_old = dot_vec(D, lmo_col, grad);
                for (int k = 0; k < K_act; ++k) {
                    act_w[k] *= (1.0 - gamma);
                    dots[k] = (1.0 - gamma) * dots[k] + gamma * (G_mat[(size_t)k * max_act + idx] - g_tgt[k]);
                }
                act_w[idx] = gamma;
                dots[idx] = (1.0 - gamma) * d_new_old + gamma * (g_nn - g_tgt[idx]);
                dist2 -= gamma * (2.0 * fw_gap - gamma * dd);
                if (dist2 < 0.0) dist2 = 0.0;
                K_act++;
            } else { Phi *= 0.5; }
        } else {
            Phi *= 0.5;
            if (Phi < 1e-16) break;
        }
        if (verbose && (n_lmo % 100 == 0 || n_lmo <= 5)) {
            double dist = sqrt(dist2);
            printf("  [AMX-BPCG v0=%.5f] lmo=%5d pw=%8lld act=%4d drops=%4d dist=%.4e nu2=%.7f Phi=%.2e\n",
                   v0, n_lmo, total_pw, K_act, drops, dist, 1.0 / (1.0 + dist), Phi);
            fflush(stdout);
        }
    }
    memset(x, 0, (size_t)D * sizeof(double));
    double ws = 0.0;
    for (int k = 0; k < K_act; ++k) ws += act_w[k];
    for (int k = 0; k < K_act; ++k) {
        act_w[k] /= ws;
        double w = act_w[k];
        const double *ck = C_act + (size_t)k * D;
        for (int i = 0; i < D; ++i) x[i] += w * ck[i];
    }
    for (int i = 0; i < D; ++i) grad[i] = x[i] - target[i];
    *out_dist = sqrt(dot_vec(D, grad, grad));
    memcpy(out_w, act_w, (size_t)K_act * sizeof(double));
    memcpy(out_a, act_a, (size_t)K_act * (size_t)m);
    memcpy(out_b, act_b, (size_t)K_act * (size_t)m);
    memcpy(out_x, x, (size_t)D * sizeof(double));
    free(target); free(x); free(grad); free(neg_grad); free(Y);
    free(C_act); free(act_w); free(act_a); free(act_b);
    free(G_mat); free(g_tgt); free(dots);
    free(lmo_a); free(lmo_b); free(lmo_col);
    return K_act;
}
