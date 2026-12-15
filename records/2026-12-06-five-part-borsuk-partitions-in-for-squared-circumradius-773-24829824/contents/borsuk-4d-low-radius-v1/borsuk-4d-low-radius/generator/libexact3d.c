/* libexact3d.c — Exact 128-bit integer 3D Phi_k upper-bound & worst-point oracle
 * (used as a cutting-plane oracle by generate_asym_cert.py; zero floats!).
 */
#define main verify_orig_main
#include "verify_3phase_exact.c"
#undef main

typedef struct { Box3 b; i128 ub; } BNode;

static i128 eval_box_phi_ub_lib(Box3 box, bool is_I, const int64_t Qk[4][4], const int64_t bk[4], Box3 *tb_out, bool *feas) {
    EndInfo e = eval_box3(box);
    if (!e.feasible) { *feas = false; return -((i128)1 << 110); }
    *feas = true;
    *tb_out = e.b;
    int64_t ulo[4], uhi[4];
    if (is_I) {
        ulo[0]=e.C0; uhi[0]=e.C1; ulo[1]=e.Z0; uhi[1]=e.Z1;
        ulo[2]=e.D0; uhi[2]=e.D1; ulo[3]=e.F0; uhi[3]=e.F1;
    } else {
        ulo[0]=(int64_t)div_floor(-2*(i128)e.C1*TS_TRIG + S5_LO*(i128)e.Z0, 3*TS_TRIG);
        uhi[0]=(int64_t)div_ceil (-2*(i128)e.C0*TS_TRIG + S5_HI*(i128)e.Z1, 3*TS_TRIG);
        ulo[1]=(int64_t)div_floor(S5_LO*(i128)e.C0 + 2*(i128)e.Z0*TS_TRIG, 3*TS_TRIG);
        uhi[1]=(int64_t)div_ceil (S5_HI*(i128)e.C1 + 2*(i128)e.Z1*TS_TRIG, 3*TS_TRIG);
        ulo[2]=-e.F1; uhi[2]=-e.F0; ulo[3]=-e.D1; uhi[3]=-e.D0;
    }
    int64_t u0[4], hu[4];
    for (int i = 0; i < 4; i++) {
        u0[i] = (int64_t)div_floor((i128)ulo[i] + (i128)uhi[i], 2);
        hu[i] = (int64_t)imax((i128)uhi[i] - (i128)u0[i], (i128)u0[i] - (i128)ulo[i]);
    }
    i128 Qu0[4];
    for (int i = 0; i < 4; i++) {
        i128 s = 0;
        for (int j = 0; j < 4; j++) s += (i128)Qk[i][j] * (i128)u0[j];
        Qu0[i] = s;
    }
    i128 a0_sum = 0, b0_sum = 0;
    for (int i = 0; i < 4; i++) {
        a0_sum += (i128)u0[i] * Qu0[i];
        b0_sum += 2 * (i128)bk[i] * (i128)u0[i];
    }
    i128 a0_hi    = div_ceil(a0_sum, (D_CERT * U2) / S_Q);
    i128 beta0_hi = div_ceil(b0_sum, (D_CERT * (i128)U) / S_Q);
    i128 t0 = e.t_lo, t1 = R_SQRT_UP;
    i128 p0 = a0_hi * t0 * t0 + beta0_hi * t0 * (i128)U;
    i128 p1 = a0_hi * t1 * t1 + beta0_hi * t1 * (i128)U;
    i128 pmax = imax(p0, p1);
    if (a0_hi < 0) {
        i128 ma = -a0_hi;
        if (2 * ma * t0 < beta0_hi * (i128)U && beta0_hi * (i128)U < 2 * ma * t1) {
            i128 pv = div_ceil(beta0_hi * beta0_hi, 4 * ma) * U2;
            if (pv > pmax) pmax = pv;
        }
    }
    i128 lin_sum = 0;
    for (int i = 0; i < 4; i++) {
        i128 g_lo  = t0 * Qu0[i] + (i128)bk[i] * U2;
        i128 g_hi  = t1 * Qu0[i] + (i128)bk[i] * U2;
        i128 g_abs = imax(i128abs(g_lo), i128abs(g_hi));
        i128 g_s   = div_ceil(g_abs, (D_CERT * U2) / S_Q);
        lin_sum += g_s * (i128)hu[i];
    }
    i128 lin_term = 2 * t1 * lin_sum;
    i128 q_err = 0;
    for (int i = 0; i < 4; i++) {
        if (Qk[i][i] > 0) q_err += (i128)Qk[i][i] * (i128)hu[i] * (i128)hu[i];
        for (int j = i + 1; j < 4; j++) {
            q_err += 2 * i128abs((i128)Qk[i][j]) * (i128)hu[i] * (i128)hu[j];
        }
    }
    i128 q_s = div_ceil(q_err, (D_CERT * U2) / S_Q);
    i128 quad_term = q_s * t1 * t1;
    return pmax + lin_term + quad_term;
}

#define HEAP_CAP 65536
static BNode heap_arr[HEAP_CAP];
static int heap_n = 0;
static void heap_push(BNode nd) {
    if (heap_n >= HEAP_CAP - 1) return;
    int i = heap_n++;
    heap_arr[i] = nd;
    while (i > 0) {
        int p = (i - 1) / 2;
        if (heap_arr[p].ub >= heap_arr[i].ub) break;
        BNode tmp = heap_arr[p]; heap_arr[p] = heap_arr[i]; heap_arr[i] = tmp;
        i = p;
    }
}
static BNode heap_pop(void) {
    BNode top = heap_arr[0];
    heap_arr[0] = heap_arr[--heap_n];
    int i = 0;
    for (;;) {
        int l = 2*i+1, r = 2*i+2, b = i;
        if (l < heap_n && heap_arr[l].ub > heap_arr[b].ub) b = l;
        if (r < heap_n && heap_arr[r].ub > heap_arr[b].ub) b = r;
        if (b == i) break;
        BNode tmp = heap_arr[b]; heap_arr[b] = heap_arr[i]; heap_arr[i] = tmp;
        i = b;
    }
    return top;
}

void exact3d_init(int64_t r_n, int64_t r_d, int64_t h0_n, int64_t beta_n, int64_t del_n,
                  int64_t a2_n, int64_t b_n, int64_t q_a) {
    R_NUM=r_n; R_DEN=r_d; H0_NUM=h0_n; BETA_NUM=beta_n; DELTA_NUM=del_n;
    A2_NUM=a2_n; B_NUM=b_n; Q_ANG=q_a;
    verify_constants();
}

int64_t exact3d_max(int64_t s0, int64_t s1, int64_t d0, int64_t d1, int64_t f0, int64_t f1,
                    int is_I, const int64_t *Q_flat, const int64_t *b_flat, int max_iters,
                    int64_t *worst_sdf_out) {
    int64_t Qk[4][4], bk[4];
    for (int i = 0; i < 4; i++) {
        bk[i] = b_flat[i];
        for (int j = 0; j < 4; j++) Qk[i][j] = Q_flat[4*i + j];
    }
    Box3 box = {s0, s1, d0, d1, f0, f1};
    heap_n = 0;
    Box3 tb; bool feas;
    i128 ub = eval_box_phi_ub_lib(box, is_I != 0, Qk, bk, &tb, &feas);
    if (!feas) return -99999999999LL;
    heap_push((BNode){tb, ub});
    for (int it = 0; it < max_iters && heap_n > 0; it++) {
        BNode top = heap_pop();
        if (top.b.s1 - top.b.s0 <= 2 && top.b.d1 - top.b.d0 <= 2 && top.b.f1 - top.b.f0 <= 2) {
            heap_push(top); break;
        }
        Box3 c1, c2; split_box3(top.b, &c1, &c2);
        Box3 tb1, tb2; bool f1, f2;
        i128 u1 = eval_box_phi_ub_lib(c1, is_I != 0, Qk, bk, &tb1, &f1);
        i128 u2 = eval_box_phi_ub_lib(c2, is_I != 0, Qk, bk, &tb2, &f2);
        if (f1) heap_push((BNode){tb1, u1});
        if (f2) heap_push((BNode){tb2, u2});
    }
    if (heap_n == 0) return -99999999999LL;
    Box3 wb = heap_arr[0].b;
    worst_sdf_out[0] = (wb.s0 + wb.s1) / 2;
    worst_sdf_out[1] = (wb.d0 + wb.d1) / 2;
    worst_sdf_out[2] = (wb.f0 + wb.f1) / 2;
    i128 scale = (S_Q / D_CERT) * U2;
    return (int64_t)div_ceil(heap_arr[0].ub, scale);
}
