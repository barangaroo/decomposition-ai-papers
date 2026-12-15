"""Recompute every p-valued comparison in phase2/PHASE2_REPORT.md on seeds 0-4 and held-out seeds 5-9.

Usage:
    python compare_heldout_p2.py <p2_seeds_0_4> <p2_seeds_5_9> <out.json> \
        [--p1-base ROOT] [--p1-heldout ROOT/heldout_seeds_5_9]

<p2_*> are Phase 2 roots (the directory holding stream2_spectral_operator/, stream3_morpho_plasticity/,
stream4_recursive_topo/). --p1-* are Part I roots holding harness/baseline_5seed_and_fno.json
(defaults: parent of <p2_seeds_0_4>, and <that parent>/heldout_seeds_5_9).

Statistics follow heldout_seeds_5_9/compare_heldout.py and the paper (Section 4 preamble): sample sd (ddof=1),
two-sided Welch t (p_W, scipy ttest_ind equal_var=False) and two-sided Mann-Whitney U (p_U, scipy default method).
Per-seed (or per-episode) values are read from the stored records; seeds are never hard-coded, so the same
mapping works on a tree written with seeds 5-9.

For seed set 0-4 the script also checks recomputed means / differences / p-values against the numbers printed
in PHASE2_REPORT.md (to the printed precision) and reports any mismatch.
"""
import argparse, json, math, statistics as st, sys, warnings
from pathlib import Path
from scipy import stats
warnings.filterwarnings("ignore", message="Precision loss occurred")

# --------------------------------------------------------------------------------------------- file layout
F_PER = "stream2_spectral_operator/round2_cross_pollination/r2_b1_period_p_resonance.json"
F_H1 = "stream4_recursive_topo/round2_cross_pollination/hybrid1_h4_nyquist_results.json"
F_H1C = "stream4_recursive_topo/round2_cross_pollination/hybrid1c_curriculum_cure_results.json"
F_GSF = "stream2_spectral_operator/h_spec2_results.json"
F_R2C = "stream3_morpho_plasticity/round2_cross_pollination/results/r2_hybrid_c_results.json"
F_B2 = "stream2_spectral_operator/round2_cross_pollination/r2_b2_2unitary_pc.json"
F_H3 = "stream4_recursive_topo/round2_cross_pollination/hybrid3_stasheff_s4_s5_results.json"
F_P1 = "harness/baseline_5seed_and_fno.json"   # relative to a Part I root

_cache = {}
def J(root, rel):
    p = Path(root) / rel
    if p not in _cache:
        if not p.exists():
            raise FileNotFoundError(str(p))
        _cache[p] = json.load(open(p))
    return _cache[p]

# Each getter returns a "sample": {"vals": [...], "ids": [...] or None, "src": relpath, "kind": "per_seed"|"per_episode"}
# or, for summary-statistics-only groups, {"summary": (mean, sd, n), ...}.
def S(vals, ids, src, kind="per_seed"):
    return {"vals": [float(v) for v in vals], "ids": ids, "src": src, "kind": kind}

def g_period(period, treat, metric):
    def f(R):
        rows = J(R["p2"], F_PER)["resonance_matrix_runs"][f"period_{period}"][treat]
        return S([r["metrics"][metric] for r in rows], [r["seed"] for r in rows], F_PER)
    return f

def g_h1(cfg, L):
    def f(R):
        rows = J(R["p2"], F_H1)["records"][cfg]
        return S([r["eval"][L] for r in rows], [r["seed"] for r in rows], F_H1)
    return f

def g_h1c(cfg, L):
    def f(R):
        rows = J(R["p2"], F_H1C)["configs"][cfg]
        return S([r["eval"][L] for r in rows], [r["seed"] for r in rows], F_H1C)
    return f

def g_gsf(task, method, metric):
    def f(R):
        rows = [r for r in J(R["p2"], F_GSF)["records"] if r["task"] == task and r["method"] == method]
        rows.sort(key=lambda r: r["seed"])
        return S([r["metrics"][metric] for r in rows], [r["seed"] for r in rows], F_GSF)
    return f

def g_gsf_pend_matched(method, metric):
    """GSF-v2 Pendulum returns evaluated on the same initial states as Part I (eval seed 100).
    Seeds 0-4 were evaluated with seed 100 already; the held-out reruns used seed 4100, so for them we read
    pendulum_gsf_eval100.json (retrained policies, seed-4100 returns asserted equal to the stored ones)."""
    def f(R):
        p = Path(R["p2"]) / "pendulum_gsf_eval100.json"
        if p.exists():
            d = json.loads(p.read_text())
            return S(d["gsf_k1_4b_eval100"], [r["seed"] for r in d["rows"]], "pendulum_gsf_eval100.json")
        out = g_gsf("ctrl_pendulum", method, metric)(R)
        assert all(int(i) <= 4 for i in out["ids"]), "held-out Pendulum rows need pendulum_gsf_eval100.json (matched start states)"
        return out
    return f

def g_p1(task, method, metric):
    def f(R):
        rows = [r for r in J(R["p1"], F_P1)["all_5seed_records"] if r["task"] == task and r["method"] == method]
        rows.sort(key=lambda r: r["seed"])
        return S([r["metrics"][metric] for r in rows], [r["seed"] for r in rows], "PartI:" + F_P1)
    return f

def g_r2c_pend(cfg, metric):
    def f(R):
        rows = J(R["p2"], F_R2C)["r2_c1_pendulum_5seed"]["configs"][cfg]["seeds"]
        return S([r[metric] for r in rows], [r["seed"] for r in rows], F_R2C)
    return f

def g_r2c_vis(ds, cfg, metric):
    def f(R):
        rows = J(R["p2"], F_R2C)["r2_c2_vision_5seed"]["datasets"][ds][cfg]["seeds"]
        return S([r[metric] for r in rows], [r["seed"] for r in rows], F_R2C)
    return f

def g_r2c_plast(ds, cfg):
    def f(R):
        blk = J(R["p2"], F_R2C)["r2_c3_plasticity_5ep"]
        return S(blk["datasets"][ds][cfg]["episode_accs"], None, F_R2C, "per_episode (angles %s)" % blk.get("episodes"))
    return f

def g_b2_vis(ds, fam):
    def f(R):
        eps = J(R["p2"], F_B2)["part2_vision_5seed"][ds]["pc_families"][fam]["episodes"]
        return S([e["test_acc"] for e in eps], None, F_B2, "per_episode")
    return f

def g_b2_reg(reg, fam):
    def f(R):
        v = J(R["p2"], F_B2)["part3_regression_5seed"][reg]["pc_families"][fam]["per_ep_r2"]
        return S(v, None, F_B2, "per_episode")
    return f

def g_s5(cfg, frac):
    def f(R):
        v = J(R["p2"], F_H3)["part3b_group_s5_nonsolvable"]["matrix_operads"][cfg]["by_frac"][frac]["raw_seed_unseen"]
        return S(v, None, F_H3)
    return f

def g_dyck(regime, metric):
    def f(R):
        rows = J(R["p2"], F_H3)["part3c_dyck1_bicyclic_stasheff"]["regimes"][regime]["seeds"]
        return S([r[metric] for r in rows], [r["seed"] for r in rows], F_H3)
    return f

def g_s4_summary(which):
    # per-seed values are NOT stored for part 3A (only n/mean/std); Welch is recomputed from summary stats.
    def f(R):
        a = J(R["p2"], F_H3)["part3a_group_s4_pareto"]
        s = (a["mlp_baseline_5seed"]["unseen_acc"] if which == "mlp"
             else a["matrix_operad_by_k"]["k4"]["pareto_quantization"]["qmax_7"]["unseen_acc"])
        return {"summary": (s["mean"], s["std"], s["n"]), "ids": None, "src": F_H3, "kind": "summary_only"}
    return f

# --------------------------------------------------------------------------------------------- comparisons
# paper: dict of printed values for the self-check on seeds 0-4.
#   "A","B": printed means; "diff": printed A-B; "W"/"U": printed p (string; may start with <=, >=, <).
#   "scale": factor applied to recomputed means/diffs before comparing (100 for accuracy in % / pp).
# tests: tests the paper reports, primary (used for the verdict) first.
# claim: direction claimed in the paper, in terms of A - B on the metric ("A>B", "A<B", or "n.s.").
C = []
def add(cid, desc, line, metric, A, B, ga, gb, tests, claim, paper, hib=True, n=5):
    C.append(dict(id=cid, desc=desc, line=line, metric=metric, A=A, B=B, ga=ga, gb=gb, tests=tests,
                  claim=claim, paper=paper, higher_is_better=hib, n_expected=n))

# --- Period-p RoPE resonance (r2_b1) -------------------------------------------------------------------
res = {2: "w_2pi_2_pi", 3: "w_2pi_3", 4: "w_2pi_4_pi2"}
m16 = {2: ("+19.65", "0.0039", "91.29"), 3: ("+38.71", "0.0018", "88.63"), 4: ("+29.88", "0.0248", "73.63")}
for p in (2, 3, 4):
    d, pw, ma = m16[p]
    add(f"period{p}_m16_resonant_vs_std", f"Period-{p}: resonant omega_7=2pi/{p} vs StdRoPE at m=16 (2x length)",
        "14,143,210", "ood_m16_tok_acc", res[p], "StdRoPE", g_period(p, res[p], "ood_m16_tok_acc"),
        g_period(p, "StdRoPE", "ood_m16_tok_acc"), ["W"], "A>B", dict(A=ma, diff=d, W=pw, scale=100))
m32 = {2: ("+15.98", "34.26"), 3: ("+19.49", "34.57"), 4: ("+13.75", "25.59")}
for p in (2, 3, 4):
    d, ma = m32[p]
    add(f"period{p}_m32_resonant_vs_std", f"Period-{p}: resonant omega_7=2pi/{p} vs StdRoPE at m=32 (4x length)",
        "210", "ood_m32_tok_acc", res[p], "StdRoPE", g_period(p, res[p], "ood_m32_tok_acc"),
        g_period(p, "StdRoPE", "ood_m32_tok_acc"), ["W"], "A>B", dict(A=ma, diff=d, W="<=0.047", scale=100))
add("period4_id_subharmonic_pi_vs_std", "Period-4: sub-harmonic omega=pi vs StdRoPE, ID accuracy (collapse)",
    "14,145,307", "id_tok_acc", "w_2pi_2_pi", "StdRoPE", g_period(4, "w_2pi_2_pi", "id_tok_acc"),
    g_period(4, "StdRoPE", "id_tok_acc"), ["W", "U"], "A<B",
    dict(A="11.52", B="76.17", diff="-64.65", W="0.00462", U="0.00794", scale=100))
add("period2_m32_pi2_vs_pi", "Period-2 at m=32: off-diagonal omega=pi/2 vs resonant omega=pi",
    "145", "ood_m32_tok_acc", "w_2pi_4_pi2", "w_2pi_2_pi", g_period(2, "w_2pi_4_pi2", "ood_m32_tok_acc"),
    g_period(2, "w_2pi_2_pi", "ood_m32_tok_acc"), ["W", "U"], "n.s. (A>B)",
    dict(A="45.20", B="34.26", diff="+10.94", W="0.1094", U="0.1508", scale=100))

# --- H4 Nyquist curriculum cure (hybrid1c vs hybrid1) ---------------------------------------------------
CUR2, CUR1 = "H4_Q4_ord2_NyquistPi_Curr_s2500", "H4_Q4_ord1_NyquistPi_Curr_s2500"
for L, d, ma in (("L64", "+15.74", "76.95"), ("L128", "+15.70", "55.47"), ("L256", "+15.66", "35.82")):
    add(f"h4ord2curr_vs_h4ord2std_{L}", f"H4_Q4_ord2_NyquistPi_Curr vs H4_Q4_ord2_StdRoPE (s2500), {L}", "208",
        f"{L}_acc", CUR2, "H4_Q4_ord2_StdRoPE_s2500", g_h1c(CUR2, L), g_h1("H4_Q4_ord2_StdRoPE_s2500", L),
        ["W"], "A>B", dict(A=ma, diff=d, W="<=0.0035", scale=100))
for L, d, pw in (("L64", "+46.76", "<=1.68e-4"), ("L128", "+48.67", "<=1.68e-4"), ("L256", "+32.81", "1.68e-4")):
    add(f"h4ord2curr_vs_densenyq_{L}", f"H4_Q4_ord2_NyquistPi_Curr vs Dense_tf64_NyquistPi (s2500), {L}",
        "14,147,208", f"{L}_acc", CUR2, "Dense_tf64_NyquistPi_s2500", g_h1c(CUR2, L),
        g_h1("Dense_tf64_NyquistPi_s2500", L), ["W"], "A>B", dict(diff=d, W=pw, scale=100))
for L, d in (("L16", "+8.01"), ("L32", None), ("L64", None), ("L128", "+19.37"), ("L256", None)):
    pp = dict(W="<=0.0209", scale=100)
    if d: pp["diff"] = d
    add(f"h4ord1curr_vs_h4ord1std_{L}", f"H4_Q4_ord1_NyquistPi_Curr vs H4_Q4_ord1_StdRoPE (s2500), {L}", "209",
        f"{L}_acc", CUR1, "H4_Q4_ord1_StdRoPE_s2500", g_h1c(CUR1, L), g_h1("H4_Q4_ord1_StdRoPE_s2500", L),
        ["W"], "A>B", pp)
for L, d, t, pv in (("L16", "-6.33", "U", "0.0079"), ("L64", "-9.65", "W", "0.055"), ("L128", "-8.40", "W", "0.0353")):
    add(f"h4ord2std_noB6_vs_B6_{L}", f"B6 ablation inside H4_Q4_ord2_StdRoPE (s2500): NoB6 vs with B6, {L}", "131",
        f"{L}_acc", "H4_Q4_ord2_NoB6_StdRoPE_s2500", "H4_Q4_ord2_StdRoPE_s2500",
        g_h1("H4_Q4_ord2_NoB6_StdRoPE_s2500", L), g_h1("H4_Q4_ord2_StdRoPE_s2500", L), [t], "A<B",
        {"diff": d, t: pv, "scale": 100})

# --- GSF-v2 (h_spec2) vs Part I baselines and K2 vs K1 --------------------------------------------------
add("gsf_pend_K1_4b_vs_B1_tiny8", "Pendulum GSFv2_K1_d128_4b vs Part I B1_mlp_tiny8_4bit (Part I start states)", "212", "id_return",
    "GSFv2_K1_pendulum_d128_4b", "B1_mlp_tiny8_4bit", g_gsf_pend_matched("GSFv2_K1_pendulum_d128_4b", "id_return"),
    g_p1("ctrl_pendulum", "B1_mlp_tiny8_4bit", "id_return"), ["W", "U"], "n.s.",
    dict(A="-289.84", B="-300.44", W="0.814", U="0.151", scale=1))
add("gsf_burgers_K1_vs_fno_hf", "Burgers GSFv2_K1_d160_4b vs Part I B2_fno1d_w8_m6_L2_4bit, high-freq OOD", "213",
    "ood_highfreq_rel_l2", "GSFv2_K1_burgers_d160_4b", "B2_fno1d_w8_m6_L2_4bit",
    g_gsf("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b", "ood_highfreq_rel_l2"),
    g_p1("pde_burgers_1d", "B2_fno1d_w8_m6_L2_4bit", "ood_highfreq_rel_l2"), ["W"], "A<B",
    dict(A="0.6912", B="1.304", W="0.0154", scale=1), hib=False)
add("gsf_burgers_K1_vs_fno_r128", "Burgers GSFv2_K1_d160_4b vs Part I B2_fno1d_w8_m6_L2_4bit, res-128 OOD", "213",
    "ood_res128_rel_l2", "GSFv2_K1_burgers_d160_4b", "B2_fno1d_w8_m6_L2_4bit",
    g_gsf("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b", "ood_res128_rel_l2"),
    g_p1("pde_burgers_1d", "B2_fno1d_w8_m6_L2_4bit", "ood_res128_rel_l2"), ["W"], "n.s.",
    dict(A="0.0713", W="0.139", scale=1), hib=False)
add("gsf_mnist_K1_vs_sublora_id", "MNIST GSFv2_K1_cnns_d512_3b vs Part I PRNG B5_sublora_d768_4bit, ID", "216",
    "id_acc", "GSFv2_K1_mnist_cnns_d512_3b", "B5_sublora_d768_4bit",
    g_gsf("mnist", "GSFv2_K1_mnist_cnns_d512_3b", "id_acc"), g_p1("mnist", "B5_sublora_d768_4bit", "id_acc"),
    ["W"], "A>B", dict(A="89.38", B="87.79", W="0.0244", scale=100))
add("gsf_mnist_K2_vs_K1_id", "MNIST GSFv2 K2 vs K1 (cnns_d512_3b), ID", "216,311", "id_acc",
    "GSFv2_K2_mnist_cnns_d512_3b", "GSFv2_K1_mnist_cnns_d512_3b",
    g_gsf("mnist", "GSFv2_K2_mnist_cnns_d512_3b", "id_acc"), g_gsf("mnist", "GSFv2_K1_mnist_cnns_d512_3b", "id_acc"),
    ["W"], "A>B", dict(A="91.00", B="89.38", diff="+1.62", W="0.0227", scale=100))
add("gsf_burgers_K2_vs_K1_r256", "Burgers GSFv2 K2 vs K1 (d160_4b), mean rel. L2 error at res 256", "311",
    "ood_res256_rel_l2", "GSFv2_K2_burgers_d160_4b", "GSFv2_K1_burgers_d160_4b",
    g_gsf("pde_burgers_1d", "GSFv2_K2_burgers_d160_4b", "ood_res256_rel_l2"),
    g_gsf("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b", "ood_res256_rel_l2"), ["W"], "n.s.",
    dict(B="0.0730", W="0.695", scale=1), hib=False)

# --- SC-MIO R2 (r2_hybrid_c) ----------------------------------------------------------------------------
SC5, DY, DK = "SCMIO_R2_B5_4b_LaplaceRANS", "Dyadic2S_Bi3_Bq2_B6_4b", "Disk_Bi5_B6_4b"
add("scmio_pend_B5_vs_gsfK1", "Pendulum SCMIO_R2_B5_4b (H=512 return) vs GSFv2_K1_d128_4b", "211", "id_return",
    SC5, "GSFv2_K1_pendulum_d128_4b", g_r2c_pend(SC5, "H512_id"),
    g_gsf("ctrl_pendulum", "GSFv2_K1_pendulum_d128_4b", "id_return"), ["U"], "A>B",
    dict(A="-265.02", B="-289.84", U="0.0079", scale=1))
add("scmio_mnist_dyadic_vs_B1cnn_id", "MNIST Dyadic2S_B6_4b (H=512) vs Part I B1_cnn2d_s_p50_4bit, ID", "214",
    "id_acc", DY, "B1_cnn2d_s_p50_4bit", g_r2c_vis("mnist", DY, "H512_id"),
    g_p1("mnist", "B1_cnn2d_s_p50_4bit", "id_acc"), ["W"], "n.s.",
    dict(A="91.80", B="91.76", W="0.957", scale=100))
add("scmio_mnist_dyadic_vs_disk_ood", "MNIST Dyadic2S_B6_4b vs Disk_Bi5_B6_4b (81 modes), OOD", "16,214,278",
    "ood_acc", DY, DK, g_r2c_vis("mnist", DY, "H512_ood"), g_r2c_vis("mnist", DK, "H512_ood"), ["W"], "A>B",
    dict(A="75.18", diff="+0.86", W="0.0235", scale=100))
add("scmio_mnist_dyadic_vs_sublora_id", "MNIST Dyadic2S_B6_4b vs Part I PRNG B5_sublora_d768_4bit, ID", "214",
    "id_acc", DY, "B5_sublora_d768_4bit", g_r2c_vis("mnist", DY, "H512_id"),
    g_p1("mnist", "B5_sublora_d768_4bit", "id_acc"), ["W"], "A>B", dict(diff="+4.01", W="<1e-4", scale=100))
add("scmio_mnist_dyadic_vs_sublora_ood", "MNIST Dyadic2S_B6_4b vs Part I PRNG B5_sublora_d768_4bit, OOD", "214",
    "ood_acc", DY, "B5_sublora_d768_4bit", g_r2c_vis("mnist", DY, "H512_ood"),
    g_p1("mnist", "B5_sublora_d768_4bit", "ood_mean_acc"), ["W"], "A>B", dict(diff="+6.38", W="<1e-4", scale=100))
add("scmio_fmnist_disk_vs_B1cnn_id", "FMNIST Disk_Bi5_B6_4b vs Part I B1_cnn2d_s_p50_4bit, ID", "215", "id_acc",
    DK, "B1_cnn2d_s_p50_4bit", g_r2c_vis("fmnist", DK, "H512_id"),
    g_p1("fashion_mnist", "B1_cnn2d_s_p50_4bit", "id_acc"), ["W"], "A>B",
    dict(A="80.74", diff="+6.08", W="<=0.0044", scale=100))
add("scmio_fmnist_dyadic_vs_B1cnn_id", "FMNIST Dyadic2S_B6_4b vs Part I B1_cnn2d_s_p50_4bit, ID", "215", "id_acc",
    DY, "B1_cnn2d_s_p50_4bit", g_r2c_vis("fmnist", DY, "H512_id"),
    g_p1("fashion_mnist", "B1_cnn2d_s_p50_4bit", "id_acc"), ["W"], "A>B",
    dict(A="80.22", diff="+5.56", W="<=0.0044", scale=100))
add("scmio_fmnist_dyadic_vs_disk_ood", "FMNIST Dyadic2S_B6_4b vs Disk_Bi5_B6_4b (81 modes), OOD", "16,215,278",
    "ood_acc", DY, DK, g_r2c_vis("fmnist", DY, "H512_ood"), g_r2c_vis("fmnist", DK, "H512_ood"), ["W", "U"], "A>B",
    dict(A="67.91", B="66.26", diff="+1.65", W="0.0327", U="0.0317", scale=100))

# --- Zero-backprop PC plasticity, 5 episodes (r2_hybrid_c r2_c3) ----------------------------------------
P3 = "P3_PC_Morph_OrthGabor"
for ds, dsl, a_m in (("mnist", "MNIST", "94.29"), ("fashion_mnist", "FMNIST", "84.19")):
    for comp, cname, dd, pw in (("P2_FastWeight_Delta_Morph", "readoutonly", {"mnist": "+3.94", "fashion_mnist": "+3.42"}, "<=1.2e-6"),
                                ("P3_PC_Ablat_SmoothSeed", "smoothseed", {"mnist": "+3.23", "fashion_mnist": "+8.65"}, "<=2.4e-6"),
                                ("P3_PC_Ablat_RandomSeed", "randomseed", {"mnist": "+0.43", "fashion_mnist": "+0.65"}, "<=0.0042")):
        add(f"pc_{dsl.lower()}_P3_vs_{cname}", f"{dsl} rot+perm episodes: {P3} vs {comp}", "225", "test_acc",
            P3, comp, g_r2c_plast(ds, P3), g_r2c_plast(ds, comp), ["W"], "A>B",
            dict(A=a_m, diff=dd[ds], W=pw, scale=100,
                 note="paper bound taken from p_welch stored rounded to 6 decimals in r2_hybrid_c_results.json"))

# --- 2-unitary PC seeding (r2_b2), vision episodes and regression ---------------------------------------
for ds, dsl, a_m, d_s in (("mnist", "MNIST", "93.73", "+2.30"), ("fashion_mnist", "FMNIST", "83.61", "+7.76")):
    add(f"pc2u_{dsl.lower()}_cauchy_vs_smooth", f"{dsl} PC episodes: Cauchy_W2m_Full vs RegimeI_Smooth", "226",
        "test_acc", "Cauchy_W2m_Full", "RegimeI_Smooth", g_b2_vis(ds, "Cauchy_W2m_Full"), g_b2_vis(ds, "RegimeI_Smooth"),
        ["W"], "A>B", dict(A=a_m, diff=d_s, W="<=0.00017", scale=100))
    for fam in ("Walsh_H_Full", "DCT_Orth_Full", "Random_Gaussian"):
        add(f"pc2u_{dsl.lower()}_cauchy_vs_{fam}", f"{dsl} PC episodes: Cauchy_W2m_Full vs {fam} (tie claim)",
            "226,289,315", "test_acc", "Cauchy_W2m_Full", fam, g_b2_vis(ds, "Cauchy_W2m_Full"), g_b2_vis(ds, fam),
            ["W"], "n.s.", dict(W=">=0.11", scale=100))
add("reg4d_cauchy_vs_gaussian", "4D regression episodes: Cauchy_W2m_Full vs Random_Gaussian (R^2)", "227,310", "r2",
    "Cauchy_W2m_Full", "Random_Gaussian", g_b2_reg("reg_4d", "Cauchy_W2m_Full"), g_b2_reg("reg_4d", "Random_Gaussian"),
    ["W"], "n.s. (A<B)", dict(A="0.2835", B="0.5874", W="0.083", scale=1,
                      note="paper rounds the stored 5-decimal summary mean 0.28355; per-episode mean is 0.283548"))
add("reg16d_cauchy_vs_gaussian", "16D regression episodes: Cauchy_W2m_Full vs Random_Gaussian (R^2)", "227,310", "r2",
    "Cauchy_W2m_Full", "Random_Gaussian", g_b2_reg("reg_16d", "Cauchy_W2m_Full"), g_b2_reg("reg_16d", "Random_Gaussian"),
    ["W"], "n.s. (A>B)", dict(A="0.2937", B="0.2799", W="0.805", scale=1))
add("reg16d_cauchy_vs_smooth", "16D regression episodes: Cauchy_W2m_Full vs RegimeI_Smooth (R^2)", "227", "r2",
    "Cauchy_W2m_Full", "RegimeI_Smooth", g_b2_reg("reg_16d", "Cauchy_W2m_Full"), g_b2_reg("reg_16d", "RegimeI_Smooth"),
    ["W", "U"], "A>B", dict(A="0.2937", B="0.0534", W="0.00138", U="0.00794", scale=1))

# --- Matrix operads S4 / S5 and Dyck-1 Stasheff (hybrid3) ------------------------------------------------
add("s4_k4q7_vs_mlp", "group_s4 OrthoOperad k=4 qmax=7 vs unstructured MLP, unseen accuracy (summary-stat Welch)",
    "217", "unseen_acc", "k4_qmax7", "MLP_unstructured", g_s4_summary("k4q7"), g_s4_summary("mlp"), ["W"], "A>B",
    dict(A="99.31", B="0.00", W="2.76e-9", scale=100))
add("s5_k4_vs_k3_frac50", "group_s5 OrthoOperad k=4 vs k=3 at 50% train, unseen accuracy", "15,171,218",
    "unseen_acc", "k4_ortho", "k3_ortho", g_s5("k4_ortho", "frac_0.5"), g_s5("k3_ortho", "frac_0.5"), ["U", "W"],
    "A>B", dict(A="100.00", B="67.28", U="0.0097", W="0.0319", scale=100))
add("s5_k4_ortho_vs_noortho_frac10", "group_s5 k=4 ortho vs no_ortho at 10% train, unseen accuracy", "172,218",
    "unseen_acc", "k4_ortho", "k4_no_ortho", g_s5("k4_ortho", "frac_0.1"), g_s5("k4_no_ortho", "frac_0.1"), ["U"],
    "A>B", dict(A="99.46", B="83.37", diff="+16.09", U="0.00794", scale=100))
add("s5_k4_vs_k5_frac075", "group_s5 k=4 vs k=5 at 7.5% train, unseen accuracy", "172", "unseen_acc",
    "k4_ortho", "k5_ortho", g_s5("k4_ortho", "frac_0.075"), g_s5("k5_ortho", "frac_0.075"), ["U"], "n.s. (A>B)",
    dict(A="95.86", B="81.34", U="0.0556", scale=100))
DS, D0 = "stasheff_2.0_nowarmup_trap", "no_stasheff_matched"
for mk, d, pw in (("L32_bal", "+22.11", "<=0.0366"), ("L64_bal", "+30.12", "<=0.0366"), ("L128_bal", None, "<=0.0366"),
                  ("L16_lf", "+38.59", "0.0109"), ("L16_rf", "+40.78", "0.0075")):
    pp = dict(W=pw, scale=100)
    if d: pp["diff"] = d
    add(f"dyck_stasheff2_vs_lam0_{mk}", f"Dyck-1 Stasheff lam=2.0 vs lam=0, {mk}", "174,219", mk, DS, D0,
        g_dyck(DS, mk), g_dyck(D0, mk), ["W"], "A>B", pp)

NOT_RECOMPUTABLE = [
    {"id": "sheaf_W22_vs_haar_stalk_entropy", "line": "15,153",
     "desc": "1-hop stalk entropy 2.0000 b (all 102 W_{2,2}) vs Haar O(16) 1.2530 b, p_U < 10^-300",
     "reason": "One side is deterministic (all 1,632 W_{2,2} values = 2.0 exactly, by theorem); the 1,600 Haar "
               "per-sample entropies are not stored (hybrid2_2unitary_sheaf_results.json keeps only n/mean/std/min/max "
               "and the MWU p rounded to 0.0), so p_U cannot be recomputed. Excluded per task rules."},
]

# --------------------------------------------------------------------------------------------- statistics
def pvals(a, b):
    out = {}
    if "summary" in a or "summary" in b:
        ma, sa, na = a["summary"] if "summary" in a else (st.mean(a["vals"]), st.stdev(a["vals"]), len(a["vals"]))
        mb, sb, nb = b["summary"] if "summary" in b else (st.mean(b["vals"]), st.stdev(b["vals"]), len(b["vals"]))
        out["W"] = float(stats.ttest_ind_from_stats(ma, sa, na, mb, sb, nb, equal_var=False).pvalue)
        out["U"] = None
        return out, (ma, sa, na), (mb, sb, nb)
    x, y = a["vals"], b["vals"]
    out["W"] = float(stats.ttest_ind(x, y, equal_var=False).pvalue)
    try:
        out["U"] = float(stats.mannwhitneyu(x, y, alternative="two-sided").pvalue)
    except ValueError:
        out["U"] = float("nan")
    return out, (st.mean(x), st.stdev(x), len(x)), (st.mean(y), st.stdev(y), len(y))

def evaluate(c, R):
    a, b = c["ga"](R), c["gb"](R)
    p, (ma, sa, na), (mb, sb, nb) = pvals(a, b)
    if c["n_expected"] == 5:
        assert (na, nb) == (5, 5), (c["id"], na, nb)
    else:
        assert na in (3, 5) and nb in (3, 5), (c["id"], na, nb)
    return {"n": [na, nb], "A_mean": ma, "A_sd": sa, "B_mean": mb, "B_sd": sb, "diff": ma - mb,
            "p_W": p["W"], "p_U": p["U"],
            "A_vals": a.get("vals"), "B_vals": b.get("vals"),
            "A_ids": a.get("ids"), "B_ids": b.get("ids"),
            "A_src": a["src"], "B_src": b["src"], "kind": a["kind"] if a["kind"] == b["kind"] else f"{a['kind']}/{b['kind']}"}

def sgn(x):
    return 0 if x == 0 or x != x else (1 if x > 0 else -1)

def verdict(c, r0, r1):
    t = c["tests"][0]
    p0, p1 = r0["p_" + t], r1["p_" + t]
    if p0 is None or p1 is None or p0 != p0 or p1 != p1:
        return "undefined (p is NaN)"
    same = sgn(r1["diff"]) == sgn(r0["diff"])
    if p0 < 0.05:
        if not same:
            return "reverses (significant)" if p1 < 0.05 else "reverses (n.s.)"
        return "holds" if p1 < 0.05 else "loses significance"
    if p1 < 0.05:
        return "n.s. on 0-4, significant on 5-9 (%s direction)" % ("same" if same else "opposite")
    return "n.s. on both" + ("" if same else " (sign of difference flips)")

# --------------------------------------------------------------------------------------------- paper self-check
def _dec(s):
    s = s.lstrip("+-")
    if "e" in s.lower():
        return None
    return len(s.split(".")[1]) if "." in s else 0

def _match_num(val, printed):
    """True if val rounds to the printed number (decimals for fixed, 3 sig figs for e-notation)."""
    pv = float(printed)
    if "e" in printed.lower():
        mant = printed.lower().split("e")[0]
        sig = len(mant.replace("-", "").replace("+", "").replace(".", "").lstrip("0")) or 1
        return float(f"{val:.{sig - 1}e}") == float(f"{pv:.{sig - 1}e}")
    d = _dec(printed)
    return round(val + 0.0, d) == round(pv, d) or abs(val - pv) <= 0.5 * 10 ** (-d) + 1e-12

def _check_p(val, printed):
    if val is None or val != val:
        return False
    for op in ("<=", ">=", "<", ">"):
        if printed.startswith(op):
            bound = printed[len(op):]
            pv = float(bound)
            if "e" in bound.lower():
                v = val
            else:
                v = round(val, _dec(bound))
            return {"<=": v <= pv, ">=": v >= pv, "<": val < pv, ">": val > pv}[op]
    return _match_num(val, printed)

def paper_check(c, r0):
    pp, sc, bad, rows = c["paper"], c["paper"].get("scale", 1), [], []
    for key, val in (("A", r0["A_mean"] * sc), ("B", r0["B_mean"] * sc), ("diff", r0["diff"] * sc),
                     ("W", r0["p_W"]), ("U", r0["p_U"])):
        if key not in pp:
            continue
        ok = _check_p(val, pp[key]) if key in ("W", "U") else _match_num(val, pp[key])
        rows.append({"field": key, "paper": pp[key], "recomputed": val, "match": bool(ok)})
        if not ok:
            bad.append(f"{key}: paper {pp[key]} vs recomputed {val:.6g}" if val is not None else f"{key}: not computable")
    return rows, bad

# --------------------------------------------------------------------------------------------- main
def fmt_p(p):
    return "  n/a  " if p is None else (f"{p:.3g}")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("p2_base"); ap.add_argument("p2_heldout"); ap.add_argument("out")
    ap.add_argument("--p1-base", default=None); ap.add_argument("--p1-heldout", default=None)
    a = ap.parse_args()
    root = Path(a.p2_base).resolve().parent
    RA = {"p2": a.p2_base, "p1": a.p1_base or str(root)}
    RB = {"p2": a.p2_heldout, "p1": a.p1_heldout or str(root / "heldout_seeds_5_9")}
    self_mode = Path(RA["p2"]).resolve() == Path(RB["p2"]).resolve()

    rows, mismatches, layout_errors, stale = [], [], [], []
    for c in C:
        row = {k: c[k] for k in ("id", "desc", "line", "metric", "A", "B", "tests", "claim", "higher_is_better")}
        row["verdict_test"] = {"W": "Welch t (p_W)", "U": "Mann-Whitney U (p_U)"}[c["tests"][0]]
        r0 = evaluate(c, RA)
        row["seeds0_4"] = r0
        chk, bad = paper_check(c, r0)
        row["paper_check_0_4"] = {"fields": chk, "all_match": not bad}
        if bad:
            if "note" in c["paper"]:
                bad = bad + ["note: " + c["paper"]["note"]]
            mismatches.append((c["id"], c["line"], bad))
        claim_sign = 1 if c["claim"].endswith("A>B") or c["claim"].endswith("A>B)") else (-1 if "A<B" in c["claim"] else 0)
        if claim_sign and sgn(r0["diff"]) != claim_sign:
            mismatches.append((c["id"], c["line"], [f"direction: claim {c['claim']} but recomputed diff {r0['diff']:.4g}"]))
        try:
            r1 = evaluate(c, RB)
        except (FileNotFoundError, KeyError, AssertionError, IndexError, TypeError) as e:
            row["seeds5_9"] = None
            row["verdict_5_9"] = f"missing in held-out tree: {type(e).__name__}: {e}"
            layout_errors.append((c["id"], row["verdict_5_9"]))
            rows.append(row)
            continue
        row["seeds5_9"] = r1
        row["verdict_5_9"] = verdict(c, r0, r1)
        ids1 = (r1["A_ids"] or []) + (r1["B_ids"] or [])
        if not self_mode and ids1 and set(ids1) & set(range(0, 5)):
            stale.append((c["id"], sorted(set(ids1))))
        if not self_mode and r1["A_vals"] is not None and r1["A_vals"] == r0["A_vals"] and r1["B_vals"] == r0["B_vals"]:
            stale.append((c["id"], "identical values to seeds 0-4"))
        rows.append(row)

    # ----- print table
    for r in rows:
        a0, b1 = r["seeds0_4"], r["seeds5_9"]
        t = r["tests"][0]
        s = (f"{r['id']:42} L{r['line']:11} {t} | 0-4: n={a0['n'][0]}v{a0['n'][1]} {a0['A_mean']:.4g} vs {a0['B_mean']:.4g} "
             f"d={a0['diff']:+.4g} pW={fmt_p(a0['p_W'])} pU={fmt_p(a0['p_U'])}")
        if b1:
            s += (f" | 5-9: n={b1['n'][0]}v{b1['n'][1]} {b1['A_mean']:.4g} vs {b1['B_mean']:.4g} d={b1['diff']:+.4g} "
                  f"pW={fmt_p(b1['p_W'])} pU={fmt_p(b1['p_U'])}")
        s += f" | {r['verdict_5_9']}"
        print(s)

    counts = {}
    for r in rows:
        v = r["verdict_5_9"].split(":")[0] if r["seeds5_9"] is None else r["verdict_5_9"]
        counts[v] = counts.get(v, 0) + 1
    print(f"\n{len(rows)} comparisons recomputed ({len(NOT_RECOMPUTABLE)} not recomputable, listed below)")
    for k in sorted(counts):
        print(f"  {k}: {counts[k]}")
    for n in NOT_RECOMPUTABLE:
        print(f"  not_recomputable: {n['id']} (line {n['line']}): {n['reason']}")
    print("\nPaper self-check on seeds 0-4: " + ("ALL MATCH" if not mismatches else f"{len(mismatches)} MISMATCH(ES)"))
    for cid, line, bad in mismatches:
        print(f"  MISMATCH {cid} (line {line}): " + "; ".join(bad))
    if self_mode:
        print("NOTE: both Phase 2 roots are the same directory (self-check mode); 5-9 columns repeat 0-4.")
    if layout_errors:
        print(f"Held-out layout: {len(layout_errors)} comparison(s) could not be read")
        for cid, e in layout_errors:
            print(f"  {cid}: {e}")
    else:
        print("Held-out layout: every comparison found its fields")
    if stale:
        print(f"WARNING: {len(set(i for i, _ in stale))} comparison(s) read seed ids 0-4 or identical values from the held-out tree (not rerun yet?)")
        for cid, ids in stale:
            print(f"  {cid}: {ids}")

    Path(a.out).write_text(json.dumps({
        "roots": {"seeds0_4": RA, "seeds5_9": RB}, "self_check_mode": self_mode,
        "conventions": "sample sd ddof=1; two-sided Welch t (scipy ttest_ind equal_var=False) and Mann-Whitney U "
                       "(scipy mannwhitneyu two-sided, default method); verdict uses the first test in 'tests'",
        "comparisons": rows, "not_recomputable": NOT_RECOMPUTABLE,
        "summary_counts": counts,
        "paper_self_check_mismatches": [{"id": i, "line": l, "issues": b} for i, l, b in mismatches],
        "heldout_layout_errors": [{"id": i, "error": e} for i, e in layout_errors],
        "heldout_stale_warnings": [{"id": i, "detail": str(d)} for i, d in stale],
    }, indent=1, default=float))
    return 0

if __name__ == "__main__":
    sys.exit(main())
