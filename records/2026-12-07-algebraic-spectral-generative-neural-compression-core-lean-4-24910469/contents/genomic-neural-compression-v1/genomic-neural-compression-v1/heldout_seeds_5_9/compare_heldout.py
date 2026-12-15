"""Recompute the held-out comparison table (paper Section 8, item 8).

Usage, from the package root:
    python heldout_seeds_5_9/compare_heldout.py . heldout_seeds_5_9 heldout_seeds_5_9/comparisons.json
Arg 1 holds the seed 0-4 result JSONs, arg 2 the seed 5-9 result JSONs (same relative layout).
Prints one line per comparison and asserts that every comparison has 5 vs 5 seeds on both seed sets.
"""
import json, sys, math, statistics as st
from pathlib import Path
from scipy import stats
FILES = {"spectral":("experiments/spectral/results/winners_5seed.json","records"),
         "morpho":("experiments/morpho/results/exp5_5seed_winners.json","runs"),
         "matched":("harness/baseline_matched_controls.json","all_5seed_records"),
         "fno_env":("harness/baseline_5seed_and_fno.json","all_5seed_records")}
def load(root):
    out={}
    for src,(f,k) in FILES.items():
        p=Path(root)/f
        if not p.exists(): continue
        for r in json.load(open(p))[k]:
            fn=r.get("four_numbers") or {kk:r["accounting"][kk] for kk in ("genome_coded_bits","total_executable_bits")}
            key=(r["task"],r["method"])
            e=out.setdefault(key,{"src":src,"seeds":{},"bits_by_seed":{}})
            e["seeds"][r["seed"]]=r["metrics"]; e["bits_by_seed"][r["seed"]]=fn
    for e in out.values():
        e["bits"]={k: st.mean(b[k] for b in e["bits_by_seed"].values()) for k in ("genome_coded_bits","total_executable_bits")}
    return out
# (task, ours, baseline, metric, higher_is_better, paired)
COMPARISONS = [
 ("seq_associative_recall","H4_Wlp_Q4_ord1_4b_s1100","B1_tf64_p75_3bit_s2600","ood_L32_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord1_4b_s1100","B1_tf64_p75_3bit_s2600","ood_L64_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord1_4b_s1100","B1_tf32_p0_4bit_s4200","ood_L64_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord2_4b","B1_tf64_p50_4bit_s2600","ood_L64_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord2_4b","B1_tf_p0_6bit","ood_L64_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord1_4b","H4_Wlp_Q2_ord1_4b","ood_L64_tok_acc",1,1),
 ("seq_associative_recall","H4_Wlp_Q4_ord2_4b","H4_Wlp_Q4_ablat_NoWlp","ood_L64_tok_acc",1,1),
 ("seq_associative_recall","TC_M2_Cauchy256_tf32_d4096_3b_QADMM","B1_tf32_p0_4bit_s4200","ood_L32_tok_acc",1,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_Jdiag","B2_fno1d_w8_m8_L2_6bit_s2600","ood_res128_rel_l2",0,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_Jdiag","B2_fno1d_w8_m8_L2_6bit_s2600","ood_highfreq_rel_l2",0,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_s700","B2_fno1d_w4_m4_L2_4bit","ood_res128_rel_l2",0,0),
 ("pde_burgers_1d","TC_M2_Cauchy64_spec1d_d192_5b_g4","B2_fno1d_w8_m8_L2_6bit_s2600","ood_highfreq_rel_l2",0,0),
 ("pde_burgers_1d","TC_M2_Cauchy64_spec1d_d192_5b_g4_700st","B2_fno1d_w4_m4_L2_4bit","ood_res128_rel_l2",0,0),
 ("pde_rd_2d","M4_op2d_L2_h6_P2_6b","M4_op2d_L2_h6_P2_6b_Jdiag","ood_res64_rel_l2",0,1),
 ("mnist","H3_cnn2d_m_K255_4b","B5_sublora_d768_4bit","ood_mean_acc",1,0),
 ("mnist","H3_cnn2d_m_K255_4b","B5_sublora_d768_4bit","id_acc",1,0),
 ("fashion_mnist","H3_cnn2d_m_K255_4b","B1_cnn2d_s_p50_4bit","ood_mean_acc",1,0),
 ("mnist","TC_M2_Cauchy256_cnns_d512_3b","B5_sublora_d768_4bit","ood_mean_acc",1,0),
 ("mnist","TC_M2_Cauchy256_cnns_d1024_3b","B3_zador_learned_latent_c8_h32_6b","ood_mean_acc",1,0),
 ("mnist","TC_M2_Cauchy256_mlp_d1024_3b","B5_sublora_d768_4bit","id_acc",1,0),
 ("fashion_mnist","TC_M2_Cauchy256_cnns_d1024_3b","B5_sublora_d768_4bit","ood_mean_acc",1,0),
 ("fashion_mnist","TC_M2_Cauchy256_cnnm_d2048_3b","B1_cnn2d_m_p0_4bit_s2400","ood_mean_acc",1,0),
 ("mnist","H3_cnn2d_m_K128_4b","H3_cnn2d_m_K128_ablat_smooth","id_acc",1,1),
 ("fashion_mnist","H3_cnn2d_m_K128_4b","H3_cnn2d_m_K128_ablat_smooth","id_acc",1,1),
 ("ctrl_pendulum","H3_K32_4b","H3_K32_ablat_smooth","id_return",1,1),
 ("ctrl_pendulum","TC_M2_Cauchy64_ctrl_d128_4b_g4","B1_mlp16_p50_4bit_s480","id_return",1,0),
 ("ctrl_reacher2d","H3_K32_4b","H3_K32_ablat_smooth","id_return",1,1),
 ("fashion_mnist","H3_cnn2d_m_K255_4b","B1_cnn2d_m_p0_4bit","ood_mean_acc",1,0),
 ("mnist","H3_cnn2d_m_K255_4b","B2_kronecker_r4_4bit","id_acc",1,0),
 ("mnist","H3_cnn2d_m_K255_4b","B2_kronecker_r4_4bit","ood_mean_acc",1,0),
 ("fashion_mnist","H3_cnn2d_m_K255_4b","B3_zador_learned_latent_c8_h32_6b","ood_mean_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord1_4b_s1100","B1_tf64_p50_4bit_s2600","ood_L32_tok_acc",1,0),
 ("seq_associative_recall","H4_Wlp_Q4_ord2_4b","B1_tf64_p50_4bit_s2600","ood_L32_tok_acc",1,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_Jdiag","B2_fno1d_w4_m4_L2_4bit","ood_highfreq_rel_l2",0,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_Jdiag","B2_fno1d_w8_m8_L2_6bit","ood_res128_rel_l2",0,0),
 ("pde_burgers_1d","M4_unf_L4_h8_P2_6b6b_s700","B2_fno1d_w4_m4_L2_4bit","ood_highfreq_rel_l2",0,0),
 ("fashion_mnist","TC_M2_Cauchy256_cnns_d1024_3b","B1_cnn2d_m_p0_4bit","id_acc",1,0),
 ("fashion_mnist","TC_M2_Cauchy256_cnns_d1024_3b","B1_cnn2d_m_p0_4bit","ood_mean_acc",1,0),
]
def summ(v,metric,seeds):
    xs=[v["seeds"][s][metric] for s in seeds if s in v["seeds"]]
    return xs
def compare(A,B,out):
    rows=[]
    for t,o,b,m,hi,paired in COMPARISONS:
        row={"task":t,"ours":o,"baseline":b,"metric":m,"higher_is_better":bool(hi),"test":"paired t" if paired else "Welch t"}
        for lab,D,seeds in (("seeds0_4",A,range(0,5)),("seeds5_9",B,range(5,10))):
            if (t,o) not in D or (t,b) not in D: row[lab]=None; continue
            x=summ(D[(t,o)],m,seeds); y=summ(D[(t,b)],m,seeds)
            if paired:
                p=stats.ttest_rel(x,y).pvalue
            else:
                p=stats.ttest_ind(x,y,equal_var=False).pvalue
            d=st.mean(x)-st.mean(y)
            row[lab]={"n":[len(x),len(y)],"ours_mean":st.mean(x),"ours_sd":st.stdev(x),
                      "base_mean":st.mean(y),"base_sd":st.stdev(y),"diff":d,"p":float(p),
                      "ours_better":(d>0)==bool(hi),
                      "ours_genome_mean":D[(t,o)]["bits"]["genome_coded_bits"],"base_genome_mean":D[(t,b)]["bits"]["genome_coded_bits"]}
        rows.append(row)
    Path(out).write_text(json.dumps(rows,indent=1))
    return rows

if __name__ == "__main__":
    A, B = load(sys.argv[1]), load(sys.argv[2])
    rows = compare(A, B, sys.argv[3])
    for r in rows:
        for lab in ("seeds0_4", "seeds5_9"):
            assert r[lab] is not None and r[lab]["n"] == [5, 5], (r["ours"], r["baseline"], lab)
        a, b = r["seeds0_4"], r["seeds5_9"]
        print(f"{r['task']:24} {r['ours']:38} vs {r['baseline']:36} {r['metric']:20} "
              f"| 0-4: {a['ours_mean']:.4f} vs {a['base_mean']:.4f} p={a['p']:.3g} "
              f"| 5-9: {b['ours_mean']:.4f} vs {b['base_mean']:.4f} p={b['p']:.3g} {'' if b['ours_better'] else 'WORSE'}")
    print(f"{len(rows)} comparisons recomputed")
