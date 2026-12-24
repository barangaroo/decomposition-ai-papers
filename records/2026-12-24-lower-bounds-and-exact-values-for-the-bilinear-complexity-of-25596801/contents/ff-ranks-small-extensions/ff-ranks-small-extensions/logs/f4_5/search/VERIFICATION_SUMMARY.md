# Independent Python 3 Stdlib Verification Summary: $R_{\mathbb{F}_4}(D) \ge 11$ for All 5D Division Algebras over $\mathbb{F}_4$

**Directory:** `verify/f4_5/search/py_verify/` (in this package)  
**Constraints verified:** 100% from-scratch Python 3.9.6 standard library ONLY (zero numpy, zero third-party packages, zero floating-point arithmetic in any mathematical logic, zero code shared with C++).

---

## Theorem Independently Verified

> **Theorem.** Every $5$-dimensional division algebra $D$ over $\mathbb{F}_4$ (not assumed associative, commutative, or unital) has bilinear tensor rank
> $$R_{\mathbb{F}_4}(D) \ge 11.$$
> In particular, combined with the known upper bound $\mu_4^{\mathrm{sym}}(5) \le 11$ (Cenk–Özbudak 2010; Ballet–Bonnecaze–Pacifico `arXiv:2007.16082v2`, Table 3), the exact tensor rank of the finite field $\mathbb{F}_{4^5} = \mathbb{F}_{1024}$ over $\mathbb{F}_4$ is
> $$R_{\mathbb{F}_4}(\mathbb{F}_{4^5}) = R_{\mathbb{F}_4}^{\mathrm{sym}}(\mathbb{F}_{4^5}) = \mathbf{11}.$$

---

## Verification Suite & Exact Results (All PASS, Zero Discrepancies)

| # | Script / Output | Scope & Method | Result & Exact Counts |
| :-: | :--- | :--- | :--- |
| 1 | `gf4_lib.py` | From-scratch $\mathbb{F}_4 = \mathbb{F}_2[x]/(x^2+x+1)$ arithmetic, exact $\mathbb{F}_4/\mathbb{F}_2$ linear algebra, bit-packed ops, coding theory, trilinear Schur/det/tensor verifier, Kaplansky unital isotope, nuclei/center/centroid/field analyzer, exact integer Griesmer/NMDS. | **PASS** — GF(4) axioms, Gaussian vs Leibniz det/inv, packed vs naive ops, `[6,3,4]_4` hexacode (`W = 1 + 45y^4 + 18y^6`). |
| 2 | `positive_control.py`, `positive_control_witness.json` | Exact integer Griesmer/NMDS proofs + RREF spread-set positive controls at $k=3, n=6$ and tight $k=4, n=8$. | **PASS** — `[10,5,>=5]_4` & `[12,6,>=6]_4` forced NMDS; `[7,4,>=4]_4` impossible ($g_4(3,5)=8>7 \Rightarrow R_{\mathbb{F}_4}(D_4)\ge 8$). Positive Control #1 ($k=3,n=6$): finds $\mathbb{F}_{4^3}$ (`3,969/3,969` pairs, `0` Schur fails, `63/63` det$\neq 0$). Positive Control #2 ($k=4,n=8$, tight $2k$): finds $\mathbb{F}_{4^4}$ (`65,025/65,025` pairs, `0` Schur fails, `255/255` det$\neq 0$, `|N_l|=|N_m|=|N_r|=|Z|=|\Gamma|=256`, primitive elem `[0,1,0,0]`, min poly $x^4+\omega^2 x^3+x+\omega$). |
| 3 | `classify_10_5_5_independent.py`, `independent_10_5_5_classification.json` | Blind from-scratch lossless `[10,5,>=5]_4` enumeration & exact framed-presentation canonicalization (explicit monomial witnesses for every matrix). | **PASS** — Exact **4 monomial = 4 semilinear classes** (`M_0..M_3`), `|S_5|=(30,30,31,32)`, `|S_5 \cap S_5^c|=0`, `dim(C \odot C)=10`, `|PAut_mon|=(4,5,5,8)`, `|Aut_mon|=(12,15,15,24)`, `|Aut_semi|=(24,30,30,48)`, all self-conjugate & monomially self-dual, total distinct codes on `[10]` = `55,354,894,560`. 100% blind exact match with `cpp_classify/`. |
| 4 | `verify_10_5_5_deep.py`, `independent_10_5_5_deep_audit.json` | Explicit group elements & closure of `PAut_mon` + exact reproduction of loose systematic counts with explicit monomial witnesses. | **PASS** — `PAut_mon` = `(C_4, C_5, C_5, Q_8)`; reproduced `9,144` (with Frob: `2880, 2304, 2400, 1560`) and `15,048` (without Frob: `4680, 3744, 3984, 2640`) with verified monomial witness for every matrix. |
| 5 | `verify_candidate_triple.py` | Reusable full $(4^k-1)^2$ Schur + $(4^k-1)$ det + tensor + Kaplansky unital isotope + algebra invariant verifier. | **PASS** — Verified both positive control witnesses + benchmarked full `1,046,529` ($1023 \times 1023$) pair check in `0.922s`. |
| 6 | `audit_classifier_orbits.py` | Complete audit of `cpp_classify/` (`classes.json`, `mi_pair_orbits_ordered.txt`, `mi_pair_orbits_unordered.txt`) + independent Burnside's Lemma + matrix-level twisted action + zero-symmetry full $S_{10}$ backtracking. | **PASS** — `PAut_semi` = `(C_8, C_10, D_5, SD_16)`; Burnside matches all 16 pairs (`11,249,280` cosets $\to$ `2,179,836` mon / `1,090,880` semi orbits); twisted action $(g \circ \sigma \circ f_b^{-1})$ & transpose $\sigma^{-1}$ verified directly on generator matrices (pushforward convention); all `55,054` ordered & `28,318` unordered MI orbits verified MI, exact sizes, 100% disjoint, `28,318/28,318` have `dim W = 10`; zero-symmetry $S_{10}$ backtracking reproduces all `561,272` MI cosets (`0` missed). |
| 7 | `verify_psym_10_5_5.py` | Independent 6-pivot-set RREF exhaustion of all 12 Phase 1A pairs `(G_i, G_i)`, `(G_i, bar(G_i))`, `(G_i, H_i)` for `M_0..M_3`. | **PASS** — `0 / 12` survivors (`|I_proj|` for `(G_i, G_i)` = `259072, 259248, 259072, 259200`). |
| 8 | Adversarial code audit of `cpp_search/exhaustive_search.cpp` | Line-by-line mathematical & implementation audit of `exhaustive_search.cpp` (1,413 lines). | **PASS** — Zero bugs: pushforward convention consistent everywhere; Cauchy-Binet coordinate layout & depth order exact; `q in {4,5}` RREF pivot restriction & dual col-zero rules 100% lossless; all `1+3+16+64+256` projective linear combinations & `xor_perm64_bl` bit shifts exact; buffer bounds safe (`648 < 650`). |
| 9 | `verify_phase2_independent.py`, `python_full_exhaustion_report.json` | **Full independent pure-Python 3 stdlib exhaustion of ALL 28,318 unordered MI pair orbits**, using an **independent Single-Pivot-Set Theorem** ($P_0 = \{0,6,7,8,9\}$ is always an information set of any $C_3 \subseteq I(M_a, G_2) \cup \{0\}$, since row 0 of $M_a$ vanishes on $F_0 = \{1,2,3,4,5\}$, asserted `nz_masks[0] == 0` on every orbit) + split-half 1024-bit Cauchy-Binet + 10-stage butterfly XOR-perm tables + 3-for-1 projective collapse. | **PASS — 0 / 28,318 SURVIVORS** (`3,119.85s` wall-clock on 18 workers, `110.17 ms/orbit`). Self-tests passed (butterfly `1024/1024`, CB vs Gaussian `500/500`, planted `M_0..M_3`). **100% exact digit-for-digit agreement with `cpp_search/exhaustion_report.txt`!** |

---

## Side-by-Side Exact Cross-Check (C++20 vs Independent Python 3 Stdlib)

| Metric / Unordered Pair | `cpp_search/exhaustive_search.cpp` (`q in {4,5}`) | `py_verify/verify_phase2_independent.py` (Single-Pivot `P_0`) | Agreement |
| :--- | :---: | :---: | :---: |
| `(M_0, M_0)` orbits / survivors | `3,376` / `0` | `3,376` / `0` | EXACT |
| `(M_0, M_1)` orbits / survivors | `4,832` / `0` | `4,832` / `0` | EXACT |
| `(M_0, M_2)` orbits / survivors | `4,594` / `0` | `4,594` / `0` | EXACT |
| `(M_0, M_3)` orbits / survivors | `2,714` / `0` | `2,714` / `0` | EXACT |
| `(M_1, M_1)` orbits / survivors | `2,138` / `0` | `2,138` / `0` | EXACT |
| `(M_1, M_2)` orbits / survivors | `3,626` / `0` | `3,626` / `0` | EXACT |
| `(M_1, M_3)` orbits / survivors | `2,186` / `0` | `2,186` / `0` | EXACT |
| `(M_2, M_2)` orbits / survivors | `1,959` / `0` | `1,959` / `0` | EXACT |
| `(M_2, M_3)` orbits / survivors | `2,161` / `0` | `2,161` / `0` | EXACT |
| `(M_3, M_3)` orbits / survivors | `732` / `0` | `732` / `0` | EXACT |
| **Total orbits / survivors** | **`28,318` / `0`** | **`28,318` / `0`** | **EXACT** |
| `min |I_proj(G_1, G_2)|` | `244,844` | `244,844` | **EXACT** |
| `max |I_proj(G_1, G_2)|` | `259,248` | `259,248` | **EXACT** |
| `mean |I_proj(G_1, G_2)|` | `245,661` | `245,661` (`sum = 6,956,630,580`) | **EXACT** |
