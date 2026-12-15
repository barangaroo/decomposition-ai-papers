# Sandwiched Norm Multiplicativity, $\mathbb{Z}_2$-Covariant Rényi Capacities, and Strong-Converse Exponents for Rank-One-Reset Channels, with Schur-Weighted Schatten Compression and a Scalar $3\times 3$ Support-Graph Classification (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25184702. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies the preprint proving four unconditional exact results — three in arbitrary finite dimensions on sandwiched norm multiplicativity, quantum channel capacities, and Schur-weighted block Schatten compression, and one fixed-dimension classification and obstruction result for $3\times 3$ support graphs and $4$-level bosonic pure loss:

1. **Sandwiched $p$-norm multiplicativity for rank-one-reset channels (Theorem 1, Lemmas 1–3):** Extending Fang's Theorem 4 triangular-factorization method (`arXiv:2609.14621v2`) via the new ingredient Lemma 3 (alongside the standard auxiliary identity Lemma 2(ii)), for every finite-dimensional rank-one-reset channel $\mathcal{A}(\rho) = K_0 \rho K_0^\dagger + \mathrm{Tr}((I - K_0^\dagger K_0)\rho)|0\rangle\langle 0|$ ($d_{\mathrm{in}}, d_{\mathrm{out}} \ge 2$, arbitrary contraction $K_0$, not assumed diagonal or phase-covariant), every $H = h_0 |0\rangle\langle 0| + H_\perp \ge 0$ commuting with $|0\rangle\langle 0|$, every finite-dimensional completely positive map $\Phi$, and every $p \in [1,\infty]$, $\nu_p(\mathcal{A}_H \otimes \Phi) = \nu_p(\mathcal{A}_H)\nu_p(\Phi)$.
2. **Strong additivity of $S_p^{\min}$, $\widetilde{\chi}_\alpha$, $E_{\mathrm{sc,c}}$, and V-type formulas (Theorem 2):** Strong additivity $S_p^{\min}(\mathcal{A}\otimes\mathcal{M}) = S_p^{\min}(\mathcal{A}) + S_p^{\min}(\mathcal{M})$ for all $p \in [1,\infty]$ without covariance; strong additivity $\widetilde{\chi}_\alpha(\mathcal{A}\otimes\mathcal{M}) = \widetilde{\chi}_\alpha(\mathcal{A}) + \widetilde{\chi}_\alpha(\mathcal{M})$ ($\alpha > 1$) and the single-letter strong-converse exponent $E_{\mathrm{sc,c}}(r,\mathcal{A}) = \sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r - \widetilde{\chi}_\alpha(\mathcal{A})]$ for all $\mathbb{Z}_2$-covariant rank-one-reset channels (including all $d$-level V-type amplitude-damping channels $\mathcal{A}_{\mathrm{V}}^{(d)}$ for $d \ge 2$); and closed-form scalar formulas for $\widetilde{\chi}_\alpha$ and $C = \chi$ of symmetric $d$-level V-type channels $\mathcal{A}_{\mathrm{V},\gamma}^{(d)}$.
3. **Schur-weighted block Schatten-$s$ compression (Theorem 3):** Exact Schatten-$s$ compression inequalities for $C \odot H$ ($0 < s \le 2$), rank-one $H$ with arbitrary block-diagonal $W \ge 0$ ($0 < s \le 2$), and arbitrary $H, W \ge 0$ at $s = 2$.
4. **Scalar $3\times 3$ support-graph classification and bosonic obstruction (Theorem 4):** All $25$ non-isomorphic nonempty bipartite support graphs $G \subseteq K_{3,3}$ ($511$ labeled) satisfy scalar Schatten-$q$ ($q \in (0,2)\cup(2,4)$) and scalar entropy compression iff $G$ is $C_6$-free ($21$ classes / $477$ labeled, embedding into $G_{\max} = K_{2,3}+e$); tridiagonal $3\times 3$ and anti-triangular $4\times 4$ patterns fail scalar (and hence block) compression; $F_{C_6}$ fails concavity with certified rational-interval gap in [-0.0075903040, -0.0075903039] nats; and the $4$-level Fock-truncated bosonic pure-loss channel $\mathcal{A}_{1/2}^{(4)}$ realizes exact dyadic-rational quartics refuting the positive-phase branch inequality for all $p \in (0,2)$ (certified von Neumann gap in [-0.0937363376, -0.0937363375] nats, analytic bound $< -1/512$, while preserving $\mathrm{Tr}(\rho^2) = 125/256$).

| Path | Content |
|---|---|
| `paper/` | Preprint LaTeX source (`rank-one-reset-block-compression.tex`) and compiled PDF (`rank-one-reset-block-compression.pdf`). |
| `verify/verify.py` | Standalone pure Python 3.9+ stdlib verifier (`-B -I` compatible, refuses `-O`): exact `int`/`Fraction` checks of $K_{3,3}$ classification (Check 1), $C_6$ / ladder / anti-triangular certificates (Check 2), certified rational-interval non-concavity of $F_{C_6}$ (Check 3), exact rational Kraus-to-similarity derivation and certified rational-interval Bosonic4 witness (Check 4), independent exact $\mathbb{Q}[i]$ triangular factorization identity check (algebraic identity only, not Lemma 1) and $\mathbb{Z}[i]$ $G_{\max}$ minor inequalities (Check 5), plus lightweight floating-point random-sampling sanity checks and Table 1 V-type capacities with analytic first-order stationarity check (Check 6). |
| `verify/stress.py` | Standalone pure Python 3.9+ stdlib adversarial stress suite (`-B -I` compatible, refuses `-O`): `-O` refusal on both scripts, independent DFS $C_6$ count (34 labeled / 4 classes), Newton–Vieta $F_{C_6}$ and Bosonic4 purity cross-checks, boundary/excluded cases (including $q \in \{2,4\}$, all 21 $C_6$-free classes, $\gamma \in \{0,1\}$, Lemma 3(a) $d=3$ IVT + degenerate $\det M(t_0) = 0$ branch, Lemma 3(b) $d=2$ ellipsoid, $[H, P_0] \ne 0$ rejection on the full triangular factorization), and 12/12 live mutations of `verify.py` (9 corrupted-witness calls + 3 live patched-source runs). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (external online queries run on 2026-12-14; not offline-reproducible). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (code in `verify/`) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected output from `verify.py` (comment header line with Python version omitted):

```text
[OK] Check 1 (K_{3,3} graph classification): 25 classes = 21 C6-free + 4 with C6; unique maximal G_max has 7 edges.
[OK] Check 2 (C6 / ladder3x3 / antitri4x4 exact certificates): 16<27, 12<16, 108>100; entropy gap in [-0.1744160480, -0.1744160479] nats.
[OK] Check 3 (F_{C_6} rational interval non-concavity): gap in [-0.0075903040, -0.0075903039] nats (< 0).
[OK] Check 4 (Bosonic4 gamma=1/2 certified rational witness): S(pos) in [0.86132518, 0.86132519], S(imag) in [0.76758885, 0.76758886], diff in [-0.0937363376, -0.0937363375] nats.
[OK] Check 5 (Exact Q[i] triangular factorization identity & Z[i] G_max minor inequalities): all identities hold exactly.
[OK] Check 6 (Floating-point sanity checks for Thms 1 & 3; Thm 2(c) V-type capacity table):
     d=2 | g=0.2: C=0.73164546 (q*=0.432786)  g=0.5: C=0.47172939 (q*=0.403895)  g=0.8: C=0.22674228 (q*=0.400412)
     d=3 | g=0.2: C=1.14611402 (q*=0.607145)  g=0.5: C=0.71345565 (q*=0.570246)  g=0.8: C=0.31948866 (q*=0.532371)
     d=4 | g=0.2: C=1.45554244 (q*=0.715361)  g=0.5: C=0.89711042 (q*=0.688153)  g=0.8: C=0.38710620 (q*=0.625775)
ALL VERIFICATION CHECKS OK in 0.16s.
```

Expected output from `stress.py` (comment header line with Python version omitted):

```text
[OK] Stress 1 (-O refusal): 2/2 scripts refused Python -O with RuntimeError.
[OK] Stress 2 (Independent recomputation): DFS C6 count (34 labeled / 4 classes), Newton+Vieta F_{C6}, Bosonic4 purity matched.
[OK] Stress 3 (Boundary, excluded & JNR checks): q=2,4 endpoints, all 21 C6-free classes, gamma=0,1, d=3 IVT (30/30 + degenerate), d=2 ellipsoid (30/30), [H,P0]!=0 excluded.
[OK] Stress 4 (Live mutations of verify.py): 12/12 rejected (9 corrupted-witness calls + 3 live patched-source runs).
ALL STRESS CHECKS OK in 0.48s.
```

Recorded fresh-unzip runtimes on Apple M5 Max (arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 0.16 s (Python 3.12.13) / 0.42 s (Python 3.9.6); `stress.py` 0.48 s (Python 3.12.13) / 1.32 s (Python 3.9.6).

## What the programs do and do not check

Checks 1–5 of `verify/verify.py` use exact integer and rational arithmetic (`int`, `fractions.Fraction`, `math.comb`, `math.isqrt`) and outward-rounded rational intervals with remainder bounds; Check 5a verifies only the algebraic factorization identity $MM^\dagger = (\mathcal{A}_H \otimes \Phi)(|\psi\rangle\langle\psi|)$ over $\mathbb{Q}[i]$ and does not test the cited norm-compression inequality Lemma 1. Check 6 performs lightweight floating-point random-sampling sanity checks (60 random entangled states per $p$, asserting eigenpair residuals and eigenvector unitarity errors $< 10^{-10}$; not an optimization proof) and evaluates Table 1 with an analytic first-order derivative check $|f'(q^*)| < 10^{-6}$. Every `[OK]` line prints only after all assertions succeed, both scripts run under `python3 -B -I` (tested on Python 3.12.13 and macOS Python 3.9.6) and refuse `-O`, and all 12 live mutations in `stress.py` (9 corrupted-witness calls directly into `verify.py` checkers plus 3 live source-patched subprocess runs of `verify.py`) assert rejection with `AssertionError`. The scripts verify the finite combinatorial, algebraic, and rational-interval components of Theorems 1–4; they do not formally verify the general paper proofs of Theorems 1–3, Lemma 1, or the analytic homotopy arguments of Theorem 4.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
