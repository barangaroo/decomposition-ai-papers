# Skeptic review of referee-cavity (X-107)

Labels: [EXACT] = exact algebra or Fraction arithmetic. [LIT] = read in the source text in refs/.
[EST] = non-rigorous numerics.

## Re-derivations
- Psi_inf = E log(A+B-AB) - 2a E log(1-R1R2R3). [EXACT]. Checked against main.tex
  eqs. (moments), (musquare), (psi) and Prop. energy (lines 485-541).
- The SP rewrite is correct [EXACT, re-derived line by line].
  - N_i = N_{i->a} - eta*Pi^u = N_{i->a}(1 - eta P^u).
  - Sigma^c_a = sum log N_{i->a} + log(1 - Pi_a).
  - Summing gives N Sigma = sum_j log N_j + (1-K) sum_a log(1 - Pi_a).
  - The SP update in sp_popdyn.py, R' = A_s(1-A_o)/N, is the correct P^u.
- Stationarity at the SP fixed point. The referee asserted this without derivation; I derived it myself.
  - The first variation in the direction delta is 6a ∫ delta(r) [E log(1 - r R' P^u_new) - E log(1 - r R' R'')] dr.
  - It vanishes for every delta exactly when R' P^u_new has the same law as R' R'', which holds at the fixed point. CONFIRMED.
- The logic "satisfiable whp at a implies Psi_T >= 0" is correct.
  - The referee skipped two transfers: from the rep model to the distinct-variable model, and from Pois(an) clauses to floor(an) clauses. Both are o(n) energy changes.

## Literature (MMZ cs/0309020 text in refs/MMZ.txt; DSS 1411.0650 text in refs/DSS1.txt)
- Confirmed [LIT]:
  - eq. (43), alpha_c(3) = 4.26675 +- 0.00015, with error bars given as 2 sigma;
  - "totally unproven";
  - the stability point alpha_s(3) ~ 4.15;
  - alpha_d = 3.927 +- 0.004;
  - the complexity eqs. (3)-(5).
- Confirmed [LIT]: DSS write "deduced from the interpolation bounds of [FL03, PT04]". In Sec. 4.5 their trial measure is built from the SP fixed point zeta, with fields in {beta, -beta, 0}.
- CORRECTION to the referee's [MEM] note on Panchenko-Talagrand. DSS footnote 18 says PT04 Thm 3 is *stated for even k*. Odd k (k = 3) is covered by Talagrand's 2011 book, Ch. 6. So "PT cover K-SAT for all K" is not literally true.
- Lelarge-Oulamara arXiv:1708.02457 exists (J Stat Phys, doi 10.1007/s10955-018-1964-6). I did not check the FL and PT arXiv ids, because the lookup tool rejects old-style ids.

## Numerics
1. v1 law, a = 4.268. I used a *different algorithm*: I enumerated the law of A as a compound Poisson (730,752 states, omitted mass 8.6e-12) and computed mu_k = sum P(A)(1-A)^k, which has no cancellation (`enum_A.py`). Results [EST]:
   - Psi_128 = -1.1202520e-5 (referee -1.1202545e-5; the difference is within the pruning error);
   - Psi_256 = -2.67092e-5, Psi_384 = -2.81027e-5, Psi_512 = -2.84018e-5.
   - CONFIRMED.
2. Three-point optimum. I wrote my own Decimal evaluator and Nelder-Mead and ran 12 random starts at a = 4.2672.
   - 11 starts converge to the referee's law (0.1478, 0.6138, 0.9196; 0.4798, 0.3946, 0.1256) with Psi_128 = +3.434e-8. The 12th collapses to the trivial law R ~ 0 (Psi ~ 0).
   - So the zero lies at ~4.26720. CONFIRMED [EST].
   - Extra finding: four atoms do better. Psi_128(4.2672) = -2.25e-6 (best of 4 starts, law r = (0.063, 0.370, 0.735, 0.939), p = (0.263, 0.403, 0.250, 0.085)). The three-point number is not the method's T = 128 limit.
3. v2 correction term.
   - The referee's code adds the "tail estimate" m_H^3 H/4. That formula is wrong: m_h ~ C h^{-4/3} gives a tail of ~ m_H^3/4, not m_H^3 H/4.
   - As a result its corr = 0.789368457649018 is about 1.63e-13 too high.
   - My independent Beta-form sum to H = 60000 gives 0.78936845764885552. This equals the referee's own corr minus its tail term, 0.78936845764885552.
   - This is numerically negligible, but it is a wrong formula.
4. v2 Psi_5120 and Psi_inf. REFUTED as stated.
   - The author's S_5120 is exact-rational and MPFR cross-checked: -0.78936845815764862161. Adding the true correction gives Psi_5120 ~ -5.088e-10 [EST]. That sits at the *upper end* of the author's interval [-6.575e-10, -5.064e-10]. The interval is wide only because of the correction-tail bound.
   - The referee's extrapolation gave -5.8e-10 to -6.1e-10, which is 15-20% too negative. Its "agreement" holds only because the interval is wide.
   - Fitting c T^-q through (1536, 2048, 5120) gives q ~ 3.13 and Psi_inf ~ -1.15e-9, not -1.5e-9. The local exponent drifts upward (3.07 to 3.13), so even -1.15e-9 is probably too negative.
   - The conclusion "the v2 law's own zero is within ~1e-8 of 4.266785" survives, with a shift of about 1.2e-8 instead of 1.6e-8.
5. v2 Psi_T at T = 128..1024. Rerunning the referee's code reproduces it bit for bit. That checks determinism only, not correctness, because it is the same algorithm.
6. Tail-matching claim ("matches over three decades"). OVERSTATED.
   - Agreement is within about 5% for eps >= 0.01.
   - At eps = 0.003 and 0.001 the values differ by 27% and 40% (0.00062 vs 0.00049; 0.00014 vs 0.00010).
   - At eps = 1e-4 the population value comes from 1 sample out of 1e5.
   - The population from alpha = 4.20 differs by a factor of 2.5 at eps = 0.01.
   - The 1/3 exponent is supported as an effective exponent for 0.01 < eps < 0.3 only.

## Independence
- The referee used the paper's binomial-moment algorithm (psi_lib), not an independent route. My enumeration supplies an independent route for v1 only.
- For the v2 moments it used the author's closed form, but it re-verified it exactly against the Beta integral.
- It compared its extrapolation with the author's interval before finishing and called it agreement. The comparison was loose and the extrapolation was off.
- The Psi_5120 and Psi_inf extrapolation numbers are not produced by any script in its folder; they are not in results.json.
