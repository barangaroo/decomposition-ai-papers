# Skeptic review of num-v1-decimal (v1 certificate, alpha = 1067/250)

All commands were run from this folder with `/usr/bin/python3 -I`. I did not edit the verifier's files; copies are here.

## What I reran
- `psi_decimal.py 130 128`: the output is byte-identical to `../run_p130_T128.txt`, apart from the timing line.
- `psi_decimal.py 60 128` (`rerun_p60.txt`): the enclosure widens to about 1.6e-28 and still gives Psi_128 <= -1e-5. This is consistent with the claimed cancellation loss of about 39 digits.
- `paper_lambda_W.py`: reproduces W_paper = 0.76118158614967813520853721...

## Line-by-line audit of psi_decimal.py
- **Distribution.** Four equally likely labels (0.05, 0.85, 0.4, 0.4) give P(1/20) = 1/4, P(2/5) = 1/2, P(17/20) = 1/4. Correct.
- **Formulas.** nu_j, x_j = (3a/2)(nu_j - 1), M_j, mu_k and Psi_T match main.tex eqs. (moments), (psi) and Sec. 6 (lines 485-529, 544-607).
- **Rounding directions.** I checked every one. Powers of a and the sums use floor and ceil correctly, all factors being positive. x_lo uses floor on nu - 1 <= 0 times a positive constant. exp_pos_lo builds floor terms. exp_pos_hi uses ceiling terms plus the remainder t^{N+1}/(N+1)! / (1 - t/(N+2)), with t < N+2 asserted. The tail bound is correct. M_lo = floor(1/upper e^{t_big}) with t_big = -x_lo >= t, and M_hi is the mirror image. Correct.
- **mu_k sign split.** Correct. `D(int)` is exact.
- **Log.** The lower bound is the ceiling partial sum plus the tail z^{H+1}/((H+1)(1-z)); this tail bound is valid. `1 - z` and `ri*rj*rl` are evaluated in the default context, but they are exact, and the trap guarantees it.
- **W.** W_hi = ceil(-2a * Elo) is the upper bound on the correction, because -2a < 0 and Elo <= E. Correct.
- **Clamp.** max(0, L) is used, and L_k > 0 throughout (min 7.40e-3), so the result does not even depend on mu_k >= 0.

I found no rounding-direction error.

## Bug-story check
I built `mutant_unary_minus.py`: unary minus in place of copy_negate, traps off. It reproduces the claimed symptom: min L_k = -2.518e7 while the reported widths stay about 1e-92. With traps on (`mutant_trap.py`), the same mutation raises `decimal.Inexact`. Claim confirmed.

## Independent recomputation (different method), `indep_int.py`
- Exact Fraction values for nu_j and x_j.
- Binary fixed point at 2^-700 (2^-1100 for T = 512), using integer floor and ceil.
- e^{-t} by the **alternating** Taylor series bracketed by consecutive partial sums. There is no inversion and no geometric remainder.
- Log by an exact Fraction Taylor sum with H = 400 plus the tail.

Results (`indep_T128.txt`, `indep_T512.txt`), with two-sided enclosures agreeing to all 40 printed digits:
- Psi_64 = +1.0886479435443554961740064557835e-4
- Psi_128 = -1.12025452384297593015926085842795159e-5. The verifier's U lies inside my enclosure, which has width about 1e-88.
- Psi_256 = -2.67091892875434451889992564471773e-5
- Psi_512 = -2.84018627444671851431567165184189e-5
- W = 0.7611815516097718765254786665878896...

Every key number is confirmed.

## Lean-side V + W (the verifier labelled it an estimate)
`paper_VW_exact.py` mirrors `GridExponential.bounds (2^320) 160` and the rounding to the 2^160 grid in NumericalMoments.lean, with lambda at H = 32. It computes V + W exactly as a Fraction:

    V + W = -1.11680053026...e-5 <= -1/100000   (margin 1.168e-6)
    V_paper - V_true = 2.95e-14

The verifier's "at most about 1e-9" bound on the grid shift is valid but very conservative. Its estimate of -1.1168e-5 is correct.

This assumes my reimplementation is faithful to the Lean definitions I read. I did not run Lean.

## Comparison with the author
I checked this with exact Fractions from results/certificate_4.268.json:
- psi_upper - U = 1.18966e-29. Almost all of it is edge_upper, which is the correction rounded up to 33 digits: edge - W = 1.1886e-29.
- vertex_upper + edge_upper = psi_upper exactly.
- Display values match the table in main.tex.

## Corrections and concerns
1. **"Method differs from the paper" is only partly true.** The exp method (e^x = 1/e^{-x}, Taylor with the geometric remainder t^{N+1}/(N+1)!/(1 - t/(N+2))) is the same as the author's own Python cross-check: `src/certificate.py` `exp_bounds`, which main.tex Sec. 6 also describes as "rational Taylor enclosures". It differs from the Lean squaring recursion, and its log enclosure differs from the author's atanh-type `log_unit`. The arithmetic (decimal) is the verifier's own. My alternating-series run removes this concern for the numbers.
2. **An unsupported claim in NOTES.md.** It says a "Decimal.ln at 60 digits" cross-check was done, but no such code appears in the delivered files. It is non-rigorous and immaterial.
3. **Clean room cannot be verified from the filesystem.** Access times look relatime-like: src/certificate.py was last accessed at clone time, and the JSON was first accessed at 20:15:14. All of the verifier's files have mtimes from 20:15:42 onward, so the order cannot be established. Since the numbers are independently reproduced to 40 digits, this does not affect correctness.
4. **The verifier did not check analytic correctness** (Sections 2-5 and 7) or the Lean proof, and says so.
