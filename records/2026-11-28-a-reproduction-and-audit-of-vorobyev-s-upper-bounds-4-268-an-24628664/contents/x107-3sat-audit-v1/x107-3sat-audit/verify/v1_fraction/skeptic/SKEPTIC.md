# Skeptic review of num-v1-fraction (v1 certificate, alpha = 1067/250)

Files in this folder:
- `v1_certificate_copy.py`: verbatim copy of the verifier's script. I reran it with `python3 -I`, and `result_v1.json` and `enclosures_v1.json` came out byte-identical to the verifier's.
- `skeptic_check.py`: my own code, written from main.tex Sec 5-6.
  - Part A re-implements the Sec 6 recipe in a different way (W uses the 10 distinct products with their multiplicities).
  - Part B is a rigorous two-sided bracket of Psi_128 by a different method. exp uses 1400-bit fixed-point Taylor with directed rounding and a proved tail bound of at most 2 t_{N+1} for N = 700 and y <= 7. log(1-z) uses 400 terms with tail in [z^401/401, z^401/(401(1-z))]. mu_k >= 0 (main.tex l.513) gives mu_k^2 in [max(0,L_k)^2, U_k^2].
  - Part C gives the rigorous sign of Psi_128 at alpha = 4.267875 and 4.267876.
- `skeptic_T.py`: the same bracket for T = 96 and T = 160.
- `author_vs_rig.py`: checks that the author's JSON bounds really lie above the rigorous Psi.
- Output: `skeptic_result.json`.

## Confirmed (rigorously, exact rationals)
- The recipe V and W match the verifier's fractions **exactly** (`A_V_equals_verifier_exactly`, `A_W_equals...` are True). V + W = -1.11680053026541820338e-5 <= -1e-5 holds, with 1.168e-6 to spare.
- Psi_128(4.268) lies in [psi_lo, psi_hi] with width 6.5e-89. Its value is -1.12025452384297593015926085842795159475e-5, so the verifier's "estimate" is in fact correct to all digits printed.
- Site part = -0.761192754155010306284780259196473889060337146. Clause part = +0.761181551609771876525478666587889609544389643.
- The recipe looseness is V+W - Psi_128 = 3.45399357755772677e-8. Of this, V - site = 2.95e-14 and the rest comes from the lambda tail. Confirmed.
- All true mu_k > 0, with min mu_128 = 0.00740437711612. All recipe L_k > 0, with min L_128 = 0.0074043769930. Confirmed.
- Psi_96(4.268) = +1.3289317640738e-5 > 0 and Psi_160(4.268) = -1.9960933999253e-5. Both are rigorous brackets. Confirmed.
- Psi_128(4.267875) is in +3.7999e-8 (+-1e-80) and Psi_128(4.267876) is in -5.1924e-8. So by continuity a root lies in (4.267875, 4.267876), which agrees with alpha* ~ 4.2678754226. Uniqueness and monotonicity are NOT proved, by them or by me.
- The author's JSON bounds really are upper bounds: Va - site = +3.5e-73 and Wa - clause = +1.19e-29. Both are >= 0.
- The Lean definitions in lean/SatUpper match the recipe: GridExponential.bounds, NumericalMoments (2^320, 160 squarings, 2^160), LogEnclosures.logOneSubLower x 32, NumericalLogs.edgeUpper, VertexEnclosures.vertexUpper, Witness (alpha = 1067/250, cutoff 128, roundedUpper = -1/10^5), and Obligations.badMass/markMoment. I checked definitions only, not proofs. There is no build output for v1 Lean.

## Refuted / corrected
1. **NOTES.md (d) is logically wrong.** It says the step max(0,L_k)^2 <= mu_k^2 "needs mu_k >= 0" and "Without mu_k >= 0 the step fails". That is false. If L_k <= mu_k, then max(0,L_k)^2 <= mu_k^2 holds for every real mu_k:
   - if L_k < 0, the left side is 0 <= mu_k^2;
   - if L_k >= 0, then 0 <= L_k <= mu_k.
   The author's Lean lemma `VertexEnclosures.clamped_square_le` proves exactly this. Its docstring reads "Squaring a clamped lower endpoint needs no sign assumption on the target". The manuscript's "Since mu_k >= 0" (l.588) is a harmless, unnecessary hypothesis. The verifier should have flagged it, not endorsed it. This does not affect the verdict. (mu_k >= 0 IS needed for my two-sided bracket, but that is not the recipe.)
2. **"The author's W_a exceeds my clause-part estimate by about 1e-26" is off by a factor of about 1000.** The exact difference is 1.18966e-29. Minor.

## Independence
- The method is the author's own Sec 6 recipe. The task required that, so agreement with the Lean witness is a check of arithmetic, not of method. My Part B gives an independent method and agrees.
- File access times are consistent with the claimed order. results/certificate_4.268.json was last accessed at 20:15:14, after psi_estimate.out (20:14:46) and before compare.py (20:15:24). The src/*.py atimes are all 20:04:08, one second after the clone, which looks like a bulk read at clone time. That neither proves nor disproves that the verifier read src/.
- The claim "re-derived Sec 5 identities by hand" is not backed by any file. It is unverifiable. I re-read Sec 5.2 (eqs moments/mixed/musquare) and the argument is standard Poisson thinning. I found no error, but this is outside a numeric audit.

## Not checked
Sections 2-4 (cubic inequality, comparison model), the Lean proofs and build, and MMZ 4.26675 (the verifier did not claim it).
