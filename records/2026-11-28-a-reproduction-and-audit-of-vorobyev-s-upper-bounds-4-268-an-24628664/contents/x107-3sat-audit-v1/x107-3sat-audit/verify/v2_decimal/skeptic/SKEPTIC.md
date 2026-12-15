# Skeptic review of V4 (num-v2-decimal), v2 claim alpha = 853357/200000

Folder: verify/v2_decimal/skeptic. V4's files were not edited. Its scripts write output
next to themselves, so I copied them into skeptic/rerun/ and ran the copies there
(python3.12 -I). My own independent code is skeptic/indep.py.

## 1. Target functional (checked against Lean)
- SatFinal/PolynomialCriterion.lean: `site P m r a = -expected P (sideMoment m r ((r+1)a/2))`,
  `expected P m = sum_h c_h (m h)^2`; `upperBound` needs hminor (P <= -log(1-x) on [0,1)),
  summability, and `site + r*alpha*sum_h m_{h+1}^{r+1}/(h+1) < 0`.
- SatKUpper/ContinuousCriterion.lean: rowMoment = sum_l (-1)^l C(j,l) m_l^r, productMoment =
  exp(a(row-1)), sideMoment = sum_j (-1)^j C(h,j) productMoment.
- With r = 2 this is exactly V4's Psi(P) = -sum c_h s_h^2 + 2 alpha sum m_h^3/h, a = 3alpha/2. CONFIRMED.
- Lean `u a b h = prod_{i<h} (a+i)/(a+b+i)` (SatKUpper/BetaMoments.lean:54); Quadratic.lean:100
  gives m_h = u(1,10/3,h)(81h^2+299h+442)/442. My first try used the wrong convention for u.
  My exact assert against the Beta form of the stated density caught that, so the check works.
  The corrected form equals the Beta form exactly for h <= 40 (indep.py asserts this).

## 2. Reruns of V4's code (copies)
- selftest.py: passes. MC agrees with s_1..s_5 to within 3e-4 (labelled estimate).
- partA.py 853357 200000 95 600 20000: same output. Psi in [-5.912761860607202e-10, -5.912761208757244e-10],
  ceil(Psi_hi*2^80) = -714808969048243. The R file is byte-identical to V4's.
- author_poly_check.py: the JSON is identical to V4's.

## 3. Independent recomputation (indep.py, no reuse of ivl.py)
Arithmetic: decimal floating point with ROUND_FLOOR/ROUND_CEILING contexts. exp comes from the
decimal module, which is documented as correctly rounded (half-even), widened by +-1 ulp with
next_minus/next_plus. Moments use the Lean closed-form ratio recurrence (a different route from V4's Beta recurrence).
Exact Fraction polynomial expansion; the minorant identity 1-(1-x)P'(x) = (1-(1-x)R(x))^2 is
checked as a full polynomial identity, not only at 3 points.
- V4's own degree-192 P (prec 700): Psi in [-5.9127618606072e-10, -5.9127612087572e-10],
  ceil(Psi_hi*2^80) = -714808969048243. Same as V4.
- Author's P (seed json): same Psi interval to 14 digits. Its site sum agrees with V4's to 28+ printed digits.
- Correction: my partial sums give the same C_lo = 0.0925015506580312177398834951547 and
  2alphaC_hi = 0.789368457648855523953533401268, the same as V4's to 30 digits.
- Taylor (prec 800): Psi_192 = +1.3200019292e-5, Psi_512 in [7.81273783e-7, 7.81273783e-7],
  Psi_1024 in [9.5587179030e-8, 9.5587179095e-8]. All positive. Same as V4.
- Taylor T=5120 (prec 2800): see section 6.

## 4. Author comparison claim
- The author's tail after H=512 is correction_upper/(2alpha) - sum_{1..512} m_h^3/h = 1.76990e-11 (exact
  rational arithmetic on the author's certificate number and my partial sum). The true tail is at least
  sum_{513..20000} = 1.742232e-11, and at most that plus 7.6e-18.
  So the author's upper bound on the correction is about 2alpha*2.77e-13 = 2.36e-12 loose. That accounts for
  -5.889e-10 against -5.913e-10. CONFIRMED. The author's formula in certify_polynomial.py l.45/59 is a
  cruder bound, (315/221)^3 raw^3/(H+1)(1+(7/3+H+1)/4), which is consistent with this.
- Caveat on V4's wording: the author's "independent_decimal_check.correction" (420 digits) is not
  an exact value of the correction. It includes the same loose tail bound, so it agrees with the
  author's rational upper bound and not with the true correction. V4 reported this correctly.

## 5. Rigour review of ivl.py / derivation.txt (line by line)
- Beta recurrence: floor/ceil products with positive factors. Valid. Q_h is algebraically correct.
- diff_table: [a]-[b] = [a.lo-b.hi, a.hi-b.lo] on exact integers. Valid.
- Clamps rho_j in [0,1] and s_h in [0,1]: valid. rho_j = E(1-R1R2)^j, e_j = E Z^j with
  Z = prod_{i<=N}(1-R1R2), N ~ Poisson(a), so s_h = E(1-Z)^h.
- Exponential: the lower bound truncates a positive series with floors. The upper bound ceils each step,
  stops at t <= 1, and adds 1 ulp for the remainder (needs z <= 1/2, and z <= 6.4/2^12 here). Squarings are ceiled.
  The reciprocal is rounded outward. Valid.
- Tail bound for the correction: B_{i+1}/B_i = 1-(4/3)/(i+7/3) <= exp(-(4/3)/(i+7/3)). The sum of 1/(i+7/3) is
  at least the integral. sum_{h>H} h^-5 <= 1/(4H^4). The density factor satisfies 24-34r+37r^2 <= 27 on [0,1]. All valid.
- The precision argument in derivation.txt is only heuristic, but rigour does not depend on it: the
  interval widths are computed, not assumed.
- Minor: the summary prints C_lo as 0.09250155065803121468 (a float rendering). The exact lower end is
  ...121773988... The printed value is still a valid but weaker lower bound. This does not matter.

## 6. Part B T=5120 / first negative T = 4230
- The rerun of V4's partB.py copy (5120, P=2560) is identical to V4's JSON apart from timing. It took 56 s here,
  against the 379 s V4 reported, probably because V4's machine was under load.
- Independent indep.py taylor 5120 2800 (11 min). For the lower end of exp it uses exp(x_lo) >= exp(x_hi)(1-(x_hi-x_lo)),
  which is valid because exp(-d) >= 1-d. Results:
  Psi_4096 in [1.2078371113e-10, 1.2078377631e-10] (positive); Psi_4229 in [7.826e-13, 7.827e-13] (positive);
  Psi_4230 in [-6.0289e-14, -6.0224e-14] (negative); Psi_5120 in [-5.0879316284e-10, -5.0879309766e-10].
  The first T with a rigorous negative value is 4230. All of these match V4.

## Verdict
No main claim of V4 is refuted. Each rigorous number I checked was reproduced by separate code that
uses a different arithmetic, a different moment route and a different summation. The issues are minor:
the degree-scan file is unlabelled, the summary prints a float for C_lo, the author comparison came before
the deg-512 run, and V4 did not check MMZ (I checked it here and it holds). Out of scope, for V4 and for me: the soundness of the Lean
framework (de-Poissonization, the model statement) and whether Lean's mu really is the stated density.

## 7. Degree scan file
partA_degree_scan.txt has unlabelled rows from failed runs: deg 384 at +2.87e71 and deg 512 at +1.40e166.
These look like runs where the Cholesky step at prec 520 lost precision, so the R was bad. The bounds are
still valid, just useless. The JSONs that were kept (P = 800/1000/1300) give -1.0175e-9, -1.0950e-9 and
-1.1002e-9, as V4 reports. This is a documentation gap only.

## 8. Independence
- V4 uses the author's architecture (P' = 2R-(1-x)R^2 from the README and Lean, H truncation, the same
  functional). That was allowed by the task. Its R optimisation code is its own; the author's generator
  does not contain the seed optimiser. Its own R lands on essentially the same optimum as the author's,
  since the two site sums agree to about 70 digits. This is expected, because the quadratic optimum is unique.
- Timestamps: the core results (d95 at 20:20, partB at 20:19/20:26) come before author_poly_check (20:29).
  The deg-512 run (20:34) and derivation.txt (20:30) come after it. So "numbers final before comparison"
  holds for the headline claim but not for the whole degree scan.

## 9. External claim
MMZ (arXiv cs/0309020, Random Struct. Alg.) eq. (43): "alpha_c(3) = 4.26675 +- 0.00015". I extracted
this from the PDF. V4's estimate of about 4.26678 lies inside that interval. CONFIRMED. V4 itself had not checked it.
