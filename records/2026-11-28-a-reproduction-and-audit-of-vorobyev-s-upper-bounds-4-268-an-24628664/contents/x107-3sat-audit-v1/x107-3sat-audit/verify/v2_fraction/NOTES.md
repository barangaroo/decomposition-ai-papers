# X-107 v2 clean-room verifier V3 (exact rational arithmetic)

Claim: random 3-SAT at alpha = 853357/200000 = 4.266785 is unsatisfiable w.h.p. (repo tag v2.0.x, bound-4266785/).

## 1. Which real inequality the Lean proof needs (read from statements only)

Chain: `SatFinal.satisfiabilityProbability_tendsto_zero` <- `Numerics.upperBound_4266785`
<- `PolynomialNumerics.Checks.upperBound` <- `PolynomialBounds.rational_upperBound`
<- `PolynomialCriterion.upperBound (mu := Quadratic.measure) (P := realPolynomial (fromArray coefficients)) (r := 2)`.

`PolynomialCriterion.upperBound mu P r alpha` needs
* (hminor) P(x) <= -log(1-x) for x in [0,1);
* (hs) summability of m_{h+1}^{r+1}/(h+1);
* (hneg) `site P m r alpha + r*alpha*sum_{h>=0} m_{h+1}^{r+1}/(h+1) < 0`,
  with `site P m r alpha = -expected P (sideMoment m r ((r+1)alpha/2))`,
  `expected P s = sum_h coeff_h(P) * s_h^2`.

With r = 2 (k = 3) and `Quadratic.measure` = Beta(1,4/3) reweighted by (24-34x+37x^2)/(663/35),
i.e. density rho(x) = (140/1989)(1-x)^{1/3}(24-34x+37x^2):

    Psi_v2(alpha) = - sum_{h=1}^{192} c_h S_h^2  +  2 alpha sum_{h>=1} m_h^3 / h

    m_a  = E R^a                                  (R ~ rho)
    nu_j = rowMoment m 2 j = sum_{l<=j} (-1)^l C(j,l) m_l^2  = E(1-RR')^j
    M_j  = productMoment = exp(lam (nu_j - 1)),   lam = 3 alpha / 2
    S_h  = sideMoment = sum_{j<=h} (-1)^j C(h,j) M_j
    c_h  = coefficients of P (Lean `Data.coefficients`, c_0 = 0, degree 192)

The Lean theorem is: Psi_v2(853357/200000) < 0  ==>  UpperBound 3 alpha.
(The Lean numerics then bound Psi_v2 above by a rational; I did not use those tables.)

Role of P: in the finite-law site argument, the per-vertex entropy contribution is
log(1 - (1-delta) X) with X = conflict = (1-A)(1-B) in [0,1] (product of the two sides of a vertex);
`exists_softened_bound` turns P <= -log(1-x) into log(1-(1-delta)x) <= -P(x) + K delta, and
E P(X) = sum_h c_h E X^h = sum_h c_h S_h^2 because the two sides are independent Poisson objects with
equal h-th moments S_h (`integral_conflict`). So P replaces the infinite series -log(1-x) = sum x^h/h
(the v1-type functional, truncated at T with weights 1/h) by a degree-192 polynomial minorant with
arbitrary-sign coefficients; any polynomial minorant is admissible, and a better minorant (closer to
-log(1-x) where the law of X lives) gives a smaller Psi.

## 2. Minorant check (load_poly.py, exact Fraction)

* R taken from `certificate/polynomial-seed.json` (96 coefficients / 2^128); equals Lean `squareCoefficients` exactly.
* P = Lean `coefficients` (193 entries), P(0) = 0.
* P' == 2R - (1-x)R^2 checked coefficient by coefficient in exact rationals: TRUE.
* Then d/dx[-log(1-x) - P(x)] = 1/(1-x) - 2R + (1-x)R^2 = (1-(1-x)R)^2/(1-x) >= 0 on [0,1), and the
  difference vanishes at 0, so P(x) <= -log(1-x) on [0,1). (Same argument as Lean `square_minorant`.)
* |c_h| up to ~2^441, 94 negative coefficients: Sum c_h S_h^2 has huge cancellation, so S_h is needed
  to ~2^-1400 absolute; that is why everything below is at W = 1600 bits.

## 3. Moments (exact)

u_h = B(h+1,4/3)/B(1,4/3) = prod_{i<h} (3+3i)/(7+3i), B(1,4/3) = 3/4,

    m_h = (140/1989)(3/4) [24 u_h - 34 u_{h+1} + 37 u_{h+2}] = f_h u_h,
    f_h = (105/1989)[24 - 34 q1 + 37 q2], q1 = (3h+3)/(3h+7), q2 = q1 (3h+6)/(3h+10).

Checked m_0 = 1 exactly; nu_0 = 1; float quadrature agrees with m_1, m_2, m_5 to 1e-11 (estimate only);
also m_h equals the Lean closed form u_h * 35(81h^2+299h+442)/(221(3h+7)(3h+10)) for h <= 192.
w(r) = 24-34r+37r^2 > 0 (discriminant < 0) and w <= 27 on [0,1] (convex, endpoint values 24, 27).

nu_j for j <= 192 computed as exact Fractions.

## 4. exp enclosures (psi_v2.py: exp_lo_hi)

x_j = lam (nu_j - 1) exact rational <= 0, rounded outward to scale 2^W (W = 1600).
y = x / 2^12 exact at working scale 2^(W+76). Taylor partial sums of e^y with Lagrange remainder
e^xi y^{n+1}/(n+1)!: for y <= 0 the partial sum with n odd is a lower bound, n even an upper bound.
Terms bounded by floor/ceil fixed-point recursions, signs handled with directed rounding; then 12
squarings with floor (lower) / ceil (upper); final outward rounding to scale 2^W. Monotonicity of exp
gives [L(xl), U(xu)] containing M_j. Resulting S_h enclosure widths <= 2^193 * 2^-1600.
S_h: lower = sum_even C(h,j) L_j - sum_odd C(h,j) U_j, upper symmetric.
Site lower bound: c_h >= 0 uses min square over the S_h interval (0 if it straddles 0), c_h < 0 uses max square.
(All S_h intervals are inside (0,1) and strictly decreasing in h, as they must be for moments.)

## 5. Correction 2 alpha sum m_h^3/h with proved tail

Finite part h = 1..N-1 (N = 20000 default; 40000 also run): u_h upper by ceil recurrence
u_h = u_{h-1} * 3h/(3h+4) at scale 2^320, m_h <= ceil(f_h u_h), term <= ceil(m^3/h).

Tail h >= N. (i) m_h = (140/1989) int r^h (1-r)^{1/3} w(r) dr <= (140/1989) 27 B(h+1,4/3) = (315/221) u_h.
(ii) Let q_h = u_{h+1}/u_h = (h+1)/(h+7/3) = 1 - t_h, t_h = (4/3)/(h+7/3). Set g(h) = K u_h^3. Then
g(h) - g(h+1) = K u_h^3 (1 - q_h^3) >= K u_h^3 * 3 t_h (1 - t_h) (since (1-t)^3 <= 1 - 3t + 3t^2).
h t_h = (4/3) h/(h+7/3) and 1 - t_h both increase in h, so with K = 1/(3 N t_N (1 - t_N)) we have
g(h) - g(h+1) >= u_h^3/h for all h >= N. g(h) -> 0, so sum_{h>=N} u_h^3/h <= g(N) = K u_N^3. Hence

    sum_{h>=N} m_h^3/h <= (315/221)^3 u_N^3 / (3 N t_N (1 - t_N)).

N = 20000: tail <= 7.64e-18 (N = 40000: 4.77e-19).

A rigorous LOWER bound on the correction is the truncated sum with floor rounding (terms >= 0); together
with an upper bound on sum c_h S_h^2 this gives a rigorous lower bound on Psi_v2 too.

## 6. Results (run_main.txt; W = 1600, N = 20000; robust under W = 1200/2400, N = 5000/40000)

    sum c_h S_h^2          ~ 0.78936845824013  (enclosure width negligible)
    sum_{h>=1} m_h^3/h     ~ 0.09250155065803
    Psi_v2(853357/200000) <= -714808969086315 / 2^80  ~ -5.91276121e-10   (rigorous)
    Psi_v2(853357/200000) >= -714809047867817 / 2^80  ~ -5.91276186e-10   (rigorous)
    (N = 40000: [-714808974031166, -714808969107198] / 2^80)

So Psi_v2 < 0 at the claimed alpha: the real inequality required by the Lean proof holds.

Comparison (done only after the above was final): author's rational upper bound
-711954580248631/2^80 ~ -5.88916e-10. My enclosure lies below it (my upper bound is smaller by
~2.36e-12), consistent with the author's bound being a valid but slightly looser upper bound
(its tail is cut at 513 terms).

## 7. Best alpha for this exact certificate (alpha_root.py, run_alpha_root.txt)

Psi_v2 is DEcreasing in alpha near here (slope ~ -0.0925, estimate): Psi_v2(4.2667) ~ +7.86e-6,
Psi_v2(4.2668) ~ -1.39e-6, Psi_v2(4.267) ~ -1.99e-5 (estimates from rigorous enclosures).
Rigorous: Psi_v2 > 0 at alpha = 533348124201/125000000000 = 4.266784993608 and
Psi_v2 < 0 at alpha = 4266784993609/10^12 = 4.266784993609, so (by continuity) the zero lies in
[4.266784993608, 4.266784993609]; secant estimate alpha* ~ 4.2667849936086. Uniqueness of the zero is
not proved. The claimed alpha = 4.266785 sits only ~6.4e-9 above the smallest alpha this exact (rho, P)
pair can certify (in this neighbourhood).

## Files
* load_poly.py   - parses P, R (data), exact identity check
* psi_v2.py      - main rigorous computation (`python3 -I psi_v2.py [num den W N]`)
* alpha_root.py  - rigorous bracket of the zero in alpha
* scan.py        - coarse alpha scan (estimates)
* run_main.txt, run_alpha_root.txt - outputs

Not opened: any author Python, results/ JSON, or certificate JSON other than polynomial-seed.json
(only the R array) ; Lean Data.lean used only for the `coefficients` / `squareCoefficients` arrays.
