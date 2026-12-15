# V2 clean-room decimal-interval check of the v1 certificate (alpha = 1067/250)

Files: `psi_decimal.py` (the verifier), `paper_lambda_W.py` (the paper's own log enclosure W),
`run_p130_T128.txt`, `run_p250_T128.txt`, `run_p260_T512.txt`, `run_paper_lambda_W.txt`.
Run: `/usr/bin/python3 -I psi_decimal.py PREC TMAX` (stdlib only, under 4 s).

Clean room: before the numbers below were final I read only main.tex Sections 5 and 6 (the definitions).
I did not open src/, certificate/ or generate_* files. I opened results/certificate_4.268.json only afterwards, to compare.

## Result
Rigorous, with Python `decimal` and directed rounding, at 130 and at 250 digits (the two agree to every printed digit):

    Psi_128 <= U = -1.120254523842975930159260858428e-5   (the exact decimal is in run_p130_T128.txt)
    U <= -1e-5 : TRUE (margin 1.2025e-6)

The enclosure has two sides. The lower and upper bounds agree to more than 30 significant digits, so this is the value of Psi_128 itself:
  site part      -sum mu_k^2/k   = -0.7611927541550103062847802591965...
  correction  -2a E log(1-R1R2R3) = +0.7611815516097718765254786665879...
  E log(1-R1R2R3)                 = -0.08917309648661807363231943141845...

## Method (differs from the paper)
All arithmetic runs in two `decimal.Context`s: ROUND_FLOOR for lower endpoints and ROUND_CEILING for upper endpoints.
The default context traps Inexact and Rounded, so any operation that slips into the default context and rounds raises an error.
There is no Fraction, no float and no repeated squaring.

1. **nu_j.** The 16 values a = 1 - r_i r_l are exact short decimals in (0,1). Powers a^j are formed by repeated multiplication, rounded down for the lower endpoint and up for the upper. Every factor is positive, so the products are monotone and the bounds hold by induction. The two sums are divided by 16, rounded down and up respectively.
2. **x_j = 6.402 (nu_j - 1).** Here 3*alpha/2 = 6.402 exactly. The map is increasing in nu_j, so x_lo comes from nu_lo with floor rounding and x_hi from nu_hi with ceiling rounding. Also x_j <= 0.
3. **exp.** Write e^x = 1/e^t with t = -x in [0, 6.41]. For e^t:
   - Lower bound: the Taylor partial sum sum_{n<=N} t^n/n!. The terms come from the recursion term_n = term_{n-1}*t/n with floor rounding. Each rounded term is at most t^n/n!, by induction, because all quantities are positive.
   - Upper bound: the same sum with ceiling rounding, plus the remainder bound sum_{n>N} t^n/n! <= t^{N+1}/(N+1)! * sum_m (t/(N+2))^m = t^{N+1}/(N+1)! * (N+2)/(N+2-t). This needs t < N+2, which is asserted. It is evaluated with outward rounding.
   - The stopping rule (n > 2t+10 and term < 10^-(P+20) * sum) affects only tightness, not validity.
   - Then M_j is in [floor(1/up(e^{-x_lo})), ceil(1/low(e^{-x_hi}))]. This uses only that exp is monotone.
   - Check: at 130 digits the maximum width of an M_j interval is 9.7e-129.
4. **mu_k = sum (-1)^j C(k,j) M_j.** C(k,j) is an exact integer. L_k adds C*M_lo (rounded down) for even j and subtracts C*M_hi (rounded up) for odd j. U_k does the reverse.
   - Cancellation bound: |terms| <= C(k,j) <= C(128,64) < 2.4e37, and sum_j C(k,j) = 2^k <= 3.4e38. The enclosure width is therefore at most 2^k * max_j width(M_j) plus 2(k+1) roundings, each at most one ulp at magnitude <= 2.4e37 (about 1e-92 at 130 digits). That totals below 1e-89. At most about 39 of the 130 digits are lost.
   - Observed maximum width of a mu_k enclosure: 8.5e-92 at 130 digits, 1.7e-106 at 260 digits with T = 512.
   - Validity does not depend on this bound. The interval arithmetic carries the error automatically; the bound only explains why the result is tight.
5. **Squaring.** Squaring uses 0 <= mu_k (paper eq. musquare: mu_k = E(1-A_v)^k), via max(0,L_k)^2 <= mu_k^2 <= U_k^2. At T = 128, min_k L_k = 7.40e-3 > 0, so the clamp never fires.
6. **log.** The lower bound of log(1-z) for each of the 64 equally likely z = r_i r_j r_l (exact decimals, z <= 0.614125) is

       -sum_{h<=600} z^h/h  -  z^601/(601 (1-z)).

   The tail bound is sum_{h>H} z^h/h <= z^{H+1}/((H+1)(1-z)). That tail is below about 1e-127, so the bound is sharp to the working precision. The paper's lambda is cruder: H = 32 with tail z^33/(1-z). The upper bound uses the plain partial sum. Since -2a < 0, the upper bound on the correction is -2a * (lower bound on E log). A correctly rounded `Decimal.ln` at 60 digits gives the same E log, as a non-rigorous cross-check.
7. **Combining.** Psi_T upper = (-sum floor(max(0,L_k)^2/k)) + ceil(-2a*E_lo).

## Bug found and fixed during this work (a lesson for other verifiers)
The first draft wrote `-x` (unary minus) on 130-digit Decimals. Python evaluates unary minus, and any binary operator, in the *default* context: precision 28, ROUND_HALF_EVEN. That silently cut x_j to 28 digits and made the M_j wrong by about 1e-30.
After the 2^128 cancellation, the mu_k came out as large as -2.5e7. The interval widths still looked tiny, because the rounding happened outside the interval bookkeeping.
The fix: use `copy_negate()`, which is exact, and route every operation through DF or DC. The default context now traps Inexact and Rounded, so this kind of bug cannot recur silently. Anyone checking a decimal-based verifier should check it for this bug.

## Truncation cost
These are rigorous two-sided enclosures from the same script at 260 digits, shown rounded:

| T   | site part             | Psi_T          |
|-----|-----------------------|----------------|
| 64  | -0.76107268681541744  | +1.08865e-4  (positive: the certificate fails at T = 64) |
| 128 | -0.76119275415501031  | -1.12025e-5  |
| 256 | -0.76120826079905942  | -2.67092e-5  |
| 512 | -0.76120995347251634  | -2.84019e-5  |

As T grows, Psi_T decreases toward a limit near -2.85e-5. That limit is an estimate, not proved. T = 128 captures about 39% of that limiting negativity. The margin below -1e-5 at T = 128 is only 1.2e-6.

## The Lean-side inequality V + W <= -1e-5 with the paper's lambda
The Lean statement uses W built from lambda with H = 32, which is cruder.
- `paper_lambda_W.py` encloses that W rigorously: W_paper = 0.7611815861496781352085... That is 3.45e-8 above the true correction.
- My exact site part gives V + W_paper ~= -1.11680e-5.
- That figure is an estimate, for two reasons. The paper's V uses exp intervals rounded to the grid 2^-160. After the 2^128 cancellation this widens L_k by at most about 2^128 * 2^-159 ~ 5e-10, which shifts V by roughly 1e-9 at most; I estimated this but did not compute it rigorously. Also, I did not recompute the paper's V itself.
- So the inequality in Lean should hold with a margin of about 1.17e-6. Lean decides it in any case.

## Comparison with the author (done after my numbers were final)
results/certificate_4.268.json gives:
- vertex_upper = -0.7611927541550103
- edge_upper = 0.7611815516097719
- psi_upper = -1.1202545238429759e-5
- certified_negative = true

These agree with the paper's table (-0.7611927541550103, +0.7611815516097719, sum -0.000011202545238429759).
The author's exact psi_upper is above my upper bound by 1.19e-29. So the author's bound is valid and slightly looser, consistent with my two-sided enclosure.
Agreement: all 17 printed digits of each table entry.
