# Skeptic audit of verifier `num-v2-fraction` (X-107 v2, alpha = 853357/200000)

Scope: try to refute the main claims of ../NOTES.md and ../psi_v2.py. Nothing in ../ or lit/ was edited.

## 1. Reproduction
`python3 -I ../load_poly.py` and `python3 -I ../psi_v2.py`, run from this folder, reproduce run_main.txt
exactly: PSI_UPPER <= -714808969086315/2^80 and PSI_LOWER >= -714809047867817/2^80.

## 2. Functional versus Lean statements (read by me)
- `PolynomialCriterion.upperBound`: hminor is P <= -log(1-x) on Ico 0 1. hneg is
  `site P (moment mu) r alpha + r*alpha*tsum m(h+1)^(r+1)/(h+1) < 0`.
- `site = -expected P (sideMoment m r ((r+1)alpha/2))`, with `expected P s = sum_h coeff_h * s_h^2`. The h=0 term
  drops out because coefficients[0] = 0.
- `ContinuousCriterion`: rowMoment = sum (-1)^l C(j,l) m_l^r, productMoment = exp(a(row-1)),
  sideMoment = sum (-1)^j C(h,j) productMoment.
- `Quadratic.measure` = base(1,4/3) (the pushforward of Mathlib's betaMeasure) with density weight/(663/35),
  where weight = 24-34x+37x^2. This gives rho = (140/1989)(1-x)^(1/3) w(x).
- Assembly: `upperBound` calls `PolynomialBounds.rational_upperBound` with `fromArray coefficients`.
  `polynomial_minorant` comes from `square_minorant` with R = `squareCoefficients`.
  `array_coeff` shows that coefficients[h] is the coefficient of x^h, so the order is not reversed.

Psi_v2 in NOTES.md section 1 is exactly the Lean hneg with r = 2. CONFIRMED.

## 3. Independent recomputation (skeptic_psi.py; it shares no code with the verifier)
- Own parser: it counts every token per comma-separated item, rather than taking one regex match per line.
  Same P (193 entries) and R (96 entries). The exact identity P(0)=0, P'=2R-(1-x)R^2 holds.
- Moments come from Beta integrals B(n+1,4/3) = n!/prod(4/3+i), not from the u/f recurrence. They are equal to the
  verifier's moments and to Lean's `multiplier` closed form for h <= 194, and m_0 = 1.
- exp comes from libmpdec `Context.exp` at 700 digits, which is documented as correctly rounded. Inputs are rounded
  outward and outputs widened by 3 ulp. After that everything is exact Fraction arithmetic. All S_h lie in (0,1).
- Correction: the finite part uses directed fixed point at 2^-400 on B_h. The tail uses a DIFFERENT proved bound:
  1-z <= e^-z and sum 1/(i+7/3) >= log((h+7/3)/(N+7/3)) give u_h/u_N <= ((N+7/3)/(h+7/3))^(4/3).
  Hence tail <= (315/221)^3 u_N^3 (N+7/3)^4 (1/N^5 + 1/(4N^4)) = 7.640e-18 at N = 20000.
  Their tail is 7.636e-18, and the finite parts agree to 4e-97.
- Result (run_main_700.txt): Psi_v2(853357/200000) is in [-714809047867817, -714808969048231]/2^80.
  The upper end differs from the verifier's by 3.8e4 units of 2^-80, all of it from my slightly weaker tail.
  CONFIRMED: negative.
- Line-by-line check of their method. exp parity: n odd gives a lower bound and n even an upper bound when y <= 0;
  the stopping rule respects parity. The magnitude rounding is directed correctly and the squarings use floor/ceil.
  In the S_h interval, odd j uses the opposite endpoint. The site sign rule is min square for c >= 0 and
  max square for c < 0. Their telescoping tail proof also holds: 1-(1-t)^3 >= 3t(1-t), and h t_h (1-t_h)
  increases in h. Precision: the S width is at most 2^-1407, against |c_h| <= 2^441. I found no errors.

## 4. alpha* bracket and scan (run_alpha_*.txt, my code, 600 digits)
- At alpha = 533348124201/125000000000 (4.266784993608), Psi is in [5.3879e-14, 5.3944e-14] > 0.
- At alpha = 4.266784993609, Psi is in [-3.8632e-14, -3.8567e-14] < 0.
  The sign-change bracket is CONFIRMED.
- Psi(4.2667) = +7.8628e-6, Psi(4.2668) = -1.3883e-6 and Psi(4.267) = -1.9891e-5. These match their estimates, and
  the slope is about -0.0925.

## 5. Independence
- `ls -lTu` atimes: every author .py in bound-4266785 (generate_polynomial_witness.py, certificate/*.py,
  lean/*.py) still shows the clone time 20:04:07, so no author Python was read after the clone.
- certificate/polynomial-certificate.json was accessed at 20:15:32. The verifier says it opened this file to list
  its keys.
- Files in results/ (lean-verification.json at 20:22:51, the polynomial-*.json files at 20:25:38) and
  certificate/mpfr-crosscheck.json (20:25:38) were accessed AFTER the verifier's run_main.txt (20:16). The atime
  cannot show which process read them: other audit agents and the main session are active. Even if the verifier
  read them, its headline number was already on disk before then. The alpha_root work (20:38) came later.
  This is weak evidence and cannot be attributed to anyone.
- Method overlap: the tail constant 315/221 and the moment closed form appear verbatim in the author's
  Quadratic.lean, which the verifier was told to read. Its tail derivation is its own: a different formula from the
  author's `BetaCertificate.tail`. The overall approach (Taylor series, squarings, outward rounding) is generic, and
  the author also uses Taylor terms plus squarings. My recomputation removes that overlap, since it uses decimal exp
  and a different tail.
- P is the author's, which the task allows. Its minorant property is checked exactly.

## 6. Residual caveats (not refutations)
- Only the real inequality was checked. The Lean proof of the criterion, and whether `UpperBound` matches the
  intended model, were not audited here.
- My exp rigor relies on libmpdec's documented correct rounding. The 3-ulp slack makes it robust to a 1-ulp slip,
  and an independent Taylor-based implementation (theirs) agrees to 1e-96.
