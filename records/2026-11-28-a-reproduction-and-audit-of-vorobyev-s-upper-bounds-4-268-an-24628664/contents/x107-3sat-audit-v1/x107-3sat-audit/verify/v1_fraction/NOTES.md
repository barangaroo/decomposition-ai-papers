# V1 clean-room check of the v1 certificate (alpha = 1067/250), Section 6 of arXiv:2610.10599 v1

Files: `v1_certificate.py` (exact Fraction recipe), `result_v1.json` (exact V, W, V+W),
`enclosures_v1.json` (l_j, u_j, L_k), `psi_estimate.py` / `psi_estimate.out` (labelled estimate),
`check_lambda.py`, `compare.py` / `compare.out` (comparison with the author's JSON, done last).
The code was written from main.tex Section 6 only. I did not open the author's src/, certificate/ or results/
until after the numbers below were final.

## 1. Exact result (Python 3.9 `fractions`, about 3 s)
- V   = -0.76119275415498078939057105742435060119... (exact fraction in result_v1.json, denominator 498 bits)
- W   = +0.76118158614967813520853721409644762003...
- V+W = -0.0000111680053026541820338433279029811611... (denominator 762 bits)
- V+W + 1/100000 = -1.168005302654...e-6 < 0, so **V+W <= -1/100000 holds exactly**.
- Every L_k is positive (no k needs the max(0, .) clamp). min_k L_k = L_128 = 0.0074043769930008513...
- Largest enclosure width u_j - l_j = 1.37e-48. (Decimals are truncated, not rounded; the fractions are exact.)

## 2. Enclosure claims: proofs

**(a) I_t(x) encloses e^x and has nonnegative endpoints, for every rational x < 2^t (so for every x <= 0).**
If you unroll the recursion, I_t(x) is t outward-rounded squarings applied to I_0(x/2^t). This is what the
code and the Lean `GridExponential.bounds` both compute.
Base case: write y = x/2^t < 1. Then 1+y <= e^y and 0 < e^y, so max(0,1+y) <= e^y. Also
0 < 1-y <= e^{-y}, and inverting gives e^y <= 1/(1-y). Both endpoints are >= 0.
Step: suppose 0 <= l <= e^{x/2} <= u. Squaring keeps order on [0, inf), so l^2 <= e^x <= u^2.
Then D_s(l^2) = floor(s l^2)/s <= l^2, and D_s(l^2) >= 0 because l^2 >= 0 means floor(s l^2) >= 0.
Also U_s(u^2) = -D_s(-u^2) >= u^2. QED.

**(b) Outward rounding to the grid 2^160 keeps the enclosure.** D(l) <= l <= e^x <= u <= U(u), and D(l) >= 0
as in (a). Every x_j <= 0 because nu_j <= 1 (each 1 - r_i r_l lies in [0,1]), and nu_0 = 1, x_0 = 0.

**(c) L_k <= mu_k.** By eq. (moments), mu_k = sum_j c_kj M_j with M_j = exp(x_j), and M_j lies in [l_j, u_j].
If c >= 0 then c l_j <= c M_j. If c < 0 then c u_j <= c M_j. Sum over j. This step depends on the identity
M_j = E A_v^j = exp((3 alpha/2)(nu_j - 1)) from Section 5. I re-derived it by Poisson thinning: the number of
sites in S_{v,0} is Poisson(3 alpha n * 1/(2n)) = Poisson(3 alpha/2), and the factors (1 - R_2 R_3)^j are iid
with mean nu_j. I also checked that the four equally likely labels (1/20, 17/20, 2/5, 2/5) give the law (eq:law).

**(d) max(0,L_k)^2 <= mu_k^2 needs mu_k >= 0.** This comes from mu_k = E(1-A_v)^k with
A_v = prod(1 - R_2 R_3) in [0,1] (end of Sec. 5.2, after eq. (musquare)). If L_k < 0, the left side is
0 <= mu_k^2. If L_k >= 0, then 0 <= L_k <= mu_k and squaring keeps order. Hence
V >= -sum_{k<=128} mu_k^2/k, so V is an upper bound on the site part. Without mu_k >= 0 the step fails
(squaring is not monotone on negatives). The manuscript states this condition and handles it correctly.
Numerically it is never needed here, because all L_k > 0.

**(e) lambda(z) <= log(1-z) on [0,1).** log(1-z) = -sum_{h>=1} z^h/h, and
sum_{h>=33} z^h/h <= sum_{h>=33} z^h = z^33/(1-z). So log(1-z) >= -sum_{h=1}^{32} z^h/h - z^33/(1-z) = lambda(z).
All 64 products r_i r_j r_l lie in [0, 4913/8000], inside [0,1) (checked exactly). Then
-2 alpha E log(1-R_1R_2R_3) = -(2 alpha/64) sum log(...) <= -(2 alpha/64) sum lambda(...) = W.

Assembly: Psi_128 = (site part) + (clause part) <= V + W <= -1/100000.

**Nothing false found** in the Section 6 recipe or its enclosure lemmas. Two small remarks:
- The claim "for x < 2^t" is correct as stated. The base case only needs x/2^t < 1.
- The Section 6 argument depends on the Section 5 moment identities (mu_k = alternating sum of exp(x_j),
  E[((1-A)(1-B))^k] = mu_k^2, which uses Poisson independence of S_{v,0} and S_{v,1}). I checked these by hand
  but did not audit them formally. They are outside the rational certificate.

I read the Lean definitions (GridExponential.bounds, NumericalMoments.bounds with 2^320 / 160 / 2^160,
LogEnclosures.logOneSubLower x 32, NumericalLogs.edgeUpper, VertexEnclosures.vertexUpper,
Witness.roundedUpper = -1/10^5, Obligations.badMass). They match the manuscript recipe that I implemented.

## 3. Labelled estimate (NOT rigorous; 200-digit Decimal, no propagated error bound)
- site part   = -0.761192754155010306284780259196473889060337146
- clause part = +0.761181551609771876525478666587889609544389643
- Psi_128(4.268) = -1.120254523842975930159260858427951594750e-5
- How loose the rigorous bound is: V+W - Psi_128 is about 3.454e-8. Of this, about 3.45e-8 comes from the
  geometric tail in lambda and about 2.95e-14 from the exponential grid.
- Psi_T(4.268) for T = 32, 64, 96, 128, 160, 256: +8.72e-4, +1.09e-4, +1.33e-5, -1.120e-5, -2.00e-5, -2.67e-5.
  So T = 128 is about the smallest multiple of 32 that works.
- Psi_128 is decreasing in alpha (dPsi/dalpha is about -0.08993 at 4.268). Psi_128 = 0 at
  **alpha* ~ 4.26787542256897889755**, so the margin in alpha is about 1.25e-4.
  The margin in Psi is 1.2e-6 below the -1e-5 target (rigorous V+W), or 1.12e-5 below 0.

## 4. Comparison with results/certificate_4.268.json (opened after steps 1-3)
The author's JSON comes from a different method (Taylor exp with 385 terms at 107 digits, and a tighter log bound).
- author vertex_upper + edge_upper == psi_upper exactly; psi_upper <= -1/100000 holds exactly; certified_negative = true.
- mine minus author: V - V_a = +2.95e-14, W - W_a = +3.454e-8, (V+W) - psi_a = +3.454e-8.
  Both are upper bounds, mine is looser, and the differences match the sources named in section 3.
- The author's V_a agrees with my estimate of the site part to all 45 printed digits. The author's W_a exceeds my
  clause-part estimate by about 1e-26. The paper's table (-0.7611927541550103, +0.7611815516097719,
  -1.1202545238429759e-5) matches.
- **No mismatch.**
