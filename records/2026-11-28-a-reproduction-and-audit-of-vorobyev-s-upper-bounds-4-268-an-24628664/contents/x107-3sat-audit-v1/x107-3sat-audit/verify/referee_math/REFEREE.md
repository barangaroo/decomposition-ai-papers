# X-107 referee report: arXiv:2610.10599 v1 (alpha = 4.268) and the v2 continuous-law extension (alpha = 4.266785)

Referee: referee_math subagent, 2026-11-28. Source read: `lit/2610.10599-src/x/main.tex` (all 875 lines), and the Lean files
`bound-4266785/lean/SatKUpper/{Criterion,ContinuousCriterion,FiniteApproximation,TiltedBeta,BetaMoments}.lean`,
`SatFinal/{PolynomialLog,PolynomialCriterion,PolynomialBounds,Quadratic,Endpoint}.lean`, and `SatFinal/PolynomialNumerics/Endpoint.lean`.
Nothing under `lit/` was modified. No Lean build was started.

**Verdict.** I found no mathematical error in the v1 argument. Every displayed equation and lemma is correct as stated. Some steps
have small, routine gaps in how they are written up (listed below). None needs a new idea. The human-level v2 extension (continuous
law by downward rounding, polynomial minorant in place of Taylor truncation) is also sound. It includes a uniform softened bound
that holds for a polynomial with coefficients of both signs. The numerical certificates themselves (the v1 value of Psi_128, and the
v2 rational bound) are outside this report. My one numerical check is a labelled high-precision estimate, which agrees with the author.

Legend: **C** = correct; **CG** = correct with a gap (the gap is stated); **W** = wrong.

## Part A: v1 manuscript, step by step

| # | Location | Claim | Status | Comment |
|---|---|---|---|---|
| 1 | Thm 1.1, Sec. 1 | The model: n variables, floor(4.268n) iid clauses, each with 3 distinct uniform variables and fair independent signs, repeats allowed | C | This is the standard F_3(n,m) model with replacement. An ordered triple of distinct variables gives the uniform 3-set. Lean's `LegalFormula` matches (Appendix A, and `Model.lean` lines 27-34). 1067/250 = 4.268 exactly, so natural division gives exactly floor(4.268n). |
| 2 | (j) monotonicity | "Unsat whp at floor(4.268n)" is equivalent to an upper bound on the threshold | C (not in paper, my argument) | Append clauses: the first m clauses of m' >= m iid clauses form the m-clause formula, so P(sat, m') <= P(sat, m). Hence unsat whp for every m(n) >= floor(4.268n). With Friedgut's r_3(n), this gives limsup r_3(n) <= 4.268. If a limiting threshold exists, it is <= 4.268. This is the same sense as DKMP's 4.4898. The paper does not spell this out (note). |
| 3 | (eq:integer) | E(H+1_P) = E(H) + 1{every minimizer of H lies in P} | C | If some minimizer s is outside P, then E(H+1_P) <= H(s) = E(H), and adding a constraint never lowers E. If every minimizer is in P, a minimizer of H gets E(H)+1, and every other s has H(s) >= E(H)+1 because costs are integers. Integrality is essential, and the paper says so (Sec. 8). |
| 4 | (eq:expinsert) | e^{-yE(H+1_P)} = e^{-yE(H)}(1 - qB_P), with q = 1-e^{-y} | C | Follows from #3 since B_P is in {0,1}. |
| 5 | Sec. 2.2 construction, (eq:law) | Seed (i,J,R), row of 3 iid seeds, site S = 1{s_{i1}=J1}W2W3 with P(W_j=1 given R_j) = R_j | C | Clauses ignore R. Sites ignore R1, i2, J2, i3, J3. All rows are iid. |
| 6 | (eq:functional) | Z_y = E_a e^{-yE_a}, Phi_y = log Z_y, f(K,L) = E_rows Phi_y | C | Finite sums. Z_y >= e^{-y(K+L)} > 0. f depends on n and y, which the notation hides (note). |
| 7 | (eq:growth) and the increment claim | -y(K+L) <= Phi_y <= 0. Adding a constraint changes Phi_y and f by an amount in [-y,0] | C | Pointwise e^{-y} <= ratio of weights <= 1, and Z_y preserves this. |
| 8 | Def. of mu_y, b(x,a) | Reweighted measure on coin outcomes. b = 1{literal false in every minimizer of H_a} | C | |
| 9 | Commutation before (eq:clause) | "every minimizer violates C" equals the product over j of b(x_j,a), also when positions repeat | C | Two universal quantifiers commute. Check of a repeated position i1=i2 with J1 != J2: the clause is never violated, and b(x1)b(x2) = 0 because a minimizer exists. Consistent. |
| 10 | (eq:clause) | Delta_C Phi = log(1 - q<b b b>) | C | A clause adds no coins. Z'/Z = E_a[e^{-yE_a}(1-qB)]/Z = 1 - q<B>. |
| 11 | (eq:site) | Delta_S Phi = log(1 - q R2R3 <b(x1,a)>) | C | Under the product measure P, the new coins W2,W3 are independent of the old outcomes a (they are new independent tosses). So E_{a,W}[e^{-yE_a}(1 - qW2W3 b)] = E_a[e^{-yE_a}(1 - qR2R3 b)]. The reweighted measure mu_y enters only through the old outcomes a. The new coins are averaged under P, not under mu_y. This is legitimate because the identity is Z'/Z, with Z' an average under P. |
| 12 | (eq:dy) | d_y = E log(1-qR1R2R3) | C | Finite (R1R2R3 <= 0.614). |
| 13 | Lemma 3.1, series step | log(1-qz) = -sum q^h z^h/h, absolutely bounded by y uniformly for z in [0,1] | C | sum q^h/h = -log(1-q) = y. All averages are finite sums, so termwise averaging is trivially justified. |
| 14 | Lemma 3.1, replica identities | E_x <b b b>^h = <B_h^3>_h, E_x <b R2R3>^h = <B_h C_h^2>_h, E (R1R2R3)^h = C_h^3, with one shared seed per position across the h replicas | C | <g>^h = <prod_t g(a_t)>_h for iid a_t ~ mu_y. With x_j fixed, prod_t prod_j b(x_j,a_t) = prod_j prod_t b(x_j,a_t). The x_j are independent of each other and of (rows, a_1..a_h), so E_x factorizes into prod_j E_{x_j} prod_t b(x_j,a_t) = B_h^3. The seed must be shared across replicas, and it is, since the h-th power is taken with x fixed. For the site term: (R2R3)^h <prod_t b(x1,a_t)>_h, then average over the independent (x1,R2,R3) to get C_h^2 <B_h>_h. B_h does not depend on R1, so including R in the seed is harmless. |
| 15 | Lemma 3.1, cubic | B^3 - 3BC^2 + 2C^3 = (B-C)^2(B+2C) >= 0 for B,C >= 0, and with weight -q^h/h <= 0 the claim follows | C | Checked by expansion. B_h is in [0,1] and C_h >= 0 pointwise, so positivity holds pointwise in (a_1..a_h). This is the place where the indicator (frozen-literal) representation avoids the odd-k obstruction of spin-overlap expansions (Sec. 8 remark). I see no hidden sign issue. |
| 16 | (eq:local) to (eq:difference) | f(K+1,L) - 3f(K,L+1) + 2f(K,L) + 2d_y <= 0 | CG (exposition) | Rows are iid, and Phi is symmetric under permuting rows of the same type. So f(K+1,L) = E_{old rows} E_{new row} Phi(old + new clause), and likewise for sites. The new row is independent of the old rows and coins (it is a fresh draw). Then E[Delta_C] = f(K+1,L) - f(K,L) and E[Delta_S] = f(K,L+1) - f(K,L), and the algebra gives (eq:difference). f(K,L) is the right object. The clause and site increments use separate fresh rows, so no coupling between them is needed. Gap: the paper says only "Averaging the existing rows" without stating the symmetry and iid facts. They are routine. |
| 17 | Lemma 4.1, Pascal | T_{N+1}(K,L) = T_N(K+1,L) + 2T_N(K,L) | C | Checked via C(N+1,j) = C(N,j-1) + C(N,j). |
| 18 | (eq:binomial), induction | T_N(K,L) <= 3^N(f(K,L+N) - 2Nd/3), for all (K,L) simultaneously | C | The hypothesis is used at (K+1,L) and (K,L), then (eq:difference) at (K,L+N): f(K+1,L+N) + 2f(K,L+N) <= 3f(K,L+N+1) - 2d. The arithmetic -2Nd - 2d = -2(N+1)d checks. The sign of d is irrelevant (d_y <= 0 here). |
| 19 | Poisson average and thinning | e^{-3a}(3a)^N/N! C(N,j)(1/3)^j(2/3)^l = e^{-3a} a^j/j! (2a)^l/l! | C | Exact. The left side becomes E_{Pois(a)} f(.,0), and the right side E_{Pois(3a)} f(0,.) - 2ad. |
| 20 | Lemma 4.1, absolute convergence | "Bounded increments give at most linear growth, justifying all rearrangements" | CG (minor) | |f(K,L)| <= |f(0,0)| + c(K+L), and the Poisson laws have first moments. So sum over (j,l) of the Poisson(a) x Poisson(2a) weights times |f(j,0)| is finite, and Fubini/Tonelli applies. Stated tersely but correct. (Here f(0,0) = 0 and c = y.) |
| 21 | f(K,0) = -y E en(F^rep_K) | With no sites, E_a is trivial, so Phi_y = -y en(F) | C | The R-coordinates of clause rows are irrelevant. |
| 22 | (eq:poissonenergy) | Divide Lemma 4.1 at a = alpha n by n | C | 2ad/n = 2 alpha d. |
| 23 | Sec. 5.1, conflict lower bound | E_a >= #{v : N_{v,0} > 0 and N_{v,1} > 0} | C | In fact the site-only minimum is exactly sum_v min(N_{v,0}, N_{v,1}). The bound is weaker and valid. |
| 24 | A_v, B_v, G_v | A = prod over S_{v,0} of (1-R2R3), etc. G = A + B - AB | C | Each site has its own coins, and S_{v,0}, S_{v,1} are disjoint, so the events are independent given the rows. |
| 25 | (eq:vertex) | Phi_y <= sum_v log(G_v + (1-G_v)delta) | C | Each site belongs to exactly one v (its first index), so the coin sets for different v are disjoint and independent. Then E_a prod_v delta^{X_v} = prod_v (G_v + (1-G_v)delta). |
| 26 | Lemma 5.1 | log(1-(1-delta)x) <= -sum_{k<=T} x^k/k + T delta on x in [0,1], delta in (0,1] | C | Drop the tail. -(1-delta)^k x^k/k <= -x^k/k + delta x^k by Bernoulli, and delta x^k <= delta. At x=1 the series converges for delta > 0. At delta = 1: T - H_T >= 0. |
| 27 | Product formula | E prod_{i<=L} h(X_i) = exp(3 alpha n (E h - 1)) for L ~ Pois(3 alpha n) | C | E[(Eh)^L] for a Poisson L. |
| 28 | (eq:mixed) thinning | P(site lies in S_{v,s}) = 1/(2n). Contribution mean 1 + (nu_j - 1)/(2n) + (nu_l - 1)/(2n). E[A^j B^l] = M_j M_l | C | Membership is determined by (i1, J1). i1 is uniform on [n], J1 is a fair sign, and both are independent of (R2,R3), so the conditional law of R2R3 given membership is unconditional. That gives nu_j = E(1-RR')^j. A site cannot lie in both sets. The exponent is 3 alpha n (nu_j + nu_l - 2)/(2n) = (3 alpha/2)(nu_j + nu_l - 2), independent of n. |
| 29 | (eq:moments) | M_j = exp((3 alpha/2)(nu_j - 1)), mu_k = sum (-1)^j C(k,j) M_j | C | The case l = 0 of #28, then binomial expansion. |
| 30 | (eq:musquare) | E[((1-A)(1-B))^k] = mu_k^2 | C | Expand both factors. Factorization holds for every (j,l). mu_k >= 0 is trivial since 0 <= A <= 1. |
| 31 | (eq:sitebound) | (1/n) E_L f(0,L) <= -sum mu_k^2/k + T e^{-y} | C | Here x_v = 1 - G_v, and G + (1-G)delta = 1 - (1-delta)x. Only a polynomial is integrated. log(G + (1-G)delta) >= -y is bounded anyway. By symmetry every v gives the same value. |
| 32 | d_y >= E log(1-R1R2R3); (eq:psi) | Since q <= 1, d_y >= E log(1-R1R2R3), and -2 alpha d_y <= -2 alpha E log(1-RRR) | C | Direction checked. |
| 33 | Prop. 5.2, (eq:energybound) | -(y/n) E en(F^rep_{Pois(alpha n)}) <= Psi_T + T e^{-y} | C | Combine #22, #31, #32. Psi_T does not depend on n or y. It is nonincreasing in T. |
| 34 | Sec. 6, I_0 and I_t | I_t(x) encloses e^x for x < 2^t, with nonnegative endpoints | C | e^x >= 1+x and e^{-x} >= 1-x > 0. Squaring preserves enclosure for nonnegative bounds, and rounding is outward. Here x_j is in [-6.402, 0]. |
| 35 | L_k, V | L_k <= mu_k, and max(0,L_k)^2 <= mu_k^2 | C | The sign-split choice of endpoints is right. Clamping before squaring is right and is explained. |
| 36 | lambda(z) | lambda(z) <= log(1-z) on [0,1) | C | sum_{h>=33} z^h/h <= z^33/(1-z). W >= -2 alpha E log(1-RRR), with 64 = 4^3 equally likely labels. |
| 37 | (eq:negative), (eq:rational) | Psi_128 <= -1e-5 | not refereed here (numerics) | My labelled estimate (Part C) gives Psi_128(4.268) of about -1.12e-5, matching the author's -1.1202545e-5. The exact rational check belongs to v1_fraction / v1_decimal. |
| 38 | Choice of y | y = log(512*10^5) gives 128 e^{-y} = 1/400000 = eps/4 | C | Exact (Fraction check). |
| 39 | (eq:depois) | Expected-energy difference <= E|N-M| <= sqrt(alpha n + (alpha n - M)^2) <= sqrt(alpha n + 1) | C | Couple on one iid clause sequence. en is monotone and 1-Lipschitz in the number of clauses. 0 <= alpha n - M < 1. |
| 40 | (eq:linear) | E en(F^rep_M) >= c n with c = eps/(2y) for large n | C | -eps + eps/4 + eps/4 = -eps/2. y is fixed before n tends to infinity. |
| 41 | (eq:variance) | Var en(F^rep_M) <= M | C | Doob martingale over iid clauses. Bounded differences of 1, because two values of clause j give outcomes within 1 under the same future clauses, and E[.|F_{j-1}] averages those. Increments are orthogonal. |
| 42 | (eq:chebyshev) | P(en = 0) <= alpha/(c^2 n) | C | P(X = 0) <= P(|X - EX| >= EX) <= Var/(EX)^2. |
| 43 | (eq:conditioning) | P(A)^{-1} = (n^2/((n-1)(n-2)))^M <= e^{6M/n} <= e^{6 alpha} for n >= 6 | C | P(distinct) = (n-1)(n-2)/n^2. log r <= r - 1 = (3n-2)/((n-1)(n-2)), and r - 1 <= 6/n is equivalent to 3n^2 - 16n + 12 >= 0. The roots are about 0.90 and 4.43, so it holds for n >= 5 (exact check for n = 5..2000; it fails at n = 4). The paper's n >= 6 is safe. Given A, the clauses are iid uniform ordered distinct triples with fair signs, which is exactly the target model. P(B|A) <= P(B)/P(A). |
| 44 | Final display | P(sat) <= e^{6 alpha} alpha/(c^2 n), which tends to 0 | C | The constant is astronomically large (about 7e24/n with c of about 2.8e-7), as the author concedes. It is asymptotic only. |
| 45 | No-repeated-clauses remark | P(some repeat) <= C(M,2)/N_n = O(1/n). Conditioning gives sampling without replacement | C | Two iid clauses coincide as unordered signed clauses with probability exactly 1/(8 C(n,3)). Gap (note): the independent-inclusion model, where each clause appears with probability p, is not addressed. It follows by standard monotone coupling. |
| 46 | (eq:bridge), Sec. 8 | Phi_{m beta} <= log E Z_beta^m <= Phi_{m beta} + mn log 2 | C | Not needed for the theorem. |
| 47 | Sec. 1 / Fig. 1 history | 5.191 (FP), 4.506 (DBM), 4.4898 (DKMP), 3.52 (HS, KKL) | C as far as I know | From memory, not re-fetched. |
| 48 | Cavity value | "near 4.267" | C | Confirmed from arXiv:cs/0309020 (Mertens-Mezard-Zecchina), Eq. (43): alpha_c(3) = 4.26675 +- 0.00015 (+-2 sigma, population dynamics). The text was extracted from the PDF content streams. |
| 49 | LO attribution: "condition (4), equation (30)" | | not checked | I did not read LO. |

### Summary of gaps (none fatal, none major)
* G1 (minor, #16): the passage from (eq:local) to (eq:difference) needs one sentence. It uses that rows are iid, that Phi is symmetric under permuting rows of the same type, and that the appended row is independent of the old rows and coins. The step is true as written.
* G2 (minor, #20): absolute convergence in Lemma 4.1 is asserted, not written out. It is routine: |f(K,L)| <= y(K+L).
* G3 (note, #2): the paper never states the monotone coupling, which turns "unsat whp at floor(4.268n)" into "unsat whp for every m >= floor(4.268n)" and a limsup bound on Friedgut's r_3(n).
* G4 (note, #11): the text says the new coins are "independent of all existing coin outcomes". This is true under P, which is where it is used. It is not true under mu_y, and a reader might misread it that way. The proof is unaffected.
* G5 (note, #45): only the with-replacement and without-replacement fixed-m models are covered explicitly.
* G6 (note): f, Z_y and Phi_y hide their dependence on n and y.

### Why the argument does not look "too good" (adversarial sanity check, estimate only)
The bound is the zero-temperature, y -> infinity form of the Franz-Leone/Panchenko-Talagrand 1RSB interpolation bound, with surveys as trial fields. If Psi_T(trial) < 0 held for some trial law at an alpha below the cavity alpha_s, that would be a red flag. It would not be a disproof, since the cavity value is not a theorem. For the v1 three-point law I estimated where Psi_T crosses zero (Part C). The crossing is about 4.2679 at T = 128 and about 4.2677 at T = 512 and 1200, which is above 4.26675 + 0.00015. So the v1 law behaves as a sub-optimal trial should. The v2 alpha = 4.266785 lies within the MMZ error bar (3.5e-5 above its centre). That is consistent, with no contradiction, but it is right at the edge of the cavity value. Any v2 numerical slip would matter more there.

## Part B: v2 continuous law and polynomial minorant (human-level soundness)

| # | Lean location | Claim | Status | Comment |
|---|---|---|---|---|
| B1 | `SatKUpper/Criterion.lean` `value`, `poisson_bound`, `upperBound` | General k = r+1. value = -sum_{h<=T} mu_h^2/h (site rate (r+1) alpha/2) + r alpha corr, with corr = -E log(1 - R_1...R_{r+1}). value < 0 implies UpperBound(r+1, alpha) | C (human level) | This is the v1 chain with the cubic replaced by B^k - kBC^{k-1} + (k-1)C^k >= 0 for B,C >= 0 (weighted AM-GM), and with each site carrying r warnings. For r = 2 it reduces to v1. The thinning constant (r+1) alpha n/(2n) is right. |
| B2 | `FiniteApproximation.lean` | Round each rate down to the grid {i/(d+1)}. Moments are <= the original moments and converge to them (dominated convergence) | C | Downward rounding keeps rates in [0,1). |
| B3 | `ContinuousCriterion.lean` `correction_le` | corr(rounded law) <= sum_h m_{h+1}(mu)^{r+1}/(h+1) | C | corr = sum_h E[(R...)^h]/h = sum_h m_h^{r+1}/h, with nonnegative terms that are monotone in the moments. Only domination is needed, not convergence. Summability of the continuous series is a hypothesis (`hs`), discharged for v2 by `Quadratic.correction_summable`, since m_h <= (315/221) u_h ~ h^{-4/3}. |
| B4 | `ContinuousCriterion.siteValue_tendsto` | The site part depends continuously on finitely many moments (T fixed), so it converges along the rounding | C | |
| B5 | `ContinuousCriterion.upperBound` | If siteValue(mu) + r alpha corr(mu) < 0, then some finite d has value(law_d) < 0, hence UpperBound | C | A strict inequality survives the limit. The finite-law theorem then applies. This is sound: no measure-theoretic version of the cavity argument is needed, only the finite-law theorem applied to one finite approximant. |
| B6 | `TiltedBeta.lean`, `BetaMoments.lean`, `Quadratic.lean` | Beta(1,4/3) moments u_h = prod (1+i)/(7/3+i). Density 1 + tau x(1-x) tilt (general file). v2 measure = Beta(1,4/3) with density weight (24 - 34x + 37x^2)/(663/35) | C | Checked exactly: the integral of (1-r)^{1/3}(24 - 34r + 37r^2) dr is 1989/140, so rho = (140/1989)(1-r)^{1/3}(...) is a probability density. The quadratic has discriminant -2396 < 0, so the weight is > 0. (Beta(1,4/3) density = (4/3)(1-r)^{1/3}, and (35/663)(4/3) = 140/1989.) The general `TiltedBeta` file is not the v2 law, since 24 - 34r + 37r^2 is not of the form 1 + tau r(1-r). v2 uses `Quadratic.lean` directly. |
| B7 | `PolynomialLog.log_minorant`, `square_minorant` | P(0) = 0 and P' = 2R - (1-x)R^2 imply P(x) <= -log(1-x) on [0,1) | C | (1-x)P' = 1 - (1 - (1-x)R)^2 <= 1, so (-log(1-x) - P)' = (1 - (1-x)R)^2/(1-x) >= 0 on [0,1), with value 0 at 0. The more general `log_minorant` needs only (1-x)P' <= 1 on [0,1). Taylor truncation satisfies it, since (1-x)P' = 1 - x^T, so v2 strictly generalizes v1 here. |
| B8 | `PolynomialLog.exists_softened_bound` (replaces Lemma 5.1) | There is K in N with log(1-(1-delta)x) <= -P(x) + K delta for all x in [0,1] and delta in (0,1] | C | Proof: z = (1-delta)x lies in [0,1), so log(1-z) <= -P(z). Then |P(x) - P(z)| <= sup_{[0,1]}|P'| * (x - z) <= K delta x <= K delta by the mean value theorem on [0,1]. Signs of the coefficients are irrelevant because only sup|P'| on [0,1] enters. The bound is uniform on [0,1], including x = 1, and the error K delta tends to 0 as delta -> 0. K may be huge (it is existential and never computed). This is harmless because y is chosen after K, with K e^{-y} <= eps/4, in the de-Poissonization. |
| B9 | `PolynomialCriterion.integral_polynomial`, `PolynomialBounds.signed_square` | E P(x_v) = sum_h c_h mu_h^2 exactly. Rational enclosures l <= mu_h <= u with l >= 0 give c_h mu_h^2 >= c_h l^2 if c_h >= 0 and >= c_h u^2 if c_h < 0 | C | Exact integration of a polynomial (finitely many monomials, each bounded and integrable). The mixed-sign coefficients are handled correctly by the sign-split. This is the v2 analogue of the clamp in v1 Section 6. Note that l >= 0 is required and is a hypothesis. |
| B10 | `PolynomialCriterion.upperBound`, `PolynomialBounds.rational_upperBound`, `Quadratic.correction_bound`, `tail_bound` | Final assembly: -S + 2 alpha (sum_{h<H} C_h + E) < 0 implies UpperBound 3 alpha | C (human level) | Correction = finite sum of upper bounds plus tail <= (315/221)^3 * beta tail. The tail comparison m_h <= (315/221) u_h is proved. |
| B11 | `SatFinal/Endpoint.lean` | floor((853357/200000) n) = 853357n/200000, and the limit statement | C | |

**Answer to the specific v2 question.** For the polynomial P (degree 192, coefficients of both signs), the replacement for Lemma 5.1 is
log(1-(1-delta)x) <= -P(x) + K delta, uniformly on x in [0,1], with K = ceil(max_{[0,1]} |P'|). It holds and is proved in Lean, and
K delta tends to 0 as delta = e^{-y} -> 0. The coefficient signs do not matter. The positive-coefficient structure of the Taylor
case was only needed for the Bernoulli-based constant T, and the mean value theorem argument does not use it.

The human-level v2 argument is therefore sound, given (i) the finite-law theorem (= v1 chain for general k) and (ii) the rational
certificate. Point (ii) is not refereed here.

## Part C: labelled numerical estimate (not a proof)

`psi_scan.py` (stdlib Decimal, 450 digits, correctly rounded exp/ln, no outward-rounding argument). It computes the v1 law's Psi_T(alpha) = -sum mu_k^2/k - 2 alpha E log(1-RRR). Output is in `psi_scan.out`.
| alpha | Psi_128 | Psi_512 | Psi_1200 |
|---|---|---|---|
| 4.2660 | +1.686e-4 | +1.515e-4 | +1.513e-4 |
| 4.2665 | +1.237e-4 | +1.065e-4 | +1.064e-4 |
| 4.2667 | +1.057e-4 | +8.85e-5 | +8.84e-5 |
| 4.2670 | +7.87e-5 | +6.15e-5 | +6.14e-5 |
| 4.2675 | +3.38e-5 | +1.66e-5 | +1.64e-5 |
| 4.2680 | -1.1203e-5 | -2.840e-5 | -2.857e-5 |

At alpha = 4.268, Psi_128 is -1.120255e-5 (estimate), agreeing with the author's -1.1202545e-5 to every displayed digit.
The slope is about -0.090 per unit alpha. Linear interpolation puts the zero at about 4.26788 for T = 128 and about 4.26768 for T = 1200.
Both lie above the MMZ value 4.26675 +- 0.00015, so this trial law behaves as expected. The T-tail beyond 128 is worth about 1.7e-5,
which explains part of how v2 can go lower. The rest must come from the better (continuous) law.
