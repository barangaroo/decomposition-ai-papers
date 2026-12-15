# X-107 cavity referee: what Psi is, in cavity language

Rigor labels: **[EXACT]** means exact rational arithmetic or an algebraic identity proved here.
**[LIT]** means read in the cited source (the text is quoted or paraphrased below).
**[MEM]** means recalled, not re-read. **[EST]** means a non-rigorous numerical estimate
(floating point or Decimal without directed rounding, or Monte Carlo).

## 0. What I read

- Mertens, Mezard, Zecchina, *Threshold values of random K-SAT from the cavity method*,
  arXiv:cs/0309020 v2 (RSA 28 (2006) 340-373). I extracted the text from the arXiv PDF with
  stdlib zlib (`refs/MMZ_cs0309020.pdf`, `refs/MMZ.txt`). Read: Section 2 (the SP equations
  (1)-(2), complexity (3)-(5)), Section 5.3 (thresholds, Table 1, eq. (43)), and Section 5.4.
- Ding, Sly, Sun, *Proof of the satisfiability conjecture for large k*, arXiv:1411.0650
  (`refs/DSS_1411.0650.pdf`). Read: the introduction around eq. (1.12) and the outline of
  Section 4.5.
- Abstract pages only: Franz-Leone cond-mat/0208280 (J. Stat. Phys. 111 (2003) 535);
  Panchenko-Talagrand math/0405357 (PTRF 130 (2004)); Lelarge-Oulamara arXiv:1708.02457
  (J. Stat. Phys. 173 (2018) 917); Achlioptas-Menchaca-Mendez, ICALP 2012 (abstract and
  metadata from a search only).
- The X-107 manuscript main.tex, Sections 2-5 and 7, and v2 `certify_quadratic.py`,
  `certify_polynomial.py` and its README.

## 1. The identification (task item 1)

### 1.1 The paper's functional
From main.tex eqs. (moments), (psi):

    A = prod_{b=1}^{N_+} (1 - R_b R_b'),   B = prod_{b=1}^{N_-} (1 - R_b R_b'),
    N_+, N_- iid Poisson(3 alpha/2),  all R iid ~ law(R),
    mu_k = E(1-A)^k,   Psi_T = - sum_{k<=T} mu_k^2/k - 2 alpha E log(1 - R1 R2 R3).

A and B are independent, and E[((1-A)(1-B))^k] = mu_k^2 (paper eq. (musquare)). So

    -sum_{k>=1} mu_k^2/k = E sum_k ((1-A)(1-B))^k (-1/k) = E log(1-(1-A)(1-B)) = E log(A+B-AB).

Monotone convergence applies because every term has the same sign. Hence **[EXACT]**

    Psi_inf := lim_T Psi_T = E log(A + B - AB) - 2 alpha E log(1 - R1 R2 R3),
    Psi_T = Psi_inf + sum_{k>T} mu_k^2/k  >=  Psi_inf   (Psi_T decreases in T).

### 1.2 The SP complexity (MMZ conventions)
MMZ eqs. (1)-(5), y = infinity (SAT-phase SP, counting only zero-energy clusters):

- The survey eta_{a->i} is the probability that clause a warns i. It equals
  prod_{j in a minus i} P^u_{j->a}.
- P^u_{j->a} = Pi^u/(Pi^u+Pi^s+Pi^0), with Pi^u = (1-A_o)A_s, Pi^s = (1-A_s)A_o and Pi^0 = A_s A_o.
  Here A_s (A_o) is the product of (1-eta) over the other clauses where j appears with the same
  (opposite) sign as in a. This gives
  `P^u = A_s(1-A_o)/(A_s+A_o-A_sA_o)`.
- Sigma = (1/N)[ sum_a Sigma^c_a - sum_j (n_j - 1) Sigma^v_j ]  (MMZ eq. (3)), with
  Sigma^v_j = log(prod_{W+}(1-eta) + prod_{W-}(1-eta) - prod_{W}(1-eta))  (eq. (5)) = log N_j,
  Sigma^c_a = log[ prod_{i in a} N_{i->a} - prod_{i in a} Pi^u_{i->a} ]  (eq. (4)),
  where N_{i->a} = Pi^u+Pi^s+Pi^0 is the cavity normaliser of i without a.

**Rewriting in u-messages [EXACT algebra].** Let a contain i and send it the warning eta.
Including a multiplies i's same-sign product by (1-eta), so

    N_i = A_s(1-eta) + A_o - A_s(1-eta)A_o = N_{i->a} - eta A_s(1-A_o) = N_{i->a} (1 - eta P^u_{i->a}),

and eta_{a->i} P^u_{i->a} = prod_{l in a} P^u_{l->a} =: Pi_a. Therefore

    Sigma^c_a = sum_{i in a} log N_{i->a} + log(1 - Pi_a)
              = sum_{i in a} [log N_i - log(1 - Pi_a)] + log(1 - Pi_a).

Insert this into MMZ (3). Each variable appears in n_j clauses, so the sum of log N_i over
clause slots equals sum_j n_j log N_j. That cancels against -(n_j-1) log N_j and leaves log N_j:

    N Sigma = sum_j log N_j  +  (1-K) sum_a log(1 - prod_{l in a} P^u_{l->a}).

The tree-like (cavity) average with K = 3, M = alpha N, variable degree Poisson(3 alpha)
split by fair signs into two Poisson(3 alpha/2), and iid P^u ~ law(R) gives

    Sigma[law R] = E log(A + B - AB) - 2 alpha E log(1 - R1 R2 R3) = Psi_inf(alpha; law R).

**Conclusion [EXACT as an identity of functionals].** The paper's Psi_inf is the
zero-temperature (y = infinity) 1RSB/SP complexity functional. It is written in the
variable-to-clause "u-message" parametrisation, P^u ~ R, and evaluated at a trial survey law.
The site term is the variable (Bethe site) term. The "clause-replacement correction"
-2 alpha E log(1-R1R2R3) is the (1-K) alpha clause/edge term with K-1 = 2.

- **Sign.** Psi = **+Sigma**, not -Sigma. The bound -(y/n)E e <= Psi_T + T e^{-y} is
  useful exactly when the complexity of the trial law is negative. That is the cavity
  UNSAT criterion Sigma(alpha) < 0.
- **The paper's coin R_j** is the probability that variable j is forced to falsify its
  literal: the cavity bias P^u_{j->a}. The site weight R_2R_3 is the clause-to-variable survey
  eta (MMZ eq. (2)). The paper's "warnings" are exactly MMZ's warnings.
- **Where the identification is not literal.**
  (i) At the SP fixed point, Psi_inf equals Sigma. For any other law it is the Bethe/
  Franz-Leone variational functional, which is stationary at the fixed point. The cavity
  method uses only the fixed point; the interpolation bound allows any law.
  (ii) The paper takes y -> infinity inside the bound, via q = 1-e^{-y} <= 1 in d_y and the
  error term T e^{-y}. So Psi is the y = infinity limit of the energetic 1RSB functional
  Phi(y) = max_e [Sigma(e) - y e], namely the zero-energy complexity Sigma(e = 0). It is not the finite-y energetic functional of Mezard-Parisi /
  Franz-Leone eq. (45) at finite y. Section 7 of the manuscript says this itself.
  (iii) The truncation Psi_T with T = 128 is strictly larger than Psi_inf (Section 3).
  (iv) The rigorous model has repeated variables within a clause (the "rep" model). This is
  irrelevant at the cavity level.

### 1.3 Consequence for what any law can certify (task item 2)
Rigorous direction [EXACT logic, given the paper's Proposition 5.x]: if F is satisfiable
w.h.p. at alpha, then E en(F)/n <= alpha P(unsat) -> 0. Then Prop. (energybound) gives
0 <= Psi_T + T e^{-y} for every y, so **Psi_T(alpha; law) >= 0 for every law and every T**.
No law can certify an alpha below the true threshold alpha_c(3). Any law that certifies
gives alpha_c(3) <= that alpha.

Cavity direction [conjecture]: the method's own threshold
alpha_meth = inf{alpha : inf_law Psi_inf(alpha; law) < 0} satisfies
alpha_c <= alpha_meth <= alpha_s(SP). The second inequality holds because the SP fixed
point law is an admissible trial law with Sigma < 0 just above alpha_s. The 1RSB conjecture
alpha_c(3) = alpha_s(SP) would force alpha_meth = alpha_s. Every valid certificate then
needs alpha >= alpha_s, so the v2 value 4.266785 must satisfy 4.266785 >= alpha_s(3).

Published value [LIT, MMZ Sec. 5.3 eq. (43)]: "our best estimate is alpha_c(3) = 4.26675 +- 0.00015".
The error bar is 2 sigma, with sigma the empirical standard deviation over independent
population-dynamics runs. Table 1 lists 4.267 (bold, population dynamics), alpha_d = 3.927 +- 0.004,
and the 1RSB stability point 4.15. Note on naming: MMZ's alpha_s is the *stability* point,
while their SAT/UNSAT threshold is alpha_c. In this file alpha_s(SP) means the point where Sigma vanishes.

Gap [EXACT]: 4.266785 - 4.26675 = 7/200000 = 3.5e-5 = **0.233 error bars (7/30)**, i.e. 0.467 sigma.
The v2 claim therefore sits *inside* the cavity error bar, on the upper (allowed) side of the
central value. For comparison, v1 at 4.268 is 1.25e-3 = 8.33 error bars above.


## 2. Numerics (task item 3). All values are [EST] unless marked otherwise

Code: `psi_lib.py` (Decimal evaluation of Psi_T; working precision 0.61 T + 60 digits).
Both binomial transforms cancel about 0.3 T digits each. A first version used 0.3 T + 60 and was
garbage at T >= 512; it was caught and fixed. Other code: `opt3.py`, `eval3_T.py`, `v2eval.py`,
`sp_popdyn.py`, `popeval.py`, `summarize.py`. Collected numbers are in `results.json`.

**Sanity check.** The author's v1 law at alpha = 4.268 gives Psi_128 = -1.1202545238e-05. This
matches the reported -1.1202545e-5. The same law at larger T gives Psi_256 = -2.6709e-5,
Psi_384 = -2.8103e-5 and Psi_512 = -2.8402e-5. **The T = 128 truncation costs about 1.7e-5,**
which is more than the margin the paper claims.

### (a) Three-point laws (3 atoms and 2 free weights, i.e. 5 parameters; Nelder-Mead, 3 starts)
| alpha | min Psi_128 | optimal law (r; p) |
|---|---|---|
| 4.2665 | +6.433e-5 | (0.1479, 0.6136, 0.9195; 0.4797, 0.3948, 0.1255) |
| 4.2670 | +1.841e-5 | (0.1479, 0.6138, 0.9196; 0.4798, 0.3947, 0.1256) |
| 4.2675 | -2.754e-5 | (0.1478, 0.6139, 0.9196; 0.4798, 0.3945, 0.1256) |

The slope is dPsi/dalpha = -0.0919. **The smallest alpha with min over three-point laws of
Psi_128 < 0 is about 4.26720.** For comparison, v1's own law crosses zero near 4.2679.
Even within T = 128, three atoms could have certified about 4.2675 instead of 4.268.
Without truncation, the 4.267-optimal three-point law gives Psi_640 = +3.380e-5 at 4.2665 and
-1.216e-5 at 4.2670, so its zero is 4.26687. That law was not re-optimised at large T, so
4.26687 is only an upper estimate for the three-point family at T = infinity.

### (b) SP population dynamics (`sp_popdyn.py`, N = 1e5, 400 sweeps, alpha = 4.20, 4.25, 4.2667, 4.28)
- The direct Monte Carlo complexity, averaged over sweeps 201-400, is Sigma = 0.0055 +- 0.0020 (4.20),
  -0.0006 +- 0.0022 (4.25), 0.0029 +- 0.0023 (4.2667) and 0.0025 +- 0.0023 (4.28). It is far too
  noisy to locate a zero. MMZ needed N = 1e6, up to 7e4 sweeps and more than 1e14 random numbers.
- **Variational evaluation instead.** Each population is coarse-grained to 300 quantile atoms
  plus its exact atom at 0, and Psi_1024 of that finite law is evaluated deterministically.
  Every such law is a legitimate trial law, so its zero is an upper estimate of the method's
  threshold.

| population from alpha | Psi_1024 at 4.2660 | at 4.2667 | at 4.2675 | zero |
|---|---|---|---|---|
| 4.20   | 1.374e-4 | 7.490e-5 | 3.43e-6  | 4.26754 |
| 4.25   | 9.569e-5 | 3.234e-5 | -4.007e-5 | 4.26706 |
| 4.2667 | 8.524e-5 | 1.965e-5 | -5.533e-5 | 4.26691 |
| 4.28   | 7.532e-5 | 1.013e-5 | -6.439e-5 | 4.26681 |

  The run-to-run spread is about 1e-4 in alpha. That is the same order as MMZ's error bar.
  **My cavity numerics cannot resolve alpha_s to the 3.5e-5 needed to test v2 independently.
  The best estimate they give is alpha_s <~ 4.2668 (an upper estimate, since finite-N noise
  biases Psi upward).** All of my SP-population laws are worse trial laws than the v2 density.
- Fixed-point atom at 0: the populations have P(R=0) = 0.0016-0.0022. This matches
  p0 = exp(-(3 alpha/2)(1-p0)^2), which gives about 0.0017 at alpha = 4.2667. The v2 density has no atom.

### (c) The v2 density rho(r) = (140/1989)(1-r)^{1/3}(24-34r+37r^2)
[EXACT] (`exact_checks.py`): the integral of rho is 1. The moments are
m_h = 140/1989 [24 B(h+1,4/3) - 34 B(h+2,4/3) + 37 B(h+3,4/3)], with
B(h+1,4/3) = h!/prod_{l=0}^{h}(l+4/3). They equal the author's closed form
(1)_h/(13/3)_h (81h^2+299h+442)/442 for h = 0..59. The quadratic factor has discriminant -2396 < 0.

[EST] Psi_T(4.266785) is +4.024e-5 at T = 128, +5.866e-6 at 256, +7.81e-7 at 512, +9.56e-8 at 1024,
+2.65e-8 at 1536 and +1.009e-8 at 2048. The correction term is 0.789368457649. That lies inside
the author's [C_lower, C_upper] = [0.7893684575002, 0.7893684576512].
The block increments of mu_k^2/k decay like k^{-4.13}. Extrapolating from T = 2048 gives
**Psi_5120 ~ -5.8e-10 to -6.1e-10.** The author's interval is [-6.575e-10, -5.064e-10], so the two agree.
Extrapolating further gives **Psi_inf(v2; 4.266785) ~ -1.5e-9.** Finite differences at T = 1024 give
dPsi/dalpha = -0.0925 per unit alpha. **So the v2 law's zero crossing is about 4.266785 - 1.6e-8 =
4.26678498 at T = infinity, and about 4.26678499 at T = 5120.** The certificate sits within about 1e-8 of the
best its law can do, and needs T in the thousands. At T = 128 the same law is positive until about 4.26722.

### Why (1-r)^{1/3}? (partial answer)
The v2 density's tail near r = 1, P(1-R < eps) ~ 1.425 eps^{4/3}, matches the SP fixed-point population
over three decades [EST]:

| eps | 0.3 | 0.1 | 0.03 | 0.01 | 0.003 | 0.001 | 1e-4 |
|---|---|---|---|---|---|---|---|
| v2 rho  | 0.2277 | 0.0609 | 0.0130 | 0.00304 | 0.00062 | 0.00014 | 1e-5 |
| SP pop 4.2667 | 0.2301 | 0.0635 | 0.0135 | 0.00315 | 0.00049 | 0.00010 | 1e-5 |
| SP pop 4.28   | 0.2293 | 0.0632 | 0.0136 | 0.00270 | 0.00043 | 0.00009 | 2e-5 |

The means also agree: v2 has E R = 0.42917 [EXACT: (3/13)(822/442)], and the populations give 0.430-0.431.
So the factor (1-r)^{1/3} is the effective local exponent of the SP survey law P^u near 1.
The CDF exponent is about 1.3 on [0.01, 0.1] and about 1.4-1.5 on [0.001, 0.03]. Separately,
any rational exponent b keeps every moment rational (Beta(h+1, b)), which the exact certificate needs.

I **cannot** derive 1/3 as an exact asymptotic. A heuristic tail recursion suggests the opposite:
if P(1-R<eps) ~ eps^b, then 1-eta ~ (1-R)+(1-R') has exponent 2b, and P^u_new inherits 2b.
No finite b > 0 is a fixed point of b -> 2b. A self-consistent ansatz
-log P(1-R<eps) ~ c L log L with L = log(1/eps) does close.
That suggests a true tail faster than any power, with 4/3 as an intermediate-range effective
exponent. This is heuristic, not checked.

## 3. The general claim (task item 4)
Claim: for random k-SAT, inf over survey laws of Psi_inf(alpha; law) crosses zero exactly at the
1RSB point alpha_s(k), where Sigma_SP = 0.

- Psi_T(alpha; law) >= 0 for every law when alpha < alpha_c. This is a **theorem**: it follows
  from the paper's Proposition 5.1, i.e. from Franz-Leone / Panchenko-Talagrand-type interpolation.
- The method's threshold is at most alpha_s. This holds whenever the SP fixed-point law exists
  with Sigma(alpha) < 0 above alpha_s. It is **heuristic** for k = 3, because existence of the
  fixed point and the sign of Sigma are not proven.
- For **k >= k0 (large k)** the whole chain is a theorem.
  - [LIT] Ding-Sly-Sun (arXiv:1411.0650) prove alpha_sat = alpha_* (the 1RSB value).
  - [LIT] Their upper bound (Prop. 1.3, Sec. 4.5) "is deduced from the interpolation bounds of
    [FL03, PT04]". They choose the trial measure as a reparametrisation of the SP fixed-point
    law zeta.
  - So for large k, the interpolation bound optimised over survey laws achieves exactly the
    1RSB threshold, and nothing below the true threshold.
  - [MEM, not re-read] DSS use the finite-temperature 1RSB functional with Parisi parameter;
    the reduction to the y = infinity energetic form used here is my reading.
- For **k = 3** the claim is a **conjecture**. It is equivalent to alpha_c(3) = alpha_s(3) plus
  the SP law being the minimiser near alpha_s. MMZ call alpha_c = (Sigma = 0 point) "a natural
  conjecture, totally unproven so far" [LIT].
  - MMZ find alpha_c(3) inside the 1RSB-stable region; their stability point is 4.15 < 4.2667 [LIT].
    This supports 1RSB exactness. If 1RSB were unstable, higher-RSB interpolation laws could do better.
- Lelarge-Oulamara (2018) and Achlioptas-Menchaca-Mendez (ICALP 2012) give rigorous energetic
  interpolation bounds [LIT, abstracts only]. Neither claims tightness for k = 3, as far as the
  abstracts show.
- [MEM] Panchenko-Talagrand 2004 cover K-SAT; I believe for all K. Only the abstract was checked,
  and it names "the K-SAT model" without a range of K.

**Consequence for X-107.** If the v2 certificate is valid, its law shows that the SP functional
dips below 0 at 4.266785 + 0. If the SP fixed point is the minimiser, as the cavity conjecture
requires, that gives alpha_s(3) <= ~4.266785. MMZ's central value 4.26675 +- 0.00015 is below that.
The gap is +3.5e-5 = **0.233 error bars [EXACT arithmetic on the published numbers]**.
**The cavity side is consistent with v2 and cannot refute it.** v2 is not "below the physics
threshold". If the v2 bound holds, it would pin alpha_s(3) into the lower 62% of MMZ's 2-sigma interval
[4.26660, 4.26690] under the 1RSB conjecture. A rigorous v2 strictly below MMZ's central value would have been a red flag.
v1 at 4.268 sits 8.3 error bars above, as an under-optimised law should.
