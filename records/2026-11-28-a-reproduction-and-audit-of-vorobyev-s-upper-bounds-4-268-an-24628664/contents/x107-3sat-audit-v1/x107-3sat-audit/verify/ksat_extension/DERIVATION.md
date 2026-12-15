# X-107(b): the general-k functional

Source: arXiv:2610.10599 v1 (`lit/2610.10599-src/x/main.tex`), Sections 2-6, carried from 3 to k
literals. Checked against the author's general-k Lean *statements* in
`lit/repo/bound-4266785/lean/SatKUpper/` (statements only, no build run). In Lean, `r = k-1`.

## 1. Model and functional (unchanged from the paper)

Auxiliary model: K clauses, k variable positions each sampled with replacement, fair signs; L sites.
A *seed* is x = (i, J, R) with R from the coin law; a *row* is k seeds. A site keeps literal 1 and replaces
literals 2..k by independent coins W_j with P(W_j = 1 | R_j) = R_j:

    S_{x,W}(sigma) = 1{sigma_{i_1} = J_1} W_2 ... W_k .

Z_y = E_a e^{-y E_a}, Phi_y = log Z_y, f(K,L) = E_rows Phi_y. The insertion identity
e^{-y E(H + 1_P)} = e^{-y E(H)} (1 - q B_P), q = 1 - e^{-y}, does not depend on k.
Increments in [-y, 0] (Lean: `clause_increment_bound`, `site_increment_bound`).

## 2. Local inequality (paper Lemma 3.1 at general k)

Clause increment: Delta_C Phi = log(1 - q < prod_{j=1}^k b(x_j,a) >).
Site increment:   Delta_S Phi = log(1 - q < b(x_1,a) R_2 ... R_k >).
Correction:       d_y = E log(1 - q R_1 ... R_k).

Expand log(1-qz) = -sum_h q^h z^h / h; with h replicas a_1..a_h from mu_y,
B_h = E_x prod_t b(x,a_t) in [0,1], C_h = E R^h in [0,1):

    E[<prod_j b(x_j,a)>^h] = <B_h^k>_h,
    E[<b(x_1,a) R_2...R_k>^h] = <B_h C_h^{k-1}>_h,
    E[(R_1...R_k)^h] = C_h^k.

So E Delta_C - k E Delta_S + (k-1) d_y = -sum_h (q^h/h) < B_h^k - k B_h C_h^{k-1} + (k-1) C_h^k >_h <= 0,
because for B, C >= 0 weighted AM-GM gives B^k + (k-1) C^k >= k B C^{k-1}. Equivalently

    B^k - k B C^{k-1} + (k-1) C^k = (B - C)^2 * sum_{i=0}^{k-2} (i+1) B^{k-2-i} C^i  >= 0

(at k = 3 this is (B-C)^2 (B+2C)). Sign condition B, C >= 0 is all that is needed; no parity
restriction on k (contrast with Franz-Leone / Panchenko-Talagrand, where odd k needs extra work).

Averaging the existing rows:

    f(K+1,L) - k f(K,L+1) + (k-1) f(K,L) + (k-1) d_y <= 0.

Lean (`LocalComparison.power_nonpos`): `(E clause diff) - (r+1)(E site diff) + r*edgeMean <= 0`, with
`edgeMean = E log(1-(1-e^{-y}) prod_j rate)` over r+1 coins. **Matches** (r = k-1).

## 3. Poisson comparison (paper Lemma 4.1 at general k)

T_N(K,L) = sum_j C(N,j) (k-1)^{N-j} f(K+j,L) = k^N E f(K+Bin(N,1/k), L).
Pascal: T_{N+1}(K,L) = T_N(K+1,L) + (k-1) T_N(K,L). Induction gives
T_N(K,L) <= k^N ( f(K,L+N) - (k-1) N d / k ): the step is

    k^N [ f(K+1,L+N) + (k-1) f(K,L+N) - (k-1) N d ] <= k^N [ k f(K,L+N+1) - (k-1) d - (k-1) N d ].

Average N ~ Poisson(k a); Bin(N,1/k) thinning gives Poisson(a) clauses and E N = k a:

    E f(Pois(a), 0) <= E f(0, Pois(k a)) - (k-1) a d.

Lean (`PoissonComparison.comparison`): `expectation f a 0 <= expectation f 0 ((r+1)*a) - r*a*d`. **Matches.**

## 4. Site-only system and moments

L ~ Poisson(k alpha n) sites. Each site's retained variable is uniform and its penalised value is a fair
coin, so it lies in S_{v,s} with probability 1/(2n). A_v = prod_{S_{v,0}} (1 - R_2...R_k), similarly B_v.
Compound-Poisson product formula:

    E A_v^j B_v^l = exp( (k alpha/2)(nu_j + nu_l - 2) ) = M_j M_l,
    nu_j = E (1 - R_2 ... R_k)^j   (k-1 iid coins),
    M_j  = exp( (k alpha / 2)(nu_j - 1) ),
    mu_t = sum_{j=0}^t (-1)^j C(t,j) M_j = E (1 - A_v)^t >= 0,
    E[((1-A_v)(1-B_v))^t] = mu_t^2.

Vertex bound and Lemma 5.1 (truncation, independent of k) give
(1/n) E f(0, Pois(k alpha n)) <= -sum_{t=1}^T mu_t^2/t + T e^{-y}.

Lean (`SiteBound.endpoint` with q = (r+1) alpha n, moment parameter q/(2n); `SiteProducts.poissonMoment
law r a j = exp(a (E mark^j - 1))`, `mark = 1 - prod_{j<r} rate`; `Criterion.value` uses
`complementMoment law r ((r+1) alpha/2)`). **Matches**: a = k alpha/2 and the mark uses k-1 coins.

## 5. The criterion

With d_y >= E log(1 - R_1...R_k) (q <= 1):

    Psi^(k)_T = -sum_{t=1}^T mu_t^2/t - (k-1) alpha E log(1 - R_1 ... R_k),
    -(y/n) E En(F^rep_{Pois(alpha n)}) <= Psi^(k)_T + T e^{-y}.

Lean `Criterion.value law r alpha T = negativeMomentSum T (complementMoment law r ((r+1) alpha/2))
+ r * alpha * EdgeBound.correction law r`, where `negativeMomentSum T mu = -sum_{h<T} mu(h+1)^2/(h+1)` and
`correction = -E log(1 - prod_{j<r+1} rate)`. **Identical to Psi^(k)_T with k = r+1.**
`Criterion.upperBound : value law r alpha T < 0 -> Model.UpperBound (r+1) alpha`, where
`Model.UpperBound k alpha` is: P(sat) -> 0 for floor(alpha n) iid uniformly random signed k-clauses with
distinct variables in each clause (ordered positions, repeated clauses allowed). The de-Poissonisation,
variance (bounded differences) and conditioning-on-distinct-variables steps carry over with a k-dependent
constant: P(A)^{-1} = (n^k / (n)_k)^M <= exp(C_k alpha) for n large, C_k ~ k(k-1)/2 (plus slack).

### Differences from the author's Lean (flags)
* None in the functional. The expected shape given in the task is confirmed term by term.
* `CoinLaw t` is a probability measure on `Fin t` with real rates in [0,1); my laws (finitely many
  rational atoms, rational weights) are of this form, so the *criterion* applies with t = number of atoms.
* What is **not** in SatKUpper for general r with a discrete law is a kernel-checked numerical
  certificate: `CertificateBounds.upperBound` is stated for the tilted-Beta (continuous) family
  `TiltedBeta.m a b tau` with general r; the v1 discrete-law numerics (`GridExponential`,
  `NumericalMoments`, ...) live in `SatUpper` and are specialised to r = 2 and the 4-label v1 law.
  So my k = 4 certificate would need: a `CoinLaw 3` instance (weights 1/4,1/2,1/4 or whatever law is
  certified), a proof that its nu_j equal the rational values used, exponential enclosures, and a
  `decide +kernel` (or equivalent) check of the rational inequality V + W < 0; then
  `Criterion.upperBound (r := 3)` gives `Model.UpperBound 4 alpha`.

## 6. Rigorous enclosures used by `certify_k.py`

1. nu_j: exact rationals (finite law). x_j = c (nu_j - 1) exact in [-c, 0], c = k alpha/2, rounded outward
   to the grid 2^-P.
2. exp(x), x <= 0: y = x/2^m, |y| <= 1/256. Taylor S_N(y), N = 40; Lagrange remainder
   |e^y - S_N(y)| = e^xi |y|^N/N! <= 2 |y|^N/N!. Lower endpoint floor((S - 2R) 2^P) (clamped >= 0),
   upper ceil((S + 2R) 2^P); m squarings rounding down/up. Since t -> t^2 is increasing on [0, inf)
   the enclosure is kept; exp increasing so lower uses the rounded-down argument and upper the rounded-up.
3. L_t = sum_j (-1)^j C(t,j) (lower M_j for + signs, upper M_j for - signs) <= mu_t; since mu_t >= 0,
   max(0,L_t)^2 <= mu_t^2, so V = -sum_t max(0,L_t)^2/t >= -sum mu_t^2/t.
4. For 0 <= z < 1: -log(1-z) = sum_h z^h/h <= sum_{h<=H} z^h/h + z^{H+1}/((H+1)(1-z)) (tail terms
   z^h/h <= z^h/(H+1), geometric sum). W = (k-1) alpha E[that] (exact finite sum over the k-fold product law).
5. Psi^(k)_T <= V + W, an exact Fraction. Negative => Criterion premise holds (given the Lean theorem).

Sanity check: k = 3, alpha = 1067/250, v1 law, T = 128 reproduces the paper's table to all printed digits
(site -0.7611927541550103, correction +0.7611815516097719, sum -1.12025452384e-5).
