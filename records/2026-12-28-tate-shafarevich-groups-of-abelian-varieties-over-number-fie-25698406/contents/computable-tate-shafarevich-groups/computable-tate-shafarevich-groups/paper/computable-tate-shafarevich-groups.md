---
title: "Tate–Shafarevich groups of abelian varieties over number fields are computable, assuming OpenAI's finiteness preprint, its inputs and an audit of its constants"
subtitle: "An effective bound on the primes dividing Ш(A/K), and the resulting algorithm"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "28 December 2026 · doi:10.5281/zenodo.25698406 · Preprint, not peer reviewed"
---

# Abstract

Let $A$ be an abelian variety over a number field $K$. We give an algorithm that computes an integer $B(A/K)\ge1$ such that $\mathrm{Ш}(A/K)[\ell]=0$ for every prime $\ell>B(A/K)$, and then outputs the invariant factors of the Tate–Shafarevich group $\mathrm{Ш}(A/K)$. There is no restriction on the dimension, the Mordell–Weil rank, the polarization or the endomorphisms. The result is conditional. It assumes the statements of the OpenAI preprint on finiteness of $\mathrm{Ш}$ for abelian varieties over number fields [OF] and of the OpenAI preprint on symmetric powers of elliptic curves [OS], at the lines listed in Appendix F, together with the three further OpenAI preprints on which [OF] relies ([ERH], [ATG], [SimAdelic]). None of these has been peer reviewed, and we do not prove them. Given finiteness, M. K. Pham showed that computing $\mathrm{Ш}(A/K)$ for general $A/K$ is equivalent to computing a bound on its largest prime divisor [P1, Proposition 1.7]. We supply that bound by making effective the outer parameter of the argument in [OF] for a single class of prime order: an auxiliary split prime $p$ with $P=\log p$ gives an upper bound $P^{-4}$ and a lower bound larger than $1/(400gk_*UP)$ on the same pairing increment, which is impossible once $P^3>400gk_*U$. The statements of [OF] and [OS] hold for sufficiently large parameters with absolute constants; to compute the thresholds from equations for $A$, the theorem also assumes the effectivity claims of Appendices A–D (Hypothesis E), a line-by-line audit of [OF] and [OS] that bounds every outer threshold used in the proof by explicit expressions. Independent referees confirmed a sample of the cited source passages but could not verify this audit, so Hypothesis E is not independently verified. If the thresholds are computable from the fixed data but with values other than those of Appendices A–D, the argument shows only that such an algorithm exists, without exhibiting it. The bound is doubly exponential and is far too large for computation. As a separate check of the final group computation at an exceptional prime, we determine $\mathrm{Ш}$ of three genus-two Jacobians with two elliptic quotients: trivial, $(\mathbb Z/4)^2$ and $(\mathbb Z/10)^2$, the last two under the Birch and Swinnerton-Dyer formula for two elliptic curves of rank two. Selected finite steps are checked by exact programs with independent recomputations and mutation tests. Not peer reviewed.

# 1. Introduction and prior work

The Tate–Shafarevich group $\mathrm{Ш}(A/K)$ of an abelian variety $A$ over a number field $K$ measures the failure of the local–global principle for torsors under $A$. Descent computes the $n$-Selmer group $\mathrm{Sel}_n(A/K)$ for each $n$, and the exact sequence
$$0\to A(K)/nA(K)\to\mathrm{Sel}_n(A/K)\to\mathrm{Ш}(A/K)[n]\to0$$
relates it to $\mathrm{Ш}$. If $\mathrm{Ш}(A/K)$ is finite, then for each fixed prime $\ell$ a search for points run alongside descents of increasing $\ell$-power level eventually determines the $\ell$-primary part $\mathrm{Ш}(A/K)[\ell^\infty]$ [P1, §§4.1–4.2]. Finiteness alone does not say when to stop testing primes: a finite group can have a prime divisor larger than every prime tested so far, and a long list of primes with trivial components certifies nothing about the next one. Pham [P1, Proposition 1.7] showed that, for the class of all abelian varieties over number fields, computing $\mathrm{Ш}(A/K)$ is Turing-equivalent to computing an upper bound on $\ell_{\max}(A/K)=\max(\{1\}\cup\{\ell:\mathrm{Ш}(A/K)[\ell]\ne0\})$, and noted that the finiteness proof of [OF] gives no effective bound; the sequel [P2, Theorem 1.5(c)] restates this boundary. The stopping criterion for a single prime is the corollary "Stabilization in finite descent" of [OF] (line 50537).

The OpenAI preprint [OF] states that $\mathrm{Ш}(A/K)$ is finite for every abelian variety over every number field. Its proof bounds the orders of classes by comparing filtrations attached to multiples of a single class, using lattice estimates from [OS]. The proof is an existence argument with unspecified outer thresholds. This paper extracts from it, for classes of prime order, a threshold that an algorithm can compute from equations for $A$. Together with Pham's reduction this gives Theorem 1. We use the fixed-instance theorems of [OF] and [OS] as inputs, at commit `0364b3e` of the repository `openai/math`, including the correction of 25 December 2026 to [OF]. Their correctness is not established here, and they had not been peer reviewed when we wrote this. [OF] in turn relies on three further OpenAI preprints, on the extended Riemann hypothesis for Dedekind zeta functions [ERH], on arithmetic tensor geometry [ATG] and on simultaneous adelic comparison [SimAdelic] ([OF], bibliography entries at lines 50919–51035).

**Why the Birch and Swinnerton-Dyer formula at the same commit does not already give the result.** The same commit contains an OpenAI preprint stating finiteness of $\mathrm{Ш}$ and the Birch and Swinnerton-Dyer leading-term formula for every abelian variety over every number field [OB, theorem at line 155]. If that formula could be evaluated, it would give $\#\mathrm{Ш}(A/K)$ and hence a bound. But [OB] continues $L(A/K,s)/(s-1)^r$ only to the union of $\operatorname{Re}s>1$ with a disk about $1$, without a functional equation, and states that it gives no effective constants for one of its equidistribution steps ([OB] line 8017); the companion preprint [SAC4] recovers $\log$ of the right side of the formula for $A/\mathbb Q$ only up to an error $O_A(2^{-H/6})$ with an unspecified constant ([SAC4] lines 836–842). Neither gives a terminating procedure that encloses $L^{(r)}(A/K,1)/r!$ to a prescribed accuracy for general $A/K$, which is what the route of [OR, lines 982–1046] requires; the route of [SO, Proposition 1.2 and Theorem 1.4] requires instead a functional equation and a growth hypothesis (Conjecture 3.1 and Hypothesis 3.5, both part of Hypothesis 1.1 there) and, for Theorem 1.4, a Szpiro-type conjecture, none of which [OB] states. For elliptic curves over $\mathbb Q$ the strong-BSD preprint [OSB] does give computable enclosures of the rank and leading term ([OSB] proposition at line 14594), so there Pham's reduction combined with [OSB] already computes $\mathrm{Ш}(E/\mathbb Q)$; Theorem 1 concerns general $A/K$, where we found no such enclosure.

**Other conditional algorithms.** Table 1 lists the results we compared. Surroca Ortiz [SO, Proposition 1.2] bounds the product of $\#\mathrm{Ш}$ and the regulator under analytic hypotheses on $L(A/K,s)$, including a functional equation. Pham [P2, Theorem 1.5(a),(b)] gives terminating algorithms for elliptic curves over $\mathbb Q$ and several further classes under hypotheses stated there. An unreviewed GitHub manuscript [OR, lines 982–1046] gives a conditional extension theorem using certified enclosures of the leading coefficient and other terms of the Birch and Swinnerton-Dyer formula, or an entire completed $L$-function with a functional equation. The OpenAI preprint [OA, Proposition at line 15646] computes $\mathrm{Ш}$ for the Jacobian twists in the tower it studies, passing to a field of potential modularity. Our algorithm uses no evaluation of $L$-functions, no functional equation and no regulator for the input variety; the price is the dependence on [OF] and [OS] and a bound of no practical use.

**Search.** We found no earlier computable bound on the primes dividing $\mathrm{Ш}(A/K)$ for general abelian varieties over number fields (arXiv, OpenAlex with works citing [P1] and [P2], zbMATH Open, TheoremSearch, Zenodo, DataCite, Hexagon, GitHub repositories and pull requests, and the pinned OpenAI, Google DeepMind and Anthropic repositories, searched 28 December 2026; the log ships in the archive). Two citation channels were rate limited and fell back to keyword search, so citation coverage is incomplete. This is not a claim of priority.

| Source | Setting and hypotheses | Statement |
|---|---|---|
| Pham [P1, §§4.1–4.2] | $A/K$ with $\mathrm{Ш}(A/K)$ finite | Computes each $\ell$-primary part; reduces $\mathrm{Ш}(A/K)$ to a bound on its prime divisors |
| Pham [P2, Thm. 1.5(a),(b)] | Elliptic curves over $\mathbb Q$ and further listed classes; hypotheses of [P2] | Terminating algorithm for $\mathrm{Ш}$ in arbitrary rank |
| Pham [P1, Prop. 1.7]; [P2, Thm. 1.5(c)] | All $A/K$ | Computing $\mathrm{Ш}(A/K)$ is equivalent to computing a bound on $\ell_{\max}(A/K)$ |
| OpenAI [OB, line 155] (unreviewed) | All $A/K$ | Finiteness and the BSD leading-term formula; continuation near $s=1$ only, no effective enclosure |
| OpenAI [OSB, line 14594] (unreviewed) | Elliptic curves over $\mathbb Q$ | Computable enclosures of rank and leading term; with [P1] this computes $\mathrm{Ш}(E/\mathbb Q)$ |
| Surroca Ortiz [SO, Prop. 1.2] | Principally polarized $A/K$; finiteness of $\mathrm{Ш}$, the BSD formula, a functional equation and a growth hypothesis | Upper bound on $\#\mathrm{Ш}(A/K)$ times the regulator |
| [OR, lines 982–1046] (unreviewed) | Certified analytic data for the BSD formula, or a completed $L$-function | Conditional extension of a certified computation of $\mathrm{Ш}$ |
| OpenAI [OA, line 15646] | Twists in one tower of genus-two Jacobians | Terminating computation of $\mathrm{Ш}(J^\chi/\mathbb Q)$ |
| **This paper, Theorem 1** | All $A/K$; the statements of [OF] and [OS] listed in Appendix F and their inputs (H), and the effectivity audit of Appendices A–D (E) | Computable $B(A/K)$ with $\mathrm{Ш}(A/K)[\ell]=0$ for $\ell>B(A/K)$, then the invariant factors |

: Conditional algorithms and bounds for Tate–Shafarevich groups that we compared with Theorem 1. Theorem numbers were read in the cited versions; the hypotheses are abbreviated, and the full statements are in the sources.

![Proof map of Theorem 1 (schematic). Arrows show which step feeds which; the section or appendix of each step is in its box. The shaded boxes use the fixed-instance results of the pinned preprints [OF] and [OS]. The two estimates on the same increment, in Appendices B–C and D, contradict each other for large $P$, which yields the bound computed in Appendix E.](figures/fig1_proof_map.pdf){width=100%}

Figure 1 shows how the parts of the proof fit together, and Figure 2 shows the final comparison. Section 2 states the results. Section 3 gives the algorithm and the reduction to simple principally polarized factors; Appendices A–E contain the estimates for one factor. Section 4 treats the genus-two family. Section 5 describes the programs and Section 6 the limits of what is shown.

# 2. Results

**Hypothesis H.** Every statement (theorem, proposition, lemma, corollary or construction) of [OF], with its correction of 25 December 2026, and of [OS], at commit `0364b3e` and at the source lines listed in Appendix F, holds as stated; this includes the results of [ERH], [ATG] and [SimAdelic] on which [OF] relies.

**Hypothesis E.** Every outer threshold on $P$ used in Appendices A–D (including the outer lower bounds of Appendices A.3–A.6 and the implied constants of the $O(\cdot)$ and $\ll$ estimates of [OF] lines 1498–3791 made effective in Appendix A), for the statements of [OF] and [OS] that hold "for $P$ sufficiently large" or with an implied or "absolute" constant, is bounded by the explicit expressions of Appendices A–D in terms of the fixed data of the factor. This is the effectivity audit of those appendices; it has not been independently verified.

**Theorem 1.** Assume Hypotheses H and E. There is an algorithm with the following input and output. The input is a number field $K$, given by a defining polynomial, and an abelian variety $A/K$, given by projective equations with its origin and group law as algebraic maps (or an equivalent effective presentation). The algorithm computes an integer $B(A/K)\ge1$ such that $\mathrm{Ш}(A/K)[\ell]=0$ for every prime $\ell>B(A/K)$, and then outputs the invariant factors of $\mathrm{Ш}(A/K)$. No restriction is placed on the dimension, the rank of $A(K)$, the polarization or the endomorphisms.

Hypothesis H alone makes the cited statements true for sufficiently large parameters, but does not make the thresholds computable from equations for $A$; that is the content of Hypothesis E. If H holds and every outer threshold is bounded by some computable function of the fixed data, but not necessarily by the expressions of Appendices A–D, the same argument shows that an algorithm as in Theorem 1 exists, without exhibiting it.

The only consequence of [OF] used in the last step (Section 3.4) is its main theorem, the finiteness of $\mathrm{Ш}(A/K)$. In particular the algorithm does not assume the Birch and Swinnerton-Dyer formula, an effective analytic continuation or functional equation of $L(A/K,s)$, or a regulator estimate, and it never evaluates an $L$-function.

For squarefree $n\equiv1\pmod 8$ put $D=2n$ and let $J_n$ be the Jacobian of the smooth projective curve $y^2=6(x^2+4D)(x^2+D)(x^2-2D)$ over $\mathbb Q$. Let $E_m$ be the elliptic curve $y^2=x^3-m^2x$ and $B=E_n\times E_1$. Write $\omega(n)$ for the number of prime factors of $n$.

**Theorem 2.** If $\mathrm{Ш}(J_n/\mathbb Q)$ and $\mathrm{Ш}(B/\mathbb Q)$ are finite (which [OF] states), then
$$2\,\mathrm{Ш}(J_n/\mathbb Q)\simeq\mathrm{Ш}(B/\mathbb Q),\qquad \dim_{\mathbb F_2}\mathrm{Ш}(J_n/\mathbb Q)[2]=2\omega(n)-\operatorname{rank}B(\mathbb Q).$$

**Computational result 3.** Assume finiteness as in Theorem 2, and the Birch and Swinnerton-Dyer formula for $E_1$, $E_{1513}$ and $E_{110057}$ (which the strong-BSD preprint [OSB, theorem at line 195] states for all elliptic curves over $\mathbb Q$; we assume it rather than rely on [OSB], and evaluate it with the attached programs). Then $\mathrm{Ш}(J_n/\mathbb Q)$ is as in Table 2.

| $n$ | $\mathrm{Ш}(B/\mathbb Q)$ | $\#\mathrm{Sel}_\psi$ | size of the image of $B(\mathbb Q)$ | $\mathrm{Ш}(J_n/\mathbb Q)$ | order |
|---:|---|---:|---:|---|---:|
| $1$ | $0$ | $16$ | $16$ | $0$ | $1$ |
| $1513=17\cdot89$ | $(\mathbb Z/2)^2$ | $256$ | $64$ | $(\mathbb Z/4)^2$ | $16$ |
| $110057=157\cdot701$ | $(\mathbb Z/5)^2$ | $256$ | $64$ | $(\mathbb Z/10)^2$ | $100$ |

: The three genus-two Jacobians of Computational result 3. The Selmer sizes and images are computed exactly by `verify/split.py` and independently by `verify/check_split.py`; the orders of $\mathrm{Ш}(E_m)$ behind the second column come from `verify/pilot.py` and `verify/check_twists.py` (Section 4.4); the last two columns follow by Theorem 2.

These examples are computed through the two elliptic quotients, not through the bound of Theorem 1, which is far too large for any computation. They test the step of Section 3.4 at the prime $2$, which divides the degree of the isogeny $J_n\to B$ and is therefore excluded from the prime-to-isogeny transfer of Section 3.2.

# 3. Proof of Theorem 1

## 3.1 Inputs and conventions

We write [OF] for the OpenAI preprint *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* (19 December 2026) and [OS] for *The Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric powers* (19 December 2026), both at commit `0364b3e06d1c3b91010358658966a9ae79491f15` of `github.com/openai/math`. A reference such as "[OF] 3572–3614" means lines 3572–3614 of the file `build/main.tex` of that preprint at that commit (SHA-256 of the files in Section 6). The correction of 25 December 2026 to [OF] is at line 40449. We use the fixed-instance theorems of [OF] and [OS] as mathematical inputs, including the arithmetic lattices, propagation and entropy results of [OF], not only its finiteness statement. Fixed-instance existence arguments may use nonconstructive mathematics, because the algorithm never asks for their witnesses. In the appendices the letter $F$ also denotes a number field; the label of the preprint is always written [OF].

Let $G=\mathrm{Ш}(A/K)=\ker\big(H^1(K,A)\to\prod_v H^1(K_v,A)\big)$. The input is promised to be valid. For $\dim A=0$ the algorithm returns $B=1$ and the empty list. The strategy is to bound the **prime orders** of elements of $G$ directly, by making effective the large outer parameter of the finiteness argument in [OF]. The rank and the leading term of $L(A/K,s)$ are never evaluated.

The final step of Section 3.3 compares two bounds on one quantity, as in Figure 2.

![The final comparison for one factor (schematic; the constant $c=400gk_*U$ is replaced by $c=10$ so that both curves fit on one plot). For an everywhere locally soluble class of large prime order, the auxiliary prime gives $P=\log p$ and a pairing increment $\Delta$ with $|\Delta|\le P^{-4}$ (Appendix B) and $|\Delta|>1/(cP)$ (Appendix D). Both hold only where the solid curve lies above the dashed one, that is for $P^3<c$; the algorithm forces $P$ beyond this point (Appendix E).](figures/fig2_squeeze.pdf){width=80%}

## 3.2 An effective reduction to simple polarized varieties

Search over finite extensions $F$ of $K$, over finite products of positive-dimensional geometrically simple abelian varieties $X_i/F$ each carrying a symmetric ample line bundle inducing a principal polarization, and over morphisms
$$
 A_F\xrightarrow{u}\prod_i X_i\xrightarrow{v} A_F,\qquad
 vu=[d],\quad uv=[d],\quad d\in\mathbb Z_{>0}.
$$
Use enumeration by total finite description size. A witness exists by the argument at [OF] 335–375. Apply Poincaré complete reducibility over the algebraic closure and pass each factor to a principally polarized isogenous variety by quotienting by a maximal isotropic subgroup of the polarization kernel. Over the algebraic closure the theta group splits on the subgroup by choosing commuting lifts of cyclic generators and correcting their orders. The descended polarization is principal by the degree formula. A translate makes the line symmetric since multiplication by two is surjective. Isogenies have inverses up to integral multiplication. These finitely presented data descend to a finite extension. All subsequent searches over algebraic data can be interleaved, so that a failed candidate cannot delay a successful one.

Here are details of recognizing a witness.

* Enumerate projective equations, affine chart covers, compatible formulas and bundle transition functions. Smoothness, geometric irreducibility, coverage, gluing, the abelian group laws, the two identities and a specified symmetry isomorphism are finite algebraic tests by polynomial ideal algorithms. Include an isomorphism from a positive tensor power of each line bundle to the hyperplane bundle in the chosen embedding. For dimension $g$, if that power is $m$, require the projective degree to equal $m^g g!$. The line is ample and the abelian Riemann–Roch formula gives a polarization of degree one. Such embeddings exist by ampleness.
* To decide geometric simplicity of a candidate $X$, form $F(X[3])$ by solving a finite étale system and adjoining the coordinates. Every geometric endomorphism is defined there. Indeed the Galois action on the finite free endomorphism group has finite image because a basis is defined over some finite extension. Over the indicated field it is trivial modulo 3, since a morphism killing $X[3]$ factors through $[3]$. The group $1+3M_n(\mathbb Z_3)$ has no nonidentity element of finite order. For a matrix differing from identity by valuation $a\ge1$, taking a prime power step of exponent $q$ preserves that valuation if $q\ne3$, and increases it to exactly $a+1$ if $q=3$, by the binomial formula.
* Compute the **rational** endomorphism algebra over this field. This is a variant of [Alpöge and Lawrence, Algorithm 7.6, v1, p. 22](https://arxiv.org/pdf/2408.11653v1#page=22). Enumerate endomorphisms by their formulas. Their differentials at zero represent them faithfully in characteristic zero. Compute a lower bound on the dimension by taking their span over $\mathbb Q$ in the matrix space over the number field. Simultaneously, for $a=1,2,\ldots$, compute the dimension over $\mathbb F_2$ of the restrictions to $X[2]$ of Galois-equivariant endomorphisms of $X[2^a]$, using the finite splitting field and group table at each stage. These spaces decrease. Their intersection is the reduction of the centralizer on the 2-adic Tate module, by compactness of the tree of compatible finite lifts. That centralizer is saturated in the integral matrix ring (the commuting equations are linear over a torsion-free ring), so its dimension modulo 2 is its rank. By [Faltings' theorem in Milne, Abelian Varieties, v1.1, Theorem 19.3](https://www.jmilne.org/math/CourseNotes/AV110.pdf#page=74), this rank is exactly the desired dimension. Thus the lower and upper bounds eventually agree, and matrix composition in the resulting rational basis gives a multiplication table.
* By complete reducibility the resulting algebra $E$ is semisimple, and $X$ is geometrically simple exactly when $E$ is a division algebra. Indeed a nonzero endomorphism of a simple variety is an isogeny, and a proper factor up to isogeny gives a nontrivial rational idempotent. Compute the center by linear equations. A reduced finite commutative algebra over $\mathbb Q$ is a product of fields. Find a primitive element by enumeration until its powers span (choose primitive elements in the factors with pairwise coprime minimal polynomials by translating by integers). Reject a product center by factoring that polynomial.
* For a field center $Z$ put $n^2=\dim_Z E$. Dovetail enumeration of nontrivial idempotents in $E$ with computation of local indices for successive places of $Z$. A global nontrivial idempotent rejects the candidate. Locally find the largest number $j_v\le n$ of pairwise orthogonal nonzero idempotents by the local decision procedure of [Pham, v1, Lemma 2.2](https://hexagonmath.org/pdf/2612.04924v1#page=7). This is the matrix size over the local division algebra by the direct sum of the images on its defining module, with equality attained by diagonal units. The local index is $n/j_v$. Accept when their running least common multiple reaches $n$. Indeed writing $E=M_j(D)$ over its global division algebra, the least common multiple is $\sqrt{\dim_Z D}$ by [Milne, Class Field Theory, v4.03, VIII.2.6 and the argument immediately before it](https://www.jmilne.org/math/CourseNotes/CFTc.pdf#page=242). This equals $n$ exactly when $j=1$, in which case a finite set of places attains the least common multiple. Otherwise enumeration finds a projector. This computation needs neither a homology basis nor an effective isogeny-height theorem.

Take a common further extension, Galois over $\mathbb Q$, including the fixed data of Appendix A.1. We may take the union of the fixed exceptional sets. Recompute all fixed data depending on the final base field and call it $F$. The additional affine charts, bounds and good reduction certificates suffice over that field without another extension. For this purpose one first adjoins all algebraic choices, including the flags, trivializations and any division points required by the fixed geometric data, then computes bounds. The later auxiliary fields that depend on a prime are never part of $F$.

If $G$ has an element of prime order $\ell$ not dividing $[F:K]d$, restriction to $F$ and then $u$ carries it to a nonzero element, since corestriction after restriction is multiplication by $[F:K]$ and $vu=[d]$. Local triviality is preserved. Cohomology and the local maps commute with finite products, so some factor has a class of order $\ell$. Thus it is enough to return
$$
 B(A/K)=\max\big(\{[F:K]d\}\cup\{B_i: X_i/F\text{ a factor}\}\big).
$$
Each bound $B_i$ concerns classes over the final $F$. This argument only transfers **exclusion** from the factors. It does not assert that the full group is unchanged by extension or by isogeny.

## 3.3 The algorithm for a factor

Fix one factor $X/F$ of dimension $g$ and use the following recipe. In estimates with the letter $K$ in [OF] and in the appendices, it denotes a varying field auxiliary to $X/F$, unrelated to the original input field.

1. Compute the fixed presentation, the exceptional set and the majorants of Appendix A and Appendix D.1. Take $A_*=1000(g+1)$, $C=10^4A_*$, $B=10C$, $k_*=200Bg^2$, $C_0=10^5 k_*$, $r_0=64C_0$. The exponent $B$ in the appendices is distinct from the algorithm output. Use the repetition count and clipping threshold of Appendix D.5.
2. Form an integer $P_0$ meeting the finite list of outer lower bounds of Appendices A.3–A.6, Appendix B and Appendices D.1–D.5. In taking maxima include all the hypotheses of the inequalities used there. Strict power savings are made effective by the positive-series rule at the start of Appendix D. A real upper estimate may always be replaced by a larger integer. For a positive quantity known to be nonzero and computed by enclosures, refine until the lower endpoint is positive before reciprocating. No test of equality on computable reals is needed.
3. Apply the split-prime construction in Appendix A.2. With $a_F=[F:\mathbb Q]$, choose $s_*$ at least $P_0$, $2^{104}(64a_F)^{101}$ and 4, increasing it so that $x=2^{2s_*}$ meets all the polynomial and fixed-prime lower bounds there and exceeds every member of the fixed exceptional set. Return $B_i=2^{s_*^{102}}$. Appendix E gives the detailed arithmetic for these comparisons and a compressed representation. In particular it specifies the last multipliers without choosing an unknown absolute constant.

To check this recipe, suppose $M>B_i$ is prime and there is an everywhere locally soluble class of order $M$. Appendix A gives a split prime $p$ with $P=\log p\ge P_0$, $2P^{101}\le\log M\le P^{102}$ and the arithmetic instance of [OF] 3572–3614. All the nonzero signed differences retain order $M$. The same auxiliary field, measures, probes and tag homomorphisms cover the whole finite list of differences. At this point freeze $P$ and the instance. Appendix B produces the model of [OF] 44943–45074 with an increment of absolute value at most $P^{-4}$. The estimates in Appendix D give a lower bound strictly larger than $P^{-4}$ on this same increment in this same model. This is a contradiction.

Only the choice of $P_0$ and the elementary conversion in step 3 enter the output. In particular there is no search for a limit in the number of bits, a width of the final tape, a value of $p$ for an unknown $M$, or a torsor of large order. The separate quantifiers on the outer and inner choices are essential.


## 3.4 Computing the group on the original variety

This last reduction is known. See [M. K. Pham, 20 December 2026, §§4.1–4.2, pp. 12–15](https://hexagonmath.org/pdf/2612.04924v1#page=13) and [27 December 2026, Theorem 1.5(c) and §6.2](https://hexagonmath.org/pdf/2612.09529v1#page=25). We include its details to make the stopping condition precise.

For $n=\ell^j$, the finite Kummer sequence is
$$
 0\to A(K)/nA(K)\xrightarrow{\delta_n}\operatorname{Sel}_n(A/K)
   \xrightarrow{\pi_n}G[n]\to0.
$$
Here the Selmer group consists of the classes in $H^1(K,A[n])$ locally in the Kummer images. Exactness follows from the multiplication sequence globally and locally. We describe a finite procedure for computing these groups, the images of specified points and the transition maps.

Compute a finite set $S$ including all archimedean places, all above $n$, and all places without a certificate of good reduction by spreading out the equations and group maps. Outside $S$ the torsion is unramified and the local Kummer image equals the unramified subgroup. Indeed the formal kernel of reduction is uniquely $n$-divisible there, the reduction on points is surjective by smoothness, and the finite-field Kummer sequence ends with zero first cohomology of the connected group by Lang's theorem. Finite étaleness identifies the two torsion modules.

Let $L=K(A[n],\mu_n)$ and take $S_L$ above $S$. Compute generators represented by $b_i$ of
$$
 L(S_L,n)=\{b\in L^\times/L^{\times n}: v_w(b)=0\bmod n\text{ off } S_L\}
$$
using $S_L$-units modulo powers and the $n$-torsion in the $S_L$-ideal class group. The map to the latter sends $(b)$ away from $S_L$ to the class of its $n$-th ideal root. Its kernel is the unit contribution, and principal generators of $n$-th powers give lifts. Set $D=L(\sqrt[n]{b_i}:i)$. The group of classes generating the extension is Galois stable, so $D/K$ is Galois. It is unramified off $S$. On the absolute group of $L$, the restriction of any unramified-outside-$S$ cocycle is a homomorphism to the constant $A[n]\simeq\mu_n^{2\dim A}$ and hence factors through $D$ by Kummer theory. Thus the original cocycle factors through $\operatorname{Gal}(D/K)$. Conversely inflation of finite cocycles is unramified off $S$ and injective on cohomology, since the coboundary test uses the same torsion points.

Enumerate those finite cocycles modulo coboundaries. At each $v\in S$ choose $w$ of $D$ over $v$ and check for a point $Q\in A(D_w)$ with
$$\sigma Q-Q=c(\sigma)\quad\text{for all }\sigma\in\operatorname{Gal}(D_w/K_v).$$
This is equivalent to local solubility of the class in $H^1(K_v,A)$, since a solution in the algebraic closure is already fixed by the absolute group of $D_w$. Express $D_w$ with a basis over $K_v$ and use the decision procedure for real closed fields or finite extensions of $\mathbb Q_p$, as in Pham §2 and §4.1. To present the local extension in this test one may take a primitive element of $D/K$ and specify the coefficients of its factor over $K_v$ by sufficiently close approximations. Indeed there are only finitely many monic factors of a prescribed degree of a separable polynomial. They are separated by an effective positive distance by computing in a splitting field at a place above $w$. The factor is therefore definable over $K_v$ using divisibility and finitely many valuation inequalities with centers in $K$. The actions on the primitive element are polynomials over $K$ because $D/K$ is Galois. This supplies all the parameters for the local decision procedure. Alternatively the local equations define a smooth proper twist by descent, permitting simultaneous Hensel search and exclusion modulo successive powers on projective charts. For a given $P\in A(K)$ find a solution to $[n]Q=P$ over algebraic numbers and take $\sigma Q-Q$. For transitions from $mn$ to $n$ apply $[m]$ to the cocycle. Compare cocycles by inflation to finite composita. This specifies all finite operations.

List primes $\ell\le B(A/K)$. For each, run stages $h=1,2,\ldots$. In $\operatorname{Sel}_\ell$ compute the subgroup $L_h$ generated by Kummer images of points in the first $h$ **candidates** of an exhaustive enumeration of $K$-rational projective coordinates that satisfy the equations. The stage counts tuples inspected, including misses, so it advances even when $A(K)$ is finite. Also compute
$$ U_h=\operatorname{im}(\operatorname{Sel}_{\ell^{1+h}}\to\operatorname{Sel}_\ell). $$
Stop at equality $L_h=U_h$. Indeed $L_h$ lies in the Kummer image, contained in $U_h$. Under $\pi_\ell$, $U_h$ maps onto $\ell^hG[\ell^{1+h}]$ by the diagram of Kummer sequences. Thus equality certifies absence of classes of order $\ell^{1+h}$, so $\ell^h$ kills the entire $\ell$-primary group. Conversely finiteness ensures this happens eventually and the finite Kummer image is exhausted at some finite stage. Now
$$ G[\ell^\infty]\simeq
 \operatorname{Sel}_{\ell^h}\,/
 \operatorname{im}(\operatorname{Sel}_{\ell^{2h}}\to\operatorname{Sel}_{\ell^h}) .$$
Indeed the image contains the full Kummer subgroup by surjective reduction on rational points modulo powers and maps to zero in $G[\ell^h]$. Compute the invariant factors of this finite quotient, then of the direct sum over the finite list, for example by Smith normal form. This includes the case of trivial primary groups and requires no generators for the full Mordell–Weil group.

The separate split genus-two calculation (Section 4) tests the distinction between prime exclusion and computing a group at an exceptional prime. It is not used as evidence for the general outer estimates.

# 4. The split genus-two family

Let $n$ be a positive squarefree integer congruent to 1 modulo 8, $D=2n$, and $E_m$ the curve $y^2=x^3-m^2x$. Let $J_n$ be the Jacobian of the smooth projective model of

$$C_n:\quad y^2=6(x^2+4D)(x^2+D)(x^2-2D).$$

All groups in this section are over $\mathbb Q$ unless indicated. Write $B=E_n\times E_1$. Under finiteness of the relevant Tate–Shafarevich groups,

$$2\mathrm{Ш}(J_n)\simeq\mathrm{Ш}(B),\qquad
\dim_{\mathbb F_2}\mathrm{Ш}(J_n)[2]=2\omega(n)-\operatorname{rank}B(\mathbb Q).$$

Here $\omega$ counts distinct prime factors and $\mathrm{Ш}$ denotes the Tate–Shafarevich group. These determine the group. Keep the odd primary components of $\mathrm{Ш}(B)$. Replace each cyclic factor of order $2^a$ with $a\ge1$ by one of order $2^{a+1}$ and add order-two factors until their count reaches the displayed dimension. This is a test of a transfer step. No novelty is claimed for this family.

## 4.1 The two maps

The sextic has six simple roots. The following pairs of functions give maps $f:C_n\to E_n$, $h:C_n\to E_1$.

$$
 f=\big((x^2+D)/6,y/36\big),\qquad
 h=\big(-(x^2+4D)/(3x^2),-2y/(9x^3)\big).
$$

Substitution gives their equations. Both extend to the smooth projective models. In each case adjoining $x$ generates the entire function field, with $x^2$ already in the subfield. The nontrivial involutions are $\sigma:(x,y)\mapsto(-x,y)$ and $\iota\sigma$, where $\iota$ is the hyperelliptic involution. Thus both degrees are two. With the usual principal polarizations, the maps
$\phi=f^*+h^*:B\to J_n$ and $\psi=(f_*,h_*):J_n\to B$ are dual by Jacobian autoduality (pullback is dual to norm). Since $\iota$ acts by $-1$ on divisor classes of degree zero,

$$\phi\psi=(1+\sigma)+(1-\sigma)=[2].$$

Both are isogenies of degree four and $\psi\phi=[2]$ as well.

Index the three nonzero 2-torsion points on the first curve by their abscissas $(-n,0,n)$, and on the second by $(0,1,-1)$ **in that order**. The pairs lie over $x^2=-4D,-D,2D$, respectively. The pullbacks of each matched pair of branch divisors coincide. The pullbacks of the elliptic origins are respectively the pair over $\infty$ and the pair over $0$ on the $x$-line, which are linearly equivalent by $\operatorname{div}(x)$. Thus $\ker\phi$ is the graph of the indicated isomorphism. In these coordinates $J_n[\psi]=\phi(B[2])$ identifies with a single copy of the common group $V$ via the sum map on $V\oplus V$.

## 4.2 Local images

For any field $k$ used below the boundary $B(k)/2B(k)\to H^1(k,J_n[\psi])$ for $\psi$ is the sum of the two elliptic Kummer maps, by $\psi\phi=[2]$. The boundary for $\phi$ embeds, via $\ker\phi\to B[2]$, diagonally into the two elliptic cohomology groups. Its projections land in both elliptic Kummer images. Indeed, for $P\in J_n(k)$ a lift $Q\in B(\bar k)$ with $\phi Q=P$ is a half of $\psi P$. This also proves the assertion directly on cocycles.

Use triples of square classes of product one, recording the first two. For ordered roots $e_i$ the coordinates are $x-e_i$, replacing a zero entry by the product of the others and using all ones at infinity. To see the character in slot $i$, for $P=2Q$ put $u=x(Q)-e_i$ and $b=(e_i-e_j)(e_i-e_k)$. A square root of $x(P)-e_i$ is $(u^2-b)/(2y(Q))$. Translation by $(e_i,0)$ sends $(u,y)$ to $(b/u,-by/u^2)$ and fixes this function. The character is nontrivial since $x-e_i$ is not a square in the geometric function field (a square root would have just one simple pole). This identifies the character by its kernel, compatibly with the ordering on both curves. The two other slots give the zero-entry rule.

The elliptic image has size 2 over $\mathbb R$, 8 over $\mathbb Q_2$ and 4 over every odd $\mathbb Q_p$. Indeed the real group has two components, while at finite places a sufficiently small open subgroup is $\mathbb Z_p$ and the full group has four points killed by 2. Taking the kernel/cokernel ratio of doubling gives these sizes.

* Over the reals the nonzero pairs of signs are $(+,-)$ and $(-,-)$.
* At 2, $n$ is a square and rescaling the first curve reduces to $n=1$. In multiplicative notation the first image contains $(2,1),(1,-1),(5,1)$ from the points with $x=1,0,1/4$. At $1/4$ the cubic has value $-15/64$, a square in $\mathbb Q_2$. Rotating the three slots gives $(1,2),(-1,-1),(1,5)$ for the second image. The six pairs are independent since $-1,2,5$ form a square-class basis.
* At odd $p\mid n$, the first curve's torsion gives both independent valuation parities in the two coordinates, using $x=-n,0$. The second image is the full space of unit classes in both coordinates.
* At odd $p\nmid n$ both images equal that unit space. In fact at odd primes of good reduction for these cubic models the roots are distinct modulo $p$. For integral $x$ at most one difference has positive valuation, so that valuation is even, with the same conclusion by the replacement rule. For nonintegral $x$ all valuations agree and their sum is even. The unit-pair space has size four.

Thus the images are complementary at $S=\{\infty,2\}\cup\{p:p\mid n\}$ and both unramified elsewhere.

## 4.3 Global consequence

A $\phi$-Selmer element has both square classes locally trivial at $S$ and even valuations outside $S$, by the diagonal inclusion. It is trivial over $\mathbb Q$. Hence $\phi$ is injective on $\mathrm{Ш}(B)$. The $\psi$-Selmer group consists of two arbitrary square classes supported on $S$, of total dimension $4+2\omega(n)$. The map from $B(\mathbb Q)/2B(\mathbb Q)$ is injective. In fact a pair in its kernel would give an element common to both elliptic Kummer images, trivial by the same local argument. Its dimension is $4+\operatorname{rank} B(\mathbb Q)$. The isogeny Kummer exact sequence therefore gives the claimed dimension of $\mathrm{Ш}(J_n)[\psi]$, which equals $\mathrm{Ш}(J_n)[2]$ since $\phi$ is injective on $\mathrm{Ш}(B)$.

By the perfect, functorial Cassels–Tate pairing for finite groups, $\psi$ on $\mathrm{Ш}$ is surjective, being dual to this injection. See [David Sherman, The Cassels–Tate Pairing and work of Poonen–Stoll, 11 November 2015, pp. 1 and 7](https://math.stanford.edu/~conrad/BSDseminar/Notes/L7.pdf#page=7). Consequently $2\mathrm{Ш}(J_n)=\phi\mathrm{Ш}(B)$, proving the assertions. No alternation assumption on the Jacobian is required.

## 4.4 The elliptic inputs under the BSD formula

Using the elliptic inputs and their checks (Section 5; `verify/pilot.py`, `verify/check_twists.py`), $E_1$ has rank zero and trivial $\mathrm{Ш}$. The other two elliptic curves have rank two. The order computations of the rank-two inputs use the two independent enclosures computed by `verify/pilot.py` and recomputed by `verify/check_twists.py` (Section 5). Each has square order equal to a prime squared, so the indicated structure follows from the perfect alternating Cassels–Tate pairing for elliptic curves with rational origin.

Here is a second calculation for $E_1$. The above formula at $n=1$ forces rank zero by nonnegativity. Reduction at 3 and 5 gives 4 and 8 points respectively, hence torsion order 4 by injectivity on prime-to-residue-characteristic torsion and the visible 2-torsion. The discriminant is 64. At 2 translating $x$ by 1 and replacing $y$ by $y+x$ gives $y^2+2xy=x^3+2x^2+2x$. Tate's algorithm gives type III since $a_6=0$ and $v_2(b_8)=2$. Hence $c_2=2$, conductor exponent 5 by Ogg's formula, in agreement with the [local data for 32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3). The period $2\pi/\operatorname{AGM}(\sqrt2,1)>4$. In the rank-zero modular series used in `verify/pilot.py`, $c=2\pi/\sqrt{32}>11/10$, and $\sum_{j=0}^5(11/10)^j/j!>3$. Use $a_2=0$ and $|a_n|\le 2n$ to get
$$L(E_1,1)\le 2e^{-c}+4e^{-3c}/(1-e^{-c})<8/9.$$
Thus the positive integer $8L(E_1,1)/\Omega$ is below two, proving the input under BSD.

These are the entries of Table 2. Section 5 describes the programs that check the calculations; the group-theoretic conclusions also use the proof above.


# 5. Verification

Theorem 2 is proved on paper, and Theorem 1 is proved on paper under Hypotheses H and E. The programs in `verify/` check selected finite steps and the final arithmetic; they do not implement the general algorithm. In particular they do not compute the geometric constants, the reduction to simple factors or general Selmer groups from equations. Run from `verify/` with Python 3 (tested with 3.15.3), the Python package `z3-solver`, and SageMath (tested with 10.10). Put `sage` on the path or set `SAGE_PYTHON` to a Python interpreter that can import `sage.all`. Everything runs offline; about half a minute on one core of an Apple M5 Max (observed 30 to 33 s for `stress.py --elliptic` from a fresh copy of the archive, see `logs/stress.log`, and under 1 s for `test_floors.py`; the first run on a machine can take longer while SageMath starts; allow 10 minutes on a slower machine).

| Command | Last line of output |
|---|---|
| `python3 -B stress.py --elliptic` | `STRESS OK: all direct and independent checks passed, every mutation was rejected, elliptic inputs reproduced` |
| `python3 -B test_floors.py` | `All floor certificates accepted. Growing terms and corrupt floor rejected.` |

What each step checks, with its independent route:

* **Table 2.** `split.py` enumerates the local Kummer images exactly in square classes and computes the Selmer groups and the images of $B(\mathbb Q)$. `check_split.py` (Sage) recomputes them by a separate polynomial, finite-field and matrix route; it compares point counts over six prime fields and their quadratic extensions. The option `--base` runs $n=1$; `--mutate` replaces the matching of the two 2-torsion groups by the identity and must fail.
* **Elliptic inputs.** `pilot.py` (Sage) computes, for $E_1$, $E_{1513}$ and $E_{110057}$, the rank, the index of the computed points, the period and certified enclosures of $L^{(r)}(E,1)/r!$, and encloses the quotient in the Birch and Swinnerton-Dyer formula around the integers $1$, $4$ and $25$. `check_twists.py` recomputes the two rank-two cases over the quadratic fields $\mathbb Q(\sqrt{1513})$ and $\mathbb Q(\sqrt{110057})$ with exact rational arithmetic, including an index correction of $2$; ignoring that correction fails (`pilot.py --mutate`). For $E_1$ the bound of Section 4.4 is also checked in exact rationals by `stress.py`.
* **The prime-order field of Appendix A.** `ramification.py` and `check_ramification.py` (Sage) compute the flex field of $3x^3+4y^3+5z^3=0$: degree $18$, normalized different exponents $2/3$, $11/6$, $2/3$ at $2$, $3$, $5$. Imposing tameness at $3$ fails.
* **Constants of Appendix E.** `test_schedule.py` restates the formulas for $A_*,C,B,k_*,C_0,r_0,U,N,A',R$ and the exponent $e$ of Appendices D and E independently and compares them with `bound.py` for 30 choices of $(g,[F:\mathbb Q])$ and 4 sets of inputs; changing $k_*=200Bg^2$ to $2g$ in `bound.py` makes it fail.
* **Final inequalities of Appendix E.** `endpoint.py` checks the coefficient and exponent inequalities in exact rational arithmetic; `check_endpoint.py` checks the same polynomial implications over the reals with Z3. Replacing the exponent $1/(20g)$ by $1/(8g)$ breaks the coarse comparison and is rejected. `bound.py` performs the last integer operations of Section 3.3 on certified inputs; a run with arbitrary inputs bounds nothing.
* **Uniform thresholds.** `test_floors.py` exercises `floors.py`, which certifies that a finite sum of terms $cP^aL^b(\log L)^j$ is below $1$ for every $L$ at or above a computed floor. It tests six dimensions, 1,000 generated rational lists, a corrupted floor and a growing term with a tiny coefficient.

`stress.py` runs every direct script, its base case and its mutation, each independent script, damaged copies of the three independent scripts and of `bound.py`, the schedule test, and the elliptic inputs. It requires 8 deliberate corruptions to be rejected and 7 scripts to refuse `python -O`. Every success line comes from assertions. The archived logs are runs from a fresh copy of the archive on one core of an Apple M5 Max.

# 6. Scope and limits

* **Conditional on unreviewed preprints.** Theorem 1 assumes Hypothesis H: the statements of [OF] and [OS] at the lines listed in Appendix F (SHA-256 of `build/main.tex` at commit `0364b3e`: [OF] `967198eb…1552e`, [OS] `54f32184…7830`), and through [OF] the results of [ERH], [ATG] and [SimAdelic]. We checked how the cited passages are applied; we did not check those preprints, which run to tens of thousands of source lines. If a statement we use fails, Theorem 1 is unproved.
* **Effectivity audit not independently verified.** Appendices A–D assign explicit values to thresholds and implied constants that [OF] and [OS] leave unspecified or call absolute, and Appendix D asserts that every threshold depending on an auxiliary field disappears in a limit taken at a fixed instance. This is Hypothesis E of Theorem 1. Independent AI referees confirmed that a sample of the cited source passages exist and say what is claimed, but could not verify these audits; the weakest point is the order-independent constant of Appendix C. If the thresholds are computable but not bounded as in Appendices A–D, the argument shows only that an algorithm exists, not which one.
* **No peer review or formalization.** Theorem 2 and the rest of the argument were checked by AI referees only.
* **No implementation.** The algorithm of Theorem 1 is specified mathematically. The code covers the finite tests and the terminal arithmetic only. No running time is claimed; the bound $B(A/K)=2^{2^{e}}$ is doubly exponential in effective constants and is of no practical use.
* **Examples.** Computational result 3 additionally assumes the Birch and Swinnerton-Dyer formula for $E_1$, $E_{1513}$ and $E_{110057}$. The rank-two upper bound comes from PARI's `ellrank` with `proof=True`, called by `pilot.py`; `check_twists.py` takes the rank as given. No novelty is claimed for this family; it tests the computation at an exceptional prime.
* **Priority.** The prior-work search is dated and incomplete (Section 1). Close results with further analytic hypotheses are listed in Table 1.
* **Sources.** All cited theorem numbers and line ranges were read in the stated versions. The OpenAI preprints are cited by commit and line, since they have no DOI.

# 7. AI disclosure

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.

# Appendix A. From a large prime to a common field for two prescribed reductions

*Status of this appendix.* This appendix is an effectivity audit: it assigns explicit values to constants that [OF] and [OS] state to exist or call absolute, by tracing the cited passages. It has not been independently verified; see Section 6.

This appendix uses F for the number field in formulas and [the finiteness paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex) for the pinned text, lines 1498–3791. The line numbers in this appendix are for that file. We extract only the case of prime period. We keep its notation, including $P=\log p$, $L=\log P$, $f=P^{-2/5}$, $l=\lceil P^{300}\rceil$. Throughout, logarithms are natural unless a base is displayed.

**Statement.** Fix a geometrically simple $g$-dimensional abelian variety $X/F$, $g\ge1$, with a symmetric principal line $\Theta$. We allow an effective finite enlargement of $F$ before testing classes. Given integers $A_*>600g+204$, $C\ge10^4 A_*$ and $B\ge10C$, one can compute a threshold such that each everywhere locally soluble class of prime order $M$ above the threshold gives all the conclusions of `abseed:main` (3572–3614) with
$$2P^{101}\le\log M\le P^{102}.$$
The implied constants in the height and ramification inequalities are computably majorized. Any additional effective lower bound on $P$ can be enforced. The other data are existential, in particular there is no size requirement on the common final field. This is a quantitative implication for **one** prime order. It makes no assumption that the group is infinite.

## A.1 Fixed presentation and bounds

Make $F$ Galois over $\mathbb Q$, containing $i$, $X[4]$ and $X[5]$. Thus $X$ has semistable reduction everywhere by the Raynaud criterion, using whichever order is invertible. Moreover inertia at residue characteristic $q\ne M$ is unipotent on the $M$-adic Tate module, with trivial action on both a subspace and the quotient. See [Silverberg–Zarhin, 1995, pp. 405–406, Theorems 3.3 and 3.5](https://www.numdam.org/article/AIF_1995__45_2_403_0.pdf#page=5). In particular its finite image on $X[M]$ is an $M$-group. This also follows elementwise by reducing $(\sigma-1)^2=0$ modulo $M$ and using Cauchy's theorem.

Choose the fixed data of lines 1612–1637, omitting the local models used solely to obtain an auxiliary origin. We take the generating curve $Z$ to be $X$ in dimension one and a smooth complete intersection of fixed very ample divisors otherwise. The summation $Z^j\to X$ is surjective for some fixed $j$. Indeed equal consecutive dimensions of images force invariance by the subgroup generated by differences, which is all of $X$ by simplicity. Test surjectivity or use $j=g$. Take a smooth flag through zero for the Taylor expansions, symmetric embedding powers, global sections and a nonvanishing volume form, enlarging $F$ and taking normal closure again as necessary.

All choices can be made by enumerating algebraic data. Smoothness and incidence conditions are algebraic tests on affine charts. Geometric connectedness here follows from ample connectedness, or can be tested by decomposition. Use full linear systems and take sufficiently large Veronese powers. To certify generation of all sections by coordinates, one can compute a graded free resolution of the ideal, use the resulting regularity bound and check the finitely many smaller twists by linear algebra. Spread out the finite presentations, Gröbner bases, exact complexes with their syzygy certificates, morphisms, line isomorphisms and open covers by clearing coefficients and inverting the finitely many bad leading coefficients and denominators. Any empty affine exceptional locus in characteristic zero has a polynomial unit-ideal certificate, hence stays empty away from computably many primes. For the image of the sum map use elimination over algebraically closed fields on a finite chart cover, recording the nonzero coefficients needed by the elimination. Include all exceptional primes, $2$, the discriminant primes of $F$ and the later fixed Taylor exceptions in a finite rational set $S$ before varying $M$. The construction works for any effective enlargement of $S$.

We spell out how to bound numerical constants used for heights. For a fixed embedding power $H$ of $\Theta$, express the rigidified isomorphism $[2]^*H\simeq H^4$ by homogeneous polynomials of degree four in the embedding coordinates, by normal generation. On vectors of maximum norm one the largest output norm is bounded above by the coefficient sums and bounded away from zero by homogeneous unit-ideal identities expressing powers of each input coordinate modulo the equations. The same computation works at finite places using maximum norms, giving both bounds one outside a computable finite set. Take rational upper bounds for the absolute logs. The geometric sum of log errors under fourth-root iteration bounds the local differences between the projective and canonical metrics, hence also the global height comparison. This argument is unchanged for a fixed isomorphism of tensor powers by taking an additional common power first. In particular all torsion points have effectively bounded projective height. Apply the canonical divisor estimate of lines 2041–2092 to $X$, whose canonical top height is zero by doubling. For $Z$ one may first apply the same estimate to its fixed defining complete intersection on $X$, using a common power for the fixed cuts. This bounds the initial curve height; no numerical evaluation of arithmetic intersections is necessary.

In the estimates below $U\ll_{\rm eff}V$ means that a positive rational majorant of the multiplier and a starting threshold are obtained by the indicated operations on these data. Rounding logarithms upwards is harmless. Powers of $P$ of strictly smaller rational exponent can be absorbed effectively, also with fixed log powers, by the positive series for the exponential applied to $L$. Every use of "large" below concerns such an inequality or a finite algebraic test.

## A.2 An effective supply of split primes

Let $G$ be the monic minimal polynomial of an integral primitive element of $F$ and $d=[F:\mathbb Q]$. Include the discriminant primes of $G$ in $S$. Fix $a\in\mathbb Z$ with $G(a)\ne0$, and include all prime divisors of $G(a)$ in $S$. Put $N=|G(a)|\prod_{q\in S}q$. For every sufficiently large integer $x$ there is a prime split completely in $F$ outside $S$ in
$$x<p\le x^{32d}.$$
Here is an elementary bound. Put $Y=x^{16}$ and form the product of $|G(a+Nj)|$ for $Y\le j<2Y$. Each factor lies between $Y^d/2$ and $Y^{2d}$ as soon as $Y$ exceeds twice the sum of the absolute coefficients of $G(a+NT)$ plus two, by its leading term. At the primes of $S$ the valuations are fixed. At all remaining primes there are at most $d$ roots modulo each prime power, by separability and Hensel lifting.

If all prime divisors were at most $x$, the log product would be at most
$$Y\log |G(a)|+dY\sum_{q\le x}\frac{\log q}{q-1}+2d^2 x\log Y,$$
where $q$ ranges over primes. The last term comes from the extra one in counting each residue class. The sum is at most $4\log x$ since $\lfloor x/q\rfloor\ge x/(2q)$ and $\log x!\le x\log x$. For $x\ge\max(100d,2,|G(a)|)$ the upper bound is strictly less than $Y(d\log Y-\log2)$. A larger prime divisor gives a root outside the discriminant and hence a degree-one place, which splits completely by normality. The upper bound follows from the factor size.

Take $j_0=\lfloor\log_2 M\rfloor$, $s=\lceil j_0^{1/102}\rceil$, $x=2^{2s}$. We have $s\le P\le64ds$ and
$$2^{-103}s^{102}\le\log M\le s^{102}$$
for $j_0\ge3$. Thus $s\ge2^{104}(64d)^{101}$ suffices for the required range, in particular $p<M$. Increase $s$ to meet the previous threshold for $x$ and any required threshold for $P$. An integer lower requirement $s\ge s_*$ is enforced by $M>2^{s_*^{102}}$. This substitutes a two-sided inequality for the asymptotic equivalence in `abseed:requests`. The only uses are size of the origin field and survival of the signed multiples.

## A.3 The prime-period origin

For a torsor $T$ of class killed by $M$, choose $t\in T(\bar F)$ with $\sigma t-t\in X[M]$ for every $\sigma\in G_F$. Existence follows by Kummer, or by subtracting an $M$-division of a cobounding point. Put
$$H_0=F(t,X[M]),\qquad u=t.$$
The action on $t+X[M]$ is affine, so $H_0/F$ is Galois of degree at most $M^{4g^2+2g}$. The translation in each conjugation over $F$ is torsion. The origin cost $\widehat h(u-t)$ is zero. This does **not** make the torsor trivial over $F$.

At a place of good reduction of residue characteristic $q\ne M$, subtract a local point $s_v$ of $T$. Then $M(t-s_v)\in X(F_v)$, and the whole division fibre is unramified by properness and finite étaleness of multiplication on the abelian scheme. At bad places of characteristic different from $M$, the inertia image on $X[M]$ is an $M$-group by §1. The kernel in the affine group is also an $M$-group. Thus the wild inertia, a pro-$q$ group, acts trivially. The relative different is tame at each such place.

Use $v_q(q)=1$. The relative different valuation for a local extension of ramification index $e$ is at most $1+v_q(e)$, by the leading term in the derivative of an Eisenstein polynomial (the nonzero terms have distinct valuations modulo $e$ when measured in units of the top uniformizer). In the tame case it is at most one. Consequently, with $\delta$ the log root discriminant,
$$
 \log[H_0:\mathbb Q]+\delta(H_0)\ll_{\rm eff}1+\log M,\qquad
 \max_{w\mid q} d_w(H_0)\le 1+\max_{v\mid q}d_v([OF])\quad(q\in S)
$$
once $M>\max S$. Indeed at $M$ use $v_M(e)\le\log[H_0:\mathbb Q]/\log M$, and elsewhere only $S$ contributes. The field is unramified at $p$. This replaces lines 2093–2848 for our inputs.

For a compositum the normalized different is at most the sum of the individual differents at the given local embedding. In a common Galois closure this follows by taking the union of complements of stabilizers in each lower ramification group in Hilbert's formula (lines 1911–1943). Also, for a Galois field generated by any number of subfields, its different and last upper break are at most twice the largest different of a generator at the local embeddings. Indeed, the last nonidentity lower group moves one generator, so the stabilizer of that generator has index at least two in that group and in each preceding one after intersection. These are useful even when taking the normal closure of a very long list.


## A.4 Coefficients and orbit conditions

Take the paper's $h=.01L/g$, $r=2^{\lfloor h/\log 2\rfloor}$, $D=r^{100Bg}$, $m_0=\lfloor P^{100}\rfloor$ and $W=2^{\lfloor30001\log_2P\rfloor}$. Then $2^{-100Bg}P^B\le D\le P^B$, and $D$ is a power of two. Adjoin $X[D]$ to $H_0$. Its field over $F$ has degree at most $D^{4g^2}$ and is unramified outside $S$. Thus this costs at most $O_{\rm eff}(1+\log D)$ in log degree and log root discriminant, by the local degree bound applied to this field alone and subadditivity. The individual different increments on $S$ are bounded by the same expression.

Here are effectivity details for the finite-field argument of lines 2849–2993. For the two embeddings let $d_X=e_Xl^g$ and $d_Z=e_Zl$ be the complete intersection degrees. By Bertrand choose an auxiliary prime $q_0$ above $\max(d_X,d_Z,\max S,2)$ and at most twice that maximum. This differs from $p$ for large $P$.

For a finite field of characteristic $q_0$ we need a simple hyperplane pencil in twist $l$ after cutting to a smooth curve. We use `abseed:orbit` with the following bounds on its proof. General successive cuts are smooth by first-jet separation. On the curve, failure of a pencil to be base-point-free, triple contact, and double contact at two distinct points impose respectively $2,3,4$ independent conditions with respectively $1,2,3$ moving parameters. These conclusions use length-four separation, valid for $l\ge4$. Thus the exceptional incidence projections are proper. The degrees of their closures are bounded by computable polynomials in $l$. For clarity, to output such a polynomial, use affine charts in the **fixed** projective spaces of one or two points, a pencil parameter and inverse variables for the open conditions. Write a form as a sum of degree-$l$ monomials with independent parameters. Its first and second partial derivatives have total degree $\le l+1$ counting the coefficients. For smoothness use minors, and for contact use implicit derivatives on the charts with a chosen minor invertible, clearing that minor. The number of chart types, equations per chart and matrix sizes depend only on the fixed equations and dimensions. Bound degrees by maximum under addition, sum under multiplication, and matrix size times entry bound for determinants. Multiply the resulting degree bounds (each at least one) for each chart, then sum over charts. Bézout and linear projection give the desired bound independently of the number of parameter coordinates. A proper closed subset of degree $b$ is contained in a hypersurface of degree at most $b$ by linear projection of each component. The grid nonvanishing test for polynomials works even for coefficients in the algebraic closure. This also treats the transverse incidence at $p$ below. Restricting section coefficients to a prescribed affine space first is linear substitution and does not increase the bounds.

The simple pencil of degree $d'$ ($d_X$ or $d_Z$) has geometric and arithmetic monodromy $S_{d'}$ by transitivity and the generating transpositions. It is tame since $q_0>d'$. For $X$ the cut curve has $2g_{\rm cut}-2=(g-1)d_X$ by adjunction, including $g=1$, and for $Z$ use its fixed genus. Thus the branch count is $b'=2g_{\rm cut}-2+2d'$. The Galois closure has genus $\le 1+d'! b'$ and at most $d'! b'$ geometric points over the branch locus. Twist it by a $d'$-cycle as in lines 2914–2936. The Weil bound gives an unbranched rational point over $E$ as soon as
$$|E|> (10(1+d'! (1+b')))^2.$$
The resulting member has one degree-$d'$ orbit. A polynomial bound on the required $\log |E|$ follows from $\log d'!\le (d')^2$ and the preceding incidence bounds.

Adjoin $2^a$-th roots of unity to meet these bounds. For odd $q_0$,
$v_2(q_0^{2^k}-1)=v_2(q_0^2-1)+k-1$ for $k\ge1$. Hence it suffices to take $a$ equal to $v_2(q_0^2-1)+2$ plus the ceiling of the binary logarithm of twice the polynomial bound on $\log|E|$ (increased to at least two). Both $a$ and the new log degree and log discriminant increment are $O_{\rm eff}(1+\log P)$.

For the ordinary requests the geometric fibres of the fixed sum map $Z^j\to X$ have total degree bounded by a computable integer $b_0$, by the same fixed-chart degree argument. Over a finite field of size greater than $b_0+1$, successive linear cuts avoiding positive-dimensional components give a point of degree at most $b_0$ on each nonempty fibre. For instance, choose one point of each maximal component to avoid at each step, and stop when dimension is zero. Adjoin a root of a monic polynomial of degree $b_0!$ irreducible modulo every place over $p$, by CRT. This extends the residue fields by a degree divisible by all the required degrees. The argument is simultaneous over the original places and needs no compatibility between different choices of summands. Carry out the orbit construction at $q_0$ only after this extension.

For the size of the coefficients in this last step, in any number field $H$ the second theorem of Minkowski for the product of intervals and complex disks gives mean log successive minimum at most $2+\delta(H)$ for $\mathcal O_H$. The minima are at least one. More than half the dimension is therefore spanned by integral elements of log house $\le 5+3\delta(H)$. Products of two of these span the whole field. Otherwise the nondegenerate pairing $(x,y)\mapsto\lambda(xy)$ for a nonzero rational functional annihilating the products has a totally isotropic subspace of dimension greater than half. Rounding modulo $p$ in a basis chosen from the products gives coefficient log house at most $P+\log[H:\mathbb Q]+10+6\delta(H)$. The discriminant of the monic polynomial bounds the relative discriminant, so this step costs $O_{\rm eff}(1+\log M+\log D+P)$ in log root discriminant. At $S$ use only its fixed degree for the local increment.

Thus the final coefficient field $F'$ is unramified at $p$ with
$$
 \log[F':\mathbb Q]+\delta(F')\ll_{\rm eff}P^{103},
 \qquad \max_{w\mid S}d_w(F')\ll_{\rm eff}1+\log P.
$$
It is chosen independently of the torsion offset. In fact the estimate for the first quantity uses only $1+\log M+\log D+P$.


## A.5 The two requests and their heights

We give the constant audit of lines 2994–3270. Work in the standard monomial basis. Choose positive integral weights decreasing on the replacements in a fixed homogeneous Gröbner basis (large successive powers implement the finitely many lex comparisons). In degree $a$ each reduction path has length at most $a$ times the maximum weight. An upper bound on the absolute row sum of replacement coefficients at all infinite places, at least one, raised to this length bounds the multiplication of coefficient sums. A common integral denominator raised to the same length clears denominators. Thus the extra log house and denominator cost per degree are effective. Use the analogous fixed coefficient sums of a finite covering by integral addition laws of common bidegree $(b,b)$, found by enumerating local formulas and verifying the cover. Fix $c>(g+1)b$ integral and put $j'=\lfloor l/c\rfloor$.

For a switch put $m=\lceil(fd_X)^{1/g}\rceil$, $H_*=1+Pf^{1+1/g}$. The two marks at each place above $p$ are the reductions of $s_v-u,s_v+\tau-u$, with a single mark if $\tau=0$. For $p\nmid D$, the two distinct torsion choices stay distinct under reduction. Denote by $\Lambda_a$ the coefficient lattice imposing order $m$ in the arithmetic maximal ideals at these marks in twist $a$. It has log index at most
$$2[F':\mathbb Q] P\binom{m+g}{g+1}.$$
This counts monomials of total degree less than $m$ in the $g$ local parameters and $p$. We have $m\le(1+e_X)f^{1/g}l$ for large $P$. Since $j'\ge l/(2c)$, the rank of the degree-$j'$ section space over $F'$ is bounded below by a computable positive multiple of $l^g$ (use its Hilbert polynomial). Minkowski's first theorem in these coordinates gives a nonzero $s_0\in\Lambda_{j'}$ of log house at most
$$
 2+\delta(F')+
 \frac{2P\binom{m+g}{g+1}}{h^0(X,\mathcal O_X(j'))}
 \ll_{\rm eff} lH_* .
$$
Here $l\ge P^{300}$ absorbs the $P^{103}$ term.

For each signed nonzero difference with coefficients in $\{0,\pm1\}^{m_0}$ the corresponding integer $\sum e_i2^{i-1}$ is nonzero by its lowest occupied binary place and of absolute value $<2^{m_0}<M$. Its multiple of the original class therefore has order **exactly $M$**. Use induced origins for the multiples and their sums. All their displacements are killed by $M$, so §3 applies. Over $F(\tau)$ the conjugate divisors of $s_0$ on the torsor have empty common intersection. In fact, a nonempty intersection would be a proper closed set over that field, cut out geometrically in coordinates at $u$ in degree $bj'$ by all addition laws. The index bound `abseed:conormal` (1789–1885), with restriction and corestriction, would give
$$M\le D^{2g} e_X 2^g (bj')^g.$$
This fails effectively since $\log M\ge 2P^{101}$. The high-period argument is over $F(\tau)$, **not** over the field of the chosen origin.

Here are details of uniformity in the span argument. Represent a translated conjugate by substituting $x+u-\sigma u$ into $\sigma s_0$. The translation point has height bounded by §1 since it is torsion. Over $H=F'\sigma F'$ its degree-$bj'$ Veronese coordinates can be scaled to integral entries of log house $\le bj' h_{\rm proj}(u-\sigma u)+2+\delta(H)$. Indeed use the fractional ideal of multipliers making the tuple integral and apply Minkowski at infinity with radii inverse to the local maxima times the asserted exponential. We have $\delta(H)\le2\delta(F')$ and $\log[H:\mathbb Q]\le2\log[F':\mathbb Q]$. Thus the substitutions, reductions and denominator clearings cost $O_{\rm eff}(lH_*)$ in log house. As in lines 3092–3110 the arithmetic vanishing is preserved even for a tuple vanishing on reduction. Locally it is a scalar multiple of a tuple for the sum having a unit coordinate, and the scaled evaluated tuple is integral. Since $\sigma$ fixes $F(\tau)$ it preserves the two prescribed marks in the torsor coordinates. Multiply by the integral spanning elements of §4 and trace to $F'$. This costs at most $10+6\delta(H)+\log[H:\mathbb Q]$ extra and preserves vanishing by unramifiedness at $p$. The trace pairing recovers all the translated sections after scalar extension, so there is still no common zero. Products with monomials of degree $l-bj'$ span in degree $l$ by the twisted Koszul argument, since $l-(g+1)bj'>0$. Only existence of $g+1$ general members is needed, with no bound on their coefficients. Reduce and multiply by a small integral spanning family of $F'$ once more. This gives a full rational span inside $\Lambda_l$ with log house $O_{\rm eff}(lH_*)$.

At $p$ take $l\ge2(m+1)+2$, which holds effectively because $m/l\le(1+e_X)P^{-2/(5g)}$. The two prescribed $m$-jets and a free first jet at another point can then be interpolated by products of affine linear forms. The locus of a nontransverse additional zero has proper closure of degree bounded as in §4 since at a given free point it has codimension at least $g+1$. Use $p$ larger than this degree and $m$. Lift the prescribed lower coefficients as in lines 3155–3181 so that the rescaled polynomials modulo $p$ are $\prod_{a=0}^{m-1}(Y_i-a)$. This is a unit-minor interpolation and the lifts are unchanged modulo the rescaled maximal ideal by corrections in $p\Lambda_l$. Thus each mark receives $m^g$ simple lifts. All other roots lift unramified by transversality. Combine with the orbit prescription at $q_0$ by CRT. Round modulo $pq_0\Lambda_l$ in the preceding spanning basis. The extra cost is at most $P+\log q_0+\log([F':\mathbb Q] h^0(X,\mathcal O_X(l)))$, bounded effectively by a multiple of $l$.

The canonical intersection estimate now bounds the mean height by $O_{\rm eff}(H_*)$. For each section its summed log sup is bounded above by the coefficient log house plus log monomial count plus $l$ times the fixed metric comparison. Sum over $g$ sections and divide by $l$ as in lines 2066–2085. The single orbit at $q_0$ makes this a bound on every root, and each prescribed probability is $m^g/d_X\ge f$. Adding $u=t$ gives the switch.

For an ordinary request prescribe the $j$ summands of the reduction of $D(s_v-u)$ separately at the places above $p$. For each use a section on $Z$ of degree $d_Z$ with $m_Z=d_Z-2g(Z)-4$ roots at its mark. The residual degree after imposing jets through $m_Z$ is $2g(Z)+3$, so Riemann–Roch gives the needed surjectivity and transverse choices, with the finite-field check of §4. The local lifting is the same. Here $p^{m_Z}$ times the standard basis with the integral spanning family suffices, so the log house is $O_{\rm eff}(lP)$. The fixed curve height contributes at most a computable constant after scaling by $l^2/(d_Z l)$. Each of the $j$ roots has canonical height $O_{\rm eff}(P)$ by the orbit prescription. Sum and take a $D$-division, unramified at $p$, and add $u$. The resulting height relative to $t$ is $O_{\rm eff}(P/D^2)$ by the triangle inequality for the square root of the height. The failure probability is at most $j(2g(Z)+4)/d_Z\le P^{-200}$ by the union bound. No joint independence is required. The points are defined in the fields $L_z$ obtained by adjoining the indicated roots and, for ordinary requests, their sum's division point.


## A.6 From individual fields to one instance

In the two cases $[L_z:F']\le d_X$ or $[L_z:F']\le d_Z^j D^{2g}$. Consequently $\log[L_z:\mathbb Q]\ll_{\rm eff}P^{103}$ and the normalized differents over $S$ are $O_{\rm eff}(1+L)$ by the degree bound on the last step **relative to $F'$**. Apply §3 to the normal closure $K_0$ of the full compositum to obtain the same uniform bounds on the local differents and upper breaks, independent of the list length.

For a single request the sum over $q$ of $\log q$ times the ramification probability for a random embedding of $L_z$ is at most
$$
 \sum_{q\in S}\log q+2\delta(F')+
 \sum_i e_i(e_i-1)(2h_{\max}+\log2).
$$
Here $e_i$ is the degree over $F'$ of a root used in that request and $h_{\max}$ bounds the projective heights of these roots by $O_{\rm eff}(P)$. Indeed, over unramified places of $F'$ outside $S$, ramification forces inertia to move some root (the subsequent division is étale). A moved root has contact at least $(\log q)/e_i$ with one of its conjugates by lifting normalized coordinates through the maximal unramified subfield. The sum of averaged contacts for each pair is at most $2h_{\max}+\log2$ by the product formula on a nonzero two-by-two minor. At other places use the lower bound $1/2$ on a nonzero absolute normalized different. These are the estimates of lines 3281–3360.

Multiplication by $1+d_q(K_0)$ thus gives $O_{\rm eff}(P^{600g+104})$ for each weighted sum. Indeed $e_i\le\max(d_X,d_Z)$, and $l\le2P^{300}$. In the final construction at lines 3572–3791, the union bound is over just $m_0+1$ fields for each switch. This gives $O_{\rm eff}(P^{600g+204})\le P^{A_*}$ off $S$, while $\sum_{q\in S}R_q\ll_{\rm eff}1+L$. The final choices of the small-house unit and the pole section can be made after the compositum. Their extensions are relatively unramified over $S,p$ and all previously ramified places. No new prime is involved, by the inertia calculation at lines 3756–3788. Their sizes never enter the outer threshold.

Use the same signed differences and active branches as lines 3422–3571. The failure probability for any of the $m_0$ ordinary marks within one comparison is at most $P^{-100}$, also conditional on a specified embedding of $F$. Hence the horizontal event has probability at least $f-P^{-100}$ and success on active vertical branches has conditional proportion at least $1-P^{-100}$. The paper's shift identity holds by subtraction of the corresponding torsion offsets. The ordinary arguments have heights $O_{\rm eff}(P W^2/D^2)\le P^{-B/2}$. The coarse argument has height
$$O_{\rm eff}(1+P^{.6-.4/g}+P^{201}/D^2)$$
by the squared triangle inequality. This proves the statement. All height inequalities are stable under the final extensions because the heights are absolute.

## Local control case

For $3x^3+4y^3+5z^3=0$ the nine flexes lie on the coordinate axes. The flex field is $\mathbb Q(\zeta_3,\sqrt[3]{36},\sqrt[3]{45})$. A flex is a Kummer origin since differences of flexes are 3-torsion, by their tangent divisors. The rational cube classes are independent by valuations at 2 and 5 and remain so over the quadratic cyclotomic field by the norm. Thus the degree is 18. At 2 and 5 the ramification index is 3, with different $2/3$. Roots of units here are unramified. At 3, $4/5\equiv-1\bmod9$ is a local cube (cubing maps $1+3\mathbb Z_3$ onto $1+9\mathbb Z_3$ by the logarithm). The cubic part is generated by $u^3=6$, an Eisenstein equation, with normalized different $v_3(3u^2)=5/3$. The tame quadratic step adds $1/6$ since the cubic extension is totally ramified of odd degree. Thus the absolute discriminant is $2^{12}3^{33}5^{12}$. See `verify/ramification.py`, `verify/check_ramification.py` and the stored replay of Section 5. This tests the prime-period distinction, including a case where the bound by one at the period prime fails.

# Appendix B. A common model with a small increment

*Status of this appendix.* This appendix is an effectivity audit: it assigns explicit values to constants that [OF] and [OS] state to exist or call absolute, by tracing the cited passages. It has not been independently verified; see Section 6.

We use the notation and the fixed-instance theorems of [OpenAI's finiteness paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex) ([OF]). The purpose here is to make the outer parameter requirements for [OF] 44943–45074 effective. The inputs $X/F$, the common instance and the exponents are those of Section 3. Put $L=\log P$.

## B.1 The packing threshold

The following checks suffice for the absolute threshold in [OF] 44442–44793. Use $P\ge 2^{10^{10}}$, and assume $\log|\Gamma|\le\sqrt P$. The latter follows effectively from $k_*\log r\le k_* L$ by the exponential series. The large lower bound on $P$ simplifies verification.

We record the quantitative uses of "large" in the packing theorem [OF] 4709–4721, as distinct from its limits for a fixed finite family. Write $N_c$ for the number of endpoints, $H=\max(1,\log|\Gamma|)$, $2\le N_c$, $\log N_c\le P^{105}$. In the proof of that theorem use its letters locally, in particular $M=P^2$ and $r=1-\theta$ there.

* At [OF] 5184–5210 the clipping and rounding error is $\le\sqrt 6 P e^{-P/4}+P^{-30000}\le P^{-20000}$, since $P/4\ge20003\log P$. The final centering does not increase it in norm. The adjusted scores lie in $[-M,M]$. With $\theta=(1+3/P)H/\log N_c$, if $\theta>1-1/P$ the bound $(2+10/P)H/\log N_c$ exceeds $2(1+P^{-10000})$ by multiplication. Otherwise $P^{-106}\le\theta\le1-1/P$.
* At [OF] 5211–5307 one may take the individual weights arbitrarily small at fixed $P$ for the Taylor remainders. The unweighted variance differs from one by at most $P^{-9000}$ by the root distance and clipping bounds. Each duration $b$ there is at least $P^{-107}$. The centered error divided by $bP^{-5000}$ has variance at most $P^{-40000+10214}\le P^{-9000}$. The summed quadratic error bounded by $(P^{-9000}+P^{-3004})P^{3000}$ is below $P^{-3}$. For $\epsilon=P^{-5000}$ the increase of the sum of squares $B\le P^{3000}/2$ on dividing weights by $1-\epsilon$ is at most $4\epsilon B$, and $2\epsilon B+3\epsilon<P^{-3}$. The near-maximizer satisfies $B\le(2P+1)P^{2000}$ for small $t$, leaving room for the probes. Subsequent limits in $t$ and compactness arguments in this proof fix all this data.
* At [OF] 5594–5614 we have
$$
 \frac{1+2P^{-3}/H}{(1-P^{-1})(1+3/P)}\le1-1/P,\quad
 1+2\log P<(P-1)\log 2.
$$
For the first inequality use $H\ge P^{-1}$ and expand, leaving $P^{-1}-7P^{-2}+3P^{-3}>0$. These estimates give off-diagonal mass at least $P^{-2}$.
* In [OF] 6178–6247 the power discrepancy $P^{-9000}$ is below $\delta=P^{-2000}$. The number of steps is at most $1+P(2P^{105}+800\log P)P^{106}\le3P^{212}$. Thus their total displacement is at most $15P^{-788}\le P^{-780}$. We have $\lambda^2 D^2/2+3\delta<1$ since $D^2\le1+P^{-9000}$ and $\lambda\le1$. The first-scale charge multiplied by $N_c\theta$ is at most $P^{-800}$. Finally $6\delta+2P^{-800}+4MP^{-780}\le P^{-750}$.
* In [OF] 5684–5747 this yields an upper bound of
$$
 2P^{-374}+2(1+1/P)(1+3/P)(1+2P^{-10000})H/\log N_c+2P^{-20000}.
$$
Use $H/\log N_c\ge P^{-106}$ to bound this by $(2+10/P)H/\log N_c$. The averages over probe copies have already been taken for fixed $P,N_c$. No uniform convergence rate on these averages enters the comparison.


To apply this with $N_c=2^{m_0}$, use $P^{99}\le m_0\le P^{101}$, $2\le r\le P$, $W\ge P^{30000}$ with $r,W$ dyadic. Now $r$ is the radix again. The variance bound $1+\sqrt P/\log2\le P$ gives $2e^{1/(2P)}\le3$ in [OF] 44626–44653. The cyclic relabeling fails with probability at most $m_0r/W\le P^{-29000}$. Its entropy distance is at most
$$
 2\sqrt{P^{-29000}(1+29000\log P+\sqrt P+\log P)}\le P^{-12000}.
$$
The two normalized errors sum to at most $2P^{-12000}/\sqrt{\log 2}\le P^{-10000}$. Independence and the join estimate in [OF] 44494–44626 and 44709–44761 are exact. The additional cost $2P^{-12000}\sqrt{\log r}$ is at most $H\log r/(P m_0\log 2)$. We get a nonzero signed difference with
$$
 |\delta_e|\le(2+11/P)\frac{H\log r}{m_0\log 2}\le P^{-4}.
$$

## B.2 Slot and probe requirements

Let $C_{\rm op}\ge1$ be a bound for both constants in [OF] 10957–11024, for the band of logarithmic length $.1$. We treat its value below. Enforce
$$L\ge\max(21, r_0, 4 C_{\rm op}(r_0+2C_0+2)).$$
The two ordered choices of extension and list in [OF] 44943–45024 are allowed for any such $P$. Take the spectator with $\log N_{\rm sp}\sim(\log n)^2$. Since $n$ goes to infinity after fixing the instance, all products of a fixed finite number of Taylor spaces, of polynomial sizes in $n$ at this point, fit even after individual dyadic padding. The countable list includes the auxiliary slots for integer lengths, each grid position and its finite set of threshold values. Choose reciprocal dyadic mesh $\delta\le P^{-100A_*}/(1+R_K)$ and set $\alpha=1/(1+R_K)$ as in [OF]. The slope $r_0/L$ of the unrounded ramp is at most one, and $(Lr_0+1)\delta\le\alpha/2$. The rounding slack $1/k_0\le\alpha/2$ holds at inner precision. In the extra-block case the threshold is full for $i\ge k/2$ by the dyadic mesh and $r_0/2-4C_0=28C_0$. For smaller $i$ use $i+k_0\le k$. Thus both inequalities in [OF] 11001–11007 hold.

Here $t=s$, $\nu=1-e^{-.1}\le1$. The degree at critical width is at most $C_{\rm op}s$, each probe deficit at most $C_{\rm op}(2L^2+1)s$, including the extra-block case, since $\alpha R_K\le1$. The normalized sum in [OF] 44919–44935 is bounded by
$$
 \frac{C_{\rm op}(1+(r_0+2C_0+1)(2L^2+1))}{L^3}\le 1.
$$
This suffices for the tensor theorem in F. It gives good mass at least $9/10$ with each of the three budgets bounded by $21sL^3\le sL^4$, and provides the entropy bound and the common model for §1. It preserves the arithmetic data, including the weights at $p$.


## B.3 The absolute coefficient

Use $T_*=10^{200000}$ and take $C_{\rm op}=T_*^{21}$. Appendix C supplies $T_*^{20}$ as the multiplier of $m\log(2/\lambda)$ in [OF] 14672–14699. Here we verify how that multiplier passes to the two opening bounds.

1. In [OF] 14710–14748 and 15507–15554 all sizes called small are at most $n^{.01}$, there are at most $n^{.01}$ records per color, and $\nu_i\le n^{.02}\lambda_i$. The cost of the extra term of the one-record estimate is at most a fixed absolute multiple of $n^{.01}(n^{.3}+\log(1/\lambda_i))$ with the tolerances used there. In the normalized height sum this, the basis loss $O(n^{.01})$ and the extra log width $n^{.32}+O(1)$ have total contribution bounded by a fixed absolute multiple of $n^{.01+.02+.32-1}$, since $\lambda_i\le.61$ and $\lambda_i\log(1/\lambda_i)\le1$. We average over the colors. This is $o(n^{-.5})$ for any fixed multiplier, including the one left unspecified in Appendix C. Thus the $C$ on the main term in [OF] 14847–14878 can be taken equal to $T_*^{20}$. The local deductions use the same packets and do not scale that term.
2. [OF] 33870–33880 requires wide output, $Z\ge6tR$, and preservation of the canonical lattice at ramified primes. At [OF] 35738–35758 the wide evaluation kernel has no input operators, making preservation automatic. At [OF] 35768–35798 the rows have admissible entries, which impose preservation by definition. In both uses wide width exceeds the station thresholds and $6tR$, and $Z$ covers the output width. This pays for the local annihilator in [OF] 34785–34824. The saved term $t\nu\sum_p R_p/2$ cancels exactly $t\nu R/2$ per unit volume. Relative rounding and other errors die before the kernel inequality. [OF] 35438–35472 specifies the same kernel coefficient, increased to at least one, for the upper offset in simultaneous saturation. Hence write $C_s=T_*^{20}$ there.
3. In [OF] 41594–41631 take $C_d=52000C_s$ in the critical degree bound $C_d t\nu\log(2/\rho)$. Indeed the mean in units $C_s t\nu\log(2/\rho)+\mu\nu$ is at most 3000, the mesh distribution factor is four, then 13000 allows for representatives and the final factor is two. For $\rho\le.58$, $\mu\nu=\rho t\nu\le C_s t\nu\log(2/\rho)$.
4. In [OF] 42039–42098, the degree of each positive-threshold target at width $\mu$ is bounded by $(C_d\log(2/\rho)+\rho)t\nu$ by affinity, since both thickness and slope only decrease for the thinner slot. The restriction pole adds at most $C_dt\nu\log(2/\rho)$. These are weighted by block fractions of total at most one. The width change adds $2(J/k)t\nu$ in standard part, and the lattice change at most $4\alpha R_Kt\nu$ since $\rho/(1-e^{-\rho})\le2$. Passage to the real band in [OF] 42227–42354 preserves the upper bound. For $.09\le\rho\le.11$ use $\log(2/\rho)<4$ and $J/k\ge2$ to get both bounds of §2 with $10^8(C_s+1)\le C_{\rm op}$.

All size thresholds used just to construct this fixed-instance model can depend on the arithmetic data or on the chosen $P$. The one absolute multiplier required in §2 is accounted for before comparing $L$ to it.

# Appendix C. An absolute coefficient for the one-record bound

*Status of this appendix.* This appendix is an effectivity audit: it assigns explicit values to constants that [OF] and [OS] state to exist or call absolute, by tracing the cited passages. It has not been independently verified; see Section 6.

This appendix uses [OpenAI, The Riemann hypothesis for elliptic curves over Q and their symmetric powers, December 19](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex) ([OS]). Numbers are source lines of this version. We use the constructions and qualitative pressure inequalities of that paper. We track the one coefficient that survives passage to the standard part in Appendix B. All notation is local to this appendix. In particular $g$ in [OS] is an accuracy parameter, $d$ a field degree and $m$ a positive order.

Put
$$
 D_0=10^{10000},\qquad T_*=D_0^{20}.
$$
We will use $T_*^{19}$ for the coefficient of $m\log(2/\lambda)$ in [OS] 24516–24569 at the whole half-space. In [OS] 24516–24532 on sectors we may use $T_*^{20}$ for that coefficient and leave the absolute multiplier of the **separate** term $b\log((2+b+R+(u+B)/m)/(\epsilon\lambda))$ unspecified. The latter term disappears in the application. Here and below coefficients always multiply the normalized quantities of [OS]. In particular the coefficient of $mR$ is exactly $1/2$.

## C.1 Width estimates for [OS] 21149–21593

We give detailed upper allowances since these estimates involve polynomial bounds without displayed degrees. We need numerical width bounds only in the Single case. In the Global case constants that affect only bounded prefix and bridge data at fixed parameters need not be bounded uniformly.

**Splitting and binning.** In [OS] 18623–18747 let $B\ge1$ bound an integer signal and $0<\delta\le1$ be a budget. Use half for splitting and one quarter for compactifying each output on the at most 42 oriented lines. The choices $m=\lceil20B/\delta\rceil$ and margin $\delta/(8(m+2B))$ in that construction give absolute values $\le 23B/\delta$, inverse margin $\le184B/\delta^2$ and compactness bound $\le10^5 B/\delta^2$, by $1+42(2(23B/\delta)+1)4/\delta$. For compactification alone the same upper bound suffices. A sum of $l$ bounded signals costs a factor $l$ in size and a product at most the product of the bounds, retaining the common slope bound. One subdivision uses differences of two splits of the original input at each bin, without sequentially splitting the remainder.

Here is an explicit size count for the bit part of [OS] 21260–21475. Use $h=\eta/100$ and initial bound $b=10^{10}/(\eta\delta)$ where $\eta<.01$ is the triform precision and $\delta\le1$ the total budget for this call. Keep a bound on the number of simultaneous partial lists and pieces, magnitudes of integer signals, slope bounds, inverse sign margins, positive octave endpoints and their reciprocals, and inverses of mesh upper limits used so far. Endpoints to be inverted are those of octaves away from zero. The literal cuts of signed bins need no nonzero lower bound. One may take at most 1000 rounds of the following type, replacing the current bound $b$ by $b^{10^6}$ each time.

* Split by sign, orient or choose signs by the second application of splitting in [OS] 20759–20773. Treat successive dependent splits as separate rounds. For unit bins or octaves over bounds $b$, extend by one full bin at either end. Endpoints and inverse octave endpoints are bounded by $4b$. The $M$ in [OS] 21334 ff. can be bounded by $10b$. The smallest required positive step before rounding is bounded below by $b^{-20}$: the refined mesh uses $(10b)^{-6}$ and another factor $h/10$ at worst, the relative refinement of octaves uses $h/10$, and $h^{-1}\le b$. If a later choice has smaller separation, use the current enlarged $b$ after its sign splits. The separation in the second case of the triangle is at least the earlier $\kappa$ as well, since $1/(2M)-10M^2\kappa-\kappa>\kappa$. Equal subdivision rounded up costs at most a further factor two in the number of pieces. Thus at most $b^{30}$ pieces per coordinate suffice.
* Keep at most 100 simultaneous bin indices per elementary refinement of a list. In fact the triangle has three slots and one output with six coordinates apiece, the selector uses one extra line and two input bins, and the one-dimensional threshold list has at most $2/h$ entries. There are at most three products' inputs and at most three independent sign choices for each distinguished vertex. Thus even duplicating entire lists at a join of three sublists, with all the cuts of the threshold list, we need fewer than $b^{10000}$ calls or terms in one such round, since $(b^{30})^{100}b^{10}<b^{10000}$. Each split can receive $\delta/(1000 b^{10000})$. Its reciprocal is at most $b^{10002}$. The preceding formulas even on an input of size $b^3$ give bounds below $b^{30000}$. A product of at most three of these, a sum of at most $b^{10000}$ results with coefficients of magnitude at most three, or both in that order, and the corresponding list counts are covered by the stated update.
* To count rounds, start with compactification. For each of the three distinguished slots, use up to four successive sign choices, recording the unit bins and octaves, one refinement to $\kappa$, the further sign choice if the line must be reversed, and the new bins. Even counting one round per coordinate for each binning and allowing a product or sum its own round this takes fewer than 100 rounds per slot (two axes, three inputs). The common final refinement needs at most 18 coordinate rounds. Each selector uses a product, two sign splits, two octave binnings and refinements, multiplication, a threshold split and summation. All thresholds run in parallel. Fewer than 30 rounds per selector and three selectors suffice in each arity. The six output coordinates, formation of differences and sums by patch, and the ratio assignment use fewer than 100 more. The two arities can also be done sequentially within 1000 rounds. Tests on positive micros after the construction are identities, with no splitting budget. This count does not grow with the number of micros.

Consequently each bit output has absolute value at most $(10^{10}/(\eta\delta))^{D_0}$ since $(10^6)^{1000}<D_0$. This deliberately overcounts branches. It concerns sizes in the finite construction before passing to the common formulas, as required in [OS] 21260–21273.

**Single embedding.** For a signal of width $w$, in the chosen real or complex embedding use at most 16 bits per position $j\ge0$ with coefficients of modulus at most $16e^w2^{-j}$. Indeed with the auxiliary scalar within $1/4$ of $i$, both real coefficients have modulus at most $2e^w$. Take the least power of two $H\ge 2e^w$ and expand the absolute values of the real coefficients divided by $H$ in binary, keeping the signs separately. Thus the bit weights, including the auxiliary scalar if present, are in $\mathcal O[1/2]$ and have moduli at most $5e^w2^{-j}$ since $H<4e^w$. Subtracting the resulting finite sums from the original values gives exact residuals in this same ring. Each residual can be assigned a distinct earlier position by going sufficiently far in the expansion. Zero inputs can be taken identically zero. Give each bit tuple at positions $j_i$ the budget
$$\delta\big/(10^6\prod_i(1+j_i)^2).$$
These sum to less than $\delta$, since there are at most three slots. In multilinear recombination use
$$\sum_{j\ge0}(1+j)^{2D_0}2^{-j}\le(2D_0)!\,2^{2D_0+1}$$
by the binomial series. Thus the extra log width of a triform output beyond the sum of input widths is at most $D_0^4\log(2/(\eta\delta))$. This also accounts for literal bit calls by halving the budgets, using width zero for a bit as in [OS].


**Tree of ratios.** Use $c=10^{-8}$ in [OS] 21483–21533. For count $k>1$ a positive child count $l$ has $|l-k\rho_i|\le2$, $k\rho_i\ge l/60$ and $l/k\le.99$. For the middle inequality a transfer to the second largest uses $\rho_i\ge.025$, and the largest ratio is at least $1/3$. Other positive counts were rounded down. For the last inequality use $.95k+2$ for $k\ge100$, and $k-1$ otherwise. Hence $|\log(k\rho_i/l)|\le80/l$ by separating $l\le3$ from $l\ge4$. Along a path $\sum 1/l\le100$ by the count ratio. With log rounding at step $ce^{-g}/l$ this puts all masses divided by count between $e^{-10000}$ and $e^{10000}$, starting from $1$ or $1/2$. There are at most $10^{14}ke^g$ nodes at each count. With $\eta=ce^{-g}/k^2$ the log-frequency error at an edge including rounding is at most $121ce^{-g}/l$, so the total relative error is at most $e^{-g}$. In particular these bounds include the slot count and slot parameters at count one.

Put $x=ke^g$, $g\ge2$. At count $k>1$ we have $x>14$. The output ratio grids in [OS] 21436–21460 may be chosen by subdivisions with denominator at most $10^4/\eta$ (allow twice this denominator for midpoints). Counting three entries and three possible omitted indices gives at most $10(3\cdot10^4/\eta)^3\le x^{45}$ ratios. Here $\eta^{-1}\le10^8 x^2$. There are at most $(k+1)^3$ degree tuples per ratio and node. Including both arities and the literal calls, this is at most $x^{70}$ calls in total at count $k$. Budget $x^{-100}$ per call therefore sums over $k$ to less than $e^{-g}$. After subtracting $i w$ from the bound in degree $i$, the additional log width per internal vertex is at most $D_0^5(g+\log k)$ by the triform estimate and the count of terms. Each vertex has at least two children of positive count, so there are at most $2m$ internal vertices in an expansion. Distribute $\log k$ equally among the $k$ descendant slots. Each slot is charged at most $200$ in total, using $\log k/k\le k^{-1/2}$ and $\sum_{j\ge0}(.99)^{j/2}<200$. The final Taylor operation has integer coefficients bounded by $2^{2m}$ and at most $2m+1$ terms. We have proved the Single bound of [OS] 21149–21174 with multiplier $T_*$ in $T_* mg$, and the slot bounds for both modes. In Global the bound depending on the field is only used before choosing the number of binary positions. It never multiplies the surviving height coefficient.

## C.2 Gaussian markers

We can take the marker accuracy parameter $G\ge10^6$ and coupon multiplier $10^{50}$ in [OS] 19672–19742. Here $G$ is the $g$ of the marker definition, $\varepsilon=e^{-G}$, and $p$ is the first octave's lower endpoint. We give the accounting for the estimates in [OS] 19749–20442. In this paragraph all the data including $G$ are fixed before taking the several limits of that argument.

* For the Gaussian alphabet, integration by parts bounds the mass plus the second moment in the two standard normal tails beyond $G/2$ by $10(G+1)e^{-G^2/8}$. The log scale loss from $1-\varepsilon^2$ is at most $2\varepsilon^2$, and normalization of the truncated distribution and change of second moment together cost at most twice the tail bound per real coordinate. This is less than $\varepsilon/4$ in total per coordinate. The concentration, rounding and whole-block choices for sufficiently large lane count and scale may therefore give the stated entropy loss $d\varepsilon$.
* In [OS] 19878–19931 the primary distance is at most $(1+2G\varepsilon)R_0$ for $R_0=\tau/\varepsilon$, and the other root costs at most $(1+2\varepsilon^2)B$. The perturbation of each other coordinate is at most $5\tau\varepsilon$, since $B_j/B\le2\varepsilon^2$. In the formulas of [OS] 19807–19864, $d_u\sqrt u\le 2u/\tau$, where $u=1/p_j\le1/p$. Using concavity of the square root in the average bounds the total baseline error by $100 JG\varepsilon/p$ per lane for $J$ octaves.
* In [OS] 20031–20110 the missing geometric tail per wire has mass $\le e^{-15G}$, so the change of log partition function is at most $2e^{-15G}$. For the two strips beyond the primary endpoints the height bound $l\eta p$, width $\eta p$ each and lower endpoint at least $.9p$ give a total integral at most $3l\eta^2$. The limits of the partition function ratios and the rounding of the histograms cost arbitrarily little at fixed $G$. Thus take $H_l=S_l+100m(\eta^2+\varepsilon)$ there for a group of $m$ bits, with the paper's separate slack $\delta$.
* In [OS] 20120–20195 and 20251–20324 normalize inverse endpoints to $1,1/2$, and put $\rho=\tau/B\in[e^{-3G}/2,e^{-3G}]$. The array variable $T=t/p$ tends to infinity here. Each of the two Gaussian scale factors $d_i$ and their reciprocals is bounded in modulus by $e^{5G}$ by [OS] 19807–19820. The actual parameter $b-X$ has modulus at most 3. On undoing the substitution the exponential multipliers involve degree at most two with no constant, and coefficient moduli below $e^{30G}$: the linear factors cost at most $3e^{5G}$ before the scale change, and the scale change costs at most $e^{10G}$ per quadratic monomial. On a circle of radius $e^{-40G}$ the multiplier thus has log modulus at most $T\varepsilon$. Extracting an increment of $j$ degrees costs at most $40Gj+T\varepsilon$. The factorial normalization contributes at most $j\log(40G)$ because the degrees are bounded by $40GT$. Each binomial with gap $j$ costs at most $Gj+40GT\varepsilon$, by evaluating at $e^{-G}$. This covers the final quadratic power as well by counting missing top degrees in $z^h(z-1)^h P_i(z)$, allowing one extra degree. The extra $O(G)$ per bit is negligible as $T\to\infty$.
* Translation in the two variables, the two Gaussian multipliers and the final tap and row operations of [OS] 20120–20173 involve fewer than 100 such factors per bit per path. The diagonal scalings cancel in the unit-diagonal Gaussian operations and the rescaling to $X$ is kept in the midpoint calculation. In the second sensor the exponent gap costs at most that gap times $\log(2)$ in addition to a binomial. Its sum over bits and copies is bounded by the number of moves by the endpoint histograms. For the endpoint functions $g_i(s)=\pm(s\log s-s)/2-s\log|d_i|$ the derivatives on $[\varepsilon,40G]$ are bounded by $10G$, and the variation on $[0,\varepsilon]$ is at most $10G\varepsilon$. The degree differences when replacing midpoint by final degrees sum to at most twice the number of moves on each side. Thus a bound of $10^7 G$ times the number of moves plus $10^7 G T\varepsilon$ per bit and copy suffices for all these changes, up to errors vanishing after normalization. For the histogram tails use $|g_i(s)|\le20(G+s)^2$ and integrate against the exponential densities of means $1,1/2$. Beyond $10G$ the integral is at most $10^5 G^2e^{-10G}$, using the same bound for conditioning on truncation. The RMS factor is at most $1+\varepsilon$, costing at most $2\varepsilon$ in the constant term.
* The move count in [OS] 20251–20259 is at most $(NT/\eta)(H_l+4\delta+m/T)$. Divide by $Nt$ and use $T/t=1/p$. After taking the indicated limits and then $\delta\to0$, the additional term beyond $mG_0(\rho)$ is at most $10^{10}G(H_l+m\varepsilon)/(p\eta)$. The simultaneous approximation at infinity in [OS] 20327–20419 is at fixed finite data with arbitrarily small limiting error. Its denominators and choice of approximation exponent do not enter this term. The weighted $G_0$ cancels exactly in [OS] 20425–20442. Substitution of the bound on $H_l$ and summation with weights adding to one give the claimed coupon multiplier, including the baseline error. In this step the coefficient of terminal entropy loss is multiplied only by these same weights.


## C.3 Absolute constants in the perturbation estimate

For [OS] 23349–23385 use $T=T_*$ in this and the next section. We claim one can take
$$
 g\ge T^3,\qquad A=1000T,\qquad C_{\rm Hard}=T^{10}.
$$
Choose $c_0=1/(100T)$, $C_1=10^4T$ and $A_2=10^4T$ in [OS] 23543–23744. The scaled band endpoints $x,y$ satisfy $1/2<x<y<6$, $0<\lambda=\log(y/x)<.62$. In particular $p=a\mu=1/x-1/y$ satisfies $\lambda/6\le p\le2\lambda$. All slot parameters of §1 lie in $[e^{-10000},e^{10000}]$. The bands required for a slot and their small enlargements (relative $e^{-10g}$) fit in octaves starting on the log grid of spacing $.01$ from $\log a-10010$ to $\log a+10010$, since $.62+.02<\log2$. Thus fewer than $10^7$ octaves suffice, and for the primary lower endpoint $p_0$ in §2, $a/p_0<T$. The coefficients $p_i=a\mu_i$ of [OS] 23894–23916 for ordinary inputs are at most $T$.

**Width and entropy.** In Far use $t_j=10g+c_0 j/m$ for position $j\ge1$. The individual bound $8t_j\tau$ and the largest allowed power of two give log error in each slot $\le6t_j$ (after fixing $t_j$, then taking $\tau$ large). The Single bound gives log token error at most $2Tm t_j$. Thus
$$
 2^{-j}\exp(2Tm t_j)\le 2^{-j/2}\exp(20Tmg).
$$
In Soft this gives the asserted width with room for the sum, the prefix and the finitely many bridge bits. In Hard the sum beyond $C_1mg$ is below $1/100$, even counting two coordinates at each position. In Top take $G=A_2g$. The log slot error is at most $-G/2$. The High estimate gives log token error at most $10Tmg-mG/2\le-10g$. Hence the Top error is also below $1/100$ in units of $\exp w$. As in [OS] 23634–23732, after fixing the data the number of binary positions is chosen sufficiently large in a finite range to make the prefix and bridge negligible, and all coefficients are rounded after the alphabet scale is fixed. This leaves the full width allowance of one unit in Hard. Constants for a fixed bridge do not enter the allowances.

Here are explicit checks that the entropy errors in [OS] 23733–23873 fit the powers used there. Put $\rho=e^{-g}$. For $b\ge1$,
$$\sum_{j\ge1}e^{-bt_j}\le(m/c_0)e^{-10bg},$$
by $e^u-1\ge u$. There are at most $2d$ coordinate calls per position even including the two types of archimedean blocks, and we allow a second call for specialization. There are at most $4C_1mg$ Top markers (including rounding), each using fewer than $10^7$ masks. Far uses at most $10^{14}e^{t_j}$ masks per list. With these bounds:

* Gate costs including prefix and all bridge calls are at most
$$dm\{10\rho^{11}+(4/c_0+10 C_1g)\rho^{10}\}\le dm\rho^9.$$
Here the prefix costs at most $L\rho^{11}$ with $L\le m$ the lower-order multiplier. The bridge list can use arbitrarily large $t$ once its finite bit count is known, making the sum of $e^{-t}$ over it $\le\rho^{11}$.
* Per Far mask the additional loss in the RMS comparison is at most $2d e^{-4t}+o(1)$ from $\log(1+e^{-4t})+e^{-8t}$. For Top use $d e^{-G}+o(1)$. Together these losses are bounded by
$$dm\{10^{16}(\rho^{30}/c_0+\rho^{11})+10^8 C_1g e^{-G}\}+o(1).$$
The initial data cost $d\rho^{10}$, and the tolerance for each lower order is $\rho^{11}$. Including the gates, these are below $dm\rho^7+o(1)$. The fixed coefficient losses and the $o(1)$ terms vanish for the ordered limits. The index count costs at most a further $Ld\rho^{10}$ beyond its nominal value and enlarging the lower band by $c<\rho^{11}$ costs at most $10m\rho^{11}$ in $L\ell_{\rm low}-\ell$. Hence the error in the lower bound for $e(S)$ is at most $dm\rho^4+o(1)$, using the decoding and zero residual of [OS] 23809–23861.
* In the excess comparison in [OS] 23903–23930 the $L$ lower-order contributions sum to at most $\rho^{11}$. For each Far mask the scaled cost beyond calibration is at most $Te^{-8t}/m$. The same counts and the gate bound (after normalization and multiplying by $p\le2$) give total error at most $\rho^6+o(1)$.

For these comparisons one can use $T^5(g+1)e^{-g}\le10^{-30}$ for $g\ge T^3$, immediate from the fourth power term of the exponential. At Top the use of many slots per bit affects neither the number of markers nor the count of digit calls. For the residual entropy comparisons the calibrated lower bounds are taken at fixed data, as in [OS] 23912–23923. The limiting constants depending on the widths of these particular inputs are not outer constants.

**Energy.** Let $\Delta$ be the normalized entropy increase, $l_i$ the losses of [OS] 23885–23903. Their sum is at most $dm(\Delta+\rho^9)$. For Hard, a marker's scaled charge after subtracting the heights of the noise descendants is at most
$$
 T^4\,\frac{g}{m}
 \left(\eta+\frac{e^{-G}+l_i/d}{\eta}\right)+o(1).
$$
Indeed §2 costs $10^{50}A_2(a/p_0)$ times $g/m$ before the parentheses, the number of octaves is $<10^7$, and each field weight is at most $2/d$. The noise shortfall terms have coefficients at most $T/m$ after division by $d$ and each Gaussian alphabet shortfall divided by $d$ is at most $e^{-G}$. This uses the exact cancellation by the calibration identity in [OS] 22718–22743. The displayed bound covers both types of shortfall. Summing over the markers and adding the ordinary-input contribution $\le T(\Delta+\rho^9)$ and $\rho^6$ gives the Hard estimate
$$
 T^{10}g^2\left(\eta+\frac{\rho^4+\Delta}{\eta}\right)+o(1)
$$
since $\eta<1/10$ and $G\ge10g$.

For Soft use $M_0=2T$ in the depth comparison of [OS] 23959–24081. Each of the $m$ slots in a term has fraction within relative error $e^{-t}$ of $r'/m$ and coefficient within $30 e^{-t}/r'$ of $p/r'$, by the two band endpoints. The weighted sum is at most $p+100e^{-10g}$. For the prefix use $p+10c$ since frequencies sum to the output frequency. Both are at most $p+\rho^5$. The depth comparison therefore gives the weighted loss divided by $dm$ at most $(p+\rho^5)\Delta+2T\rho^9$. After subtracting $p\Delta$ and adding $\rho^6$, the error is at most $\rho^2(1+\Delta)+o(1)$. This proves the claimed numerical choices in the two cases.


## C.4 The perturbation and slope constants do not recur with order

The lower-order step of [OS] 23234–23338 is used only to supply arbitrarily small positive tolerances and the equality $F(0+)=0$ for almost all sufficiently small enlargements. Its induction uses the calibration and comparison of orders in [OS]. The lower-order width shift, slope and alphabet may depend on the order, band and the tolerance. They are fixed before building the bridge and choosing the number of binary positions in [OS] 23513–23682. No numerical bound on those shifts is required for §3. In particular the following constants are computed once for all orders.

Use [OS] 23138–23206 and 23387–23512. Suppress additive errors going to zero at each fixed slope and width tending to infinity. For $s\ge\rho$ the optimality inequality in Soft gives
$$
 \Delta\le\frac{s\rho/m+\rho^2}{s-\rho^2}\le4\rho,\qquad
 \delta_Z\le (A+5)g .
$$
For $s\le1$, apply this at $s/2$ with $g=T^3+2\log(2/s)$. The estimate of $F(s)-F(s/2)$ is $(s/2)(A+5)g$. Summing at the dyadic slopes and using $\sum j2^{-j}=2$ gives
$$F(s)\le T^6 s\log(2/s).$$
First do this on good profiles. The arbitrarily small expansions and the fixed-width descent in [OS] 23409–23417 yield the same inequality on every profile, without changing its constant. The independent summand estimate in [OS] 23419–23443 uses the loss $\rho/m+\rho^4\le2\rho$ in addition to $\Delta$, directly from the width and entropy bounds. Thus the weak estimate needed at the next order follows as there, with no inherited increase of $A$.

More precisely, for $b=u-w_*+1+g$, changing the slope from $s$ to $t$ gives
$$F(t)\le F(s)+2\lambda b/m+(t+2\lambda)(\Delta+2\rho).$$
This is [OS] 23444–23480 with $a\mu\le2\lambda$. Set $A_1=\exp(T^5)$. For $1\le t\le(A_1/\lambda)^{20}$ use $s=\lambda$, $g=24\log(A_1/\lambda)$ in Soft. Then $t\rho\le\lambda$, $b/m\le(A+3)g$, and $\log(A_1/\lambda)\le2T^5\log(2/\lambda)$. Hence $F(t)\le T^9\lambda\log(2/\lambda)$.

For $t>(A_1/\lambda)^{20}$ put $s=t^{4/5}$, $g=3\log t$, $\eta=t^{-3/5}$ in Hard. With $v=\log t\ge20T^5$ we have $e^{v/5}\ge 10^3 T^{10}v^2$ by the tenth term of the exponential series. Thus $T^{10}g^2/\eta\le s/2$, and optimality gives
$$
 \Delta\le 2\rho/m+2T^{10}g^2(\eta+\rho^4/\eta)/s
 \le t^{-6/5}.
$$
Now $b=2+2g$, so
$$ F(t)\le F(t^{4/5})+16\lambda(\log t)/m+10t^{-1/5}.$$
The sum of logarithms before entering the previous range is at most $5\log t$. In reverse order the inverse fifth powers decrease at least geometrically by a factor $1/2$ since each preceding logarithm is $5/4$ times the next. The first term is at most $(\lambda/A_1)^4$. This proves
$$
 F(t)\le T^{12}\lambda\{\log(2/\lambda)+(\log t)/m\}
 \qquad(t\ge1).
$$

To pass to entropy tolerance $\epsilon$ take $s=T^{100}\epsilon^{-2}$. The last right hand side at $s$ divided by $s$ is $<\epsilon/2$, using $\log s\le\sqrt s$ and $\lambda\log(2/\lambda)\le1$. Convert energy by multiplying by $m/a$, using $\lambda\le6a\mu$. As in [OS] 23214–23228, this gives the excess bound
$$ X-Q_D\le T^{15}\mu\{m\log(2/\lambda)+\log(1/\epsilon)\} $$
including room for the arbitrarily small errors at large width, and with the stated entropy tolerance at the prescribed width. In [OS] 22718–22754 take $u=1,v=e^{-\lambda},\mu=1-v$ temporarily. We have $0\le I_2\le\mu$, $I_1\le\mu(1+\log(1/\mu))$, $\mu\ge\lambda/2$. Thus for a simple band the error about $\mu R/2$ is at most $10\mu\log(2/\lambda)$. Restore the inverse scale by homogeneity and the multiplicity by the quadratic scaling of $Q_D$ (the simple band's $\mu$ is the full $\mu$ divided by $m$). This gives $Q_D\le m\mu R/2+10m\mu\log(2/\lambda)$. In passing to integral basis coordinates at [OS] 20534–20563 take $\epsilon/2$ and add $\mu(B-\nu/d+\log(16/\epsilon)+\epsilon/2)$ with $B$ there the log operator norm. Replacing $B-\nu/d$ by its positive part gives the basis term used in [OS] 24525–24532. Entropy divided by the field degree is at most the log side. These estimates and the branch permutation of [OS] 24226–24256 give the whole half-space bound claimed above, allowing $T^{19}$ for each of the two loss coefficients.

## C.5 Sector transfer

Use the construction at [OS] 25066–25069, 25251–25261 and 25323–25432. With the notation there let
$$
 L=C_1+\log\frac{2+b+R+(u+B)/m}{\epsilon\lambda},\qquad \delta=e^{-L}.
$$
The absolute $C_1$ in this step can be taken arbitrarily large. It will only affect the coefficient of $bL$ and the entropy tolerance. The enlarged band has log length $\lambda+\delta^9\ge\lambda$. Hence its loss logarithm is at most $\log(2/\lambda)$. The increase of the log side is $O(bL)$, and the tolerance $\delta^9$ costs at most $9T^{19}L$ besides the main terms. Here $b$ in the sector estimate is at least one (the dimension parameter of that estimate). The change of $M$, the total denominator from transferring and averaging and the splitting errors at [OS] 25334–25418 therefore give a height per normalized unit at most
$$
 (1+C_2\delta^8)
 (u+B+m R/2+T^{19}m\log(2/\lambda)+C_3 b L),
$$
with fixed absolute $C_2,C_3$ independent of $C_1$ for sufficiently large $C_1$. In particular the tree gives **no multiplier per level** on the main term, since parent height is at most the sum of the children. We can require $C_2\delta^7<1/10$, using $R+(u+B)/m\le\delta^{-1}$. Absorb the resulting additive loss of at most $m$ and the increase of the logarithmic term by allowing $T^{20}$ in front of $m\log(2/\lambda)$. The entropy estimate of [OS] 25412–25422 holds on increasing $C_1$. Since $\log((2+b+R+(u+B)/m)/(\epsilon\lambda))\ge1$, the additional $C_1$ in $L$ costs only a fixed absolute factor in the separate $b$ term. This proves the stated coefficient bound without needing a numerical value for that separate multiplier.

# Appendix D. Outer estimates in the finiteness argument

*Status of this appendix.* This appendix is an effectivity audit: it assigns explicit values to constants that [OF] and [OS] state to exist or call absolute, by tracing the cited passages. It has not been independently verified; see Section 6.

This is a dependency audit and quantitative refinement of the [pinned finiteness paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex), called [OF] below. Line numbers refer to that source. We use its mathematical results for a fixed instance, including its spaces, operations on flags, and their inequalities. We do not take an effective version of its finiteness theorem as input.

## Order of choices

Take the presentation from the arithmetic argument (Appendix A). Throughout write $A=A_*$ for the exponent, $a_F=[F:\mathbb Q]$ for the base degree and $k_*=200Bg^2$. Take $A=1000(g+1)$, $C=10^4A$ and $B=10C$. Put $C_0=10^5 k_*$ and $r_0=64C_0$ (this $r_0$ is the score offset, not a projective dimension). Indeed for a standard Gaussian $G$ one has $\|(|G|-H)_+\|_2\le\sqrt3/H$ by the fourth moment. This suffices for [OF] 47395–47404. We will choose one fixed positive integer $N$ for the repetitions. A fixed word may have a very large alphabet but the estimates below use only the entropy bounds for the specified readings.

Fix one $P$ and the entire arithmetic data, **including** the common field $K$, before taking standard parts in [OF]. The inner cost unit is $n$. The parameter $s$ is the positive standard slot thickness. Each use of a finite number of tests or of auxiliary width going to infinity is for this fixed instance. No modulus in $n$, no bound on the size of $K$, and no uniform width in the auxiliary realization theorem will be used. For instance $O_{H,d,K}(1)/n$ is zero after this standard part, even if $d$ and $K$ were chosen using $P$. By contrast an $O_{H,d,K}(J)$ term divided by $n$ would in general be inadmissible.

We use $\preceq$ for an upper estimate with a computably obtainable multiplier and starting point, independent of $P,K,s$, the chosen difference, and the precision. Conventions for constructing majorants are as follows.

* Positive fixed factors may be replaced by larger rational numbers, strict positive lower bounds by smaller positive rationals. For sums take the sum of majorants, for products their product. Take maxima over the finitely many fixed charts, embeddings and primes. Use the next larger integer for an upper square root. All dyadic levels rounded up or down may use factors two. Keep $2^{100Bg}$ for replacing $1/D$ by $P^{-B}$.
* For converting a finite list of positive expressions into thresholds use $L=\log P$, $L\ge2$. For example to make $bL^j\le P^\alpha$ with integral $j\ge0$ and $\alpha>0$, it suffices to impose $L\ge b(j+1)!/\alpha^{j+1}$ by the positive series. The same rule after taking another logarithm deals with log powers. For $L^{-\alpha}$ use direct powering. Round all thresholds upwards. The factors retained in these rules depend only on the fixed geometry and the requested finite precision of the error, not the large prime.
* Unit coefficients below can be kept in the estimates before absorbing a strict power saving. The detailed bounds matter only for outer comparisons. For the internal algebraic comparisons we use the cited fixed-instance statements with their stated hypotheses.

## D.1 Fixed local constants

Here we justify computable multipliers for the estimates of [OF] 45315–45419 and 46205–46469.

**Local coordinates.** Choose algebraic étale coordinates at zero adapted to the flag. One needs a small analytic chart and bounds for it, its logarithm, the coordinate arcs and their translations. At each exceptional place use equations with invertible dependent Jacobian, center at zero and multiply by its inverse. The implicit system becomes $y=Ax+R(x,y)$ with all terms of $R$ of degree at least two. Use sup norms. Pick $b\ge 2$ bigger than the row sums of the coefficient moduli, counting degree times each coefficient also. On a polydisk of radius $r\le 1/(8b)$ the nonlinear map has Lipschitz bound $br$ and norm at most $br^2$. For $|x|\le r/(4b)$ this is a contraction on the $y$-disk. The same bounds work over completed algebraic closures. Shrink the charts by rational factors for the finitely many denominators nonzero at the origin, using their constant terms and coefficient sums. This constructs convergent majorants for regular functions and invariant differentials. At a good place use the integral étale chart on the open unit disk instead.

Normalize the invariant differentials to have constant matrix one at the identity. Integrating radially gives the local group logarithm by invariance and commutativity. In homogeneous degree $j$ the possible additional factor is $1/j$, with local absolute value at most $j$. For a concrete radius rule, on a smaller disk take a coefficient bound $b_1^j$ for each positive degree $j$ in the logarithm, by the preceding geometric majorants or by Cauchy on half-disks. Increasing $b_1$ to absorb the number of monomials and the factor $j$ costs at most a factor $2^{g+3}$ in the geometric base. Choose a smaller positive rational $r_1$ with $\sum_{j\ge2}j b_1^j r_1^{j-1}<1/4$. Then the logarithm differs from identity by a contraction there and has an analytic inverse on the disk of radius $r_1/2$. At a nonarchimedean place shrink to a disk subgroup, using the same estimates for the group law and inversion with linear terms integral. At infinity this also gives an injective neighborhood for the complex Lie exponential, so nonzero periods have norm at least $r_1/2$. These calculations do not require a globally defined algebraic logarithm. The arcs for [OF] 47723–47729 are the coordinate arcs of this same chart. Take $b_*$ divisible enough at the finitely many exceptional primes that the dilated arcs on the open unit disk stay in the indicated subgroups. This is a finite list of valuation inequalities. Include their primes and those of the chosen algebraic data in $S$.

For a normalized point of $X$, homogeneous unit-ideal certificates for the finitely many addition tuples near $X\times\{0\}$ give a positive lower bound on the largest output coordinate for at least one tuple, as in the metric argument of Appendix A.1. A coefficient-sum estimate for differences of the tuple at nearby arguments gives a uniform Lipschitz bound after division by this coordinate, using half the lower bound on a smaller disk. For a pole section with coefficients of modulus one the triangle inequality includes at most the number of coordinates. Together with the fixed metric comparison this constructs the $c_v,c'_v$ of [OF] 45365–45381. The factor $\rho_v=\min(1,\|b([d]t)\|_v)$ there is allowed to be small. Its weighted log loss is bounded by $d^2\widehat h_H(t)$ plus the sum of the fixed log sup bounds by the product formula. The source also uses this varying pole, evaluated at zero. Put $\rho_v(t)=\min(1,\|b([d]t)\|_v)$ and for simultaneous clearing use $\min(\rho_v(t),\rho_v(0))$ in place of $\rho_v$, paying at most the sum of the two product-formula bounds by [OF] 45398–45407. Both values are nonzero by the choice of pole section. No uniform lower bound on a varying value is needed. The analogous computation for the fixed $b_{\rm ref}$ at zero has a positive fixed lower bound.


**Real period coordinates.** We can bound all needed changes of coordinates without testing exact identities among numerical periods. At each archimedean embedding give the tangent space at zero the Euclidean metric in the preceding coordinates, transported by translations. Compare the pullback Fubini–Study form representing $c_1(H)$ with the corresponding Hermitian form. On unit tangent vectors both the upper bound and a strictly positive lower bound can be found by real closed field testing. In normalized algebraic charts the expressions are rational in the real and imaginary parts, apart from universal normalization factors such as $\pi$ which may be bounded between 3 and 4. Finitely many charts with weak inequalities on the largest homogeneous coordinate suffice. The translating differential is computed from the group law. Compactness of the unit sphere bundle and positivity guarantee termination. Translation averaging preserves the two bounds. [OF] 46337–46354 identifies the resulting invariant form with the curvature of the canonical metric. In particular, for some computable $b_2\ge2$ the Gaussian norm squared in [OF] 46355–46369 lies between $b_2^{-1}$ and $b_2$ times the original norm squared (one may enlarge the comparison factors by 100 for normalization).

In the original norm the period lattice has shortest length $\ge r_1/2$. Its covolume is bounded above effectively from the lower bound $\lambda>0$ on the normalized curvature form and $\int_X c_1(H)^g=\deg_H X$; for the standard Euclidean Kähler form this upper bound is $\deg_H X/(g!\lambda^g)$. A lower bound is the volume of an embedded ball of radius $r_1/4$. With $m=2g$, Minkowski's second theorem now bounds the last successive minimum by $2^m$ times the covolume upper bound divided by the unit-ball volume and $(r_1/2)^{m-1}$. Take $m$ independent vectors of lengths bounded by twice this estimate. Their span over the integers has index at most the product of their length bounds divided by the covolume lower bound. If this index is $b$, in the coordinates of those vectors the full lattice is between $\mathbb Z^m$ and $b^{-1}\mathbb Z^m$. Hermite normal form, or enumeration of subgroups of $(\mathbb Z/b)^m$, bounds a basis. Cofactors and the covolume lower bound also bound its inverse. Thus we may choose real period coordinates with **both** norm comparison constants effective. Each period coordinate identifies the full $d$-torsion with the regular mesh as required in [OF]. Knowledge of which torsion point receives which label is unnecessary.

**Evaluation and decay.** We summarize the resulting bounds, retaining the coefficients of the large terms. The $H$ used for Taylor expansions is the fixed embedding power. Each column in [OF] 45270–45332 uses at most $J$ pullbacks of a fixed coordinate and one of finitely many module generators fixed at that level before the inner limit. The latter, the finite linear combinations and any clearing for these contribute only additive terms fixed before that limit. Cauchy with $|\alpha|\le eJ$, $e=\deg_H X$, incurs the $eJ$-th power of an inverse radius. Include the inverse frame as well, giving at most the $(1+e)J$-th power for the dependence on the minimum above. For the varying pole one may take $c_v\rho_v$ downstairs, with a further $|d|_v$ at the exceptional finite primes to divide by $d$. The fixed embedding constants, the estimate for $\rho_v$ and $\sum_{v\nmid\infty}n_v\log |d|_v^{-1}=\log d$ therefore give the per-transfer bound after scalar clearing
$$
 \preceq (J/n)(d^2\widehat h_H(t)+\log(2d)).
 \tag{1}
$$
The scalar Minkowski loss depending on $K$ is additive before division by $n$. For the reference frame take radius $c_H D^{-3}$ at infinity in both the chart and path variables. One obtains $c_H$ by requiring the sum of their logarithmic displacements times $D$ to lie in the fixed nonvanishing chart above. At exceptional finite places take radius $c_v|d|_v$ for the divided chart and one for the dilated path. Thus no path degree occurs in the denominator. Clear the $|d|_v$ loss by $d^{eJ}$ and clear the remaining fixed-prime losses by taking at each rational prime the maximum of the fixed local log costs divided by $\log q$ and rounding up in the exponent. This costs $\preceq JL$ in log house up to additive inner constants. These are exactly the settings of [OF] 46239–46290. Good places have open unit radii since $d$ is dyadic and 2 is exceptional.

In what follows increase a computable integer $M_1\ge100$ to bound each of these fixed coefficients. For the reference matrices $U,V$ the log norms of $U$ and of the degree-increment-$j$ block $V_j$ are at most $M_1JL+o(n)$ and $M_1(J+j)L+o(n)$, respectively. Matrix dimensions contribute only $o(n)$ to log bounds. Concretely, add the column log sup bound per unit $J$, clearing cost per $JL$, inverse frame log bound per $J$ and $(e+1)(|\log c_H|+3B)$ for Cauchy. Use $L\ge1$. The same estimate for $U$ applies to the Hilbert-coordinate columns $S_0$ of [OF] 46294–46306 (without the Cauchy loss). We allow $M_1$ to increase in the following two paragraphs.

For the Gram matrices $G,Q$ of [OF] 46305–46331 the kernel bound there gives
$$
 \exp\{M_1(J+b_0)L-c_1 Jd^2\,\operatorname{dist}(x,y)^2+o(n)\},
 \qquad c_1>0 ,
 \tag{2}
$$
where $b_0=k$ for the formal path and zero otherwise, and always zero for $G$. Indeed, in period coordinates choose $c_2>0$ such that the squared Gaussian norm is at least $c_2$ times squared coordinate norm. Half the decay exponent extracts the shortest-distance Gaussian. The residual lattice sum for $Jd^2\ge1$ is at most
$(1+2\sum_{j\ge1}\exp(-c_2j/8))^{2g}$
by rounding each coordinate to the nearest integer and using $(j-1/2)^2\ge j/4$. The prefactor of the reproducing kernel has log $o(n)$. On both polydisks the two points move by at most $b_3/d$ in total in the period norm by the chart bounds. Use $(a-b)^2\ge a^2/2-b^2$ for a distance displaced by $b$ (using the positive part on the left if $b>a$). We can take $c_1=c_2/4$ and add $c_2 b_3^2$ to the exponent coefficient, besides the two Cauchy and frame costs. The diagonal estimate and Cauchy also give the stated log growth bounds for the intrinsic evaluations $u_0,v_0$, increasing $M_1$ by the sum of these estimates.

By [OF] 46424–46468 the mean of the positive negative-log singular values of $u_0$ at **each** embedding is at most $2a_F M_1JL+o(n)$. This uses the product formula for an integral nonzero maximal minor of $U$ and the equality of the singular values above each fixed embedding of $F$ by permutation of the full source grid. Losing a factor $[K:\mathbb Q]$ here would invalidate the bound.


## D.2 Localization, readings and the two corrections

Here are quantitative versions of the error estimates used in [OF] 46469–47354 and 47705–47888. All distances are the paper's normalized root mean square distances unless marked $d_1$.

**Truncation and locality.** Put $w=sL^{100}$, $a=sL^{30}$, $\tau=10nw$, $T_0=100a_F M_1JL/\epsilon$, and
$$
 \rho^2=\frac{\tau+T_0+(J+b_0)L}{Jd^2}.
$$
The fraction of eigenvalues of the source Gram matrix below $2e^{-T_0}$ is at most $\epsilon$ in standard part by the preceding mean bound and $(T_0-\log2)/2$ per such direction. In both inversions floor the eigenvalues at $e^{-T_0}$ before inverting, leaving a buffer of $e^{-T_0}$ in the count. For the original matrix this costs at most this fraction in rank apart from the infinitesimal kernel in the packet count. For the block localization take $M_2=20(1+M_1)$ and an integer $D_1>4\sqrt{2g}+4$ such that $c_1D_1^2/4\ge 4(M_2+M_1+1)$. Match each target with the nearest grid translate as in [OF] 46513–46533. The matching distance is $\le\sqrt{2g}/d\le\sqrt{2g}\rho$. If $\rho/\epsilon<1$, take periodic cells with side in $[\rho/\epsilon,2\rho/\epsilon]$. A translated mesh has a fraction at most $4gD_1\epsilon$ within distance $D_1\rho$ of faces, by averaging. Otherwise take one cell. In either case diameters of matched unions are at most $6\sqrt{2g}\rho/\epsilon$.

Delete entries between different cells. Boundary columns cost their fraction in rank. The other deleted entries join points at distance at least $D_1\rho/2$. By (2) their operator norm together is $\le\exp(-\tau-M_2(T_0+(J+b_0)L))$ since the log dimension is $o(n)$. The min-max and inverse-difference argument of [OF] 46539–46578 now works with, for example, $20(1+4gD_1)\epsilon$ for the total relative low-rank loss. Indeed the new small spectral subspace costs at most the old one plus the boundary ranks. Regularization changes each matrix only on its small spectral subspace, and the two inverse norms are $\le e^{T_0}$. The remaining norm error is bounded by the deleted norm times $(e^{T_0}+\|Q\|e^{2T_0})\|U\|$, hence $\le e^{-\tau}$. The localized forward comparison matrix has log norm $\le T_0+2M_1(J+b_0)L+o(n)$.

Whenever the sum of all three forward growth bounds in units of $n$ is $\le a<w/20$, the paper's compression result `arch:compression` and the comparison at [OF] 46757–46791 multiply the relative rank loss by at most 20. The scope is simultaneous in the complex places. The rank fraction uses the *largest* rank, not their sum. Write $R=400(1+4gD_1)$. The distance bounds in [OF] 46804–46957 can therefore use
$$
 2\delta_*+4H_0\sqrt{R\epsilon+3a/w}
 \quad\text{and}\quad
 2\delta_*+2(2H_0+M_{\rm off})(R\epsilon+2c/w)+2\theta
 \tag{3}
$$
for the ordinary $d$ and tapered formal $d_1$, respectively. Here $H_0$ bounds the scores, $M_{\rm off}$ is the offset range, $c=M_1JL/n$ in standard part, $\delta_*$ the error of a common block prescription and $\theta$ the threshold slack. These bounds follow by integrating the escaping fraction, restoring at most $(2a+c)/w$ in the first case and paying two prefix losses $c/w$ in the second. The tapered version requires the forward-motion inequality checked below.

**Bins.** Choose the dyadic $m$ rounded down from $\exp(h/(2g))$. For two translations at distance at most $u_*$ coordinatewise on a grid of level $d_*$ divisible by $m$, one can take a dyadic $p_*\le1$ at least $P^{-B-2}$ and at most
$$2\big(4g m(u_*+1/d_*)+P^{-B-2}\big)$$
for the fraction near faces in each bin. Use the third reading of [OF] 47020–47048 so that all conditional cells have identical two-letter tables. By the whole-register entropy bound (twice) and $\mathrm H_2(x)\le x(1+\log(1/x))$,
$$
 d^2\le16p_*(1+(B+2)L+2g\log m)/h .
 \tag{4}
$$
This step applies also when retaining an independent marker. It does not use a uniform distribution of individual place projections.

Put $E_L=\sqrt{\log(L)/L}$ for $L\ge 3$. Let $W_{\rm bin}$ be the place-dependent flag of [OF] 46959–47006. Its variance and its pairing with $f_y$ both equal $2g\log m/h$, differing from one by at most $2g\log2/h$. Rounding marker shifts to dyadic level $m'$ between $Lm$ and $2Lm$ costs (4) with $u_*=1/m'$. Both rounded readings refine through the finer bins, each distance at most $\sqrt{2g\log(2L)/h}$. Thus the marker absorption error for $W_{\rm bin}$ is $\preceq E_L$.

**Ordinary and coarse tests.** Take $d_0$ dyadic between $mL^{100}$ and $2mL^{100}$, and $\epsilon=L^{-20}$. Requiring $d_0,m',d_{\rm F}\le D$ suffices for all the divisibilities. The initial subreading at level $d_0$ has normalized Gaussian variance $2g\log d_0/h\le2$ and refinement distance at most $\sqrt{2g\log(2L^{100})/h}$. Clip at $L$ and round with mesh at most $4L^{-2}$. The clipping error is $\le\sqrt{12}/L$ by the fourth moment. The number of correction bits is at most $2gBL/\log 2$. The following are direct bounds from the formulas for $T_0,\rho$, using dyadic $J/n$ within factor two of the specified scales.

| Test | $J/(ns)$ scale | $T_0/(ns)$ up to fixed factor | matched diameter up to fixed factor |
|---|---:|---:|---:|
| ordinary bit | $L^{-5}$ | $L^{16}$ | $L^{73}/d_0$ |
| coarse | $L^5$ | $L^{26}$ | $L^{68}/d_{\rm F}$ |

In both rows the required growth margin $sL^{30}$ holds. In the first, (4) applies with $p_*\preceq L^{-27}$. In the second, multiply the diameter by $m|\beta|\le P^{.005/g^2+.01/g}$. Since $d_{\rm F}\ge P^{.05/g}/2$, $p_*\preceq L^{68}P^{-.035/g}+m/D+P^{-B-2}$, eventually $\le L^{-27}$. In each case the common prescription error is bounded by the square root in (4) plus $8L^{-2}$. With $H_0=L$ the first inequality of (3) gives $\preceq L^{-2}$ per step. Summation is valid because each transfer is an isometry. The total ordinary cost is $\preceq sL^{-3}$, summing the two directions of the reference growth estimate over the bits. Thus it is $\le s$ effectively.

It follows that the paper's $Y$ satisfies $d(Y,W_{\rm bin})\preceq E_L$, and its marker and coarse errors are $\preceq E_L$ as well. Its pairing with $f_y$ differs from one by at most $2g\log2/h+\sqrt{k_*}d(Y,W_{\rm bin})$. Clipping to $C_0$ costs at most $2d(Y,W_{\rm bin})+\sqrt3/C_0$, by contraction and the variance bound for $W_{\rm bin}$. This makes the clipped pairing at least $.8$ for effectively large $L$.


**Formal test.** In the choices of [OF] 47247–47353 set $\epsilon=P^{-200A}$, $\theta=P^{-180A}$, $d=D$, $J/(ns)$ within factor two of $P^C/D^2$ and $k/(ns)$ within factor two of $L^2$. Then $T_0/(ns)\preceq LP^{C-2B+200A}$ and the path growth adds at most $2M_1 L^3$. The margin $L^{30}$ still suffices. The diameter from $\rho/\epsilon$ is $\preceq P^{200A-C/2}L^{50}\le P^{-1000A}$ effectively. Hence (4) with $d_*=D$ gives $p_*\preceq P^{-400A}$. Round clipped bins on a score mesh at most $2P^{-200A}$. Thus $\delta_*\preceq P^{-200A}$.

For the tapered flag use the affine endpoint slope $-sL^{10}$ over the score interval $[-C_0,C_0]$. Its total variation fits in $a$ when $2C_0\le L^{20}$. On degree blocks of fractional length at most $2P^{-210A}$ use the offset $\bar R/4$ of [OF] 47261–47275. For offset increase $\Delta$ and degree increase $j$ one has $j/k\le4\Delta/r_0+4P^{-210A}$. Thus the divided log growth of this block is at most
$$
 2M_1s\{LP^C/D^2+L^3(4\Delta/r_0+4P^{-210A})\}.
$$
The endpoint movement $sL^{10}(\Delta+\theta/2)$ dominates by comparing the linear and constant coefficients separately. The second inequality of (3) now gives $d_1\preceq P^{-180A}$ since $c/w\preceq P^{C-2B}$. For scores in an interval of length $b$, $d^2\le b d_1$, so the displacement is $\le P^{-80A}$ effectively. Tapering cost in the initial comparison is at most $4C_0\sqrt{a/w}$ by [OF] 46856–46869. Hence the tapered $W'$ is within $\preceq E_L$ of $Y^c$.

In `arch:energy` the error in the midpoint estimate can use $8H_0\epsilon$, since both distances compared are bounded by $4H_0$ and differ by at most $\epsilon$. Use $H_0=2r_0$ for the two applications, allowing a constant offset. The first correction decreases the squared comparison distance by at least $P^{-42A}/5$ whenever displacement exceeds $P^{-21A}$, since $16r_0P^{-80A}\le P^{-42A}/20$ eventually. Starting within distance at most one yields at most $5P^{42A}\le P^{43A}$ moves. Changing the half offset to the probe mesh changes displacement by at most twice the uniform offset change, less than the remaining margin to $P^{-20A}$. The second correction ([OF] 47764–47824) uses this comparison at half offset. Each violation of $P^{-8A}$ costs at least $P^{-16A}/5$ plus the nonnegative pairing increase $b$, by $16r_0P^{-20A}\le P^{-16A}/20$. Thus fewer than $P^{17A}$ moves suffice, with $\sum b\le1$. In each procedure the distance to its comparison flag never increases. By triangle inequality the final $Z$ still satisfies $d(Z,Y^c)\preceq E_L$. This avoids multiplying a small initial error by the number of moves.

On the temporary widths of [OF] 47825–47888 the forward cost for increase $j$ is bounded by
$$
 2M_1s\{LP^C/D^2+L^3(\Delta R/r_0+\delta)\}
 \le sL^4\Delta R+sP^{-21A}
$$
for $\delta\le P^{-100A}/(1+R_K)$. The width difference pays the first term. The two poles therefore total at most $2sP^{-21A}$, since the slot slope $\nu<1$. Integrate over score intervals of length at most $2(C_0+r_0)$ and sum over the moves. This costs at most $4(C_0+r_0)sP^{-4A}$, plus $sL^4\nu\sum b\le sL^4$ from reverting widths. The initial seed used cost $\le s$ and $b_S\le sL^4$, so the negative part of $\mathcal D(Z)$ is $\preceq sL^4$.

## D.3 Switch costs and endpoint transport

For the common coarse packet floor ([OF] 47891–47932), weights are $\sum_{i<g}\alpha_i+\alpha_g/e$ with cutoff $J_{\rm F}-g$. Only a strip of width $k+1$ can have floor above $-C_0$. The count in a simplex with integral cutoff $j$ is $e\binom{j+g-1}{g}$ by summing over the first $g-1$ coordinates. Deleting a strip of integral width $k+1$ therefore removes at most $g(k+1)/j$ of the count, by comparing the $g$ factors, once $k+1<j$. In standard part this is at most $4gL^{-3}$. Hence
$$d(W,Y^c)\le d(Z,Y^c)+4C_0\sqrt g\,L^{-3/2}+1/L\preceq E_L.$$
Here $W=Z_*+\Lambda/L$ is the slot flag, distinct from the earlier bin comparison flag. Its score range is in $I=[-2C_0,2C_0]$.

Use `activation:path`, [OF] 47958–48204. In the ordinary comparison, the auxiliary translation-pole rank error $O_H(1/a)+O_{H,d,a}(1/J)$ can be made zero in the resulting inequality by first taking the internal limit and then letting the auxiliary integer $a$ tend to infinity through allowed multiples. The object whose displacement is being bounded stays fixed in this argument. Each ordinary ratio therefore costs at most $P^{-8A}$ in $d_1$ and there are at most $2gP^A$ ratios. For the coarse term the two endpoint roundings in the combined-weight score can lose at most $2(1+r_0)\delta$ in moving a cut. Integration, using the identical score law, costs at most $4(1+r_0)\delta$ in $d_1$. Thus by the bounded score range and suffix contraction the total distance is bounded above by
$$
 \sqrt{2C_0+2r_0}\left(2gP^{-3A}+2\sqrt{(1+r_0)\delta}\right)\le P^{-2A}
$$
effectively. The actual torsion shifts on ordinary grids are exact, and the single coarse shift costs $\preceq E_L$ by §2. Changes from the reference frame have no error because they fix the indicated flags. Their cost need only be finite at each fixed outer instance.


**Budget.** In the application $H(a_v)=Nk_*G_y$, $G_y=k_*\log r$, so the variance of the normalized Gaussian marker is
$$\sigma^2=Nk_*G_y/h\in[Nk_*^2/2,Nk_*^2]$$
as soon as $h\ge2\log 2$. Put $V=Nk_*^2$. Its density is bounded by one. For the charge truncation at $P$ use the eighth moment $105\sigma^8$ to bound the root mean square tail by $\sqrt{105}V^2/P^3$. Thus $sPL(\sqrt{105}V^2/P^3+P^{-4})\le s/P$ effectively. The basic degree bounds at a good leaf are $sL^4$. We now record exactly which multipliers enter the estimate `activation:cost`.

1. The layer formula at [OF] 47577–47618 changes the integrated deficit on an interval with endpoints $u,v$ containing the scores to the negative degree functional plus the endpoint term, bounded in absolute value by $(|u|+|v|)b_S$. Joining with the floor costs at most $2C_0 b_S$ by submodularity. The second budget bounds the deficit integral for $G\Psi$ by $sL^4$. Superadditivity therefore bounds the deficit integral for $G\Omega$ on $I'=[-3C_0,2C_0]$ by the negative-part bound of §2 plus $(10+10r_0+20 C_0)sL^4$, allowing the third budget for lattice shrinkage on all these cuts, as in [OF] 48239–48260.
2. In full separation use (1) for both matrices and both directions. The per-branch maximum and the integral gates give a pole bounded, up to the fixed multiplier in (1) and a factor eight for directions and dyadic rounding, by
$$s\big[P^{A+C}(P^{-B/2}+\log(2D)/D^2)
     +L^5(d_{\rm F}^2 H_c+\log(2d_{\rm F}))\big],$$
where $H_c$ bounds the coarse height for the embedding power. With $H_c\preceq1+P^{.6-.4/g}+P^{201}/D^2$, the second term is $\preceq L^5(P^{.6-.3/g}+L)$ since $.1/g\le .6-.3/g$. Both are $\preceq P^{.6-.18/g}$. The strict exponent slack is at least $.12/g$ in the coarse height term. Integrate over $I'$.
3. Returning from full separation costs at most
$$ 2\mu|I'|L^2+2\mu P^{-2A}P^A $$
in the integrated deficit, by [OF] 48365–48396. We used the arithmetic bound on $S$ after making it $\le L^2$ and the *weighted* involvement bound on its complement. This is the step that needs the much smaller path error above. To remove the offset, grading costs no increase of deficit. A fraction $1/64$ of the columns covers the desired interval, so multiply this total estimate by 64. Changing to zero on the inactive branches adds at most $|I|(b_S+2\mu L^2)$, by [OF] 48417–48449.
4. On active branches the empty switch pairs with $f_y$ by at least $.8-\sqrt{k_*}d(W,Y^c)\ge1/2$ effectively. Inactive branches contribute zero, hence the bound $1/(2a_F)$. The disjoint-word comparison at [OF] 48455–48517 and the orthogonality there are exact. For each cut the change due to charging after subtracting the constant contribution is at most $\nu s/P$ by [OF] 48518–48556. With the further $\nu s/P$ for the background comparison at [OF] 50283–50304 and division of the integrated estimate by $|I|$, this gives
$$\mathbb E_t C(M)\preceq sP^{.6-.18/g}.\tag{5}$$
Here $t$ is the common random threshold and $M$ is any mask in this comparison, distinct from the integer used for a period.

## D.4 Conditioning and the error in detecting a shift

We supply a modulus for `activation:shift`. This step must keep an estimate **after** conditioning on an event $\mathcal E$ of probability as small as $f/(4a_F)$.

First, the part without the marker-dependent correction is pointwise in the outcome ([OF] 48558–48640). Each of the two path ratios costs at most $P^{-2A}$ in distance. Translation on the probe changes at most the last $H_p=\lceil4ns\rceil$ rows of the re-expansion identity, a standard fraction $\le4/L^2$ since $k\ge nsL^2$. This is for the product of all transfers, so there is no term-count factor. The offset changes by at most $r_0(4/L^2+\delta)$ downwards in threshold, with the same law. The integrated one-sided escape is at most this threshold change. Thus $d_1$ costs at most twice this, and the rank loss contributes at most twice the score range times the lost fraction in $d_1$. Using $d^2\le (4C_0+2r_0)d_1$ and the two conjugating translations gives distance $\preceq1/L$. Cancel the offsets and add at most $2d(W,Y^c)$ and the torsion error of §3. The result is $\preceq E_L$ uniformly.

For the additional marker shift $U$, use the cuts $A_x,B_x$ of opposite Gaussian flags $F_+,F_-$ as in [OF] 48715–48738. Normalize lengths by $P\mu/n_K$ on the branch, $\mu=.1s$. The defect bound there, summed over branches before conditioning, gives
$$
 \mathbb E(\text{normalized defect}\mid\mathcal E)
 \le\frac{4a_F b_S}{fP\mu}
 \le \frac{40a_F L^4}{P^{.6}}=D_L .
 \tag{6}
$$
The branch weights cancel $n_K$. Only this estimate pays for the rare event. It holds for each fixed threshold and arbitrarily long uncharged bar, including when recodings depend on the outcome, by invariance before charging.


Let $H_L=L^{1/4}$, and work with $|x|\le H_L$ and adjacent mesh points. Enforce $H_L+2+6/L<P/2$, $P^{-4}\le1/L$. The proof at [OF] 48745–48832 needs only that $x$ and a grid point $x'$ with $5/L\le x'-x\le6/L$ be interior. Thus we can use this growing interval, which is finite for each fixed $P$. The comparison cut $H_x$ is invariant under $U$, the leakage outside it of $\overline{B_x}$ is bounded in mean by (6), and its intersection with $\overline{A_x}$ has length at most $6/L$ by the density bound. Consequently the mean discrepancy between $H_x$ and $\overline{B_x}$ is at most $6/L+2D_L$. The expected intersection length of $\overline{A_x}$ and $\overline{B_x}$ is at most $12/L+2D_L$, and the expected discrepancy of the negative cut with its translate is at most $12/L+4D_L$. In the opposite-score comparison the first of these bounds costs a factor two since the marginal cut lengths are complementary. Moving from a grid point to any threshold adds at most $4P^{-4}$ in the two indicator comparisons. Use the common upper bound
$$D'_L=40/L+8D_L+4P^{-4}.$$
Uniformity in the length of the bar in (6) permits a single sufficiently long bar for a fixed grid.

Integrating the disagreement indicators on $[-H_L,H_L]$ and bounding the absolute difference by $2H_L$ gives a clipped squared distance at most $4H_L^2D'_L$. The fourth moment bound for each of the two marginals gives
$$
 \|\overline{F_+}+\overline{F_-}\|,\quad
 d(U\overline{F_-},\overline{F_-})
 \ \le\ e_L:=2H_L\sqrt{D'_L}+2\sqrt3\,V/H_L
 \preceq L^{-1/4} .
 \tag{7}
$$
Here both distances and norms are in the product over the conditional distribution, and the first norm uses the sum of scores in the pair law.

To propagate this through [OF] 48665–48714, use its unclipped seed $Y^\#$ and $H_*=Y^\#+F_+$. Before reduction $H_*+F_-=Y^\#$ and the two pairings of $H_*$ with $F_\pm$ sum to zero. Each increases by a nonnegative amount under reduction. By superadditivity and (7) their total increase is at most $(2+\sqrt V)e_L$. Marginal norms are preserved, so the loss in squared distance to $F_-$ is at most $2(2+\sqrt V)e_L$. The midpoint inequality followed by homogeneity bounds
$$
 d(\overline{Y^\#},\overline{H_*}+\overline{F_-})
 \le \sqrt{2(2+\sqrt V)e_L}.
$$
Thus the reduced shift costs at most twice this square root, plus $e_L$, the pre-reduction absorption error of §2, and the seed approximation errors. For precision, $Y^\#$ differs from $Y$ by at most $\sqrt{12}/L+4L^{-2}$, and replacing a flag on both sides of an isometry costs at most twice its approximation error. Clipping contracts, and $W$ differs from $Y^c$ by $\preceq E_L$ per branch. This proves that the conditional root mean square shift error, including the pointwise part, is $\preceq L^{-1/8}$. In particular no factor $1/f$ multiplies the archimedean approximation error.


## D.5 Choosing the repetition count and excluding a prime

Here we combine these estimates with the opening calculation (Appendix B). We specify the choices to avoid circularity in the dependence on $N$. Throughout this section $|I|=4C_0$. Put
$$
 \eta_0=\frac1{25 a_F|I|k_*},\qquad
 N=\left\lceil64/\eta_0^2\right\rceil+1,\qquad
 A'=\left\lceil32 k_*/\eta_0\right\rceil+1.
$$
These numbers no longer depend on $P$. In particular all preceding majorants using $V=Nk_*^2$ are available.

Use the single instance of [OF] 44943–45074 for all the signed differences. For its selected nonzero difference $e$ use exactly the repetitions and reading schedule of [OF] 50131–50222. The $k_*$ place values have uniform sum since $D=r^{100Bg}$. The words whose shifts are used are balanced because of the independent uniform summand, even with an arbitrary value of $q_v$ at a failed reduction. For $h\ge 2\log 2$ we have $k_*h/2\le G_y\le k_*h$, where $h=L/(100g)$. The tensor isometry for disjoint registers gives the two end pairings' difference divided by $N$ exactly as
$$\frac{k_* PL}{\sqrt{hG_y}}\,\delta_e.$$
The barycentric tree may be chosen with root within $1/P$ of the target flag. This approximation and the control of the mass of good leaves hold for that same map $\Phi$. The norm error in the charge on the good and bad leaves is at most $s/P$ by §3. Orthogonality to the extra register and invariance under gates fixing the full marker are exact.

For each of the two horizontal events $E_\ell$ separately, [OF] 50306–50365, the event of horizontal, active and vertical success has probability at least $f/(4a_F)$ as soon as $P^{-100}\le f/2$ and $P^{-100}\le 1/2$. The arithmetic identity identifies the shift on this event with the substitution $y\gets y+q_u(x)+\ell b\tau_i$. With $u$ fixed the shift is independent of the successful branch. The marker is fixed. All inactive branches have identical zero scores. On the remaining active branches of conditional failure probability at most $P^{-100}$, the cost in $d_1$ is at most $|I|$. Write $b_{\rm shift}L^{-1/8}$ for the bound from §4. By Cauchy–Schwarz and integration over the **same** random threshold for the two masks,
$$
 \mathbb E_{u\mid E_\ell}\mathbb E_t
 \frac{\Delta(\overline{M_{ji}},\overline U_\ell\,\overline{M_0})}{sP}
 \le \frac{ b_{\rm shift}L^{-1/8}+|I|P^{-100}}{10|I|}.
$$
The prefix records $x$, so subtracting $q_u(x)$ recovers the preceding partition in both tests. This checks the shift requirements of [OF] 49743–49749. There is no union bound over words or simultaneous success condition.

Let $b_C$ be a multiplier in (5). Realize the finite tree over the auxiliary length $T$ in [OF] 49039–49063 and 50366–50450, taking depth $P$. After normalization the average height per mask is at most $2b_C P^{-.18/g}+o_T(1)$. Each of the four penalty terms, after averaging over $t$, costs at most $4 b_C P^{-.18/g}+o_T(1)$, since the unrestricted expectation is at most $2C(M)+o_T(1)$, the conditioning factor is at most $2/f$, and $fP=P^{.6}$. Two heights each enter with coefficient four. On bad leaves use the neutral choice, which has zero cost. Choose $T$ so large that the total extra cost for any step is at most $1/P$ and the signal error due to realization is at most $1/P$. Also enforce the distance bound one, possible since the limiting upper bound is $1/P+.1<1$. This uses only a finite number of requirements after fixing $P$, including the finite distribution of joint mask choices. By the slot signal of §3 and the good mass estimate, the average signal is at least
$$
 \frac{.045}{a_F|I|}\sqrt{\frac h{G_y}}-\frac2P\ \ge\ \eta_0
$$
once $P\ge400a_F|I| k_*$. An upper bound for the mean cost in [OF] 49755 on every step is
$$
 \epsilon_P=32 b_C P^{-.18/g}
      +\frac{ b_{\rm shift}L^{-1/8}+|I|P^{-100}}{5|I|}+\frac1P .
$$
Impose $\epsilon_P<\eta_0/(8k_* A')$, for instance by requiring each of its four summands to be below a quarter of that threshold.

Apply the terminal inequality of [OF] 49790 ff., in the form at lines 50454–50487. Since $\tau_2(A')\le\sqrt 3/A'$,
$$
 \frac{k_*PL}{\sqrt{hG_y}}\,\delta_e
 \ge \eta_0-\frac{1+1/P}{\sqrt N}
       -k_*(A'\epsilon_P+2\tau_2(A'))>\frac{\eta_0}2 .
$$
But $\sqrt{hG_y}/L\ge1/(200g)$. The upper bound $|\delta_e|\le P^{-4}$ for that *same* increment now implies $P^3<400gk_*/\eta_0$. Impose the reverse strict inequality. All the requirements in §§1–5 are finite outer threshold conditions, given the opening estimate and the arithmetic data.

# Appendix E. Computing and storing an outer bound

`verify/bound.py` implements the last integer operations in Section 3.3, with the bound represented by the exponent $e$ in $B_i=2^{2^e}$. The geometric preprocessing and the Selmer algorithms in the proof are mathematical algorithms. This short module does not implement those subroutines. In particular, a run with arbitrary numbers in place of certified majorants gives no bound on a specific variety.

## Collecting inputs

Take $g=\dim X\ge1$, $a_F=[F:\mathbb Q]$, and compute the fixed data of the proof, including the geometry and exceptional set. Compute the schedule first. It returns $k=k_*$, $C_0$, $r_0$, $U=25a_F|I|k$, $N=64U^2+1$, $A'=32kU+1$ and $R=32kA'U$. Here $I=[-2C_0,2C_0]$, and $1/U$ is the reserved signal. Use the following positive integer inputs, taking ceilings and maxima with one.

* `s_floor` is a sufficient lower bound on the integer $s$ at the end of Appendix A.2 for the polynomial product argument and exclusion of the exceptional set. It suffices to take $s$ at least the maximum of the lower bounds for $x$ and $Y$ there and $\max S$. The large condition involving $64a_F$ is included separately.
* `p_floor` and `log_floor` are sufficient floors on $P$ and $L=\log P$ for the earlier arithmetic and analytic estimates. Take the maxima of all the required lower bounds in Appendices A.3–A.6, Appendices D.1–D.4 and the elementary requirements in Appendix B, including $k_*L\le\sqrt P$. The packing and initial degree thresholds and the final four-term test have separate entries below. Include $h=L/(100g)\ge2\log 2$ and the choice of upward dyadic probe size $nsL^2\le k_{\rm probe}\le2nsL^2$. No particular slot thickness $s$ is an input here.
* `cost` and `shift` are the multipliers $b_C,b_{\rm shift}$ from Appendix D, inequality (5), and the end of §4. They need only be upper bounds for the fixed data and the stated floors. One may instead increase the floors and use coarser exponents with strict slack as described below.

All three floors refer to inequalities **for every** argument at or above the floor. Testing successive point values of an asymptotic expression would be insufficient. Here are more details on implementing the majorant instructions from the appendices.

1. For each fixed algebraic formula, record the degree bounds, integer denominators, coefficient sums (summed also over equations or chart indices if necessary), lower bounds from unit-ideal identities and positive chart radii of the appendices. For a finite list of such constants take the maximum of integers bounding them above, bounding away from zero by reciprocals only where positivity has been established. For instance the logarithm of the discriminant of a degree-$b$ integral monic polynomial at a fixed embedding with coefficient moduli $\le e^H$ is bounded by $\log((2b)!)+2b(\log b+H)$ from the Sylvester determinant. In the relative discriminant estimate take the normalized sum of this bound. For upper bounds on other determinants use the same Leibniz bound. The fixed polynomials in $l$ for incidence degrees are built from the equations as in Appendix A.4. For $l\ge1$ a polynomial is bounded in modulus by its coefficient sum times the leading power. For a positive leading term of a Hilbert polynomial use half that term once the argument exceeds twice the sum of absolute lower coefficients divided by the leading coefficient.
2. Attach bounds to the inequalities **before** simplifying powers. Positive constants stay as coefficients. Sum and multiply by distributivity, replace maxima by sums and use $\sqrt{x+y}\le\sqrt x+\sqrt y$. Logs of products give sums, and positive logs of a sum of $n$ terms cost at most $\log n$ plus the largest positive log. For lower bounds on $D,d_{\rm F}$ use the dyadic factors in the appendices. Use $\log M\le P^{102}$ for the degree calculation, and the reverse lower bound $2P^{101}$ for surviving multiples. Compare any positive product with $\exp(P)$ or $M$ by taking logarithms first. For a small radius choose a specified rational lower bound, as in Appendix D.1. Thus in the outer comparisons one has finite sums of terms of the form
$$
 c\,P^{a}L^{b}(\log L)^j
$$
with nonnegative rational coefficient bounds and computable rational powers. Factors independent of the outer parameter but fixed only **after** the prime is chosen occur only in errors that vanish in an inner limit. Examples are additive Minkowski terms in scalar clearing divided by $n$, the small rank lost to auxiliary poles as the auxiliary multiple grows, and realization errors with $T$ tending to infinity. Those limits are taken in the proof and are absent from the code.
3. To compare with a target monomial divide by it, apportion its coefficient among the finitely many summands and inspect the first nonzero power of $P,L,\log L$ in that order. A negative first power gives an effective upper threshold. For $P^{-\alpha}$ absorb all positive log factors into an integral power $L^q$ using $\log L\le L$, then use $e^{\alpha L}\ge(\alpha L)^{q+1}/(q+1)!$. For $L^{-\alpha}$ do the same with $\log L$ or power directly when possible. A necessary lower bound $\log L\ge t>0$ is met by $L\ge 2^{2\lceil t\rceil}$. With all powers equal retain the coefficient. In estimating a multiplier, a term with strict slack can be allotted multiplier one by increasing the floors. This is a finite arithmetic recursion on the expressions in the appendices. There is no appeal to a modulus of convergence of a sequence of heights or pressures.
4. For instance, in the coarse cost the three principal powers before absorbing $L^5$ are $.1/g$, $.6-.3/g$ and $.1/g+201-2B$, all strictly below $.6-.18/g$. The costs of returning from full separation have powers at most zero. The ordinary pole term has powers at most $A_*+C-B/2<0$. Hence the multiplier in (5) may even be taken to be one after increasing the floors by rule 3. For the shift, retain equal powers: impose $D_L\le1/L$ in (6) and $P^{-4}\le1/L$, so $D'_L\le52/L$ and $e_L\le (16+4V)L^{-1/4}$ with $V=Nk_*^2$. Then the two square-root contributions in §4 cost at most $2\sqrt{2(2+\sqrt V)(16+4V)}\,L^{-1/8}$. All other terms, including $E_L$, have strict slack. Thus $b_{\rm shift}=100(1+V)^2$ suffices once these other terms, summed, are at most $L^{-1/8}$. This gives specific choices for both final multipliers.

## Last operations

Let $\ell_2(n)=1+\lfloor\log_2 n\rfloor$ for positive integers. Take
$$
 L_0=\max\{\text{log floor},10^{10},\,4\cdot2^{14000000}(r_0+2C_0+2),
                  1000g,r_0,[R(b_{\rm shift}+1)]^8\}.
$$
The opening coefficient is covered because $10^{4200000}<2^{14000000}$ by $10^3<2^{10}$. Let $m$ be the maximum of
$$
 2L_0,\quad \ell_2(\text{P floor}),\quad\ell_2(\text{s floor}),\quad
 105+101\ell_2(64a_F),\quad6g\ell_2(32R(b_C+1)),\quad
 \ell_2(400gkU),\quad\ell_2(R).
$$
Use $s_*=2^m$. Then $2^{s_*^{102}}=2^{2^{102m}}$ and the module returns $e=102m$. For every prime above this bound we obtain $P\ge s_*$ and $L\ge m\log 2\ge L_0$. Also $P>400gkU$, which suffices for both the mean signal and the final cubic comparison. Since $P^{1/(6g)}>32R(b_C+1)$ and $.18>1/6$, we have
$$
 32b_C P^{-.18/g}<1/R,\quad
 b_{\rm shift} L^{-1/8}/(5|I|)<1/R,\quad
 P^{-100}/5<1/R,\quad 1/P<1/R.
$$
Their sum is below $1/(8kA'U)$. Also $2/\sqrt N<1/(4U)$ and $4k/A'<1/(8U)$. Thus the terminal inequality leaves more than $1/(2U)$, as required. The integer $e$ can itself be very large. Computing $2^{2^e}$ and enumerating all primes through it is a finite algorithm in the unbounded memory model.

`verify/endpoint.py` checks these coefficient inequalities and compares exponents by expanding at $g=1+v$. `verify/check_endpoint.py` separately checks polynomial implications over the reals. As a negative control, replacing $.05/g$ by $.125/g$ in the exponent for $d_{\rm F}$ gives $.6-.15/g$ in the coarse height cost, above the proposed envelope. This invalidates that comparison. It need not invalidate every argument with the altered grid.

# Appendix F. Source lines assumed in Hypothesis H

Hypothesis H assumes the statements found at the following lines of `build/main.tex` of [OF] and [OS] at commit `0364b3e06d1c3b91010358658966a9ae79491f15`, as cited in Section 3 and Appendices A–E, including the definitions they use and, for [OF], the correction of 25 December 2026 at line 40449 and the main theorem (finiteness of Ш). Where a range covers a proof, the assumption is the statement proved there. The ranges below 4000 are cited in Appendix A by number alone; they refer to [OF]. This list is extracted mechanically from the text of this paper.

**[OF]** (93 citations): 335–375, 1498–3791, 1612–1637, 1789–1885, 1911–1943, 2041–2092, 2066–2085, 2093–2848, 2849–2993, 2914–2936, 2994–3270, 3092–3110, 3155–3181, 3281–3360, 3422–3571, 3572–3614, 3572–3791, 3756–3788, 4709–4721, 5184–5210, 5211–5307, 5594–5614, 5684–5747, 6178–6247, 10957–11024, 11001–11007, 14672–14699, 14710–14748, 14847–14878, 15507–15554, 33870–33880, 34785–34824, 35438–35472, 35738–35758, 35768–35798, 41594–41631, 42039–42098, 42227–42354, 44442–44793, 44494–44626, 44626–44653, 44709–44761, 44919–44935, 44943–45024, 44943–45074, 45270–45332, 45315–45419, 45365–45381, 45398–45407, 46205–46469, 46239–46290, 46294–46306, 46305–46331, 46337–46354, 46355–46369, 46424–46468, 46469–47354, 46513–46533, 46539–46578, 46757–46791, 46804–46957, 46856–46869, 46959–47006, 47020–47048, 47247–47353, 47261–47275, 47395–47404, 47577–47618, 47705–47888, 47723–47729, 47764–47824, 47825–47888, 47891–47932, 47958–48204, 48239–48260, 48365–48396, 48417–48449, 48455–48517, 48518–48556, 48558–48640, 48665–48714, 48715–48738, 48745–48832, 49039–49063, 49743–49749, 49755, 49790, 50131–50222, 50283–50304, 50306–50365, 50366–50450, 50454–50487, 50537.

**[OS]** (51 citations): 18623–18747, 19672–19742, 19749–20442, 19807–19820, 19807–19864, 19878–19931, 20031–20110, 20120–20173, 20120–20195, 20251–20259, 20251–20324, 20327–20419, 20425–20442, 20534–20563, 20759–20773, 21149–21174, 21149–21593, 21260–21273, 21260–21475, 21334, 21436–21460, 21483–21533, 22718–22743, 22718–22754, 23138–23206, 23214–23228, 23234–23338, 23349–23385, 23387–23512, 23409–23417, 23419–23443, 23444–23480, 23513–23682, 23543–23744, 23634–23732, 23733–23873, 23809–23861, 23885–23903, 23894–23916, 23903–23930, 23912–23923, 23959–24081, 24226–24256, 24516–24532, 24516–24569, 24525–24532, 25066–25069, 25251–25261, 25323–25432, 25334–25418, 25412–25422.

# References

- [AL] L. Alpöge and B. Lawrence, *Conditional algorithmic Mordell*, arXiv:2408.11653v1, 2024. Algorithm 7.6, pp. 22–23.
- [ATG] OpenAI, *Arithmetic tensor geometry*, preprint, 9 December 2026 (repository folder dated 11 December 2026), `github.com/openai/math`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex>. Cited by [OF].
- [ERH] OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, preprint, 11 December 2026, `github.com/openai/math`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex>. Cited by [OF].
- [LMFDB] The LMFDB Collaboration, *Elliptic curve 32.a3*, <https://www.lmfdb.org/EllipticCurve/Q/32/a/3>, accessed 28 December 2026.
- [MAV] J. S. Milne, *Abelian Varieties*, course notes v1.1, <https://www.jmilne.org/math/CourseNotes/AV110.pdf>. Theorem 19.3.
- [MCFT] J. S. Milne, *Class Field Theory*, course notes v4.03, <https://www.jmilne.org/math/CourseNotes/CFTc.pdf>. Chapter VIII, 2.6.
- [OA] OpenAI, *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture*, preprint, 25 December 2026, `github.com/openai/math` at commit `0364b3e06d1c3b91010358658966a9ae79491f15`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L15646>.
- [OB] OpenAI, *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, preprint, 25 December 2026, commit `0364b3e`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex>. Theorem at line 155; line 8017.
- [OF] OpenAI, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*, preprint, 19 December 2026 (corrected 25 December 2026), same commit, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex>.
- [OR] omoriray, *Certified Sha Computation at Arbitrary Rank*, GitHub manuscript, commit `ca94424e`, <https://github.com/OmoriRay/Certified-Sha-Computation-Arbitrary-Rank/blob/ca94424e375fc2565b0b33e3b9825de7284821db/paper/main.tex#L982-L1046>. Unreviewed.
- [OS] OpenAI, *The Riemann hypothesis for elliptic curves over Q and their symmetric powers*, preprint, 19 December 2026, same commit, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex>.
- [OSB] OpenAI, *The strong Birch and Swinnerton-Dyer conjecture for elliptic curves over Q*, preprint, 25 December 2026, commit `0364b3e`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex>. Theorem at line 195; proposition at line 14594.
- [P1] M. K. Pham, *Decidability of Rational Points on Abelian Torsors and Kummer Surfaces, and Terminating Algorithms for Mordell–Weil and Tate–Shafarevich Groups*, Hexagon preprint 2612.04924v1, 20 December 2026, <https://hexagonmath.org/pdf/2612.04924v1>. Lemma 2.2, Proposition 1.7, §§4.1–4.2.
- [P2] M. K. Pham, *All-Rank Goldfeld–Szpiro Bounds, Uniform Regulator Positivity, Vertical Zero Repulsion, Hindry Brauer–Siegel Fluctuations, and Complete Tate–Shafarevich Group Decidability*, Hexagon preprint 2612.09529v1, 27 December 2026, <https://hexagonmath.org/pdf/2612.09529v1>. Theorem 1.5, §6.2.
- [SAC4] OpenAI, *Synthetic arithmetic cohomology IV. L-functions of abelian varieties*, preprint, 25 December 2026, commit `0364b3e`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex>. Lines 836–842.
- [Sh] D. Sherman, *The Cassels–Tate pairing and work of Poonen–Stoll*, notes for the Stanford BSD seminar, lecture 7, 11 November 2015, <https://math.stanford.edu/~conrad/BSDseminar/Notes/L7.pdf>.
- [SimAdelic] OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, preprint, 14 December 2026, `github.com/openai/math`, <https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex>. Cited by [OF].
- [SO] A. Surroca Ortiz, *Conjectural estimates on the Mordell–Weil and Tate–Shafarevich groups of an abelian variety*, arXiv:0801.1054v2, 2020 (v1 2008). Hypothesis 1.1, Proposition 1.2, Theorem 1.4.
- [SZ] A. Silverberg and Yu. G. Zarhin, *Semistable reduction and torsion subgroups of abelian varieties*, Ann. Inst. Fourier 45 (1995), 403–420, doi:10.5802/aif.1459. Theorems 3.3 and 3.5.
