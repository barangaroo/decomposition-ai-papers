---
title: "Explicit numerical bounds for 4-full values of integer polynomials, assuming OpenAI's Lean-checked spectral inequality (computer-assisted)"
subtitle: "Height bounds for $dY = f(x)$ when every prime exponent of $Y$ is at least 4 (or 6), and for coprime $x^2 + D = Y$, with explicit constants and no exponential tower"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "26 December 2026 · Preprint, not peer reviewed"
geometry: margin=0.75in
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,graphicx,xurl,etoolbox,microtype}
  - \setlength{\emergencystretch}{4em}
  - \sloppy
  - \hbadness=10000
  - \AtBeginEnvironment{longtable}{\scriptsize\setlength{\tabcolsep}{2.5pt}\renewcommand{\arraystretch}{1.2}}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \let\origtextunderscore\textunderscore
  - \renewcommand{\textunderscore}{\origtextunderscore\allowbreak}
---

## Abstract

Via OpenAI's unrefereed Lean-checked spectral inequality (`Global Shape.Local`, `openai/math@25d68c07`), we give explicit numerical constants of moderate size, with no exponential tower and uniform in the exponent, in polynomial height bounds for $r_0$-full values of integer polynomials. Let $f \in \mathbb{Z}[x]$ be squarefree of degree $k \ge 2$ with leading coefficient $a_0$, let $d \ne 0$, put $\tilde{d} = a_0^{k-1} d$ and $\Delta_F = a_0^{(k-1)(k-2)}\operatorname{disc}(f)$, and call $Y \ne 0$ $r_0$-full if $v_\ell(Y) \ge r_0$ for every prime $\ell \mid Y$. If $dY = f(x)$ with $x \in \mathbb{Z}$ and $Y$ $4$-full, then either $\log|Y| \le k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|$ ($D_{\mathrm{root}}$ the root diameter of $a_0^{k-1}f(X/a_0)$), or
$$\log|Y| \le C_1(k) + 10.769132\log|\tilde{d}| + 16.153698\log\operatorname{rad}_{<4}(\tilde{d}) + (23.538264 + 21.538264\,k)\log|\Delta_F|$$
with $C_1(2) = 180.76581$, $C_1(3) = 325.81983$, $C_1(4) = 483.26620$ (Theorem 1); for $6$-full $Y$ the coefficients drop to $2.7914812$, $6.9787030$, $7.5829624 + 8.3744436\,k$ with $C_2(2) = 109.89283$ (Theorem 2). For coprime $x^2 + D = Y$ with $D > 0$ and $Y$ $4$-full, $\log Y \le 233.68583 + 37.691962\log\operatorname{rad}_{\mathrm{odd}}(D)$, with no $\log D$ term; for $13$-full $Y$ the bound is $84.744918 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D)$ (Theorem 3). Bounds of the same shape, polynomial in $H(f)$ and $|d|$ and uniform in $r_0$, already follow from OpenAI's December 2026 preprint *The abc conjecture* (unrefereed): its Theorem B covers wider ranges ($r_0 \ge 2$ for $k \ge 3$, $r_0 \ge 3$ for $k = 2$) with constants that are not made effective, and its Theorem A is explicit but has the threshold $\operatorname{tow}_6(10^{15}N)$. Goel's moving-polynomial inequality (hexagon:2612.02916v2, §6.2), conditional on the same December 2026 OpenAI preprints, has the same shape with implicit constants. The Lean statements of Alpöge, Anonymous and Claude (December 2026, verified by Sutherland) include an abc inequality with constant $T_3(12n + 90)$, a triple exponential tower, and an explicit height bound without a tower for $s^N = f(t)$, $f$ squarefree over a number field, for perfect powers only. Writing $s^N = (s^{N/e})^e$, it bounds every exponent $N$ that has a divisor $e$ with $\deg f \in \{ae, ae - 1\}$ for some $a$ with $a(e - 1) \ge 3$, with a bound independent of $N$ (for $\deg f \ge 5$ every even $N$; for $\deg f = 5$ every $N$ divisible by $2$, $3$ or $5$), but it does not reach prime $N > \deg f + 1$, any $N$ when $\deg f = 2$ (no admissible divisor), or $N$ not divisible by $4$ when $\deg f = 3$; its constants are of size $(15(\deg f + 1))^{4\cdot 10^{15}}$ over $\mathbb{Q}$. What this paper adds is explicit constants of moderate size (additive constants between about $85$ and $1600$ in the bounds for $\log|Y|$ when $k \le 10$) in bounds that are uniform in the exponent ($r_0 \ge 4$, sharper for $r_0 \ge 6$; hence every $m \ge 4$ in $d y^m = f(x)$, including the exponents the Lean bound does not reach, such as prime $m > k + 1$ and every $m \ge 4$ when $k = 2$) and that cover $r_0$-full values $Y$ that are not perfect powers. Our results concern integer points over $\mathbb{Q}$ only, and they rest on a different, unrefereed upstream input. The numerical constants are certified in outward-rounded interval arithmetic by three independent scripts; the proofs are on paper and have been checked by AI referees, not by peer review.

*Upstream dependency.* Every height bound below is derived from one theorem of OpenAI's unrefereed `openai/math` release at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`: the cyclic spectral inequality `OAI.NumberTheory.Beal.Cyclic.Global Shape.Local`, obtained as `global_of_spectral @Spectral.inequality localBridge` exactly as in `lean/OAI/NumberTheory/Beal/Main.lean:36`. Only this upstream input is machine-checked. We rebuilt it locally (`lean/GlobalAxioms.lean` in the archive, checked with `lake env lean`, toolchain `leanprover/lean4:v4.34.1`); `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` only (`lean/axioms.log`). We cite the Lean declarations, not theorem numbers of the accompanying papers: OpenAI's scope note (`lean/docs/385.md`) says that the Lean proof of Beal's conjecture differs from the proof in the paper and that the formalization does not cover the main results of the companion papers. Lemmas 1–8 and Theorems 1–3 of this paper are proved on paper only.



## 1. Introduction and prior work

Given a squarefree polynomial $f \in \mathbb{Z}[x]$ of degree $k \ge 2$ and a nonzero integer $d$, we study the superelliptic equation
$$d y^m = f(x) \qquad (x, y \in \mathbb{Z},\; |y| \ge 2,\; m \ge 2)$$
and its generalization to $r_0$-full values
$$d Y = f(x) \qquad (x \in \mathbb{Z},\; Y \in \mathbb{Z}\setminus\{0\},\; v_\ell(Y) \ge r_0 \text{ for all } \ell \mid Y),$$
where $Y$ may be a product of high powers of many distinct primes rather than a single perfect power.

**Classical unconditional results.** As described in the introduction and §2 of Bérczes–Bugeaud–Győry–Mello–Ostafe–Sha `[BBGMOS24]`, Schinzel and Tijdeman `[ST76]` showed, for $f$ of degree at least $2$ without multiple roots, that there is an effectively computable $C$ depending only on $f$ such that $f(x) = y^m$ has no integer solutions with $y \notin \{0, \pm 1\}$ when $m > C$, and Bugeaud `[Bug97]` and Bérczes–Evertse–Győry `[BEG13]` gave explicit bounds for the solutions; all of these use Baker's theory of linear forms in logarithms. `[BBGMOS24]` (read in arXiv:2310.09704v1) gives, over number fields and for $f(x) = b y^m$ in $S$-integers: in Theorem 2.1, completely explicit bounds on $h(x)$ for each fixed $m$ (for squarefree $f$ and $m \ge 3$ this is case (ii)), polynomial in $H(f^*)$ and $N_S(b)$ with exponents growing with $m$; and in Theorem 2.2, $m \le 2C\log C$ with $C$ explicit, polynomial in $H(f)$ and linear in $\log^* N_S(b)$. So explicit unconditional bounds exist for every fixed $m \ge 3$, including $m \in \{4, 5, 6, 7\}$, and the classical bound on $m$ is already logarithmic (up to $\log\log$) in $|d|$. These methods bound $\log|x|$ by a quantity polynomial in $H(f)$; they do not treat $r_0$-full values $Y$ that are not perfect powers. For $x^2 + D = y^n$ with $D > 0$, $\gcd(x, y) = 1$, $n \ge 3$ and every prime factor of $D$ at most $11$, Bennett and Siksek `[BS23]` determine all solutions unconditionally (scope as stated in their abstract; full text not read).

**December 2026 conditional results with the same shape.** OpenAI's preprint *The abc conjecture* `[OAI-abc]` (December 11, 2026, unrefereed; read in `build/main.tex` at commit `25d68c07`) proves two relevant statements.

- *Theorem A (effective abc):* for coprime positive $a + b = c$ and $\varepsilon > 0$, $c \le \max\{\operatorname{tow}_6(10^{15}N), \operatorname{rad}(abc)^{1+\varepsilon}\}$ with $N = 1 + \lceil 1/\varepsilon\rceil$ and $\operatorname{tow}_{j+1}(t) = 2^{\operatorname{tow}_j(t)}$.
- *Theorem B (moving binary forms):* for fixed $d' \ge 1$, $r \ge 3$, $\eta > 0$, every number field $K$ of degree at most $d'$, every squarefree binary form $F$ of degree $r$ over $K$ and every $P \in \mathbb{P}^1(K)$ off its zeros, $(r - 2 - \eta)h(P) \le N_K(F, P) + C_{d', r, \eta}(1 + h(F) + \delta_K)$, where $N_K(F, P)$ counts each prime of $\bar F(\bar P) = 0$ once. The paper states that it does not claim effective error constants in Theorem B.

*Remark 0 (what Theorem B gives here; not used in our proofs).* Apply Theorem B over $\mathbb{Q}$ to the binary form $Z \cdot Z^k f(X/Z)$ of degree $r = k + 1$ (squarefree when $f$ is) at $P = (x : 1)$. If $dY = f(x)$ with $Y$ $r_0$-full, the primes counted divide $dY$, so $N_{\mathbb{Q}}(F, P) \le \log\operatorname{rad}(d) + \frac{1}{r_0}\log|Y|$, and $\log|Y| \le k\log\max(1, |x|) + \log((k+1)H(f))$. This gives $(k - 1 - k/r_0 - \eta)\log|x| \le \log\operatorname{rad}(d) + O_{k, \eta}(1 + \log H(f))$, a bound polynomial in $H(f)$ and $\operatorname{rad}(d)$ for every $r_0 \ge 2$ when $k \ge 3$ and every $r_0 \ge 3$ when $k = 2$, uniform in $r_0$, hence $m \ll 1 + \log H(f) + \log|d|$ for $d y^m = f(x)$, with a constant that is not explicit. As OpenAI notes `[OAI-abc, §1]`, for a fixed squarefree binary form over $\mathbb{Q}$ Granville `[Gra98]` (Theorem 5 and the sentence before it, as cited there) records this consequence of the abc conjecture and attributes it to Elkies and Langevin. We are not aware of explicit constants derived from Theorem A for the present problem; a route through Theorem A starts from a threshold of size $\operatorname{tow}_6(10^{15}N)$.

Goel `[Goe26a]` (hexagon:2612.02916v2, §6.2) proves inequality (6.2), for values of moving binary forms whose prime exponents are at least $l_i$, on $\mathbb{P}^1 \times \prod_i \mathbb{P}^{d_i}$ and states, as a Claim (6.3), that for fixed squarefree forms $(a - \varepsilon)h(x) \le R_c + \Delta + O(Z(k))$ with $a = \sum_i d_i(1 - c_i) - 1 - c_\infty$, $c_i = 1/l_i$, uniformly over forms of fixed degrees with an extra term $O_{d_i, m, \varepsilon}(\sum_i H_i)$, linear in the coefficient heights. Goel `[Goe26r]` (hexagon:2612.02922v2, eq. (1.9)) recalls from `[Goe26a, §6.2]` the moving-polynomial bound $(a - \eta)h(x) \le s(S) + (d + c + \eta)H + \beta\Delta + O_{m, d, \eta}(Z(k))$ for values that are $l$-full outside $S$, with $c = 1/l$ and $l = \infty$ allowed, valid outside a proper closed exceptional subset. Both papers rest on the December 2026 OpenAI comparison preprints (`[Goe26a, §2.1]`: *The abc conjecture*, *Vojta's conjecture and strong Bombieri–Lang*, and *Adelic comparison for tensors and Hodge filtrations*), which are not formalized, and their $O$-constants are not explicit.

**The Lean statements of Alpöge, Anonymous and Claude.** On 7 December 2026 L. Alpöge announced 41 Lean statements; their proofs are by Alpöge, an anonymous collaborator and Claude `[AAC26]`, and Sutherland's page lists them as 14 tarballs received on 12 December 2026. Sutherland's report `[Sut26]` (last updated 16 December 2026) states that all 41 statements are proved in the released Lean projects (Lean v4.34.1 and Mathlib), that every check by several independent kernels and comparison checkers passes, and that every target depends only on Lean's three standard axioms. We read two statement files as text; we did not build or run them. `AbcInequalityRationals.lean` states that for every integer $n \ge 0$ and all coprime positive integers $a, b$ with $a + b = c$,
$$c \le T_3(12n + 90)\operatorname{rad}(abc)^{1 + 1/(n+1)}, \qquad T_0(x) = x,\quad T_{j+1}(x) = 2^{T_j(x)}.$$
`EffectiveMordellSharp.lean` contains the statement `Arithmetic.CurveHeights.Superelliptic`: for integers $N \ge 2$ and $m \ge 1$ with $m = aN$ or $m + 1 = aN$ for some integer $a$ with $a(N - 1) \ge 3$, every number field $K$ of degree $d$, every squarefree $f \in K[X]$ of degree $m$ and all $s, t \in K$ with $s^N = f(t)$,
$$h(t) \le (15(m+1)d)^{2\cdot 10^8 d}\bigl(1 + h_U(f) + \log|\operatorname{disc} K|\bigr) + (15(m+1)d)^{4\cdot 10^{15} d},$$
where $h$ is the absolute logarithmic height and $h_U(f)$ is the sum of the absolute logarithmic heights of the nonzero coefficients of $f$. (The condition on $a$ makes the curve $s^N = f(t)$ of genus $(N - 1)(aN - 2)/2 \ge 2$.) This bound is explicit and has no tower. It differs from ours as follows. (i) It applies to perfect powers $s^N$ only. Call $e \ge 2$ *admissible* for $f$ if $\deg f = ae$ or $\deg f + 1 = ae$ for some integer $a$ with $a(e - 1) \ge 3$ (this is `SuperellipticCondition e (deg f)` in the statement file); every admissible $e$ satisfies $e \le \deg f + 1$. Writing $s^N = (s^{N/e})^e$, the statement bounds $h(t)$ for every exponent $N$ that has an admissible divisor $e$, with a bound independent of $N$. For $\deg f \ge 5$ the exponent $e = 2$ is admissible (with $a = \lceil \deg f/2\rceil \ge 3$), so every even $N$ is covered; for $\deg f = 5$ the admissible $e$ are $2, 3, 5, 6$, so every $N$ divisible by $2$, $3$ or $5$ is covered. An $N$ whose prime factors all exceed $\deg f + 1$ (in particular a prime $N > \deg f + 1$) has no admissible divisor; for $\deg f = 2$ no $e$ is admissible; for $\deg f = 3$ only $e = 4$ is admissible, so only the $N$ divisible by $4$ are covered; for $\deg f = 4$ the admissible $e$ are $4$ and $5$. So over $\mathbb{Q}$ and for perfect powers, the Lean bound is already uniform over the exponents it covers. The uniformity in the exponent of our Corollary 1a adds something only for the exponents $m \ge 4$ with no admissible divisor for $k = \deg f$; these include every prime $m > k + 1$ and, more generally, every $m$ whose prime factors all exceed $k + 1$; every $m \ge 4$ when $k = 2$; every $m \ge 4$ not divisible by $4$ when $k = 3$; every $m \ge 4$ divisible by neither $4$ nor $5$ when $k = 4$. The Lean statement treats no $r_0$-full values that are not perfect powers. (ii) Over $\mathbb{Q}$ its constants are $(15(\deg f + 1))^{2\cdot 10^8}$ and $(15(\deg f + 1))^{4\cdot 10^{15}}$; for $\deg f = 5$ the first is $90^{2\cdot 10^8} > e^{8\cdot 10^8}$. (iii) It bounds all $K$-rational points over every number field $K$; our results concern integer points over $\mathbb{Q}$. Its dependence on $f$ is linear in $h_U(f)$, so, like ours, logarithmic in $H(f)$.

Two December 2026 preprints make the announced abc inequality explicit in other forms. Alderliefste `[Ald26]` (hexagon:2612.00908v1) proves an explicit form of Elkies's radical inequality for algebraic points of curves and applies the announced abc inequalities to effective Mordell and to Vojta's inequality; its Remark 8.11 notes that for $y^2 = x^5 - 1$ over $\mathbb{Q}$ the bound of `Arithmetic.CurveHeights.Superelliptic` is below $2^{2^{58}}$. Liu `[Liu26]` (hexagon:2612.03616v1) writes out a proof of the rational abc inequality above; its Corollary 1.2 gives $c \le C_\varepsilon\operatorname{rad}(abc)^{1+\varepsilon}$ with $C_\varepsilon = T_3(12\lceil 1/\varepsilon\rceil + 78)$, a triple tower. A route to our problem through these abc inequalities starts from constants of this size.

So the shape of our bounds (polynomial in $H(f)$, $|d|$ and $|\Delta_F|$, uniform in $r_0$, logarithmic in $m$) is not new; it holds conditionally on the December 2026 preprints in wider ranges, and explicit bounds without a tower for superelliptic curves of genus at least two follow from `Arithmetic.CurveHeights.Superelliptic`. **What this paper adds is explicit constants of moderate size (additive constants between about $85$ and $1600$ for $k \le 10$, instead of towers or $(15(\deg f + 1)d)^{4\cdot 10^{15} d}$) in bounds that are uniform in the exponent ($r_0 \ge 4$ on the square cover, sharper for $r_0 \ge 6$ on the hexagonal cover; for perfect powers this is new only for the exponents described in (i) above, such as prime $m > k + 1$) and that cover $r_0$-full values $Y$ that are not perfect powers, derived from one Lean-checked upstream inequality.** Our dependence on $H(f)$ is logarithmic (through $\log|\Delta_F|$ and $\log D_{\mathrm{root}}$), as in Theorem B and the Lean bound, whereas the Baker-method bounds above are polynomial in $H(f)$. Table 1 places these results against the known ones.

**Lebesgue–Nagell equations.** Two December 2026 preprints give explicit spectral bounds for $x^2 + D = y^p$; Figure 1 draws them next to Theorem 3, and Table 1 lists all comparisons.

- Pham `[Pha26r, Cor. 4.1(ii)]` (hexagon:2612.02660v1), assuming Theorem 3.5 (with Lemmas 15.8–15.12) of OpenAI's preprint on the Erdős–Mollin–Walsh conjecture `[OAI-EMW]` as stated in `[Pha26r]` (OpenAI's scope note says the Lean formalization does not cover the main results of that preprint), proves for $\gcd(x, y) = 1$ and integers $p \ge 8$, for both signs of $D_0$: $|y|^p \le \max(10^{20}|D_0|^2, \exp(6093 + 912\log\operatorname{rad}_{>3}(D_0)))$. For $D > 0$ and $r_0 = 8$, our Theorem 3 gives $\log Y \le 105.03052 + 14.382399\log\operatorname{rad}_{>3}(D)$ for every $8$-full $Y$ (so for $Y = y^p$, $p \ge 8$), from a different upstream input (the Lean `Global Shape.Local` instead of `[OAI-EMW, Thm. 3.5]`). We state no $\operatorname{rad}_{>3}$ constant for $D < 0$, so the comparison is for $D > 0$ only.
- Goel `[Goe26p, Thm. 1.4]` (hexagon:2612.02411v2) proves $p\log y < 21.44\log|A| + 160$ for $x^2 = y^p + A$, $A \ne 0$, prime $p \ge 13$, $x \ge 1$, $y \ge 2$, with **no coprimality hypothesis** and $A$ of either sign; it adapts the cyclic spectral method of `[OAI-EMW, §15]` (as stated in `[Goe26p]`). With $D = -A$: on **coprime** solutions ($\gcd(x, D) = 1$), our $r_0 = 13$ bounds, $\log Y \le 84.744918 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D)$ for $D > 0$ and $\log|Y| \le \max(\log|D|, 86.845413 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D))$ for $D < 0$, are smaller than Goel's for every $D$ and both signs. Without coprimality, our bound for $x^2 + D = Y$ is Corollary 3b and Theorem 2 with $f = x^2 + D$, $\Delta_f = -4D$; at $r_0 = 13$ it reads $\log|Y| \le 98.108298 + 21.901034\log|4D|$, whose slope $21.901034$ exceeds Goel's $21.44$, so it is weaker than Goel's bound once $\log|D| > 68.40$ (and at $r_0 = 6$, $109.89283 + 24.331850\log|4D|$ is weaker once $|D| \ge 288$).

A third preprint uses the same kind of cover for other equations. Pham `[Pha26c]` (hexagon:2612.03207v2), also assuming `[OAI-EMW, Thm. 3.5]` with its Lemmas 2.7 and 15.8–15.12, classifies the cyclotomic Kummer covers that this inequality admits and shows that a hexagonal cover over $\mathbb{Q}$ ($N = 3$, $K = \mathbb{Q}(\zeta_6)$), analogous to our `H6`, minimizes the root degree for multiplicities $m \ge 5$. From it Pham obtains explicit bounds for Fermat–Catalan equations (every coprime positive solution of $x^p + y^q = z^r$ with $p, q \ge 4$, $r \ge 5$ has $z^r < 10^{249}$, Cor. 6.2) and effective finiteness, with no numerical constant stated, for coprime $x^r + D_0 = y^p$ with $x, y \ge 2$, $r \ge 5$, $p \ge 3$ (Cor. 6.3(i)). These results concern two-term relations $A \pm D = B$ and rest on `[OAI-EMW, Thm. 3.5]`, which is not formalized; our Theorems 1 and 2 treat values of a general squarefree $f$ of degree $k$, and our upstream input is the Lean-checked `Global Shape.Local`.

For $x^2 - 2 = y^p$, Lombardo `[Lom26]` proves unconditionally that $(\pm 1, -1)$ are the only solutions for every odd prime $p$, completing Katz–Pratt `[KP26]` ($p \le 13$, $p > 911$, and $y > 10^{1000}$ for any other solution); Pham `[Pha26r, Cor. 4.1(i)]` obtains the same conditionally. Our Proposition 4 is only a calibration of the method on this equation.

**Dated prior-work search.** We found no earlier explicit, tower-free numerical constants for polynomial bounds on $r_0$-full values $dY = f(x)$ ($\deg f = k \ge 2$, $r_0 \ge 4$), on $d y^m = f(x)$ with $m \ge 4$ uniform in $m$, or on coprime $x^2 + D = Y$ with $Y$ $4$-full. We searched arXiv, OpenAlex, Semantic Scholar, Crossref, TheoremSearch, zbMATH, Zenodo, DataCite, Palomar, Hexagon (listing through hexagon:2612.08158), and GitHub code, issues and pull requests on 2026-12-26 (summary in `PRIOR_WORK_SWEEP_2026-12-26.md` in the archive). This is not a claim of priority. The Lean statements of Alpöge, Anonymous and Claude and the preprints of Alderliefste, Liu and Pham (hexagon:2612.03207v2) discussed above were read at source on 26 December 2026.

| Lemma or result | Proved in | Uses |
| :--- | :--- | :--- |
| Lemma 1 (monic reduction, root bounds) | §4.1 | — |
| Lemmas 2–4 ($\ell$-adic jet losses) | §4.2 | Lemma 1; upstream jet lemmas `Jets/*.lean` |
| Lemma 5 (active sign pair) | §4.3 | Lemma 4; `JBound.peel_one` |
| Lemma 6 ($c \ge 2$ activation) | §4.3 | interval certificates of $h_2 > 0$ |
| Lemma 7 (archimedean bound, (H1)–(H9)) | §4.4 | Lemma 1 |
| Theorems 1, 2; Corollaries 1a, 2a | §4.5 | Lemmas 1–7; `Global Shape.Local` |
| Theorem 3; Corollary 3b | §4.6 | Lemmas 2–7; `Global Shape.Local` |
| Lemma 8; Proposition 4 (calibration) | §4.7 | Theorem 3 method; finite elimination scripts |

**Proof map.** Which lemma feeds which result. The single external input is the upstream Lean-checked inequality `Global Shape.Local`.

| Source | Setting | Dependency | Bound or statement |
| :--- | :--- | :--- | :--- |
| `[ST76]`, `[Bug97]`, `[BEG13]` (as described in `[BBGMOS24]`), `[BBGMOS24, Thms. 2.1, 2.2]` | $f(x) = b y^m$ over number fields, $S$-integers | unconditional (Baker's method) | explicit $h(x)$ bounds for each fixed $m$, polynomial in $H(f^*)$, $N_S(b)$; $m \le 2C\log C$ with $C$ polynomial in $H(f)$; no $r_0$-full $Y$ |
| `[BS23]` | $x^2 + D = y^n$, $D > 0$, primes of $D$ at most $11$, coprime | unconditional | all solutions determined |
| `[OAI-abc, Thm. A]` | coprime $a + b = c$ | unrefereed, not formalized | $c \le \max\{\operatorname{tow}_6(10^{15}N), \operatorname{rad}(abc)^{1+\varepsilon}\}$, explicit |
| `[OAI-abc, Thm. B]` (via Remark 0) | $r_0$-full $dY = f(x)$, $r_0 \ge 2$ ($k \ge 3$), $r_0 \ge 3$ ($k = 2$) | unrefereed, not formalized | polynomial in $H(f)$, $\operatorname{rad}(d)$, uniform in $r_0$; constants not effective |
| `[AAC26]` `AbcInequalityRationals`; `[Liu26, Cor. 1.2]` | coprime $a + b = c$ | Lean-checked (report `[Sut26]`); `[Liu26]` unrefereed | $c \le T_3(12n + 90)\operatorname{rad}(abc)^{1 + 1/(n+1)}$, $n \ge 0$; $C_\varepsilon = T_3(12\lceil 1/\varepsilon\rceil + 78)$, explicit, triple tower |
| `[AAC26]` `Arithmetic.CurveHeights.Superelliptic` | $s^N = f(t)$ over a number field $K$ of degree $d$, $f$ squarefree, $\deg f \in \{aN, aN - 1\}$, $a(N - 1) \ge 3$ (genus $\ge 2$); perfect powers only; via $s^N = (s^{N/e})^e$ every $N$ with such a divisor $e$ (every even $N$ if $\deg f \ge 5$), uniformly in $N$; no prime $N > \deg f + 1$, no $N$ if $\deg f = 2$ | Lean-checked (report `[Sut26]`) | $h(t) \le (15(\deg f + 1)d)^{2\cdot 10^8 d}(1 + h_U(f) + \log\lvert\operatorname{disc} K\rvert) + (15(\deg f + 1)d)^{4\cdot 10^{15} d}$, explicit, no tower |
| `[Goe26a, (6.3)]`, `[Goe26r, (1.9)]` | $l$-full values of fixed / moving polynomials, all $l \ge 2$ and $l = \infty$ | December 2026 OpenAI preprints (unformalized) | $(a - \eta)h(x) \le s(S) + (d + 1/l + \eta)H + \beta\Delta + O(Z(k))$, linear in $H$; constants not explicit |
| `[Pha26r, Cor. 4.1(ii)]` | coprime $x^2 + D_0 = y^p$, integer $p \ge 8$, both signs | `[OAI-EMW, Thm. 3.5]` (unformalized) | $\lvert y\rvert^p \le \max(10^{20}\lvert D_0\rvert^2, \exp(6093 + 912\log\operatorname{rad}_{>3}(D_0)))$ |
| `[Goe26p, Thm. 1.4]` | $x^2 = y^p + A$, prime $p \ge 13$, no coprimality | adapts `[OAI-EMW, §15]` (unformalized) | $p\log y < 160 + 21.44\log\lvert A\rvert$ |
| `[Pha26c, Cors. 6.2, 6.3]` | coprime $x^p + y^q = z^r$, $p, q \ge 4$, $r \ge 5$; coprime $x^r + D_0 = y^p$, $x, y \ge 2$, $r \ge 5$, $p \ge 3$ | `[OAI-EMW, Thm. 3.5]` (unformalized) | $z^r < 10^{249}$; effective finiteness, no numerical constant |
| `[Lom26]`, `[KP26]` | $x^2 - 2 = y^p$ | unconditional | only $(\pm 1, -1)$, every odd prime $p$ |
| **This paper, Thm. 1 / Cor. 1a** | $dY = f(x)$, $r_0 \ge 4$ (non-powers included); $d y^m = f(x)$, every $m \ge 4$; integer $x$ | Lean-checked `Global Shape.Local` (unrefereed); proofs here on paper | $C_1(k) + 10.769132\log\lvert\tilde{d}\rvert + 16.153698\log\operatorname{rad}_{<4}(\tilde{d}) + (23.538264 + 21.538264k)\log\lvert\Delta_F\rvert$, $C_1(2) = 180.76581$ |
| **This paper, Thm. 2 / Cor. 2a** | $dY = f(x)$, $r_0 \ge 6$; $d y^m = f(x)$, every $m \ge 6$; integer $x$ | same | $C_2(k) + 2.7914812\log\lvert\tilde{d}\rvert + 6.9787030\log\operatorname{rad}_{<6}(\tilde{d}) + (7.5829624 + 8.3744436k)\log\lvert\Delta_F\rvert$, $C_2(2) = 109.89283$ |
| **This paper, Thm. 3** | coprime $x^2 + D = Y$, $r_0 \ge 4$ / $6$ | same | $D > 0$: $233.68583 + 37.691962\log\operatorname{rad}_{\mathrm{odd}}(D)$ ($r_0 = 4$); $105.03052 + 14.382399\log\operatorname{rad}_{>3}(D)$ ($r_0 = 8$); $84.744918 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D)$ ($r_0 = 13$) |

**Table 1.** This paper against known results. Values for this paper are copied from `q4_optimization_data.json` (outward-rounded); prior bounds are copied from the cited sources, read at the versions given. Only the upstream input of this paper is machine-checked.

![Upper bounds on $\log Y$ for coprime $x^2 + D = Y$ with $D > 0$, against $\log\operatorname{rad}(D)$, for $D$ squarefree and coprime to $6$ (so $\operatorname{rad}_{\mathrm{odd}}(D) = \operatorname{rad}_{>3}(D) = D$). Computed: straight lines drawn from the constants of Theorem 3 (Table 3, outward-rounded) and from the bounds stated by Goel [Goe26p, Thm. 1.4] and Pham [Pha26r, Cor. 4.1(ii)]; log scale on the vertical axis. Goel's bound needs prime exponents $p \ge 13$ but no coprimality; Pham's needs $p \ge 8$; our $r_0 = 4$ line covers every $4$-full $Y$. Script: `paper/figures/make_figures.py`.](figures/fig1_lebesgue_nagell_bounds.pdf){width=88%}


## 2. Preliminaries and the Upstream Lean Interface

### 2.1 Notation

For an integer $n \in \mathbb{Z}\setminus\{0\}$ and prime $\ell$, let $v_\ell(n) \in \mathbb{Z}_{\ge 0}$ be the $\ell$-adic valuation of $n$. For an integer $r_0 \ge 1$, we say $Y \in \mathbb{Z}\setminus\{0\}$ is **$r_0$-full** if $v_\ell(Y) \ge r_0$ for every prime $\ell \mid Y$ (note that $Y = \pm 1$ is vacuously $r_0$-full for every $r_0 \ge 1$). For any integer $B \ge 2$, define the **$B$-truncated radical**, **odd radical**, and **$>3$-radical** by
$$\operatorname{rad}_{<B}(n) := \prod_{\substack{\ell \mid n \\ 1 \le v_\ell(n) < B}} \ell, \qquad \operatorname{rad}_{\mathrm{odd}}(n) := \prod_{\substack{\ell \mid n \\ \ell \ge 3}} \ell, \qquad \operatorname{rad}_{>3}(n) := \prod_{\substack{\ell \mid n \\ \ell \ge 5}} \ell,$$
with empty products equal to $1$.

For $f(x) = a_0 x^k + a_1 x^{k-1} + \dots + a_k \in \mathbb{Z}[x]$ of degree $k \ge 2$ with $a_0 \neq 0$ and discriminant $\Delta_f := \operatorname{disc}(f) \neq 0$, define its naive height $H(f) := \max_{0 \le j \le k} |a_j|$, its monic rescaling
$$F(X) := a_0^{k-1} f(X/a_0) = X^k + a_1 X^{k-1} + a_2 a_0 X^{k-2} + \dots + a_k a_0^{k-1} \in \mathbb{Z}[X],$$
and let $\beta_1, \dots, \beta_k \in \overline{\mathbb{Q}}$ denote the $k$ distinct algebraic-integer roots of $F$. Define
$$\Delta_F := \operatorname{disc}(F) = \prod_{1 \le i < j \le k} (\beta_i - \beta_j)^2 = a_0^{(k-1)(k-2)}\Delta_f \in \mathbb{Z}\setminus\{0\},$$
$$B_F := \max_{1 \le i \le k} |\beta_i|, \qquad D_{\mathrm{root}}(F) := \max_{1 \le i, j \le k} |\beta_i - \beta_j| \le 2 B_F.$$
Here $|\cdot|$ denotes the standard complex absolute value after fixing an embedding $\overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$; because any $\sigma \in \operatorname{Aut}(\overline{\mathbb{Q}})$ permutes $\{\beta_1, \dots, \beta_k\}$ and fixes $\mathbb{Z}$, the quantities $B_F$, $D_{\mathrm{root}}(F)$, and $d_{\min}(X) := \min_{1 \le i \le k} |X - \beta_i|$ ($X \in \mathbb{Z}$) are independent of the choice of complex embedding $\sigma : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$.

### 2.2 The Lean-Checked Cyclic Spectral Inequality (`Global Shape.Local`)

We rely on a single upstream theorem from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (`[OAI-Beal26]`): combining `Cyclic.global_of_spectral` (`OAI/NumberTheory/Beal/Cyclic/Bridge.lean:35`), `Spectral.inequality` (`SpectralBound/Inequality.lean:21`), and `localBridge` (`Cyclic/LocalEstimate.lean:88`) gives `Global Shape.Local` (`Cyclic/Global.lean:38–60`). We record its exact definitions and all nine hypotheses verbatim.

1. **Shapes (`Cyclic/Cover.lean:14–45`, `Cyclic/Local.lean:15–37`).** A shape $s \in \{\text{square}, \text{hex}\}$ has parameters:
   - For $s = \text{square}$ (used in `Q4`): $s.n = 2$, $s.\mathrm{Root}(w) \iff w^2 + 1 = 0$, $s.\delta = \log 2$, $s.\mathrm{weightLog}(\mathrm{true}) = 0$, $s.\mathrm{weightLog}(\mathrm{false}) = \frac{1}{2}\log 2$. For a prime $\ell$, $s.\mathrm{wild}(\ell) = \mathbf{1}_{\ell = 2}$, $s.\mathrm{vd}(\ell) = \mathbf{1}_{\ell = 2}$, $s.\mathrm{vf}(\ell, \mathrm{true}) = \mathbf{1}_{\ell = 2}$, $s.\mathrm{vf}(\ell, \mathrm{false}) = \frac{1}{2}\mathbf{1}_{\ell = 2}$.
   - For $s = \text{hex}$ (used in `H6`): $s.n = 3$, $s.\mathrm{Root}(w) \iff w^2 + w + 1 = 0$, $s.\delta = \frac{1}{2}\log 3$, $s.\mathrm{weightLog}(\mathrm{true}) = \frac{1}{4}\log(4/3)$, $s.\mathrm{weightLog}(\mathrm{false}) = \frac{1}{4}\log 12$. For a prime $\ell$, $s.\mathrm{wild}(\ell) = \mathbf{1}_{\ell = 3}$, $s.\mathrm{vd}(\ell) = \frac{1}{2}\mathbf{1}_{\ell = 3}$, $s.\mathrm{vf}(\ell, \mathrm{true}) = \frac{1}{2}\mathbf{1}_{\ell = 3}$, $s.\mathrm{vf}(\ell, \mathrm{false}) = 0$.
   - For both shapes, $\varepsilon(\mathrm{true}) = 1$, $\varepsilon(\mathrm{false}) = -1$,
     $$s.\mathrm{depth}(\ell, \mathrm{short}, m) := m - s.\mathrm{wild}(\ell) + s.\mathrm{vd}(\ell) - 2\,s.\mathrm{vf}(\ell, \mathrm{short}),$$
     $$\mathrm{score}(q, \sigma, c, d) := \frac{2\bigl(e^{-\sigma/2}\sqrt{q}\sqrt{d(2c - d)} - c\bigr)}{q - 1},$$
     $$\mathrm{budget}(q) := 2\log q + 2\left(\frac{q}{q-1}\log q - \log(q-1)\right) - 4.83.$$

2. **Jets (`Jets.lean:15–37`, `Jets/Algebra.lean`, `Jets/Cast.lean`, `Jets/Peel.lean`).** For a prime $\ell$ and its algebraic closure $\overline{\mathbb{Q}}_\ell$ inside $\mathbb{C}_\ell$ with normalized absolute value $\|\ell\|_\ell = \ell^{-1}$ and valuation $v_\ell(x) = -\log\|x\|_\ell / \log \ell$:
   - A **jet** $j \in \mathrm{Jet}_\ell$ is a map $j.D : \overline{\mathbb{Q}}_\ell \to \mathbb{C}_\ell$ satisfying $\|j.D(x + y) - j.D(x) - j.D(y)\|_\ell \le \max(\|x\|_\ell, \|y\|_\ell)$ and $\|j.D(xy) - x\,j.D(y) - y\,j.D(x)\|_\ell \le \|x\|_\ell\|y\|_\ell$.
   - $\mathrm{VBound}_\ell(x, c)$ means $\|x\|_\ell \le \ell^{-c}$; $\mathrm{VExact}_\ell(x, c)$ means $\|x\|_\ell = \ell^{-c}$.
   - $\mathrm{JBound}_\ell(x, c, d)$ means $\mathrm{VBound}_\ell(x, c)$ and $\forall j \in \mathrm{Jet}_\ell,\; \mathrm{VBound}_\ell(j.D(x), d)$.
   - $\mathrm{JExact}_\ell(x, c, d)$ means $\mathrm{VExact}_\ell(x, c)$ and $\forall j \in \mathrm{Jet}_\ell,\; \mathrm{VBound}_\ell(j.D(x), d)$.
   - For $a, b \in \overline{\mathbb{Q}}_\ell$, $s.\mathrm{padMin}(a, b) := \frac{2}{s.n}\min(v_\ell(a), v_\ell(b))$ (`Cyclic/Global.lean:35–36`).

3. **Local predicate (`Cyclic/Local.lean:40–55`).** $\texttt{Shape.Local}\ s\ \ell\ q\ x\ \mathrm{gain}$ holds if any one of the following three constructors holds:
   - **(`.inactive`)** $\exists m, D \in \mathbb{R}$ with $D \ge 0$, $\mathrm{JExact}_\ell(x, m, m - D)$, and
     $$\mathrm{gain} \le \min\bigl(-s.\mathrm{vd}(\ell),\; s.\mathrm{vd}(\ell) - s.\mathrm{wild}(\ell) - D + |m|/s.n\bigr).$$
   - **(`.active`)** $\exists\,\mathrm{short} \in \{\mathrm{true}, \mathrm{false}\}$, $m, c, d \in \mathbb{R}$ with $\mathrm{JBound}_\ell(x - \varepsilon(\mathrm{short}), m, m - 1)$, $s.\mathrm{vd}(\ell) < m - s.\mathrm{wild}(\ell)$, $0 \le d \le c$, $c \le s.\mathrm{depth}(\ell, \mathrm{short}, m)$, $d \le s.\mathrm{depth}(\ell, \mathrm{short}, m) - 1$, and
     $$\mathrm{gain} \le 2\,s.\mathrm{vf}(\ell, \mathrm{short}) + \mathrm{score}\bigl(q, s.\mathrm{weightLog}(\mathrm{short}), c, d\bigr).$$
   - **(`.light`)** $\exists\,\mathrm{short} \in \{\mathrm{true}, \mathrm{false}\}$, $m \in \mathbb{R}$ with $\mathrm{JBound}_\ell(x - \varepsilon(\mathrm{short}), m, m - 1)$, $s.\mathrm{vd}(\ell) < m - s.\mathrm{wild}(\ell)$, and
     $$\mathrm{gain} \le 2\,s.\mathrm{vf}(\ell, \mathrm{short}) + \min\bigl(0,\; s.\mathrm{depth}(\ell, \mathrm{short}, m) - 1\bigr).$$

4. **Global Theorem (`Global Shape.Local`, `Cyclic/Global.lean:38–60`).** Given $s \in \{\text{square}, \text{hex}\}$, $w \in \overline{\mathbb{Q}}$, a finite set $R \subset \overline{\mathbb{Q}}$, a nonempty finite index set $\iota$, maps $a, b : \iota \to \overline{\mathbb{Q}}$, reals $q > 1$ and $A \in \mathbb{R}$, and finitely supported functions $g, \mathrm{cap} : \{\text{primes}\} \to \mathbb{R}$ satisfying:
   - **(H1)** $s.\mathrm{Root}(w)$;
   - **(H2)** `inverseStable w R`: for all $t \in R$ and $\sigma \in \operatorname{Aut}(\overline{\mathbb{Q}})$, ($\sigma(w) = w \implies \sigma(t) \in R$) and ($\sigma(w) \neq w \implies (\sigma(t))^{-1} \in R$);
   - **(H3)** for all $t \in R$, $t \neq 0$, $t \neq 1$, and $t \neq -1$;
   - **(H4)** for all $i \in \iota$, $a_i / b_i \in R$;
   - **(H5)** $1 < q$;
   - **(H6)** $g$ and $\mathrm{cap}$ have finite support;
   - **(H7)** for all $i \in \iota$ and all embeddings $\sigma : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$, $\log\bigl(\|\sigma(a_i)\|^{2/s.n} + \|\sigma(b_i)\|^{2/s.n}\bigr) \le A$;
   - **(H8)** for every prime $\ell$ and every embedding $\sigma : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}}_\ell$, there exists $d : \iota \to \mathbb{R}$ such that for all $i \in \iota$, $\texttt{Shape.Local}\ s\ \ell\ q\ (\sigma(a_i)/\sigma(b_i))\ (d_i)$ and $s.\mathrm{padMin}(\sigma(a_i), \sigma(b_i)) \le \mathrm{cap}(\ell)$, and
     $$|\iota|\cdot g(\ell) \le \sum_{i \in \iota} \bigl(d_i + s.\mathrm{padMin}(\sigma(a_i), \sigma(b_i))\bigr);$$
   - **(H9)** $9 + \sum_\ell \mathrm{cap}(\ell)\log \ell \le A$;

   then
   $$\sum_{\ell} g(\ell)\log \ell \le A + s.\delta + \max\!\left(0,\; \log\!\left(\frac{s.n \cdot |R|}{2}\right) + \mathrm{budget}(q)\right).$$

For each shape $s$ and integer $r_0 \ge 2$, define the **effective rate** (in $2 h(P)$ units) at parameter $q > 1$ by
$$r_{r_0}^{(s)}(q) := \frac{1}{4}\left(\mathrm{score}\!\left(q, s.\mathrm{weightLog}(\mathrm{true}), 1, 1 - \frac{1}{r_0}\right) + \mathrm{score}\!\left(q, s.\mathrm{weightLog}(\mathrm{false}), 1, 1 - \frac{1}{r_0}\right)\right).$$
Note that for $s = \text{square}$ (`Q4`), $r_{r_0}^{(\mathrm{sq})}(q) > 1/4$ for all $r_0 \ge 4$ (for suitable $q > 1$), whereas the net rate including the inactive-pair penalty at $r_0 \le 3$ stays strictly below $1/4$ for all $q > 1$; for $s = \text{hex}$ (`H6`), $r_{r_0}^{(\mathrm{hex})}(q) > 1/6$ with zero inactive-pair penalty at good primes for all $r_0 \ge 6$.


## 3. Main Results

All theorems below assume OpenAI's Lean-checked, unrefereed `Global Shape.Local` (`openai/math@25d68c07`, Section 2.2); their proofs (Section 4) are on paper. Every numerical lower bound in Tables 2a–4 satisfies $\mathrm{printed} \le \mathrm{iv.a}$ and every upper bound satisfies $\mathrm{printed} \ge \mathrm{iv.b}$ in 60-digit `mpmath.iv` arithmetic (`verifier_exact.py`).

**Theorem 1 (Tower-free explicit polynomial bound for $r_0$-full polynomial values, `Q4`, $r_0 \ge 4$).**
Let $f(x) = a_0 x^k + \dots + a_k \in \mathbb{Z}[x]$ be a squarefree polynomial of degree $k \ge 2$ ($a_0 \neq 0$, $\Delta_f \neq 0$), let $d \in \mathbb{Z}\setminus\{0\}$, and let $r_0 \ge 4$ be an integer. Set $F(X) = a_0^{k-1} f(X/a_0)$, $\tilde{d} = a_0^{k-1} d$, $\Delta_F = a_0^{(k-1)(k-2)}\Delta_f$, and $D_{\mathrm{root}} = D_{\mathrm{root}}(F) < 2(|a_0| + H(f)) \le 4 H(f)$. Let $q > 1$ be any parameter satisfying $r_{r_0}^{(\mathrm{sq})}(q) > 1/4$, $2^{-1/4}\sqrt{q} > 1$, and
$$h_2^{(\mathrm{sq})}(q, r_0) := \mathrm{score}(q, 0, 2, 1) + \mathrm{score}\bigl(q, \tfrac{1}{2}\log 2, 2, 1\bigr) - 4\,r_{r_0}^{(\mathrm{sq})}(q) > 0,$$
and set $\mu := r_{r_0}^{(\mathrm{sq})}(q) - \frac{1}{4} > 0$. Then for every $x \in \mathbb{Z}$ and every $r_0$-full integer $Y \in \mathbb{Z}\setminus\{0\}$ with $d Y = f(x)$,
$$\log|Y| \le \max\Bigl(k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|,\; U_1(k, r_0; \tilde{d}, \Delta_F)\Bigr),$$
where
$$U_1(k, r_0; \tilde{d}, \Delta_F) := C_1(k, r_0) + \frac{1}{4\mu}\log|\tilde{d}| + \frac{3}{8\mu}\log\operatorname{rad}_{<4}(\tilde{d}) + \left(\frac{2\,r_{r_0}^{(\mathrm{sq})}(q)}{\mu} + \frac{k}{2\mu}\right)\log|\Delta_F|,$$
with
$$C_1(k, r_0) := \frac{k}{2\mu}\left[\log 2 + \max\bigl(0, \log(4k(k-1)) + \mathrm{budget}(q)\bigr) + \left(\frac{8\,r_{r_0}^{(\mathrm{sq})}(q)}{k} + 2\right)\log 2 + \log\bigl(\sqrt{1.001} + \sqrt{0.001}\bigr)\right].$$
Furthermore, $|x| \le \bigl(B_F + |\tilde{d} Y|^{1/k}\bigr) / |a_0|$ with $B_F < |a_0| + H(f)$. In particular, for all $r_0 \ge 4$ (taking $q = 133/50$):
$$U_1(k, 4; \tilde{d}, \Delta_F) \le C_1(k, 4) + 10.769132\log|\tilde{d}| + 16.153698\log\operatorname{rad}_{<4}(\tilde{d}) + (23.538264 + 21.538264\,k)\log|\Delta_F|.$$
Explicit certified values for $r_0 \in \{4, 5, 6, 7, 10\}$ and $k \in \{2, 3, 4, 5, 6, 10\}$ are given in Table 2b and `q4_optimization_data.json`.

**Corollary 1a (Uniform superelliptic height and logarithmic exponent bound, `Q4`, $m \ge 4$).**
Let $f$, $d$, $F$, $\tilde{d}$, $\Delta_F$ and $D_{\mathrm{root}}$ be as in Theorem 1. For an integer $m_0 \ge 4$, let $q > 1$ be any parameter satisfying the hypotheses of Theorem 1 with $r_0 = m_0$, and let $U_1(k, m_0; \tilde{d}, \Delta_F)$ be defined with this $q$. Then every integer solution $(x, y, m)$ of $d y^m = f(x)$ with $|y| \ge 2$ and $m \ge m_0$ satisfies both
$$m\log|y| \le \max\Bigl(k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|,\; U_1(k, m_0; \tilde{d}, \Delta_F)\Bigr)$$
and
$$m \le \frac{1}{\log 2}\max\Bigl(k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|,\; U_1(k, m_0; \tilde{d}, \Delta_F)\Bigr)$$
together with $|x| \le \bigl(|a_0| + H(f) + |\tilde{d}|^{1/k}|y|^{m/k}\bigr)/|a_0|$. Certified values of $q$, and hence numerical constants, are given only for $m_0 \in \{4, 5, 6, 7, 10\}$ (Tables 2a and 2b; Table 3 tabulates $r_0 \in \{8, 13\}$ only for the Lebesgue–Nagell bounds of Theorem 3, not constants $U_1$ for this corollary). The row $m_0 = 4$ ($q = 133/50$) gives one bound valid for all $m \ge 4$ at once.

**Theorem 2 (Tower-free explicit polynomial bound with smaller exponents, `H6`, $r_0 \ge 6$).**
Under the hypotheses of Theorem 1 with $r_0 \ge 6$, let $q > 1$ satisfy $r_{r_0}^{(\mathrm{hex})}(q) > 1/6$, $12^{-1/8}\sqrt{q} > 1$, and
$$h_2^{(\mathrm{hex})}(q, r_0) := \mathrm{score}\bigl(q, \tfrac{1}{4}\log\tfrac{4}{3}, 2, 1\bigr) + \mathrm{score}\bigl(q, \tfrac{1}{4}\log 12, 2, 1\bigr) - 4\,r_{r_0}^{(\mathrm{hex})}(q) > 0,$$
and set $\nu := r_{r_0}^{(\mathrm{hex})}(q) - \frac{1}{6} > 0$. Then every $x \in \mathbb{Z}$ and every $r_0$-full $Y \in \mathbb{Z}\setminus\{0\}$ with $d Y = f(x)$ satisfy
$$\log|Y| \le \max\Bigl(k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|,\; U_2(k, r_0; \tilde{d}, \Delta_F)\Bigr),$$
where
$$U_2(k, r_0; \tilde{d}, \Delta_F) := C_2(k, r_0) + \frac{1}{6\nu}\log|\tilde{d}| + \frac{5}{12\nu}\log\operatorname{rad}_{<6}(\tilde{d}) + \left(\frac{2\,r_{r_0}^{(\mathrm{hex})}(q)}{\nu} + \frac{k}{2\nu}\right)\log|\Delta_F|,$$
with
$$\begin{aligned}C_2(k, r_0) := \frac{k}{2\nu}\Bigl[&\frac{\log 3}{2} + \max\bigl(0, \log(6k(k-1)) + \mathrm{budget}(q)\bigr) + \left(\frac{4\,r_{r_0}^{(\mathrm{hex})}(q)}{k} + 2\right)\log 2\\ &+ \left(\frac{6\,r_{r_0}^{(\mathrm{hex})}(q)}{k} + \frac{3}{2}\right)\log 3 + \log\bigl(1.001^{1/3} + 0.001^{1/3}\bigr)\Bigr].\end{aligned}$$
In particular, for all $r_0 \ge 6$ (taking $q = 171/50$):
$$U_2(k, 6; \tilde{d}, \Delta_F) \le C_2(k, 6) + 2.7914812\log|\tilde{d}| + 6.9787030\log\operatorname{rad}_{<6}(\tilde{d}) + (7.5829624 + 8.3744436\,k)\log|\Delta_F|.$$

**Corollary 2a (Uniform superelliptic height and logarithmic exponent bound, `H6`, $m \ge 6$).**
For an integer $m_0 \ge 6$, let $q > 1$ be any parameter satisfying the hypotheses of Theorem 2 with $r_0 = m_0$, and let $U_2(k, m_0; \tilde{d}, \Delta_F)$ be defined with this $q$. Then every integer solution $(x, y, m)$ of $d y^m = f(x)$ with $|y| \ge 2$ and $m \ge m_0$ satisfies the analogues of Corollary 1a with $U_2(k, m_0; \tilde{d}, \Delta_F)$ in place of $U_1$. Certified values of $q$, and hence numerical constants, are given only for $m_0 \in \{6, 7, 8, 10, 13\}$ (Tables 2a and 2b); the row $m_0 = 6$ ($q = 171/50$) gives a bound valid for all $m \ge 6$.

| Cover, $r_0$ | $q$ | $r_{r_0}(q) \ge$ | $h_2(q, r_0) \ge$ | $\log|\tilde{d}|$ | $\log\operatorname{rad}_{<B}(\tilde{d})$ | $\log|\Delta_F|$: $a + bk$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `Q4`, $r_0 = 4$ | $133/50$ | 0.273214498937 | 0.3533211971 | 10.769132 | 16.153698 | 23.538264 + 21.538264 k |
| `Q4`, $r_0 = 5$ | $63/25$ | 0.283976762096 | 0.2609722959 | 7.3579702 | 11.036956 | 16.715941 + 14.715941 k |
| `Q4`, $r_0 = 6$ | $49/20$ | 0.290053986475 | 0.2064500001 | 6.2415760 | 9.3623640 | 14.483152 + 12.483152 k |
| `Q4`, $r_0 = 7$ | $12/5$ | 0.293804781398 | 0.1671286299 | 5.7071396 | 8.5607094 | 13.414280 + 11.414280 k |
| `Q4`, $r_0 = 10$ | $117/50$ | 0.299221826702 | 0.1128247465 | 5.0790476 | 7.6185714 | 12.158096 + 10.158096 k |
| `H6`, $r_0 = 6$ | $171/50$ | 0.226372126198 | 0.2828300566 | 2.7914812 | 6.9787030 | 7.5829624 + 8.3744436 k |
| `H6`, $r_0 = 7$ | $337/100$ | 0.228808754939 | 0.2644853365 | 2.6820256 | 6.7050639 | 7.3640511 + 8.0460766 k |
| `H6`, $r_0 = 8$ | $167/50$ | 0.230401979593 | 0.2526556241 | 2.6149816 | 6.5374539 | 7.2299631 + 7.8449447 k |
| `H6`, $r_0 = 10$ | $331/100$ | 0.232287552729 | 0.2394209382 | 2.5398418 | 6.3496044 | 7.0796836 + 7.6195253 k |
| `H6`, $r_0 = 13$ | $82/25$ | 0.233664862467 | 0.2279731315 | 2.4876292 | 6.2190730 | 6.9752584 + 7.4628876 k |

**Table 2a.** Rates, the activation margin $h_2$ of Lemma 6, and the coefficients of $\log|\tilde{d}|$, $\log\operatorname{rad}_{<B}(\tilde{d})$ and $\log|\Delta_F|$ in Theorems 1 (`Q4`, $B = 4$) and 2 (`H6`, $B = 6$).

| Cover, $r_0$ | $k = 2$ | $k = 3$ | $k = 4$ | $k = 10$ |
| :--- | :--- | :--- | :--- | :--- |
| `Q4`, $r_0 = 4$ | 180.76581 / 66.614792 | 325.81983 / 88.153055 | 483.26620 / 109.69132 | 1593.1942 / 238.92091 |
| `Q4`, $r_0 = 5$ | 124.30839 / 46.147821 | 223.37731 / 60.863761 | 330.91326 / 75.579702 | 1089.0353 / 163.87535 |
| `Q4`, $r_0 = 6$ | 105.90481 / 39.449456 | 189.96068 / 51.932608 | 281.19892 / 64.415760 | 924.40383 / 139.31468 |
| `Q4`, $r_0 = 7$ | 97.128679 / 36.242838 | 174.01455 / 47.657117 | 257.46779 / 59.071396 | 845.76192 / 127.55707 |
| `Q4`, $r_0 = 10$ | 86.836805 / 32.474286 | 155.30729 / 42.632381 | 229.62237 / 52.790476 | 753.44963 / 113.73905 |
| `H6`, $r_0 = 6$ | 109.89283 / 24.331850 | 183.56394 / 32.706293 | 262.05340 / 41.080737 | 797.24208 / 91.327398 |
| `H6`, $r_0 = 7$ | 105.63638 / 23.456205 | 176.35327 / 31.502281 | 251.69957 / 39.548358 | 765.50997 / 87.824817 |
| `H6`, $r_0 = 8$ | 103.03765 / 22.919853 | 171.94922 / 30.764797 | 245.37449 / 38.609742 | 746.11553 / 85.679410 |
| `H6`, $r_0 = 10$ | 100.13971 / 22.318735 | 167.03527 / 29.938260 | 238.31483 / 37.557785 | 724.45211 / 83.274937 |
| `H6`, $r_0 = 13$ | 98.108298 / 21.901034 | 163.59414 / 29.363921 | 233.37386 / 36.826809 | 709.31028 / 81.604134 |

**Table 2b.** Constants $C(k)$ / exponent of $|\Delta_F|$ for $k = 2, 3, 4, 10$. Strictly outward-rounded certified constants for Theorem 1 (`Q4`, $B = 4$) and Theorem 2 (`H6`, $B = 6$) across $r_0$ and $k \in \{2, 3, 4, 10\}$ (values for $k = 5, 6$ and $m$-bound constants $C(k)/\log 2$ are also recorded in `q4_optimization_data.json` and independently verified by `verifier_exact.py`).

**Theorem 3 (Odd-radical bounds for coprime Lebesgue–Nagell equations $x^2 + D = Y$).**
Let $D \in \mathbb{Z}\setminus\{0\}$, $x \in \mathbb{Z}$ with $\gcd(x, D) = 1$, and let $Y \in \mathbb{Z}\setminus\{0\}$ be $r_0$-full such that $x^2 + D = Y$.

1. **(Part A — `Q4`, $r_0 \ge 4$):** For each pair $(r_0, q)$ in the `Q4` block of Table 3,
   - if $D > 0$, then
     $$\log Y \le C_{\mathrm{pos}}^{(\mathrm{sq})}(r_0) + E_{\mathrm{rad}}^{(\mathrm{sq})}(r_0)\log\operatorname{rad}_{\mathrm{odd}}(D);$$
   - if $D < 0$, then
     $$\log|Y| \le \max\Bigl(\log|D|,\; C_{\mathrm{any}}^{(\mathrm{sq})}(r_0) + E_{\mathrm{rad}}^{(\mathrm{sq})}(r_0)\log\operatorname{rad}_{\mathrm{odd}}(D)\Bigr).$$
   In particular, for every $4$-full $Y$ ($r_0 = 4$, $q = 133/50$):
   $$\log Y \le 233.68583 + 37.691962\log\operatorname{rad}_{\mathrm{odd}}(D) \quad (D > 0),$$
   and with $242.58158$ in place of $233.68583$ when $|Y| > |D|$ ($D < 0$).

2. **(Part B — `H6`, $r_0 \ge 6$):** For each pair $(r_0, q)$ in the `H6` block of Table 3, the same inequalities hold with $C_{\mathrm{pos}}^{(\mathrm{hex})}(r_0)$, $C_{\mathrm{any}}^{(\mathrm{hex})}(r_0)$, and $E_{\mathrm{rad}}^{(\mathrm{hex})}(r_0)$ (and also with $\operatorname{rad}_{>3}(D)$ in place of $\operatorname{rad}_{\mathrm{odd}}(D)$ using $C_{\mathrm{pos}, >3}^{(\mathrm{hex})}(r_0)$). In particular, for $D > 0$:
   - $r_0 = 6$: $\log Y \le 95.469072 + 15.353147\log\operatorname{rad}_{\mathrm{odd}}(D)$ (or $112.33623 + 15.353147\log\operatorname{rad}_{>3}(D)$);
   - $r_0 = 8$: $\log Y \le 89.229836 + 14.382399\log\operatorname{rad}_{\mathrm{odd}}(D)$ (or $105.03052 + 14.382399\log\operatorname{rad}_{>3}(D)$);
   - $r_0 = 13$: $\log Y \le 84.744918 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D)$ (and $86.845413$ for $|Y| > |D|$ when $D < 0$).

*(Remark on $v_\ell(D)$ truncation.)* The proof (Section 4.6, step 2) shows that an odd prime $\ell \mid D$ contributes the deficit $\frac{7}{8}$ (`Q4`) or $\frac{11}{12}$ (`H6`) that produces the term $E_{\mathrm{rad}}\log\operatorname{rad}_{\mathrm{odd}}(D)$ only when $v_\ell(D) < 8$ (`Q4`) or $v_\ell(D) < 12$ (`H6`). For larger valuations this extra deficit is $0$. At $\ell = 3$ on `H6` the deficit is then $\frac{1}{2}$, not $0$: this is the baseline deficit at $\ell = 3$ that every solution has on `H6`, and it is already part of $C_{\mathrm{pos}}^{(\mathrm{hex})}$ and $C_{\mathrm{any}}^{(\mathrm{hex})}$. Hence $\operatorname{rad}_{\mathrm{odd}}(D)$ may be replaced by $\operatorname{rad}_{\mathrm{odd}, <8}(D) := \prod_{\ell \ge 3,\, 1 \le v_\ell(D) < 8}\ell$ in Part A and by $\operatorname{rad}_{\mathrm{odd}, <12}(D)$ in Part B (and $\operatorname{rad}_{>3}(D)$ by the corresponding truncation).

*(Remark: no $\log D$ term when $D > 0$.)* For $D > 0$ the bound of Theorem 3 contains no $\log D$. This is consistent, because $Y = x^2 + D \ge D$, so the theorem also bounds $D$: if some $x$ coprime to $D$ makes $x^2 + D$ $r_0$-full, then $\log D \le C_{\mathrm{pos}} + E_{\mathrm{rad}}\log\operatorname{rad}_{\mathrm{odd}, <8}(D)$ on `Q4` (similarly on `H6`). For example, $D = 2^a$ or $D = 2^a 3^b$ with $b \ge 8$ then satisfies $D \le e^{233.68583}$ when $r_0 = 4$. The proof supports this: for $D > 0$ the archimedean constant $A = \frac{1}{2s.n}\log Y + \log(1 + 2^{1/s.n})$ uses only $2\sqrt{D} \le 2\sqrt{Y}$; the cap is supported at $\ell = 2$ with value $1/s.n$, independent of $v_2(D)$; the deficit at each odd $\ell \mid D$ is at most $\frac{7}{8}$ or $\frac{11}{12}$ whatever $v_\ell(D)$ is; and the deficit at $\ell = 2$ is bounded by constants independent of $v_2(D)$ (Subcases 2A–2C). The shape agrees with the abc heuristic: since $\gcd(x^2, D) = \gcd(x^2, Y) = 1$, the abc conjecture would give $Y \ll_\varepsilon \operatorname{rad}(x^2 D Y)^{1+\varepsilon} \le (|x|\operatorname{rad}(D) Y^{1/r_0})^{1+\varepsilon}$ with $|x| < \sqrt{Y}$, hence $\log Y \le \left(\frac{2r_0}{r_0 - 2} + O(\varepsilon)\right)\log\operatorname{rad}(D) + O_\varepsilon(1)$, again with no $\log D$ term (exponent $4$ at $r_0 = 4$, against our $37.691962$).

**Corollary 3b (Unrestricted non-coprime quadratics $d Y = a_0 x^2 + a_1 x + a_2$).**
Let $f(x) = a_0 x^2 + a_1 x + a_2 \in \mathbb{Z}[x]$ ($a_0 \neq 0$, $\Delta_f = a_1^2 - 4 a_0 a_2 \neq 0$), $d \in \mathbb{Z}\setminus\{0\}$, and $d Y = f(x)$ with $Y \in \mathbb{Z}\setminus\{0\}$ $r_0$-full (with no coprimality condition on $x, d, \Delta_f$). Then $D_{\mathrm{root}}(F) = \sqrt{|\Delta_f|}$, so the small-distance branch $\log|Y| \le 2\log(1001) + \log|\Delta_f| - \log|a_0 d|$ is strictly dominated by $U_1(2, r_0)$ (for $r_0 \ge 4$) and $U_2(2, r_0)$ (for $r_0 \ge 6$). Hence (with no `max` and no dependence on $a_1$ or $H(f)$):
- for $r_0 \ge 4$ (`Q4`): $\log|Y| \le 180.76581 + 10.769132\log|a_0 d| + 16.153698\log\operatorname{rad}_{<4}(a_0 d) + 66.614792\log|\Delta_f|$;
- for $r_0 \ge 6$ (`H6`): $\log|Y| \le 109.89283 + 2.7914812\log|a_0 d| + 6.9787030\log\operatorname{rad}_{<6}(a_0 d) + 24.331850\log|\Delta_f|$.

| Cover & $r_0$ | $q$ | $\mathrm{margin} \ge$ | $\mathrm{Def}_2 \le$ | $E_{\mathrm{rad}}$ | $C_{\mathrm{pos}}$ ($D > 0$) | $C_{\mathrm{pos}, >3}$ ($\operatorname{rad}_{>3}(D)$) | $C_{\mathrm{any}}$ ($D < 0, \|Y\| > \|D\|$) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `Q4`, $r_0 = 4$ | $133/50$ | 0.0232144989378 | 3.6392870 | 37.691962 | 233.68583 | — | 242.58158 |
| `Q4`, $r_0 = 5$ | $63/25$ | 0.0339767620964 | 3.7038606 | 25.752896 | 160.90492 | — | 166.98291 |
| `Q4`, $r_0 = 6$ | $49/20$ | 0.0400539864753 | 3.7403240 | 21.845516 | 137.15903 | — | 142.31484 |
| `Q4`, $r_0 = 7$ | $12/5$ | 0.0438047813982 | 2.75 | 19.974989 | 109.79891 | — | 114.51325 |
| `Q4`, $r_0 = 8$ | $119/50$ | 0.0462760292368 | 2.75 | 18.908278 | 103.96354 | — | 108.42612 |
| `Q4`, $r_0 = 10$ | $117/50$ | 0.0492218267028 | 2.75 | 17.776667 | 97.807495 | — | 102.00301 |
| `Q4`, $r_0 = 13$ | $58/25$ | 0.0513870472814 | 2.75 | 17.027638 | 93.724477 | — | 97.743205 |
| `H6`, $r_0 = 6$ | $171/50$ | 0.0597054595320 | 2.8333334 | 15.353147 | 95.469072 | 112.33623 | 97.826134 |
| `H6`, $r_0 = 7$ | $337/100$ | 0.0621420882725 | 2.8333334 | 14.751141 | 91.594600 | 107.80039 | 93.859240 |
| `H6`, $r_0 = 8$ | $167/50$ | 0.0637353129263 | 2.8333334 | 14.382399 | 89.229836 | 105.03052 | 91.437865 |
| `H6`, $r_0 = 10$ | $331/100$ | 0.0656208860631 | 2.8333334 | 13.969130 | 86.594112 | 101.94077 | 88.738695 |
| `H6`, $r_0 = 13$ | $82/25$ | 0.0669981958011 | 2.8333334 | 13.681961 | 84.744918 | 99.776087 | 86.845413 |

**Table 3.** On `H6` the deficit at $\ell = 3$ is $\mathrm{Def}_3 \le 1/2$ in every row. Strictly outward-rounded certified constants for Theorem 3 ($E_{\mathrm{rad}}$ is the coefficient of $\log\operatorname{rad}_{\mathrm{odd}}(D)$) (coprime Lebesgue–Nagell $x^2 + D = Y$), copied digit-for-digit from `q4_optimization_data.json`.

**Proposition 4 (Calibration Benchmark: $x^2 - 2 = y^p$, crediting `[Lom26]` and `[Pha26r]`).**
*(Attribution: The complete proof of $x^2 - 2 = y^p$ for all odd primes $p$ is due unconditionally to Lombardo `[Lom26]`, and was also obtained, assuming `[OAI-EMW, Thm. 3.5]` and using `[KP26]`, by Pham `[Pha26r, Cor. 4.1(i)]`. We include it only to calibrate the `Q4`/`H6` constants and the finite elimination on a known case. Katz–Pratt `[KP26]` already show $y > 10^{1000}$ for any nontrivial solution, so the range $y \ge 7$ treated below is far wider than needed.)*

Let $p \ge 5$ be an odd prime and $x, y \in \mathbb{Z}$ satisfy $x^2 - 2 = y^p$.
1. Any solution with $(x, y) \neq (\pm 1, -1)$ has $x$ odd, $y \equiv 7 \pmod{8}$, and $y \ge 7$.
2. Applying `Global Shape.Local` on `Q4` at $q = 58/25$ (resp. `H6` at $q = 157/50$) gives $p\log y \le 71.07469421$ (resp. $69.68570857$) for every $p \ge 37$, yielding $p \le 36.525168 < 37$ (resp. $35.811371 < 37$) and ruling out every prime $p \ge 37$ in one step.
3. For every odd prime $5 \le p \le 31$, the certified `Q4` ceilings $\lceil Y_{\max}(p)\rceil$ in Table 4 are eliminated by certified 80-digit Legendre continued-fraction expansion in $\mathbb{Z}[\sqrt{2}]$ (`448` convergents total, threshold $b_0 = 1$, zero small-pair search), independently confirmed by `34,661` direct exact `isqrt` tests of all $y \equiv 7 \pmod 8$ for $7 \le p \le 31$ and unconditional PARI/GP `thueinit(..., 1)` for $p \in \{3, 5, 7\}$. Together with the classical case $p = 3$ (also checked unconditionally by `thueinit`), the only integer solutions of $x^2 - 2 = y^p$ for any odd prime $p$ are $(x, y) = (\pm 1, -1)$.

| Prime $p$ | `Q4` $q$ | `Q4` $\log(y^p) \le$ | `Q4` $y \le$ ($\lceil Y_{\max}\rceil$) | `H6` $y \le$ | CF $\max_r B_{\max}$ | CF convergents checked | Direct `isqrt` $y \equiv 7 \pmod 8$ checked |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $5$ | $63/25$ | 112.9611089 | 6481525782.16 (6481525783) | 56021233365.4 | 60503 | 46 | (via CF + PARI/GP) |
| $7$ | $121/50$ | 87.69103904 | 275761.403395 (275762) | 63268.2944077 | 399 | 38 | 34470 |
| $11$ | $59/25$ | 76.70922981 | 1068.02491302 (1069) | 726.419195987 | 25 | 34 | 133 |
| $13$ | $117/50$ | 74.86949418 | 317.091970635 (318) | 246.236049910 | 14 | 44 | 39 |
| $17$ | $233/100$ | 73.02735476 | 73.3855280108 (74) | 63.8929172289 | 7 | 44 | 9 |
| $19$ | $233/100$ | 72.52477537 | 45.4718494074 (46) | 40.7051018086 | 6 | 46 | 5 |
| $23$ | $58/25$ | 71.89309236 | 22.7778056206 (23) | 21.0714926239 | 4 | 60 | 3 |
| $29$ | $58/25$ | 71.39597835 | 11.7274270150 (12) | 11.1185198206 | 3 | 60 | 1 |
| $31$ | $58/25$ | 71.29163280 | 9.97149068757 (10) | 9.50199430672 | 3 | 76 | 1 |
| $\ge 37$ | $58/25$ | 71.07469421 | 6.82735735270 ($< 7$) | 6.57580845139 ($< 7$) | — | — | — |

**Table 4.** Calibration Proposition 4 ($x^2 - 2 = y^p$): strictly outward-rounded `Q4`/`H6` bounds from `q4_optimization_data.json` and Legendre continued-fraction / direct elimination counts from `finite_elimination_data.json` (total `34,661` exact `isqrt` checks for $7 \le p \le 31$ and `448` certified 80-digit CF convergents for $5 \le p \le 31$, $b_0 = 1$ in every $(p, r)$ branch). At $p = 5$ on `H6`, since $p < 6$, the inactive pair incurs $d_i = \min(0, -1 + 5/6) = -1/6$, so the effective `H6` rate includes the inactive-pair adjustment $-(1 - 5/6)/(2\cdot 5) = -1/60$.


## 4. Proofs

### 4.1 Monic Reduction and Root Bounds

**Lemma 1 (Monic reduction and Cauchy root bound).** *Let $f(x) = \sum_{j=0}^k a_j x^{k-j} \in \mathbb{Z}[x]$ ($a_0 \neq 0$, $k \ge 2$, $\Delta_f \neq 0$) and $d Y = f(x)$ with $x \in \mathbb{Z}$, $d, Y \in \mathbb{Z}\setminus\{0\}$. Set $X := a_0 x$, $\tilde{d} := a_0^{k-1} d$, and $F(X) := a_0^{k-1} f(X/a_0) \in \mathbb{Z}[X]$. Then $F(X) = \tilde{d} Y$ is monic with $k$ distinct algebraic-integer roots $\beta_1, \dots, \beta_k$, discriminant $\Delta_F = a_0^{(k-1)(k-2)}\Delta_f \in \mathbb{Z}\setminus\{0\}$, and*
$$B_F < |a_0| + H(f) \le 2 H(f), \qquad D_{\mathrm{root}}(F) \le 2 B_F < 2(|a_0| + H(f)) \le 4 H(f),$$
*and every solution satisfies $|x| \le \bigl(B_F + |\tilde{d} Y|^{1/k}\bigr)/|a_0|$.*

*Proof.* Multiplying $f(x) = d Y$ by $a_0^{k-1}$ gives $F(X) = X^k + \sum_{j=1}^k a_j a_0^{j-1} X^{k-j} = \tilde{d} Y$. The roots of $F$ are $\beta_i = a_0 \alpha_i$, where $\alpha_1, \dots, \alpha_k$ are the roots of $f$; hence $\Delta_F = \prod_{i < j} (a_0\alpha_i - a_0\alpha_j)^2 = a_0^{k(k-1)}\prod_{i < j}(\alpha_i - \alpha_j)^2 = a_0^{(k-1)(k-2)}\Delta_f$. For any root $\beta_i$, suppose $|\beta_i| \ge |a_0| + H(f) > |a_0| > 0$. Dividing $F(\beta_i) = 0$ by $\beta_i^k$ and applying the triangle inequality gives
$$1 \le \sum_{j=1}^k \frac{|a_j|\,|a_0|^{j-1}}{|\beta_i|^j} \le \frac{H(f)}{|\beta_i|}\sum_{j=0}^{k-1}\left(\frac{|a_0|}{|\beta_i|}\right)^j < \frac{H(f)}{|\beta_i|}\cdot\frac{1}{1 - |a_0|/|\beta_i|} = \frac{H(f)}{|\beta_i| - |a_0|} \le 1,$$
a contradiction. Thus $B_F < |a_0| + H(f)$, and $D_{\mathrm{root}}(F) \le 2 B_F$ by the triangle inequality. Finally, picking $i_*$ minimizing $|X - \beta_i|$, we have $|\tilde{d} Y| = \prod_{i=1}^k |X - \beta_i| \ge |X - \beta_{i_*}|^k$, so $|X - \beta_{i_*}| \le |\tilde{d} Y|^{1/k}$ and $|a_0 x| = |X| \le |\beta_{i_*}| + |X - \beta_{i_*}| \le B_F + |\tilde{d} Y|^{1/k}$. $\square$

### 4.2 Universal $\ell$-Adic Jet-Loss Calculus

Fix a prime $\ell$ and an embedding $\sigma : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}}_\ell$, writing $\beta_i$ in place of $\sigma(\beta_i)$ and $M_\ell := v_\ell(\tilde{d} Y) = v_\ell(F(X)) \ge 0$. Since each $\beta_i$ is an algebraic integer, $e_{ij} := v_\ell(\beta_i - \beta_j) \ge 0$ ($i \neq j$) and $v_i := v_\ell(X - \beta_i) \ge 0$. Set
$$\delta_i := v_\ell(F'(\beta_i)) = \sum_{j \neq i} e_{ij}, \qquad \Delta_\ell := v_\ell(\Delta_F) = 2\sum_{1 \le r < s \le k} e_{rs}.$$

**Lemma 2 (Half-discriminant and Root Jet Bound).** *For every $1 \le i \le k$, we have $\delta_i \le \frac{1}{2}\Delta_\ell$, $e_{ij} \le \min(\delta_i, \delta_j) \le \frac{1}{2}\Delta_\ell$ ($j \neq i$), and $\mathrm{JBound}_\ell(\beta_i, 0, -\delta_i)$.*

*Proof.* Because $e_{rs} \ge 0$ for every unordered pair $\{r, s\}$, each pair containing $i$ appears once in $\delta_i = \sum_{j \neq i} e_{ij}$ and once in $\sum_{r < s} e_{rs} = \frac{1}{2}\Delta_\ell$; thus $\delta_i \le \frac{1}{2}\Delta_\ell$, and $e_{ij} \le \delta_i$ immediately.

Since $F \in \mathbb{Z}[T]$ is monic, $\beta_i$ is integral over $\mathbb{Z}_\ell$, giving $\mathrm{VBound}_\ell(\beta_i, 0)$. Fix any $j \in \mathrm{Jet}_\ell$ and set $dx := j.D(\beta_i) \in \mathbb{C}_\ell$. By `Jet.proxy` (`Jets/Algebra.lean:41`), $j.\mathrm{Proxy}(\beta_i, dx, 0)$ holds; by `Jet.Proxy.pow` (`Jets/Algebra.lean:90`), $j.\mathrm{Proxy}(\beta_i^m, m\beta_i^{m-1} dx, 0)$ holds for every $m \ge 0$. Each integer coefficient $c_m$ of $F(T) = \sum_{m=0}^k c_m T^m$ satisfies $\mathrm{JBound}_\ell(c_m, 0, 0)$ (`JBound.intCast`, `Jets/Cast.lean:20`), which yields $j.\mathrm{Proxy}(c_m, 0, 0)$. Applying `Jet.Proxy.mul` (`Jets/Algebra.lean:75`) and `Jet.Proxy.add` (`Jets/Algebra.lean:57`) inductively gives
$$j.\mathrm{Proxy}\bigl(F(\beta_i),\; F'(\beta_i)\,dx,\; 0\bigr).$$
Because $F(\beta_i) = 0$, `Jet.D_zero` (`Jets/Algebra.lean:25`) gives $j.D(F(\beta_i)) = 0$, so $\mathrm{VBound}_\ell(j.D(F(\beta_i)), 0)$ holds. By `Jet.Proxy.der_iff` (`Jets/Algebra.lean:82`) with $b = a = 0$, we obtain $\mathrm{VBound}_\ell(F'(\beta_i)\,dx, 0)$, i.e., $\|F'(\beta_i)\|_\ell \|dx\|_\ell \le 1$. Since $\|F'(\beta_i)\|_\ell = \ell^{-\delta_i} > 0$, dividing gives $\|dx\|_\ell \le \ell^{\delta_i}$, i.e., $\mathrm{VBound}_\ell(j.D(\beta_i), -\delta_i)$. As $j \in \mathrm{Jet}_\ell$ was arbitrary, $\mathrm{JBound}_\ell(\beta_i, 0, -\delta_i)$. $\square$

**Lemma 3 (Nearest-Root Factorization and Cofactor Jet Bound).** *Choose $i_0 \in \{1, \dots, k\}$ maximizing $v_i = v_\ell(X - \beta_i)$, and let $Q(X) := \prod_{j \neq i_0}(X - \beta_j)$ with valuation $q_0 := \sum_{j \neq i_0} v_j$. Then:*
1. *For every $j \neq i_0$, $v_j \le e_{i_0 j}$; hence $q_0 \le \delta_{i_0} \le \frac{1}{2}\Delta_\ell$ and $v_{i_0} = M_\ell - q_0 \ge M_\ell - \delta_{i_0}$.*
2. *$\mathrm{JExact}_\ell(Q(X), q_0, q_0 - \Delta_\ell)$.*
3. *$\mathrm{JExact}_\ell\bigl(X - \beta_{i_0},\; v_{i_0},\; v_{i_0} - \max(\mathbf{1}_{M_\ell > 0}, \Delta_\ell)\bigr)$.*

*Proof.*
(1) For $j \neq i_0$, the ultrametric inequality on $\beta_{i_0} - \beta_j = (X - \beta_j) - (X - \beta_{i_0})$ gives $e_{i_0 j} \ge \min(v_j, v_{i_0}) = v_j$. Summing over $j \neq i_0$ yields $q_0 \le \delta_{i_0} \le \frac{1}{2}\Delta_\ell$, and $v_{i_0} + q_0 = v_\ell(F(X)) = M_\ell$.

(2) Since $F(\beta_{i_0}) = 0$, the identity
$$Q(X) = \frac{F(X) - F(\beta_{i_0})}{X - \beta_{i_0}} = \sum_{m=1}^k c_m \sum_{u=0}^{m-1} X^u \beta_{i_0}^{m-1-u}$$
expresses $Q(X)$ as a polynomial in $\mathbb{Z}[X, \beta_{i_0}]$ of integer coefficients. We have $\mathrm{JBound}_\ell(X, 0, 0)$ (`JBound.intCast`), $\mathrm{JBound}_\ell(c_m, 0, 0)$, and $\mathrm{JBound}_\ell(\beta_{i_0}, 0, -\delta_{i_0})$ (Lemma 2). Repeated `JBound.mul` (`Jets/Algebra.lean:206`: multiplying two bounds with value-exponent $0$ and derivative-exponents $\ge -\delta_{i_0}$ preserves value-exponent $0$ and derivative-exponent $-\delta_{i_0}$) and `JBound.add` (`Jets/Algebra.lean:162`) yield $\mathrm{JBound}_\ell(Q(X), 0, -\delta_{i_0})$. Because $v_\ell(Q(X)) = q_0$, `JBound.exact` gives $\mathrm{JExact}_\ell(Q(X), q_0, -\delta_{i_0})$. Since $q_0 + \delta_{i_0} \le 2\delta_{i_0} \le \Delta_\ell$, we have $q_0 - \Delta_\ell \le -\delta_{i_0}$, so `JExact.mono` (`Jets/Algebra.lean:135`) yields $\mathrm{JExact}_\ell(Q(X), q_0, q_0 - \Delta_\ell)$.

(3) For $F(X) = \tilde{d} Y \in \mathbb{Z}\setminus\{0\}$: if $M_\ell = 0$, `JBound.intCast` gives $\mathrm{JExact}_\ell(F(X), 0, 0)$; if $M_\ell \ge 1$, `JExact.intCast` (`Jets/Cast.lean:40`) gives $\mathrm{JExact}_\ell(F(X), M_\ell, M_\ell - 1)$. In both cases, setting $L_0 := \max(\mathbf{1}_{M_\ell > 0}, \Delta_\ell)$, `JExact.mono` gives $\mathrm{JExact}_\ell(F(X), M_\ell, M_\ell - L_0)$ and $\mathrm{JExact}_\ell(Q(X), q_0, q_0 - L_0)$. Applying `JExact.div_loss` (`Jets/Algebra.lean:244`) to $X - \beta_{i_0} = F(X) / Q(X)$ yields $\mathrm{JExact}_\ell(X - \beta_{i_0}, v_{i_0}, v_{i_0} - L_0)$. $\square$

**Lemma 4 (Universal Relative-Loss Lemma for ratios and square roots).** *Define the index set*
$$\iota := \bigl\{(r, s, \epsilon) : 1 \le r, s \le k,\; r \neq s,\; \epsilon \in \{+1, -1\}\bigr\}, \qquad |\iota| = 2k(k-1),$$
*and for $i = (r, s, \epsilon) \in \iota$ set $a_i := \epsilon\sqrt{X - \beta_s}$, $b_i := \sqrt{\beta_r - \beta_s}$ (fixing one square root of each nonzero algebraic number in $\overline{\mathbb{Q}}$ so that $(r, s, +1)$ and $(r, s, -1)$ share the same denominator $b_i$ and opposite numerators $\pm a_i$), $t_{rs} := (X - \beta_s)/(\beta_r - \beta_s)$, and $r_{rs, \epsilon} := a_i / b_i = \epsilon\sqrt{t_{rs}}$. Let $w_\ell := \mathbf{1}_{\ell = 2}$. Then:*
1. *For every $s \neq i_0$, $\mathrm{JExact}_\ell(X - \beta_s, v_s, v_s - \Delta_\ell)$, and for every $r \neq s$, $\mathrm{JExact}_\ell(\beta_r - \beta_s, e_{rs}, e_{rs} - \Delta_\ell)$.*
2. *For every $(r, s, \epsilon) \in \iota$,*
   $$\mathrm{JExact}_\ell\!\left(r_{rs, \epsilon},\; \frac{v_s - e_{rs}}{2},\; \frac{v_s - e_{rs}}{2} - L_{rs} - w_\ell\right), \qquad L_{rs} := \begin{cases} \max(\mathbf{1}_{M_\ell > 0}, \Delta_\ell) & s = i_0, \\ \Delta_\ell & s \neq i_0. \end{cases}$$
3. *For every $s \neq i_0$, setting $t_{\mathrm{eff}} := M_\ell - 2\Delta_\ell + \mathbf{1}_{\Delta_\ell \ge 1}$, we have $\mathrm{JBound}_\ell(t_{i_0 s} - 1, t_{\mathrm{eff}}, t_{\mathrm{eff}} - 1)$.*
4. *For every $i \in \iota$, $0 \le s.\mathrm{padMin}(\sigma(a_i), \sigma(b_i)) \le \frac{1}{2\,s.n}\Delta_\ell$.*

*Proof.*
(1) For $s \neq i_0$, `JBound.sub_min` (`Jets/Algebra.lean:185`) on $\mathrm{JBound}_\ell(X, 0, 0)$ and $\mathrm{JBound}_\ell(\beta_s, 0, -\delta_s)$ gives $\mathrm{JExact}_\ell(X - \beta_s, v_s, -\delta_s)$. By Lemma 3(1) and Lemma 2, $v_s + \delta_s \le e_{i_0 s} + \delta_s \le 2\delta_s \le \Delta_\ell$, so $v_s - \Delta_\ell \le -\delta_s$ and `JExact.mono` gives $\mathrm{JExact}_\ell(X - \beta_s, v_s, v_s - \Delta_\ell)$. Likewise, $\mathrm{JExact}_\ell(\beta_r - \beta_s, e_{rs}, -\max(\delta_r, \delta_s))$ and $e_{rs} + \max(\delta_r, \delta_s) \le 2\max(\delta_r, \delta_s) \le \Delta_\ell$ give $\mathrm{JExact}_\ell(\beta_r - \beta_s, e_{rs}, e_{rs} - \Delta_\ell)$.

(2) Combining (1) and Lemma 3(3) via `JExact.div_loss` gives $\mathrm{JExact}_\ell(t_{rs}, v_s - e_{rs}, v_s - e_{rs} - L_{rs})$. Since $r_{rs, \epsilon}^2 = t_{rs}$ and $\mathrm{VExact}_\ell(2, w_\ell)$ (`VExact.two`, `Jets/Peel.lean:58`), `JExact.of_pow` (`Jets/Algebra.lean:261`) with $n = 2$ yields (2).

(3) For $s \neq i_0$, $t_{i_0 s} - 1 = (X - \beta_{i_0})/(\beta_{i_0} - \beta_s)$ has valuation $v_{i_0} - e_{i_0 s} = M_\ell - q_0 - e_{i_0 s} \ge M_\ell - \delta_{i_0} - e_{i_0 s}$. Since $q_0 + e_{i_0 s} \le \delta_{i_0} + e_{i_0 s} \le 2\delta_{i_0} \le \Delta_\ell$ (by Lemma 2 and Lemma 3(1)), we have $v_{i_0} - e_{i_0 s} \ge M_\ell - \Delta_\ell$. By Lemma 3(3), (1), and `JExact.div_loss`, $\mathrm{JExact}_\ell(t_{i_0 s} - 1, v_{i_0} - e_{i_0 s}, v_{i_0} - e_{i_0 s} - L_0)$ where $L_0 = \max(\mathbf{1}_{M_\ell > 0}, \Delta_\ell)$. Now check both cases of $\Delta_\ell$:
- If $\Delta_\ell = 0$, then $q_0 = e_{i_0 s} = 0$, $v_{i_0} - e_{i_0 s} = M_\ell = t_{\mathrm{eff}}$, and $L_0 = \mathbf{1}_{M_\ell > 0} \le 1$, so `JExact.mono` gives $\mathrm{JBound}_\ell(t_{i_0 s} - 1, t_{\mathrm{eff}}, t_{\mathrm{eff}} - 1)$.
- If $\Delta_\ell \ge 1$, then $L_0 = \Delta_\ell$, $t_{\mathrm{eff}} = M_\ell - 2\Delta_\ell + 1 \le M_\ell - \Delta_\ell \le v_{i_0} - e_{i_0 s}$, and $t_{\mathrm{eff}} - 1 = M_\ell - 2\Delta_\ell \le (v_{i_0} - e_{i_0 s}) - \Delta_\ell$. Hence `JBound.mono` (`Jets/Algebra.lean:132`) yields $\mathrm{JBound}_\ell(t_{i_0 s} - 1, t_{\mathrm{eff}}, t_{\mathrm{eff}} - 1)$.

(4) Since $X - \beta_s$ and $\beta_r - \beta_s$ are algebraic integers, $v_\ell(a_i) = v_s/2 \ge 0$ and $0 \le v_\ell(b_i) = e_{rs}/2 \le \Delta_\ell / 4$ (by Lemma 2). Multiplying $\min(v_\ell(a_i), v_\ell(b_i)) \in [0, \Delta_\ell/4]$ by $2/s.n$ gives $0 \le s.\mathrm{padMin}(\sigma(a_i), \sigma(b_i)) \le \frac{1}{2\,s.n}\Delta_\ell$. $\square$

### 4.3 Active Pairing and the $c \ge 2$ Activation Lemma

**Lemma 5 (Active sign-pair peeling via `JBound.peel_one`).** *Let $s \neq i_0$ and suppose $t_{\mathrm{eff}} > 2 w_\ell$. Then one of the two signs $\epsilon \in \{+1, -1\}$ satisfies $\mathrm{JBound}_\ell(r_{i_0 s, \epsilon} - 1, t_{\mathrm{eff}} - w_\ell, t_{\mathrm{eff}} - w_\ell - 1)$ and the opposite sign satisfies $\mathrm{JBound}_\ell(r_{i_0 s, -\epsilon} - (-1), t_{\mathrm{eff}} - w_\ell, t_{\mathrm{eff}} - w_\ell - 1)$.*

*Proof.* Set $r := r_{i_0 s, +1}$. By Lemma 4(3), $\mathrm{JBound}_\ell(r^2 - 1, t_{\mathrm{eff}}, t_{\mathrm{eff}} - 1)$. Since $(r + 1) - (r - 1) = 2$, the ultrametric inequality gives $\max(\|r - 1\|_\ell, \|r + 1\|_\ell) \ge \|2\|_\ell = \ell^{-w_\ell}$. Choosing $\epsilon \in \{+1, -1\}$ so that $\|\epsilon r - 1\|_\ell \le \|\epsilon r + 1\|_\ell$ (so $\|\epsilon r + 1\|_\ell \ge \ell^{-w_\ell}$), we have
$$\|\epsilon r - 1\|_\ell = \frac{\|r^2 - 1\|_\ell}{\|\epsilon r + 1\|_\ell} \le \frac{\ell^{-t_{\mathrm{eff}}}}{\ell^{-w_\ell}} = \ell^{-(t_{\mathrm{eff}} - w_\ell)},$$
which is $\mathrm{VBound}_\ell(\epsilon r - 1, t_{\mathrm{eff}} - w_\ell)$. Since $w_\ell \le 1$ and $w_\ell < 2 w_\ell < t_{\mathrm{eff}}$, `JBound.peel_one` (`Jets/Peel.lean:31`) with $n = 2$ yields $\mathrm{JBound}_\ell(\epsilon r - 1, t_{\mathrm{eff}} - w_\ell, t_{\mathrm{eff}} - w_\ell - 1)$. Negating gives $(-\epsilon r) - (-1) = -(\epsilon r - 1)$, so `JBound.neg` (`Jets/Algebra.lean:173`) yields $\mathrm{JBound}_\ell((-\epsilon r) - (-1), t_{\mathrm{eff}} - w_\ell, t_{\mathrm{eff}} - w_\ell - 1)$. $\square$

**Lemma 6 ($c \ge 2$ Activation Lemma).** *Fix a shape $s \in \{\text{square}, \text{hex}\}$, an integer $r_0 \ge 2$, and $q > 1$. Write $\sigma_+ := s.\mathrm{weightLog}(\mathrm{true})$ and $\sigma_- := s.\mathrm{weightLog}(\mathrm{false})$. Suppose that*
1. $e^{-\sigma_-/2}\sqrt{q} > 1$, *and*
2. $h_2^{(s)}(q, r_0) := \mathrm{score}(q, \sigma_+, 2, 1) + \mathrm{score}(q, \sigma_-, 2, 1) - 4\,r_{r_0}^{(s)}(q) > 0$.

*Then for all real $c_2 \ge c_1 \ge 2$,*
$$\mathrm{score}(q, \sigma_+, c_1, c_1 - 1) + \mathrm{score}(q, \sigma_-, c_2, c_2 - 1) > 4\,r_{r_0}^{(s)}(q)\,(c_1 - 1).$$

*Proof.* To begin, for any $\sigma \in \{\sigma_+, \sigma_-\}$ and real $c \ge 2$, notice that $d(2c - d)\big|_{d = c - 1} = c^2 - 1$, so
$$\frac{d}{dc}\mathrm{score}(q, \sigma, c, c - 1) = \frac{2}{q - 1}\left(e^{-\sigma/2}\sqrt{q}\,\frac{c}{\sqrt{c^2 - 1}} - 1\right).$$
Since $\sigma_+ \le \sigma_-$ and $c/\sqrt{c^2 - 1} > 1$, hypothesis (1) gives $e^{-\sigma/2}\sqrt{q}\,(c/\sqrt{c^2 - 1}) > e^{-\sigma_-/2}\sqrt{q} > 1$, so $\mathrm{score}(q, \sigma_-, c, c - 1)$ is strictly increasing for $c \ge 2$. Hence $\mathrm{score}(q, \sigma_-, c_2, c_2 - 1) \ge \mathrm{score}(q, \sigma_-, c_1, c_1 - 1)$.

Next, set $h(c) := \mathrm{score}(q, \sigma_+, c, c - 1) + \mathrm{score}(q, \sigma_-, c, c - 1) - 4\,r_{r_0}^{(s)}(q)\,(c - 1)$ for $c \ge 2$. Differentiating gives
$$h'(c) = \frac{2}{q - 1}\left[\bigl(e^{-\sigma_+/2} + e^{-\sigma_-/2}\bigr)\sqrt{q}\,\frac{c}{\sqrt{c^2 - 1}} - 2\right] - 4\,r_{r_0}^{(s)}(q).$$
Since $c/\sqrt{c^2 - 1} > 1$ and $4\,r_\infty^{(s)}(q) := \mathrm{score}(q, \sigma_+, 1, 1) + \mathrm{score}(q, \sigma_-, 1, 1) = \frac{2}{q-1}\bigl[(e^{-\sigma_+/2} + e^{-\sigma_-/2})\sqrt{q} - 2\bigr]$, we obtain
$$h'(c) > 4\,r_\infty^{(s)}(q) - 4\,r_{r_0}^{(s)}(q) > 0 \qquad (\forall c \ge 2),$$
because $\sqrt{d(2 - d)}$ is strictly increasing on $d \in (0, 1]$ and $1 - 1/r_0 < 1$. Therefore $h(c_1) \ge h(2) = h_2^{(s)}(q, r_0) > 0$ for all $c_1 \ge 2$, which is the desired inequality. $\square$

*(Check of hypothesis (1): For `Q4` with $q \ge 58/25 = 2.32$, $e^{-\sigma_-/2}\sqrt{q} = 2^{-1/4}\sqrt{q} > 1.28 > 1$; for `H6` with $q \ge 82/25 = 3.28$, $e^{-\sigma_-/2}\sqrt{q} = 12^{-1/8}\sqrt{q} > 1.32 > 1$. Hypothesis (2) is certified in 50-digit and 60-digit `mpmath.iv` across all 22 entries in Tables 2 and 3 (`12` distinct $(s, r_0, q)$ pairs in `optimize_q4.py` and `verifier_exact.py` Stage 3), with $h_2 \ge 0.1128247465$ across Table 2a `Q4`, $h_2 \ge 0.1468067856$ at Table 3 `Q4` $r_0 = 8$ ($q = 119/50$), $h_2 \ge 0.09235832376$ at Table 3 `Q4` $r_0 = 13$ ($q = 58/25$), and $h_2 \ge 0.2279731315$ across all `H6` entries.)*

### 4.4 Translation-Invariant Archimedean Bound and (H1)–(H9) Verification

**Lemma 7 (Archimedean bound and Global setup).** *Keep the index set $\iota$ ($|\iota| = 2k(k-1)$) and maps $a_i, b_i$ of Lemma 4, and set $R_0 := \{a_i / b_i : i \in \iota\}$ and $R := R_0 \cup R_0^{-1}$. Let $s \in \{\text{square}, \text{hex}\}$, choose $w \in \overline{\mathbb{Q}}$ with $s.\mathrm{Root}(w)$, and define $\mathrm{cap}(\ell) := \frac{1}{2\,s.n}\Delta_\ell$.*
1. *Hypotheses (H1)–(H4) hold with $|R| \le 4k(k-1)$, and $\sum_\ell \mathrm{cap}(\ell)\log \ell = \frac{1}{2\,s.n}\log|\Delta_F|$.*
2. *Assume $d_{\min}(X) > \lambda\,D_{\mathrm{root}}(F)$ for a parameter $\lambda > 0$. Setting*
   $$A := \frac{1}{s.n\cdot k}\log|\tilde{d} Y| + c_{\mathrm{arch}}^{(s)}(\lambda), \qquad c_{\mathrm{arch}}^{(s)}(\lambda) := \log\!\left(\left(1 + \frac{1}{\lambda}\right)^{1/s.n} + \left(\frac{1}{\lambda}\right)^{1/s.n}\right),$$
   *hypothesis (H7) holds for every $i \in \iota$ and every embedding $\sigma : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$.*
3. *If $A < 9 + \sum_\ell \mathrm{cap}(\ell)\log \ell$, then $\log|Y| < 9\,s.n\cdot k + \frac{k}{2}\log|\Delta_F|$.*

*Proof.*
(1) (H1) holds by choice of $w$, and (H4) holds since $a_i / b_i \in R_0 \subset R$. Because every $\sigma \in \operatorname{Aut}(\overline{\mathbb{Q}})$ fixes $X \in \mathbb{Z}$, permutes $\{\beta_1, \dots, \beta_k\}$, and maps $\pm\sqrt{t}$ to $\pm\sqrt{\sigma(t)}$, we have $\sigma(R_0) = R_0$, hence $\sigma(R) = R$ and $(\sigma(R))^{-1} = R^{-1} = R$; thus `inverseStable w R` (H2) holds. Moreover $|R| \le 2|R_0| \le 2|\iota| = 4k(k-1)$. For (H3), because $t \mapsto t^{-1}$ maps $\{0, 1, -1\}\setminus\{0\}$ into itself, it suffices to verify $t \notin \{0, 1, -1\}$ for $t = r_{rs, \epsilon} \in R_0$: $t = 0 \iff X = \beta_s$ and $t = \pm 1 \iff t^2 = 1 \iff X = \beta_r$; either implies $F(X) = 0$, contradicting $\tilde{d} Y \neq 0$. Finally, $\mathrm{cap}$ is supported on the finite set of primes $\ell \mid \Delta_F$, and $\sum_\ell \mathrm{cap}(\ell)\log \ell = \frac{1}{2\,s.n}\sum_\ell v_\ell(\Delta_F)\log \ell = \frac{1}{2\,s.n}\log|\Delta_F|$.

(2) Let $d_{\max}(X) := \max_j |X - \beta_j|$. For any $u, v \in \{1, \dots, k\}$, $|X - \beta_u| \le |X - \beta_v| + |\beta_v - \beta_u| \le d_{\min}(X) + D_{\mathrm{root}}(F) < (1 + 1/\lambda)\,d_{\min}(X)$. Since $|\tilde{d} Y| = \prod_{u=1}^k |X - \beta_u| \ge d_{\min}(X)^k$, we have $d_{\min}(X) \le |\tilde{d} Y|^{1/k}$, whence
$$d_{\max}(X) < \left(1 + \frac{1}{\lambda}\right)|\tilde{d} Y|^{1/k}, \qquad D_{\mathrm{root}}(F) < \frac{1}{\lambda}|\tilde{d} Y|^{1/k}.$$
For every $i = (r, s, \epsilon) \in \iota$ and every $\sigma : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$, $\sigma$ fixes $X$ and permutes the roots $\{\beta_j\}$, so
$$\|\sigma(a_i)\|^{2/s.n} + \|\sigma(b_i)\|^{2/s.n} = |X - \sigma(\beta_s)|^{1/s.n} + |\sigma(\beta_r) - \sigma(\beta_s)|^{1/s.n} \le d_{\max}(X)^{1/s.n} + D_{\mathrm{root}}(F)^{1/s.n} < e^A.$$
Taking logarithms yields (H7).

(3) Since $c_{\mathrm{arch}}^{(s)}(\lambda) > 0$ and $|\tilde{d}| \ge 1$, the inequality $A < 9 + \frac{1}{2\,s.n}\log|\Delta_F|$ implies $\frac{1}{s.n\cdot k}\log|Y| < 9 + \frac{1}{2\,s.n}\log|\Delta_F|$, and multiplying by $s.n\cdot k$ gives $\log|Y| < 9\,s.n\cdot k + \frac{k}{2}\log|\Delta_F|$. $\square$

### 4.5 Proofs of Theorem 1, Corollary 1a, Theorem 2, and Corollary 2a

*Proof of Theorem 1 (`Q4`, $s = \text{square}$, $s.n = 2$, $r_0 \ge 4$).* Fix $x \in \mathbb{Z}$ and $r_0$-full $Y \in \mathbb{Z}\setminus\{0\}$ with $d Y = f(x)$, and write $r := r_{r_0}^{(\mathrm{sq})}(q)$ and $\mu := r - 1/4 > 0$.

**Case 1 (Small-distance regime: $d_{\min}(X) \le 1000\,D_{\mathrm{root}}$).** Pick $i_*$ with $|X - \beta_{i_*}| = d_{\min}(X) \le 1000\,D_{\mathrm{root}}$. Then for every $j \in \{1, \dots, k\}$, $|X - \beta_j| \le |X - \beta_{i_*}| + |\beta_{i_*} - \beta_j| \le 1001\,D_{\mathrm{root}}$. Multiplying over $j = 1, \dots, k$ gives $|\tilde{d} Y| = |F(X)| \le (1001\,D_{\mathrm{root}})^k$, hence $\log|Y| \le k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|$.

**Case 2 (Large-distance regime: $d_{\min}(X) > 1000\,D_{\mathrm{root}}$).** Take $\lambda = 1000$ in Lemma 7. If $A < 9 + \frac{1}{4}\log|\Delta_F|$, Lemma 7(3) gives $\log|Y| < 18k + \frac{k}{2}\log|\Delta_F|$. We check that this is strictly smaller than $U_1(k, r_0; \tilde{d}, \Delta_F)$ for every $k \ge 2$ and every valid $q$: on `Q4`, $\max_{q > 1} r_\infty^{(\mathrm{sq})}(q) < 0.305$, so $\mu < 0.055$, while $\log(4k(k-1)) + \mathrm{budget}(q) \ge \log 8 + \min_{q > 1}\mathrm{budget}(q) > 2.079 - 0.76 = 1.319$ and $3\log 2 > 2.079$, giving
$$C_1(k, r_0) > \frac{k}{2\cdot 0.055}(3\log 2 + 1.319) > 30 k > 18 k, \qquad \frac{k}{2\mu} > \frac{k}{0.11} > 9 k > \frac{k}{2}$$
(also explicitly asserted in 50-digit and 60-digit interval arithmetic in `optimize_q4.py` and `verifier_exact.py`).

Hence we may assume (H9): $9 + \sum_\ell \mathrm{cap}(\ell)\log \ell \le A$. We construct a finitely supported function $g : \{\text{primes}\} \to \mathbb{R}$ satisfying (H8) and bound the per-prime **deficit**
$$\mathrm{Def}(\ell) := \frac{2r}{k}\,v_\ell(Y) - g(\ell)$$
for every prime $\ell$ and every embedding $\sigma : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}}_\ell$. Recall $s.\mathrm{padMin} \ge 0$ everywhere by Lemma 4(4), and $v_\ell(Y) \le M_\ell = v_\ell(\tilde{d} Y)$.

- **Subcase 2.1 (Good primes: $\ell \nmid 2\tilde{d}\Delta_F$).** Here $w_\ell = 0$, $\mathrm{wild} = \mathrm{vd} = \mathrm{vf} = 0$, $\Delta_\ell = 0$, and $M_\ell = v_\ell(Y)$.
  - If $M_\ell = 0$: every $i \in \iota$ has $\mathrm{JExact}_\ell(r_i, 0, 0)$ (Lemma 4(2)), so `.inactive` gives $d_i = 0$ and we set $g(\ell) = 0$ ($\mathrm{Def}(\ell) = 0$).
  - If $M_\ell \ge 1$: because $Y$ is $r_0$-full, $M_\ell = v_\ell(Y) \ge r_0 \ge 4$. For each of the $k-1$ pairs $(i_0, s)$ ($s \neq i_0$), Lemma 5 gives active bounds with $m = t_{\mathrm{eff}} = M_\ell \ge r_0$, $\mathrm{depth} = M_\ell$. Applying `.active` with $c = M_\ell$, $d = M_\ell - 1$ (valid since $0 < d < c$ and $1 - 1/M_\ell \ge 1 - 1/r_0$, and $\mathrm{score}(q, \sigma, c, d) = c\cdot \mathrm{score}(q, \sigma, 1, d/c)$ is increasing in $d/c$) yields sum $\ge 4r M_\ell$ over the two signs $\epsilon = \pm 1$. For the $2(k-1)$ pairs $(r, i_0, \epsilon)$ ($r \neq i_0$), Lemma 4(2) gives $\mathrm{JExact}_\ell(r_i, M_\ell/2, M_\ell/2 - 1)$, so `.inactive` gives $d_i = \min(0, -1 + M_\ell/4) = 0$ (since $M_\ell \ge 4$). For the remaining $2(k-1)(k-2)$ pairs $(r, s, \epsilon)$ ($r, s \neq i_0$), Lemma 4(2) gives $\mathrm{JExact}_\ell(r_i, 0, 0)$, so `.inactive` gives $d_i = 0$. Averaging over $|\iota| = 2k(k-1)$ allows $g(\ell) = \frac{(k-1)\cdot 4r M_\ell}{2k(k-1)} = \frac{2r}{k} v_\ell(Y)$, hence $\mathrm{Def}(\ell) = 0$.

- **Subcase 2.2 (Multiplier primes: $\ell \mid \tilde{d}$, $\ell \nmid 2\Delta_F$).** Again $w_\ell = \mathrm{wild} = \mathrm{vd} = \mathrm{vf} = \Delta_\ell = 0$.
  - If $v_\ell(Y) > 0$: then $M_\ell \ge v_\ell(Y) \ge r_0 \ge 4$, so the exact same pairing as Subcase 2.1 yields $g(\ell) = \frac{2r}{k} M_\ell \ge \frac{2r}{k} v_\ell(Y)$ and $\mathrm{Def}(\ell) \le 0$.
  - If $v_\ell(Y) = 0$ and $v_\ell(\tilde{d}) \ge 4$: then $M_\ell = v_\ell(\tilde{d}) \ge 4$. Setting **every** element of $\iota$ inactive gives $d_i = 0$ for all $s \neq i_0$ (since $v_s = e_{rs} = L_{rs} = 0$) and $d_i = \min(0, -1 + M_\ell/4) = 0$ for all $s = i_0$. Hence $g(\ell) = 0 = \frac{2r}{k} v_\ell(Y)$ and $\mathrm{Def}(\ell) = 0$.
  - If $v_\ell(Y) = 0$ and $1 \le v_\ell(\tilde{d}) \le 3$ (so $\ell \mid \operatorname{rad}_{<4}(\tilde{d})$): setting all elements inactive gives $d_i = 0$ for $s \neq i_0$ and $d_i = \min(0, -1 + M_\ell/4) \ge -3/4$ for the $2(k-1)$ elements with $s = i_0$. Averaging over $2k(k-1)$ allows $g(\ell) = -\frac{3}{4k}$, so $\mathrm{Def}(\ell) = \frac{3}{4k}$.

- **Subcase 2.3 (Odd discriminant primes: $\ell \ge 3$, $\ell \mid \Delta_F$, so $\Delta_\ell \ge 1$).** Here $w_\ell = \mathrm{wild} = \mathrm{vd} = \mathrm{vf} = 0$, and $L_{rs} = \Delta_\ell$ for every pair $(r, s)$ (since $\Delta_\ell \ge 1$).
  - If $M_\ell \le 2\Delta_\ell$: setting every element of $\iota$ inactive gives $d_i = \min(0, -\Delta_\ell + |v_s - e_{rs}|/4) \ge -\Delta_\ell$, so we take $g(\ell) = -\Delta_\ell$ and
    $$\mathrm{Def}(\ell) \le \frac{2r}{k}(2\Delta_\ell) + \Delta_\ell = \left(\frac{4r}{k} + 1\right)\Delta_\ell.$$
  - If $M_\ell \ge 2\Delta_\ell + 1$: then $t_{\mathrm{eff}} = M_\ell - 2\Delta_\ell + 1 \ge 2 > 0$. By Lemma 5, each of the $k-1$ pairs $(i_0, s)$ ($s \neq i_0$) activates with $c = \mathrm{depth} = t_{\mathrm{eff}} \ge 2$ and $d = c - 1 \ge 1$ (valid since $0 = \mathrm{vd} < t_{\mathrm{eff}}$). By Lemma 6 ($c \ge 2$ Activation Lemma), the two signs sum to
    $$\mathrm{score}(q, \sigma_+, c, c - 1) + \mathrm{score}(q, \sigma_-, c, c - 1) > 4r(c - 1) = 4r(M_\ell - 2\Delta_\ell).$$
    The remaining $2(k-1)^2$ inactive elements each satisfy $d_i \ge -\Delta_\ell$. Averaging over $2k(k-1)$ gives
    $$g(\ell) \ge \frac{(k-1)\cdot 4r(M_\ell - 2\Delta_\ell) - 2(k-1)^2\Delta_\ell}{2k(k-1)} = \frac{2r}{k} M_\ell - \left(\frac{4r}{k} + \frac{k-1}{k}\right)\Delta_\ell,$$
    so $\mathrm{Def}(\ell) \le \left(\frac{4r}{k} + \frac{k-1}{k}\right)\Delta_\ell < \left(\frac{4r}{k} + 1\right)\Delta_\ell$.
  In both branches, **$\mathrm{Def}(\ell) \le \left(\frac{4r}{k} + 1\right)\Delta_\ell$ with no constant term (hence zero $\operatorname{rad}(\Delta_F)$ factor)**.

- **Subcase 2.4 (The prime $\ell = 2$).** Here $w_2 = 1$, $\mathrm{wild} = \mathrm{vd} = 1$, $\mathrm{vf}(\mathrm{true}) = 1$, $\mathrm{vf}(\mathrm{false}) = 1/2$, so $2\,\mathrm{vf}(\mathrm{true}) + 2\,\mathrm{vf}(\mathrm{false}) = 3$.
  - If $\Delta_2 \ge 1$: every element has relative loss $D = \Delta_2 + 1$, so `.inactive` gives $d_i \ge \min(-1, -(\Delta_2 + 1)) = -(\Delta_2 + 1)$.
    - For $M_2 \le 2\Delta_2 + 3$: setting all elements inactive gives $g(2) = -(\Delta_2 + 1)$ and
      $$\mathrm{Def}(2) \le \frac{2r}{k}(2\Delta_2 + 3) + \Delta_2 + 1 = \left(\frac{4r}{k} + 1\right)\Delta_2 + \frac{6r}{k} + 1.$$
    - For $M_2 \ge 2\Delta_2 + 4$: then $t_{\mathrm{eff}} = M_2 - 2\Delta_2 + 1 \ge 5 > 2 w_2$, so Lemma 5 gives $m = t_{\mathrm{eff}} - 1 = M_2 - 2\Delta_2 \ge 4$, satisfying $\mathrm{vd} = 1 < 3 \le m - \mathrm{wild}$. The depths are $c_1 := \mathrm{depth}(\mathrm{true}) = m - 2 = M_2 - 2\Delta_2 - 2 \ge 2$ and $c_2 := \mathrm{depth}(\mathrm{false}) = m - 1 = c_1 + 1 \ge 3$. Applying `.active` with $(c_1, c_1 - 1)$ and $(c_2, c_2 - 1)$ and Lemma 6 gives sum $\ge 3 + 4r(c_1 - 1) = 3 + 4r(M_2 - 2\Delta_2 - 3)$ per active pair, while the $2(k-1)^2$ inactive elements give $\ge -(\Delta_2 + 1)$ each. Thus
      $$\mathrm{Def}(2) \le \left(\frac{4r}{k} + \frac{k-1}{k}\right)\Delta_2 + \frac{6r}{k} + \frac{2k - 5}{2k} < \left(\frac{4r}{k} + 1\right)\Delta_2 + \frac{8r}{k} + 2.$$
  - If $\Delta_2 = 0$: every element has relative loss $D \le 1 + w_2 = 2$, so `.inactive` gives $d_i \ge -2$.
    - For $M_2 \le 4$: all inactive gives $g(2) = -2$ and $\mathrm{Def}(2) \le \frac{8r}{k} + 2$.
    - For $M_2 \ge 5$: $t_{\mathrm{eff}} = M_2 \ge 5 > 2 w_2$, $m = M_2 - 1 \ge 4$, $c_1 = M_2 - 3 \ge 2$, $c_2 = M_2 - 2 \ge 3$. Lemma 6 gives $3 + 4r(M_2 - 4)$ per active pair, while the $2(k-1)$ elements with $s = i_0$ have $d_i = \min(-1, -2 + M_2/4) = -1$ and the $2(k-1)(k-2)$ elements with $r, s \neq i_0$ have $d_i = -1$. Hence $\mathrm{Def}(2) \le \frac{8r}{k} + \frac{2k - 5}{2k} < \frac{8r}{k} + 2$.
  In every case at $\ell = 2$, $\mathrm{Def}(2) \le \left(\frac{4r}{k} + 1\right)\Delta_2 + \frac{8r}{k} + 2$.

Note that $g(\ell) = 0$ for all $\ell \nmid 2\tilde{d} Y \Delta_F$, so $g$ has finite support (H6). Applying `Global Shape.Local` (Section 2.2) with $|R| \le 4k(k-1)$ (so $\frac{s.n\cdot |R|}{2} \le 4k(k-1)$) and rearranging $\frac{2r}{k}\log|Y| - \sum_\ell \mathrm{Def}(\ell)\log \ell = \sum_\ell g(\ell)\log \ell \le A + \log 2 + \max(0, \log(4k(k-1)) + \mathrm{budget}(q))$ gives
$$\begin{aligned}\frac{2\mu}{k}\log|Y| \le{}& \frac{1}{2k}\log|\tilde{d}| + \frac{3}{4k}\log\operatorname{rad}_{<4}(\tilde{d}) + \left(\frac{4r}{k} + 1\right)\log|\Delta_F| + \log 2\\ &+ \max\bigl(0, \log(4k(k-1)) + \mathrm{budget}(q)\bigr) + \left(\frac{8r}{k} + 2\right)\log 2 + c_{\mathrm{arch}}^{(\mathrm{sq})}(1000).\end{aligned}$$
Dividing by $\frac{2\mu}{k} > 0$ yields $\log|Y| \le U_1(k, r_0; \tilde{d}, \Delta_F)$. The bound on $|x|$ is Lemma 1. $\square$

*Proof of Corollary 1a.* Set $Y := y^m$. Since $m \ge m_0 \ge 4$, $Y$ is $m_0$-full, so Theorem 1 with $r_0 = m_0$ and the chosen $q$ bounds $\log|Y| = m\log|y|$. Since $|y| \ge 2$, $m \le \frac{\log|Y|}{\log 2}$. $\square$

*Proof of Theorem 2 (`H6`, $s = \text{hex}$, $s.n = 3$, $r_0 \ge 6$) and Corollary 2a.* Write $r := r_{r_0}^{(\mathrm{hex})}(q)$ and $\nu := r - 1/6 > 0$. Case 1 ($d_{\min}(X) \le 1000\,D_{\mathrm{root}}$) is identical to Theorem 1. In Case 2 ($d_{\min}(X) > 1000\,D_{\mathrm{root}}$), Lemma 7 gives $A = \frac{1}{3k}\log|\tilde{d} Y| + c_{\mathrm{arch}}^{(\mathrm{hex})}(1000)$ and $\sum_\ell \mathrm{cap}(\ell)\log \ell = \frac{1}{6}\log|\Delta_F|$. If $A < 9 + \frac{1}{6}\log|\Delta_F|$, Lemma 7(3) gives $\log|Y| < 27k + \frac{k}{2}\log|\Delta_F|$, which is strictly dominated by $U_2(k, r_0; \tilde{d}, \Delta_F)$ (since $\nu < 0.07$ and the bracket in $C_2$ exceeds $4.9$, giving $C_2(k, r_0) > 35 k > 27 k$ and $\frac{k}{2\nu} > 7k > \frac{k}{2}$; also asserted in 50-digit and 60-digit interval arithmetic in `optimize_q4.py` and `verifier_exact.py`). Assuming (H9), we bound $\mathrm{Def}(\ell) := \frac{2r}{k} v_\ell(Y) - g(\ell)$ prime by prime:

- **$\ell \nmid 6\tilde{d}\Delta_F$:** Identical to Subcase 2.1, except inactive pairs $(r, i_0, \epsilon)$ have $d_i = \min(0, -1 + M_\ell/6) = 0$ because $M_\ell \ge r_0 \ge 6$; hence $\mathrm{Def}(\ell) = 0$.
- **$\ell \mid \tilde{d}$, $\ell \nmid 6\Delta_F$:** If $v_\ell(Y) > 0$, then $M_\ell \ge 6$ gives $\mathrm{Def}(\ell) \le 0$. If $v_\ell(Y) = 0$ and $v_\ell(\tilde{d}) \ge 6$, all inactive gives $d_i = \min(0, -1 + M_\ell/6) = 0$ for $s = i_0$ and $d_i = 0$ for $s \neq i_0$, so $\mathrm{Def}(\ell) = 0$. If $v_\ell(Y) = 0$ and $1 \le v_\ell(\tilde{d}) \le 5$ (so $\ell \mid \operatorname{rad}_{<6}(\tilde{d})$), all inactive gives $d_i \ge -5/6$ on the $2(k-1)$ elements with $s = i_0$ and $0$ elsewhere, giving $\mathrm{Def}(\ell) \le \frac{5}{6k}$.
- **$\ell \ge 5$, $\ell \mid \Delta_F$ ($\Delta_\ell \ge 1$):** Here $w_\ell = \mathrm{wild} = \mathrm{vd} = \mathrm{vf} = 0$. Exactly as in Subcase 2.3, both $M_\ell \le 2\Delta_\ell$ (all inactive, $d_i \ge -\Delta_\ell$) and $M_\ell \ge 2\Delta_\ell + 1$ ($t_{\mathrm{eff}} = M_\ell - 2\Delta_\ell + 1 \ge 2$, active with Lemma 6) yield $\mathrm{Def}(\ell) \le \left(\frac{4r}{k} + 1\right)\Delta_\ell$ with zero $\operatorname{rad}(\Delta_F)$ term.
- **$\ell = 2$ ($w_2 = 1$, $\mathrm{wild} = \mathrm{vd} = \mathrm{vf} = 0$):**
  - If $\Delta_2 \ge 1$: all elements have loss $D = \Delta_2 + 1$. For $M_2 \le 2\Delta_2 + 1$, all inactive gives $\mathrm{Def}(2) \le \frac{2r}{k}(2\Delta_2 + 1) + \Delta_2 + 1 = (\frac{4r}{k} + 1)\Delta_2 + \frac{2r}{k} + 1$. For $M_2 \ge 2\Delta_2 + 2$, $t_{\mathrm{eff}} = M_2 - 2\Delta_2 + 1 \ge 3 > 2 w_2$, Lemma 5 gives $m = \mathrm{depth} = M_2 - 2\Delta_2 \ge 2 > 0$, and Lemma 6 gives $\mathrm{Def}(2) \le (\frac{4r}{k} + \frac{k-1}{k})\Delta_2 + \frac{2r}{k} + \frac{k-1}{k}$.
  - If $\Delta_2 = 0$: loss $D \le 2$, so every inactive element has $d_i \ge -2$. For $M_2 \le 2$, all inactive gives $\mathrm{Def}(2) \le \frac{4r}{k} + 2$. For $M_2 \ge 3$, $t_{\mathrm{eff}} = M_2 \ge 3 > 2 w_2$, $m = \mathrm{depth} = M_2 - 1 \ge 2$, and Lemma 6 gives $> 4r(M_2 - 2)$ per active pair. The $2(k-1)$ inactive elements with $s = i_0$ have $|m| = M_2/2$ and loss $2$, so $d_i = \min(0, -2 + M_2/6) \ge -\frac{3}{2}$ (the value $-\frac{3}{2}$ is attained at $M_2 = 3$); the $2(k-1)(k-2)$ elements with $r, s \ne i_0$ have $m = 0$, loss $1$ and $d_i = -1$. Averaging over $2k(k-1)$ gives $\mathrm{Def}(2) \le \frac{4r}{k} + \frac{(k - 2) + 3/2}{k} = \frac{4r}{k} + \frac{2k - 1}{2k} < \frac{4r}{k} + 2$.
  Thus $\mathrm{Def}(2) \le (\frac{4r}{k} + 1)\Delta_2 + \frac{4r}{k} + 2$ in all cases.
- **$\ell = 3$ ($w_3 = 0$, $\mathrm{wild} = 1$, $\mathrm{vd} = 1/2$, $\mathrm{vf}(\mathrm{true}) = 1/2$, $\mathrm{vf}(\mathrm{false}) = 0$, so $2\,\mathrm{vf}$ sum $= 1$):**
  - If $\Delta_3 \ge 1$: inactive elements satisfy $d_i \ge \min(-1/2, 1/2 - 1 - \Delta_3) = -(\Delta_3 + 1/2)$. For $M_3 \le 2\Delta_3 + 2$, all inactive gives $\mathrm{Def}(3) \le (\frac{4r}{k} + 1)\Delta_3 + \frac{4r}{k} + \frac{1}{2}$. For $M_3 \ge 2\Delta_3 + 3$, $t_{\mathrm{eff}} = M_3 - 2\Delta_3 + 1 \ge 4$, so $m = t_{\mathrm{eff}}$ satisfies $m - \mathrm{wild} \ge 3 > 1/2 = \mathrm{vd}$, with $c_1 = \mathrm{depth}(\mathrm{true}) = M_3 - 2\Delta_3 - \frac{1}{2} \ge \frac{5}{2} > 2$ and $c_2 = \mathrm{depth}(\mathrm{false}) = c_1 + 1$. By Lemma 6, active pairs contribute $\ge 1 + 4r(M_3 - 2\Delta_3 - \frac{3}{2})$, so $\mathrm{Def}(3) \le (\frac{4r}{k} + \frac{k-1}{k})\Delta_3 + \frac{3r}{k} + \frac{k-2}{2k}$.
  - If $\Delta_3 = 0$: loss $D \le 1$, so inactive elements satisfy $d_i \ge -3/2$. For $M_3 \le 3$, all inactive gives $\mathrm{Def}(3) \le \frac{6r}{k} + \frac{3}{2}$. For $M_3 \ge 4$, $m = t_{\mathrm{eff}} = M_3 \ge 4$, $c_1 = M_3 - 3/2 \ge 5/2 > 2$, $c_2 = M_3 - 1/2$, and Lemma 6 gives $\mathrm{Def}(3) \le \frac{5r}{k} + \frac{3k - 4}{2k}$.
  Thus $\mathrm{Def}(3) \le (\frac{4r}{k} + 1)\Delta_3 + \frac{6r}{k} + \frac{3}{2}$ in all cases.

Applying `Global Shape.Local` with $\frac{s.n\cdot |R|}{2} \le 6k(k-1)$, $s.\delta = \frac{1}{2}\log 3$, and dividing by $\frac{2\nu}{k} > 0$ yields Theorem 2. Corollary 2a follows immediately from $Y = y^m$ and $|y| \ge 2$. $\square$

### 4.6 Proof of Theorem 3 and Corollary 3b

*Proof of Theorem 3 (Coprime $x^2 + D = Y$, $\gcd(x, D) = 1$, $Y$ $r_0$-full).* Set $\beta_1 = \sqrt{-D}$, $\beta_2 = -\sqrt{-D}$, so $F(x) = x^2 + D = (x - \beta_1)(x - \beta_2) = Y$, with $\beta_1 - \beta_2 = 2\sqrt{-D}$. As in Lemma 4 ($k = 2$, $|\iota| = 4$), set
$$a_{1, \pm} := \pm\sqrt{x + \sqrt{-D}},\quad b_{1, \pm} := \sqrt{2\sqrt{-D}}, \qquad a_{2, \pm} := \pm\sqrt{x - \sqrt{-D}},\quad b_{2, \pm} := \sqrt{-2\sqrt{-D}},$$
and $R = R_0 \cup R_0^{-1}$ ($|R| \le 8$, so $\frac{s.n\cdot |R|}{2} \le 8$ for `Q4` and $\le 12$ for `H6`). By Lemma 7(1), (H1)–(H4) hold since $Y \neq 0$.

**Archimedean bound (H7) and (H9) threshold.**
- If $D > 0$, then $Y = x^2 + D \ge D > 0$, so $|x \pm i\sqrt{D}| = \sqrt{Y}$ and $|2 i\sqrt{D}| = 2\sqrt{D} \le 2\sqrt{Y}$. Hence for every $i \in \iota$ and $\sigma : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$,
  $$\|\sigma(a_i)\|^{2/s.n} + \|\sigma(b_i)\|^{2/s.n} = Y^{1/(2\,s.n)} + (2\sqrt{D})^{1/s.n} \le \bigl(1 + 2^{1/s.n}\bigr)\,Y^{1/(2\,s.n)},$$
  giving (H7) with $A := \frac{1}{2\,s.n}\log Y + \log(1 + 2^{1/s.n})$ (independent of $|D|$).
- If $D < 0$: if $|Y| \le |D|$, the stated bound holds immediately. Assume $|Y| > |D|$. Since $Y = x^2 - |D| \ge -|D|$, we must have $Y > |D| > 0$, hence $x^2 = Y + |D| < 2Y$, so $|x| < \sqrt{2Y}$. Thus $|x \pm \sqrt{|D|}| \le |x| + \sqrt{|D|} < (\sqrt{2} + 1)\sqrt{Y}$ and $|2\sqrt{|D|}| < 2\sqrt{Y}$, giving (H7) with $A := \frac{1}{2\,s.n}\log Y + \log\bigl((\sqrt{2} + 1)^{1/s.n} + 2^{1/s.n}\bigr)$.

**Padding cap (`cap`) at every prime $\ell$.**
- If $\ell$ is odd and $\ell \nmid D$: $v_\ell(2\sqrt{-D}) = 0 \implies s.\mathrm{padMin} = 0$.
- If $\ell$ is odd and $\ell \mid D$: since $\gcd(x, D) = 1$, $\ell \nmid x$, so $v_\ell(x \pm \sqrt{-D}) = 0 \implies s.\mathrm{padMin} = 0$.
- If $\ell = 2$: if $2 \mid D$ or $2 \nmid Y$, then $v_2(x \pm \sqrt{-D}) = 0 \implies s.\mathrm{padMin} = 0$. If $2 \nmid D$ and $2 \mid Y$ (so $x, D$ odd and $M_2 := v_2(Y) \ge r_0 \ge 4$), then $v_2(2\sqrt{-D}) = 1$, while $(x + \sqrt{-D}) - (x - \sqrt{-D}) = 2\sqrt{-D}$ and $v_2(x + \sqrt{-D}) + v_2(x - \sqrt{-D}) = M_2 \ge 4$ force $\{v_2(x + \sqrt{-D}), v_2(x - \sqrt{-D})\} = \{1, M_2 - 1\}$. Hence $\min(v_2(a_i), v_2(b_i)) = 1/2$ for all $i \in \iota$, giving $s.\mathrm{padMin} = \frac{1}{s.n}$ (i.e., $1/2$ on `Q4`, $1/3$ on `H6`).

Therefore we set $\mathrm{cap}(2) := 1/s.n$ and $\mathrm{cap}(\ell) := 0$ for all odd $\ell$, giving $\sum_\ell \mathrm{cap}(\ell)\log \ell = \frac{1}{s.n}\log 2$. If $A < 9 + \frac{1}{s.n}\log 2$, then $\frac{1}{2\,s.n}\log Y < 9 + \frac{1}{s.n}\log 2$, so $\log Y < 18\,s.n + 2\log 2$ ($36 + 2\log 2 < 37.4$ on `Q4`, $54 + 2\log 2 < 55.4$ on `H6`), which is strictly smaller than every $C_{\mathrm{pos}}$ in Table 3 ($\ge 84.74$). Thus we may assume (H9).

**Prime-by-prime local analysis (note $k = 2$, so $\frac{2r}{k} = r$).**
1. **Odd $\ell \nmid D$:**
   - For `Q4` (all odd $\ell \nmid D$) and `H6` ($\ell \ge 5, \ell \nmid D$): $\Delta_\ell = 0$, $w_\ell = \mathrm{wild} = \mathrm{vd} = \mathrm{vf} = 0$, so Subcase 2.1 gives $\mathrm{Def}(\ell) = 0$.
   - For `H6` at $\ell = 3$ with $3 \nmid D$ ($\mathrm{wild} = 1$, $\mathrm{vd} = 1/2$, $\mathrm{vf}(\mathrm{true}) = 1/2$, $\mathrm{vf}(\mathrm{false}) = 0$, $w_3 = 0$):
     - If $M_3 = 0$: all inactive gives $d_i = \min(-1/2, -1/2) = -1/2$, so $\mathrm{Def}(3) = 1/2$.
     - If $M_3 \ge r_0 \ge 6$: Lemma 5 gives active pair with $m = M_3$, $c_1 = M_3 - 3/2$, $c_2 = M_3 - 1/2$, and $2\,\mathrm{vf}$ sum $= 1$; inactive pair has $d_i = \min(-1/2, -3/2 + M_3/6) = -1/2$ (since $M_3 \ge 6$). For $M_3 \ge r_0 + 2$, $c_1 \ge r_0 + 1/2$ and $(c_1 - 1)/c_1 \ge 1 - 1/r_0$, so $\mathrm{score}_+(c_1, c_1 - 1) + \mathrm{score}_-(c_2, c_2 - 1) \ge 4r(M_3 - 3/2)$, giving $g(3) \ge \frac{1 + 4r(M_3 - 3/2) - 1}{4} = r(M_3 - 3/2)$ and $\mathrm{Def}(3) \le \frac{3}{2} r < 0.36 < \frac{1}{2}$. For $M_3 \in \{r_0, r_0 + 1, r_0 + 2, r_0 + 3\}$, exact 50-digit and 60-digit interval evaluation (`optimize_q4.py`, `verifier_exact.py`) confirms $\mathrm{Def}(3) \le 1/2$ in every case.
2. **Odd $\ell \mid D$:** Let $e := v_\ell(D) \ge 1$. Since $\gcd(x, D) = 1$, $\ell \nmid x$ and $M_\ell = v_\ell(Y) = 0$. Applying `JExact.of_pow` (`Jets/Algebra.lean:261`) with $n = 2$ ($\mathrm{VExact}_\ell(2, 0)$) to $(\sqrt{-D})^2 = -D$ (which satisfies $\mathrm{JExact}_\ell(-D, e, e - 1)$ by `JExact.intCast` regardless of the size of $e$) yields
   $$\mathrm{JExact}_\ell\!\left(\sqrt{-D},\; \frac{e}{2},\; \frac{e}{2} - 1\right).$$
   Since $\mathrm{JExact}_\ell(x, 0, 0)$ and $e/2 \ge 1/2 > 0$, `JExact.add_of_lt` / `sub_of_lt` (`Jets/Algebra.lean:190–198`) gives $\mathrm{JExact}_\ell(x \pm \sqrt{-D}, 0, \min(0, e/2 - 1))$, whose relative loss is $\le 1/2 \le 1$. Meanwhile $2\sqrt{-D}$ has valuation $e/2$ and relative loss $1$ (`JExact.mul_loss`). Hence $t_i = (x \pm \sqrt{-D})/(\pm 2\sqrt{-D})$ has valuation $-e/2$ and relative loss $\le 1$, and `JExact.of_pow` ($w_\ell = 0$) gives $\mathrm{JExact}_\ell(r_i, -e/4, -e/4 - 1)$ for all $i \in \iota$. Plugging $m = -e/4$ ($|m| = e/4$) and $D_{\mathrm{loss}} = 1$ into `.inactive`:
   - On `Q4` ($s.n = 2$, $\mathrm{wild} = \mathrm{vd} = 0$): $d_i = \min(0, -1 + e/8) \ge -7/8$ (and $d_i = 0$ whenever $e \ge 8$), so $\mathrm{Def}(\ell) \le 7/8$.
   - On `H6` for $\ell \ge 5$ ($s.n = 3$, $\mathrm{wild} = \mathrm{vd} = 0$): $d_i = \min(0, -1 + e/12) \ge -11/12$ (and $d_i = 0$ whenever $e \ge 12$), so $\mathrm{Def}(\ell) \le 11/12$.
   - On `H6` for $\ell = 3$ ($s.n = 3$, $\mathrm{wild} = 1$, $\mathrm{vd} = 1/2$): $d_i = \min(-1/2, 1/2 - 1 - 1 + e/12) \ge -17/12 = -\frac{11}{12} - \frac{1}{2}$, so $\mathrm{Def}(3) \le \frac{11}{12} + \frac{1}{2}$.
   Combining with $\ell = 3 \nmid D$ above, on `H6` the deficit at $\ell = 3$ is at most $\frac{11}{12}\mathbf{1}_{3 \mid D} + \frac{1}{2}$.
3. **The prime $\ell = 2$ ($w_2 = 1$):** There are three exhaustive subcases:
   - **Subcase 2A ($2 \mid D$, $2 \nmid x$, $M_2 = 0$):** Let $e := v_2(D) \ge 1$. Applying `JExact.of_pow` with $n = 2$ (`VExact 2 2 1`) to $(\sqrt{-D})^2 = -D$ gives $\mathrm{JExact}_2(\sqrt{-D}, e/2, e/2 - 2)$ (relative loss $2$). Thus $x \pm \sqrt{-D}$ has valuation $0$ and derivative exponent $\min(0, e/2 - 2) \ge -3/2$ (relative loss $\le 3/2$), while $2\sqrt{-D}$ has valuation $1 + e/2$ and relative loss $2$ (`JExact.mul_loss`). Hence $t_i$ has valuation $-(1 + e/2)$ and relative loss $\le 2$, so $r_i$ has $|m| = \frac{1}{2} + \frac{e}{4} \ge \frac{3}{4}$ and relative loss $D_{\mathrm{loss}} = 2 + w_2 = 3$. By `.inactive`:
     - `Q4`: $d_i = \min(-1, -3 + \frac{1}{4} + \frac{e}{8}) \ge -\frac{21}{8}$, so $\mathrm{Def}(2) \le \frac{21}{8}$.
     - `H6`: $d_i = \min(0, -3 + \frac{1}{6} + \frac{e}{12}) \ge -\frac{11}{4}$, so $\mathrm{Def}(2) \le \frac{11}{4}$.
   - **Subcase 2B ($2 \nmid D$, $2 \nmid Y$, $M_2 = 0$, hence $x$ even):** Here $\delta = v_2(2\sqrt{-D}) = 1$, so Lemma 2 gives $\mathrm{JBound}_2(\sqrt{-D}, 0, -1)$, $x \pm \sqrt{-D}$ has valuation $0$ and loss $\le 1$, and $2\sqrt{-D}$ has $\mathrm{JExact}_2(2\sqrt{-D}, 1, 0)$ (because for any jet $j$, $\|2\,j.D(\sqrt{-D})\|_2 \le 2^{-1}\cdot 2 = 1$ and $\|\sqrt{-D}\,j.D(2)\|_2 \le 1$, so relative loss is $1$). Hence $t_i$ has valuation $-1$ and loss $\le 1 \le 2$, so $r_i$ has $|m| = 1/2$ and loss $\le 2 \le 3$. Using conservative $D_{\mathrm{loss}} = 3$ in `.inactive` gives $\mathrm{Def}(2) \le 3 - \frac{1}{4} = \frac{11}{4}$ on `Q4` and $\mathrm{Def}(2) \le 3 - \frac{1}{6} = \frac{17}{6}$ on `H6`.
   - **Subcase 2C ($2 \nmid D$, $2 \mid Y$, $M_2 \ge r_0$):** Here $x, D$ are odd, $s.\mathrm{padMin} = 1/s.n$ on all four elements of $\iota$, and WLOG $v_2(x + \sqrt{-D}) = M_2 - 1$, $v_2(x - \sqrt{-D}) = 1$. As in Subcase 2B, $\mathrm{JExact}_2(2\sqrt{-D}, 1, 0)$ (loss $1$) and $\mathrm{JExact}_2(x - \sqrt{-D}, 1, -1)$ (loss $2$), so `JExact.div_loss` on $x + \sqrt{-D} = Y / (x - \sqrt{-D})$ gives $\mathrm{JExact}_2(x + \sqrt{-D}, M_2 - 1, M_2 - 3)$ (loss $2$). Therefore:
     - Pair 1 ($r_{1, \pm}^2 = (x + \sqrt{-D})/(2\sqrt{-D})$) has $|m| = (M_2 - 2)/2$ and loss $D_{\mathrm{loss}} = 2 + 1 = 3$, so `.inactive` plus `padMin` gives $p_{1,\mathrm{in}} = 2\bigl(\min(-\mathrm{vd}, -3 + \frac{M_2 - 2}{2\,s.n}) + \frac{1}{s.n}\bigr)$.
     - Pair 2 ($t_2 = (x - \sqrt{-D})/(-2\sqrt{-D})$) has $v_2(t_2) = 0$ and loss $2$, so `.inactive` on $r_{2, \pm}$ ($m = 0$, $D_{\mathrm{loss}} = 3$) plus `padMin` gives $p_{2,\mathrm{in}} = 2(-3 + 1/s.n)$ ($-5$ on `Q4`, $-16/3$ on `H6`). Moreover $t_2 - 1 = (x + \sqrt{-D})/(-2\sqrt{-D})$ has $\mathrm{JExact}_2(t_2 - 1, M_2 - 2, M_2 - 4)$, so `JBound.mono` gives $\mathrm{JBound}_2(t_2 - 1, M_2 - 3, M_2 - 4)$ ($t_{\mathrm{eff}} = M_2 - 3$).
     - On `Q4`: whenever $M_2 \ge 7$, $t_{\mathrm{eff}} = M_2 - 3 \ge 4 > 2 w_2$, so Lemma 5 gives $m = M_2 - 4 \ge 3$ ($m - \mathrm{wild} = M_2 - 5 \ge 2 > 1 = \mathrm{vd}$), with $\mathrm{depth}(\mathrm{true}) = M_2 - 6$ and $\mathrm{depth}(\mathrm{false}) = M_2 - 5$. At $M_2 = 7$, `.light` on the short flag gives $2 + 0 = 2$ and `.active` on the long flag gives $1 + \mathrm{score}_-(2, 1)$, plus $2\,\mathrm{padMin} = 1$, totalling $4 + \mathrm{score}_-(2, 1)$. For $M_2 \ge 8$, `.active` on both flags plus $2\,\mathrm{vf} + 2\,\mathrm{padMin} = 4$ gives $4 + \mathrm{score}_+(M_2 - 6, M_2 - 7) + \mathrm{score}_-(M_2 - 5, M_2 - 6)$. For all $M_2 \ge 10$, Lemma 6 gives $\mathrm{score}_+ + \mathrm{score}_- > 4r(M_2 - 7)$ and $p_{1,\mathrm{in}} = -1$, so $g(2) \ge \frac{4 + 4r(M_2 - 7) - 1}{4} = r(M_2 - 7) + \frac{3}{4}$ and $\mathrm{Def}(2) \le 7r - \frac{3}{4} < 1.4 < \frac{11}{4}$. Checking every finite integer $M_2 \in [r_0, 15]$ in 50-digit and 60-digit `mpmath.iv` (`optimize_q4.py`, `verifier_exact.py`) certifies the exact worst-case $\mathrm{Def}_2$ in Table 3 ($\le 3.6392870$ at $r_0 = 4$ attained at $M_2 = 6$, and $\le 11/4 = 2.75$ for all $r_0 \ge 7$).
     - On `H6` ($r_0 \ge 6$): for every $M_2 \ge 6$, $t_{\mathrm{eff}} = M_2 - 3 \ge 3 > 2 w_2$, so Lemma 5 gives $m = \mathrm{depth} = M_2 - 4 \ge 2$ on both flags, plus $2\,\mathrm{padMin} = 2/3$. For all $M_2 \ge 20$, Lemma 6 gives $\mathrm{score}_+ + \mathrm{score}_- > 4r(M_2 - 5)$ and $p_{1,\mathrm{in}} = 2/3$, so $g(2) \ge r(M_2 - 5) + \frac{1}{3}$ and $\mathrm{Def}(2) \le 5r - \frac{1}{3} < 0.85 < \frac{17}{6}$. Checking every $M_2 \in [r_0, 22]$ in 50-digit and 60-digit `mpmath.iv` certifies $\mathrm{Def}(2) \le \frac{17}{6} \le 2.8333334$ uniformly for all $r_0 \ge 6$.

Applying `Global Shape.Local` and dividing by $r - \frac{1}{2\,s.n}$ yields Theorem 3 (with the $\operatorname{rad}_{>3}(D)$ variant on `H6` obtained by moving $\frac{11}{12}\log 3$ into the constant term). $\square$

*Proof of Corollary 3b.* For $f(x) = a_0 x^2 + a_1 x + a_2$, the monic rescaling is $F(X) = X^2 + a_1 X + a_0 a_2$ with $\Delta_F = a_1^2 - 4 a_0 a_2 = \Delta_f$ and roots $\beta_{1,2} = \frac{-a_1 \pm \sqrt{\Delta_f}}{2}$, so $D_{\mathrm{root}}(F) = |\beta_1 - \beta_2| = \sqrt{|\Delta_f|}$. Therefore the small-distance branch in Theorems 1 and 2 gives
$$\log|Y| \le 2\log(1001\sqrt{|\Delta_f|}) - \log|a_0 d| \le 2\log(1001) + \log|\Delta_f| < 13.82 + \log|\Delta_f|,$$
which is strictly smaller than both $U_1(2, 4) \ge 180.76581 + 66.614792\log|\Delta_f|$ and $U_2(2, 6) \ge 109.89283 + 24.331850\log|\Delta_f|$. $\square$

### 4.7 Proof of Calibration Proposition 4 ($x^2 - 2 = y^p$)

**Lemma 8 (Legendre continued-fraction reduction in $\mathbb{Z}[\sqrt{2}]$).** *Let $p \ge 5$ be an odd prime, and suppose $x, y \in \mathbb{Z}$ satisfy $x^2 - 2 = y^p$ with $x > 0$ and $y \ge 7$. Then there exist a sign $x' \in \{+x, -x\}$, an integer $r$ with $1 \le r \le (p-1)/2$, and coprime integers $a, b \in \mathbb{Z}$ with $b > 0$ such that $\pm(x' + \sqrt{2}) = \varepsilon^r (a + b\sqrt{2})^p$ (where $\varepsilon = 1 + \sqrt{2}$), hence $F_{p, r}(a, b) := \mathrm{coeff}_{\sqrt{2}}\bigl(\varepsilon^r(a + b\sqrt{2})^p\bigr) \in \{+1, -1\}$, satisfying:*
1. $\gcd(a, b) = 1$, $a^2 - 2 b^2 = (-1)^r y$, *and*
   $$1 \le b \le B_{\max}(p, r; Y_{\max}) := \left\lfloor \frac{\varepsilon^{r/p} + \varepsilon^{-r/p}}{2\sqrt{2}}\,(X_{\max} + \sqrt{2})^{1/p} \right\rfloor, \qquad X_{\max} := \sqrt{Y_{\max}^p + 2}.$$
2. *Define $\lambda_0 := (-1)^r \varepsilon^{-2r/p} \neq 1$, $\theta_r := \sqrt{2}\,(\lambda_0 + 1)/(\lambda_0 - 1)$, $u(x) := \bigl(\frac{x + \sqrt{2}}{x - \sqrt{2}}\bigr)^{1/p} > 1$, $\eta(x) := \frac{2\sqrt{2}}{x - \sqrt{2}} \in (0, 1/2)$, and $\mathrm{drho}(x) := \frac{1}{p}(1 - \eta(x))^{1/p - 1}\eta(x)$. Then $u(x) - 1 < \mathrm{drho}(x)$, and whenever $|\lambda_0|\,(u(x) - 1) < |\lambda_0 - 1|$, both signs $x' = \pm x$ satisfy*
   $$\left|\frac{a}{b} - \theta_r\right| \le \mathcal{E}(x) := \frac{2\sqrt{2}\,|\lambda_0|\,\bigl(u(x) - 1\bigr)}{\bigl(|\lambda_0 - 1| - |\lambda_0|\,(u(x) - 1)\bigr)\,|\lambda_0 - 1|} < \mathcal{E}_{\mathrm{drho}}(x) := \frac{2\sqrt{2}\,|\lambda_0|\,\mathrm{drho}(x)}{\bigl(|\lambda_0 - 1| - |\lambda_0|\,\mathrm{drho}(x)\bigr)\,|\lambda_0 - 1|}$$
   *(the second inequality holding whenever $|\lambda_0|\,\mathrm{drho}(x) < |\lambda_0 - 1|$). Set $x_{\min}(b) := \max\bigl(\sqrt{7^p + 2},\; x_{\mathrm{pow}}(b)\bigr)$ with $x_{\mathrm{pow}}(b) := \bigl(\frac{2\sqrt{2}\,b}{\varepsilon^{r/p} + \varepsilon^{-r/p}}\bigr)^p - \sqrt{2}$, and let $b_{\mathrm{cross}}$ be the unique positive solution of $x_{\mathrm{pow}}(b) = \sqrt{7^p + 2}$. Then for $p \ge 5$, both $b \mapsto b^2\,\mathcal{E}(x_{\mathrm{pow}}(b))$ and $b \mapsto b^2\,\mathcal{E}_{\mathrm{drho}}(x_{\mathrm{pow}}(b))$ are strictly decreasing for all $b \ge b_{\mathrm{cross}}$. Consequently, if $2 b^2\,\mathcal{E}_{\mathrm{drho}}(x_{\min}(b)) < 1$ holds for every integer $b \in [b_0, \min(B_{\max}, \lceil b_{\mathrm{cross}}\rceil)]$ and (when $\lceil b_{\mathrm{cross}}\rceil \le B_{\max}$) $2 \lceil b_{\mathrm{cross}}\rceil^2\,\mathcal{E}_{\mathrm{drho}}(x_{\mathrm{pow}}(\lceil b_{\mathrm{cross}}\rceil)) < 1$, then every solution with $b_0 \le b \le B_{\max}$ has $|a/b - \theta_r| < \frac{1}{2 b^2}$ and hence $a/b$ is a continued-fraction convergent of $\theta_r$.*

*Proof.* Since $x$ is odd, $\gcd(x + \sqrt{2}, x - \sqrt{2})$ divides $2\sqrt{2} = (\sqrt{2})^3$, while $2 \nmid (x^2 - 2) = y^p$, so $x + \sqrt{2}$ and $x - \sqrt{2}$ are coprime in the UFD $\mathbb{Z}[\sqrt{2}]$ (whose unit group is $\langle -1, \varepsilon\rangle$ with $N(\varepsilon) = -1$). Absorbing $-1 = (-1)^p$ and $p$-th powers of $\varepsilon$ into $(a_0 + b_0\sqrt{2})^p$ gives $x + \sqrt{2} = \varepsilon^{r_0}(a_0 + b_0\sqrt{2})^p$ with $a_0, b_0 \in \mathbb{Z}$, $|r_0| \le (p-1)/2$, and (taking norms) $a_0^2 - 2 b_0^2 = (-1)^{r_0} y$.

If $r_0 = 0$, equating $\sqrt{2}$-coefficients gives $1 = b_0\sum_{j=0}^{(p-1)/2} \binom{p}{2j+1} a_0^{p-1-2j} 2^j b_0^{2j}$; since $b_0 \mid 1$ forces $b_0 = \pm 1$, every summand is nonnegative (as $p - 1 - 2j$ and $2j$ are even) and the $j = (p-1)/2$ term alone is $2^{(p-1)/2} \ge 4 > 1$, contradiction. Thus $r := |r_0|$ satisfies $1 \le r \le (p-1)/2$.
- If $r_0 > 0$: set $x' := x > 0$ and $(a_1, b_1) := (a_0, b_0)$, so $x' + \sqrt{2} = \varepsilon^r(a_1 + b_1\sqrt{2})^p$.
- If $r_0 < 0$: applying Galois conjugation $\overline{\cdot}$ ($\sqrt{2} \mapsto -\sqrt{2}$, with $\overline{\varepsilon^{-r}} = (-1)^r\varepsilon^r$) to $x + \sqrt{2} = \varepsilon^{-r}(a_0 + b_0\sqrt{2})^p$ and multiplying by $-1 = (-1)^p$ gives
  $$-x + \sqrt{2} = \varepsilon^r\bigl((-1)^{r+1}(a_0 - b_0\sqrt{2})\bigr)^p = \varepsilon^r(a_1 + b_1\sqrt{2})^p,$$
  so we set $x' := -x < 0$ and $(a_1, b_1) := ((-1)^{r+1} a_0,\; (-1)^r b_0)$.

In both branches, $x' + \sqrt{2} = \varepsilon^r(a_1 + b_1\sqrt{2})^p$ with $|x'| = x$, $a_1^2 - 2 b_1^2 = a_0^2 - 2 b_0^2 = (-1)^r y$, and $F_{p, r}(a_1, b_1) = +1$. Because $\gcd(a_1, b_1)^p \mid F_{p, r}(a_1, b_1) = 1$, we have $\gcd(a_1, b_1) = 1$; if $b_1 = 0$, then $a_1^p \mid F_{p, r}(a_1, 0) = 1$ forces $a_1 = \pm 1$ and $y = \pm 1$, contradicting $y \ge 7$. Replacing $(a_1, b_1)$ by $(a, b) := (\operatorname{sgn}(b_1)\,a_1,\; |b_1|)$ normalizes $b > 0$ while preserving $a/b = a_1/b_1$, $\gcd(a, b) = 1$, and $a^2 - 2 b^2 = (-1)^r y$, and flips the sign of $F_{p, r}$ when $b_1 < 0$ (since $p$ is odd), so $\pm(x' + \sqrt{2}) = \varepsilon^r(a + b\sqrt{2})^p$ and $F_{p, r}(a, b) \in \{+1, -1\}$.

From $|a \pm b\sqrt{2}| = \varepsilon^{\mp r/p}|x' \pm \sqrt{2}|^{1/p}$ and $\{|x' + \sqrt{2}|, |x' - \sqrt{2}|\} = \{x + \sqrt{2}, x - \sqrt{2}\} \le x + \sqrt{2}$ (for both $x' = \pm x$), the triangle inequality gives
$$2\sqrt{2}\,b = |(a + b\sqrt{2}) - (a - b\sqrt{2})| \le \bigl(\varepsilon^{r/p} + \varepsilon^{-r/p}\bigr)(x + \sqrt{2})^{1/p},$$
which yields both (1) and the lower bound $x \ge x_{\min}(b)$.

For (2), dividing $x' + \sqrt{2} = \varepsilon^r(a_1 + b_1\sqrt{2})^p$ by its conjugate $x' - \sqrt{2} = (-1)^r\varepsilon^{-r}(a_1 - b_1\sqrt{2})^p$ and taking real $p$-th roots gives $\frac{a + b\sqrt{2}}{a - b\sqrt{2}} = \frac{a_1 + b_1\sqrt{2}}{a_1 - b_1\sqrt{2}} = \lambda(x')$, where $\lambda(+x) = \lambda_0\,u(x)$ and $\lambda(-x) = \lambda_0 / u(x)$. Solving for $a/b$ gives $\frac{a}{b} = \sqrt{2}\frac{\lambda(x') + 1}{\lambda(x') - 1}$ and
$$\frac{a}{b} - \theta_r = \frac{2\sqrt{2}\,(\lambda_0 - \lambda(x'))}{(\lambda(x') - 1)(\lambda_0 - 1)}.$$
Since $u(x) > 1$, we have $0 < 1 - 1/u(x) = (u(x) - 1)/u(x) < u(x) - 1$, so for **both** signs $x' = \pm x$,
$$|\lambda(x') - \lambda_0| \le |\lambda_0|\,\bigl(u(x) - 1\bigr), \qquad |\lambda(x') - 1| \ge |\lambda_0 - 1| - |\lambda_0|\,\bigl(u(x) - 1\bigr).$$
Moreover, writing $u(x) = (1 + \eta(x))^{1/p}$ with $\eta(x) = \frac{2\sqrt{2}}{x - \sqrt{2}} \in (0, 1/2)$, Bernoulli's inequality gives $u(x) - 1 < \frac{1}{p}\eta(x) < \frac{1}{p}(1 - \eta(x))^{1/p - 1}\eta(x) = \mathrm{drho}(x)$, establishing the displayed inequalities for $\mathcal{E}(x)$ and $\mathcal{E}_{\mathrm{drho}}(x)$.

Finally, for real $b \ge b_{\mathrm{cross}}$ (so $x_{\mathrm{pow}}(b) = C b^p - \sqrt{2} \ge \sqrt{7^p + 2} > \sqrt{2}$ with $C := \bigl(\frac{2\sqrt{2}}{\varepsilon^{r/p} + \varepsilon^{-r/p}}\bigr)^p > 0$), set $t(b) := \eta(x_{\mathrm{pow}}(b)) = \frac{2\sqrt{2}}{C b^p - 2\sqrt{2}} > 0$. Differentiating gives $t'(b) = -\frac{p}{b}\,t(1 + t)$, so $t(b)$, $u(x_{\mathrm{pow}}(b)) = (1 + t)^{1/p}$, and $\mathrm{drho}(x_{\mathrm{pow}}(b))$ are strictly decreasing in $b$ (hence the denominators of $\mathcal{E}$ and $\mathcal{E}_{\mathrm{drho}}$ are strictly increasing in $b$). For the numerators,
$$\frac{1}{b}\frac{d}{db}\Bigl[b^2\bigl((1 + t)^{1/p} - 1\bigr)\Bigr] = 2\bigl((1 + t)^{1/p} - 1\bigr) - t\,(1 + t)^{1/p} < \frac{2}{p}\,t - t = \left(\frac{2}{p} - 1\right) t < 0$$
(using $(1 + t)^{1/p} < 1 + t/p$, $(1 + t)^{1/p} > 1$, and $p \ge 5$), and similarly
$$\frac{d}{db}\bigl[b^2\,t(b)\bigr] = \frac{2\sqrt{2}\,b\,\bigl((2 - p)C b^p - 4\sqrt{2}\bigr)}{(C b^p - 2\sqrt{2})^2} < 0,$$
while $(1 - t(b))^{1/p - 1}$ is strictly decreasing in $b$. Thus both $b^2\,\mathcal{E}(x_{\mathrm{pow}}(b))$ and $b^2\,\mathcal{E}_{\mathrm{drho}}(x_{\mathrm{pow}}(b))$ are strictly decreasing for all $b \ge b_{\mathrm{cross}}$. By Legendre's theorem on continued fractions, every coprime $a/b$ with $|a/b - \theta_r| < \frac{1}{2 b^2}$ is a convergent of $\theta_r$. $\square$

*Proof of Proposition 4.*
(1) If $x$ is even, $x^2 - 2 \equiv 2 \pmod 4$, impossible for $y^p$ ($p \ge 2$). Thus $x$ is odd, $y^p = x^2 - 2 \equiv 7 \pmod 8$, so $y \equiv 7 \pmod 8$. Furthermore $3 \nmid y$, since $3 \mid y$ would force $x^2 \equiv 2 \pmod 3$, impossible because squares modulo $3$ are $0$ and $1$. If $y \le -2$, then $x^2 = y^p + 2 \le -30 < 0$; $y = -1$ gives $x = \pm 1$; $y \in \{0, 1, \dots, 6\}$ fails $y \equiv 7 \pmod 8$. Hence any nontrivial solution has $y \ge 7$, $3 \nmid y$, and $x = \pm\sqrt{y^p + 2}$.

(2) Applying `Global Shape.Local` to $x^2 - 2 = y^p$ ($D = -2$, $\operatorname{rad}_{\mathrm{odd}}(-2) = 1$, $2 \mid D$ and $2 \nmid x$ so Subcase 2A gives $\mathrm{Def}(2) = \frac{21}{8}$ on `Q4` and $\frac{11}{4}$ on `H6`, $\mathrm{Def}(3) = \frac{1}{2}$ on `H6` since $3 \nmid y$, and $\mathrm{cap} \equiv 0$ since $v_2(x \pm \sqrt{2}) = 0$) with $A := \log\bigl((x + \sqrt{2})^{1/s.n} + (2\sqrt{2})^{1/s.n}\bigr)$:
- If $A < 9$, then $y^p < Y_{A=9}(s) := \bigl((e^9 - (2\sqrt{2})^{1/s.n})^{s.n} - \sqrt{2}\bigr)^2 - 2$, giving $\log(y^p) < 36.0$ (`Q4`) or $< 54.0$ (`H6`).
- If $A \ge 9$, then $y^p \ge Y_{A=9}(s)$, so factoring out $y^{p/(2\,s.n)}$ yields
  $$A \le \frac{1}{2\,s.n}\log(y^p) + \log\!\left(\left(\sqrt{1 + \frac{2}{Y_{A=9}}} + \frac{\sqrt{2}}{\sqrt{Y_{A=9}}}\right)^{1/s.n} + \left(\frac{2\sqrt{2}}{\sqrt{Y_{A=9}}}\right)^{1/s.n}\right) =: \frac{1}{2\,s.n}\log(y^p) + \mathrm{arch\_ex}(s).$$
  Because $r_p^{(s)}(q)$ is strictly increasing in $p$, for every $p \ge 37$ we have $r_p^{(s)}(q) \ge r_{37}^{(s)}(q)$. Evaluating in 50-digit and 60-digit `mpmath.iv` (`optimize_q4.py`, `verifier_exact.py`) at $q = 58/25$ on `Q4` gives $\log(y^p) \le 71.07469421$ and hence $p \le 71.07469421 / \log 7 \le 36.525168 < 37$ (and on `H6` at $q = 157/50$, $\log(y^p) \le 69.68570857$ and $p \le 35.811371 < 37$). Thus no nontrivial solution exists for $p \ge 37$.

(3) For each odd prime $5 \le p \le 31$, evaluating the same `Q4` inequality at $p$ yields the certified ceilings $\lceil Y_{\max}(p)\rceil$ in Table 4. By Lemma 8, `eliminate_finite.py` and `verifier_exact.py` independently certify in 80-digit `mpmath.iv` that $b_0 = 1$ suffices in every $(p, r)$ branch ($1 \le r \le (p-1)/2$), expand $\theta_r$ with exact partial-quotient verification ($\lfloor \theta_{\mathrm{lo}}\rfloor = \lfloor \theta_{\mathrm{hi}}\rfloor$ at every step) up to denominator $> B_{\max}(p, r)$, and verify in exact arbitrary-precision integer arithmetic that $F_{p, r}(p_k, q_k) \notin \{+1, -1\}$ (other than $(a, b) = (\pm 1, 0)$, which corresponds to $y = -1$) for all `448` convergents. Independently, both scripts test all `34,661` integers $y \equiv 7 \pmod 8$ in $[7, \lceil Y_{\max}(p)\rceil]$ via exact integer `isqrt(y^p + 2)` for $7 \le p \le 31$, and `eliminate_finite.py` cross-checks $p \in \{3, 5, 7\}$ via unconditional PARI/GP `thueinit(P, 1)` (returning only `(a, b) = (1, 0)` for $r = 1$, i.e. $x = \pm 1, y = -1$, and `[]` for $r \ge 2$). $\square$


## 5. Verification

The archive's `verify/` folder holds five scripts, the two data files they produce or read, and a stress file. Every script refuses `python3 -O`. The replay logs in `logs/` were produced from a fresh unzip with `/usr/bin/python3` (Python 3.9.6, `mpmath` 1.3.0) on Apple Silicon (macOS, single thread), with PARI/GP 2.19.1 on the `PATH`.

```
cd verify
python3 optimize_q4.py && shasum -a 256 q4_optimization_data.json
python3 eliminate_finite.py && shasum -a 256 finite_elimination_data.json  # needs gp
python3 verifier_exact.py
python3 verify_cleanroom.py                                               # needs gp
python3 micro_test.py && python3 micro_test.py --base
python3 stress.py
```

Expected key lines (copied from the logs):

- `76e00f041f77af855c460878e5bad2890b4a629c91d6dae042512ec9ef263d9a  q4_optimization_data.json`
- `c6c3aab8f3c4f533e3a93f3662619abcccc80eb0cbdb2d5137d177ce884e7c18  finite_elimination_data.json`
- `VERIFIER SUMMARY: ALL 7 STAGES VERIFIED (9/9 lethal mutations killed)`
- `CLEANROOM VERIFIER SUMMARY: ALL 6 STAGES VERIFIED (7/7 mutations killed)`
- `CANDIDATE OK: Q4(r0=4) margin>=0.0232145, H6(r0=6) margin>=0.05970546, Thm3-H6(r0=8) <= 89.2298 + 14.3824 log rad_odd(D), Prop4 crude cutoff (archimedean slack 0.0005; looser than the certified 36.525168) p <= 36.5279 < 37`
- `BASE CONTROLS OK: Lean FiberNumbers + m=1,2,3 negative controls + 8 real k=2,3,4 solutions verified.`
- `recomputed: Theorems 1-3 and Proposition 4 constants agree with the data file (printed bounds outward, within 1e-6)`
- `stress checks done: 1501 checks passed, 10 mutations rejected, 6/6 -O refusals verified`

Runtime: under 10 seconds per replay line and under 30 seconds in total on Apple Silicon (Python 3.9.6, single thread; observed 0.1 to 1.1 s per line and about 3 s in total, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

1. **Interval optimizer (`optimize_q4.py`):** certifies $h_2 > 0$ for all 22 entries of Tables 2a and 3, writes all outward-rounded bounds (`Decimal` `ROUND_FLOOR`/`ROUND_CEILING` with exact assertions) into `q4_optimization_data.json` (the regenerated file is byte-identical to the shipped one; SHA-256 above), checks the upstream constants `FiberNumbers`/`TwoCubes`, and tests 26 integer solutions ($k \in \{2, 3, 4\}$, $4$-full and $6$-full non-powers, non-monic and reducible $f$).
2. **Finite elimination (`eliminate_finite.py`):** reads $\lceil Y_{\max}(p)\rceil$ from `q4_optimization_data.json`; runs `34,661` exact `isqrt` checks ($7 \le p \le 31$), `448` certified 80-digit Legendre continued-fraction convergents ($5 \le p \le 31$, $b_0 = 1$) and PARI/GP `thueinit(..., 1)` for $p \in \{3, 5, 7\}$, writing `finite_elimination_data.json` (byte-identical to the shipped one).
3. **Exact replay verifier (`verifier_exact.py`):** seven stages, importing nothing from the scripts above: (1) a text audit of the pinned upstream files (run only when `OPENAI_MATH_DIR` points to a clone at the pinned commit; otherwise it prints `SKIPPED` with the expected anchors; `logs/upstream_audit.log` records a run with clones: 655 Lean files scanned in `OAI/NumberTheory/Beal/`, no line starting with `sorry`, `admit` or `axiom`, all anchors found); (2) 60-digit `budget(q)`, `FiberNumbers`, `TwoCubes`; (3) Lemma 6 on 132 interval evaluations covering all 22 table entries; (4) 60-digit recomputation of all 524 outward-rounded bounds; (5) 28 integer solutions and $r_0 = 3$ negative controls; (6) an independent 80-digit continued-fraction and `isqrt` replay; (7) 9 deliberately false variants, all rejected.
4. **Clean-room verifier (`verify_cleanroom.py`):** written separately at 70 and 90 digits; recomputes the bounds, the analytic extrema of `budget` and $r_\infty$, 34 edge-case solutions, Proposition 4 with both signs $x' = \pm x$ and PARI/GP at $p = 3$, checks that 19 headline constants appear in this paper and in the archive README, and rejects 7 false variants. Its upstream audit (`OPENAI_MATH_DIR`, `FORMAL_CONJECTURES_DIR`) is skipped without clones.
5. **Quick test (`micro_test.py`):** headline margins and constants in 50-digit intervals; its Proposition 4 cutoff uses a cruder archimedean slack ($0.0005$) and prints the looser value $p \le 36.5279$, not the certified $36.525168$ of Table 4. `--base` runs the known constants and the $r_0 \le 3$ negative controls.
6. **Stress file (`stress.py`):** imports none of the scripts. It recomputes every constant of Theorems 1–3 and the Proposition 4 cutoff from the closed forms of this paper in 100-digit arithmetic (each printed upper bound must lie above the recomputed value and within $10^{-6}$ relative of it), recomputes the worst $2$-adic and $3$-adic deficits of Theorem 3 over valuations up to $400$, recomputes the comparison thresholds of Section 1, checks Theorems 1 and 3 on every $4$-full value found by brute force (coprime $x^2 + D$ with $|D| \le 300$, $0 \le x \le 3000$; cubics $x^3 + ax + b$ with $|a|, |b| \le 12$, $|x| \le 400$), confirms that $r_0 = 3$ is excluded on `Q4`, rejects 10 false variants and checks the `-O` refusal of all six scripts. In total 26 false variants are rejected across the scripts.

*What the code checks and does not check:* the scripts certify, in outward-rounded interval arithmetic, every numerical inequality, parameter choice, finite local case ($M_2$, $M_3$), the `A < 9 + cap` domination check, the concrete solutions and the finite elimination for Proposition 4. They do **not** check the prose proofs of Lemmas 1–8 and Theorems 1–3, and they do not run Lean. The upstream Lean check is described in `lean/README.md`: `lean/GlobalAxioms.lean` builds `Global Shape.Local` as `global_of_spectral @Spectral.inequality localBridge` inside the pinned `openai/math` project; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` (`lean/axioms.log`, copied to `logs/axioms.log`).


## 6. Scope and limits

1. **Upstream status.** Theorems 1–3, Corollaries 1a, 2a, 3b and Proposition 4(2) depend on `OAI.NumberTheory.Beal.Cyclic.Global Shape.Local` at `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` `[OAI-Beal26]`. We rebuilt it as `global_of_spectral @Spectral.inequality localBridge` and checked it with `lake env lean` (toolchain v4.34.1): axioms `propext`, `Classical.choice`, `Quot.sound` only. The upstream release is not peer reviewed.
2. **What is machine-checked.** Only the upstream input. Lemmas 1–8, Theorems 1–3 and the corollaries are proved on paper; they were checked by AI referees, not by human peer review and not in Lean.
3. **Excluded exponents ($r_0 \le 3$).** On the square cover `Q4` the net rate stays below $1/4$ for all $q > 1$ when $r_0 \le 3$ (`micro_test.py --base`, `verifier_exact.py` Stage 5 and mutation 1). $2$-full and $3$-full values, which OpenAI's Theorem B and Goel's inequality cover with non-explicit constants, are not covered here.
4. **Comparisons.** The Lean bound `Arithmetic.CurveHeights.Superelliptic` `[AAC26]` is explicit and has no tower; our results improve on it only in covering the exponents that have no admissible divisor (Section 1, item (i); e.g. prime $m > k + 1$, and every $m \ge 4$ when $k = 2$), in covering $r_0$-full values that are not perfect powers, and in the size of the constants, and it covers rational points over number fields, which ours do not. The comparison with Pham `[Pha26r]` is for $D > 0$ only. The comparison with Goel `[Goe26p]` favours our bound only on coprime solutions; without coprimality our bound is weaker for large $|D|$ (Section 1).
5. **Proposition 4.** A calibration on a known equation; the result is due to Lombardo `[Lom26]` (unconditional) and Pham `[Pha26r, Cor. 4.1(i)]` (conditional). The case $p = 3$ uses PARI/GP `thueinit(..., 1)` (which certifies the Thue solutions unconditionally with flag 1), not `Q4`.
6. **Sources read.** Read at source: the upstream Lean files at `25d68c07`; `[OAI-abc]` (`build/main.tex`, Theorems A and B and §1); `[Goe26a]` §2.1 and §6.2; `[Goe26r]` Theorem 6 and eq. (1.9); `[Goe26p]` Theorem 1.4 (v2); `[Pha26r]` Corollary 4.1; `[BBGMOS24]` §1–2 (arXiv v1). Also read at source on 26 December 2026: Sutherland's report `[Sut26]` and, as text only, the statement files `statements/AbcInequalityRationals.lean` and `statements/EffectiveMordellSharp.lean` of `[AAC26]` (we did not build or run them); `[Ald26]` abstract and Remark 8.11; `[Liu26]` Theorem 1.1 and Corollary 1.2; `[Pha26c]` abstract, Theorem 6.1 and Corollaries 6.2, 6.3. Read in abstract only: `[BS23]`, `[KP26]`, `[Lom26]`. Not read, cited as described in `[BBGMOS24]`: `[ST76]`, `[Bug97]`, `[BEG13]`; `[Gra98]`, cited as described in `[OAI-abc, §1]`.


## 7. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.


## 8. References

- `[ST76]` A. Schinzel and R. Tijdeman, *On the equation $y^m = P(x)$*, Acta Arith. 31 (1976), no. 2, 199–204. doi:10.4064/aa-31-2-199-204
- `[Bug97]` Y. Bugeaud, *Bounds for the solutions of superelliptic equations*, Compos. Math. 107 (1997), no. 2, 187–219. doi:10.1023/a:1000130114331
- `[BEG13]` A. Bérczes, J.-H. Evertse, and K. Győry, *Effective results for hyper- and superelliptic equations over number fields*, Publ. Math. Debrecen 82 (2013), no. 3–4, 727–756. doi:10.5486/pmd.2013.5748
- `[Gra98]` A. Granville, *ABC allows us to count squarefrees*, Int. Math. Res. Not. IMRN 1998, no. 19, 991–1009. doi:10.1155/S1073792898000592
- `[BS23]` M. A. Bennett and S. Siksek, *Differences between perfect powers: the Lebesgue–Nagell equation*, Trans. Amer. Math. Soc. 376 (2023), no. 1, 335–370. doi:10.1090/tran/8734 , arXiv:2109.09128v2
- `[BBGMOS24]` A. Bérczes, Y. Bugeaud, K. Győry, J. Mello, A. Ostafe, and M. Sha, *Explicit bounds for the solutions of superelliptic equations over number fields*, Forum Math. (2024). doi:10.1515/forum-2023-0381 , arXiv:2310.09704v1
- `[KP26]` E. Katz and K. Pratt, *On the Lebesgue–Nagell equation $x^2 - 2 = y^p$*, Ramanujan J. 69 (2026), no. 3, Paper No. 75. doi:10.1007/s11139-026-01334-4 , arXiv:2507.12397v3
- `[Lom26]` D. Lombardo, *Interpolation determinants and the Lebesgue–Nagell equation $a^2 - D = b^p$*, preprint (v2, Dec 2026). arXiv:2609.23899v2
- `[OAI-abc]` OpenAI, *The abc conjecture*, unrefereed preprint (December 11, 2026), `github.com/openai/math`, `preprints/The-abc-conjecture-December-11-2026/`, read at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- `[OAI-EMW]` OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in …* (title shortened here; the full title is the folder name below), unrefereed preprint (December 14, 2026), `github.com/openai/math`, `preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/`, read at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- `[OAI-Beal26]` OpenAI, *Beal's conjecture and primes of order three* (unrefereed preprint, December 14, 2026) and the Lean development `lean/OAI/NumberTheory/Beal/`, `github.com/openai/math` at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- `[Goe26a]` D. Goel, *Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc*, unrefereed preprint, hexagon:2612.02916v2 (v2 December 23, 2026). doi:10.5281/zenodo.25568179
- `[Goe26r]` D. Goel, *Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat*, unrefereed preprint, hexagon:2612.02922v2 (v2 December 23, 2026). doi:10.5281/zenodo.25568280
- `[Goe26p]` D. Goel, *Pillai's (1936) Conjecture Proved Without abc; Sierpiński's (1970) Question …* (title shortened here; the Zenodo record below gives the full title), unrefereed preprint, hexagon:2612.02411v2 (v2 December 23, 2026). doi:10.5281/zenodo.25564610
- `[AAC26]` L. Alpöge, Anonymous, and Claude, Lean statements announced by L. Alpöge on 7 December 2026 (41 statements) and their Lean proofs (release received 12 December 2026); readable edition and statement files `statements/AbcInequalityRationals.lean`, `statements/EffectiveMordellSharp.lean` at https://github.com/AndrewVSutherland/alpoge-anon-claude
- `[Sut26]` A. Sutherland, *Verification of the Alpöge–Anonymous–Claude Lean proofs*, web page, last updated 16 December 2026, https://math.mit.edu/~drew/alpoge-anon-claude/
- `[Ald26]` F. Alderliefste (contributor; text AI-generated), *An explicit form of Elkies's radical inequality for algebraic points of curves, with applications of Alpöge's announced abc inequalities to effective Mordell and Vojta's inequality*, unrefereed preprint, hexagon:2612.00908v1 (December 9, 2026).
- `[Liu26]` B. Liu, *On a complete written proof of the abc conjecture over Q*, unrefereed preprint, hexagon:2612.03616v1 (December 19, 2026).
- `[Pha26c]` M. K. Pham, *Optimal Cyclotomic, Pentagonal, and Hexagonal Kummer Covers for the Spectral Height Inequality* (title shortened here: the full title continues with a list of applications), unrefereed preprint, hexagon:2612.03207v2 (v2 December 20, 2026).
- `[Pha26r]` M. K. Pham, *Rational Kummer Spectral Bounds: Lebesgue–Nagell, Generalized Pillai, Exponent-2 Fermat–Catalan, Leyland Perfect Powers, and Cullen–Woodall Numbers*, unrefereed preprint (December 2026), hexagon:2612.02660v1.
