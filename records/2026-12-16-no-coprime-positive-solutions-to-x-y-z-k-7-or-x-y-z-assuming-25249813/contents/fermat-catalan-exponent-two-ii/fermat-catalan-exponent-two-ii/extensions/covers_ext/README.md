# Belyi covers and interval-certified cutoffs (certify_ext.py)

> The paper uses Sections 1 and 2 below (Theorems D and E). The sections on $\{2,3\}$-twists, the congruence-subgroup census and the small-$z^k$ obstruction describe computations whose results are not claimed in the paper.


This directory contains the Belyi-cover constructions, exact rational/interval-arithmetic cutoff certifications, congruence-subgroup census, and structural obstruction proofs under `extensions/covers_ext/`.

## Reproducible Verification

Run the self-contained 35-digit `mpmath.iv` + `fractions.Fraction` + SymPy certifier (assertions must remain active; running under `python3 -O` raises `RuntimeError` and exits nonzero):

```bash
python3 extensions/covers_ext/certify_ext.py
```

This verifies all symbolic Belyi identities, bad primes, non-reality properties, archimedean height enclosures (Rouché and exact Vieta-monotonicity IVT), asymptotic $p = 2, 3$ local tail bounds, and order-$3$ ($I_3$) comparisons, writing all certified parameters and bounds to `extensions/covers_ext/certified_ext.json`.

---

## 1. Extension 1 Assist: Tighter Cutoff for $x^2 + y^3 = z^{11}$ on $\Gamma(2) \cap \Gamma_0(3)$

On the degree-24 modular cover $X(\Gamma(2) \cap \Gamma_0(3))$ (6 rational cusps of widths $2^3, 6^3$; bad primes $\{2, 3\}$; Rouché-certified $R_{\mathrm{arch}} \le 0.700496$ on $b \in [0, 1]$ across 509 subintervals and $\le 0.712989$ on $b \in [-1, 1]$ across 629 subintervals), allowing a non-monotone 3-segment step profile $a(u) \in \{1, 2\}$ reduces the $(2, 2)$ frequency overlap at $p = 2$, improving $\Phi(a)$ from $-0.3547$ to $-0.3761$ while preserving $24 G_z > 1.201$:

- **Certified profile:** $a(u) = 1$ on $[1, \tfrac{107}{100})$, $a(u) = 2$ on $[\tfrac{107}{100}, \tfrac{53}{20})$, $a(u) = 1$ on $[\tfrac{53}{20}, 4)$.
- **Certified positive cutoff ($x^2 + y^3 = z^{11}$, $x, y, z > 0$):**
  $$z^{11} < 2^{135.333} < 2^{136} \implies z \le 5053$$
  (reduced from the earlier record's $H_{\mathrm{pos}}(11) \le 138.413$, $z \le 6135$).
- **Certified signed cutoff ($x^2 \pm y^3 = z^{11}$, $|y^3| \le z^{11}$, $z^{11} > 0$):**
  $$z^{11} < 2^{137.481} < 2^{138} \implies z \le 5785$$
  (reduced from $140.546$).

A 40-bin coordinate-descent screen over general step profiles $a(u) \in \{0, 1, 2\}$ on $[1, 5]$ confirms this 3-segment structure attains the lowest cutoff found in the search on $\Gamma(2) \cap \Gamma_0(3)$. As established independently in `extensions/ext2_I3/I3_LEMMA.md` (Proposition 3) and verified in Step 4 of `certify_ext.py`, order-3 jets ($I_3$) do not improve $k = 11$ on $\Gamma(2) \cap \Gamma_0(3)$ because $c_{\mathrm{long}} = 11/6 < 2 \implies d_2 < 0$.

---

## 2. Extension 2: Complete Single-Exponential Cutoffs for All $\{2, 5, k\}$ ($k \ge 6$) via $D_2 + F_{12}$

We introduce the $S_3$-invariant degree-12 rational Belyi cover
$$F_{12}(v) = \frac{4(J(v) - 1)}{J(v)^2} = \frac{27\,Q_5(v)^2}{4\,(v^2 - v + 1)^6}, \qquad Q_5(v) = v(v - 1)(v + 1)(v - 2)(2v - 1),$$
where $J(v) = \frac{4(v^2 - v + 1)^3}{27 v^2 (v - 1)^2}$ is the degree-6 $j$-cover of $\Gamma(2)$.

### Exact Algebraic and Geometric Properties of $F_{12}$
1. **Ramification and bad primes:** $4(v^2 - v + 1)^6 - 27 Q_5(v)^2 = H_6(v)^2$, where $H_6(v) = (v^2 - 4v + 1)(v^2 + 2v - 2)(2v^2 - 2v - 1)$. Ramification is $(2^6)$ over $0$ at the six rational flags $\{0, 1, \infty, 2, -1, \tfrac{1}{2}\}$ (heights $S_{H0} = \frac{1}{2}\log\frac{2}{\sqrt{3}}$ on $\{0, 1, \infty\}$ and $S_{H1} = S_{H0} + \frac{1}{2}\log 3$ on $\{2, -1, \tfrac{1}{2}\}$), $(2^6)$ over $1$, and $(6^2)$ over $\infty$. The resultant is $\operatorname{Res}(27 Q_5^2, 4(v^2 - v + 1)^6) = 2^{20} \cdot 3^{72}$, so the only bad primes are $\{2, 3\}$.
2. **Strict non-reality (hence unconditional non-rationality):** For all $v \in \mathbb{P}^1(\mathbb{R})$, $J(v) \ge 1$, whence $F_{12}(v) = 1 - ((J(v) - 2)/J(v))^2 \in [0, 1]$. Consequently, for every nonzero $\beta \in (-\infty, 1) \setminus \{0\}$, the equation $F_{12}(v) = 1/\beta$ (i.e., $4 B_0 (v^2 - v + 1)^6 - 27 B_\infty Q_5(v)^2 = 0$ with $\beta = B_\infty / B_0$) has 12 strictly non-real roots.
3. **Exact archimedean height enclosure:** $4(P_\infty - \beta P_0) = \prod_{\pm}(4(v^2 - v + 1)^3 - 27 J_\pm v^2(v - 1)^2)$ with $J_\pm = 2\beta \pm 2\sqrt{\beta(\beta - 1)}$.
   - For $\beta \in [0, 1]$, $J_- = \overline{J_+}$ and 6-root interval Rouché certifies $R_{\mathrm{arch}}(\beta) \le 0.626962$ on $[0, 1]$, $\le 0.5920$ on $[0, \tfrac{1}{2}]$, and $\le 0.519959$ on $[0, \tfrac{1}{12}]$ (152 subintervals total).
   - For $\beta \in (-\infty, 0]$, both $J_+ \in (0, 1)$ and $J_- < 0$ are real. Substituting $t = v(v - 1)$ reduces each factor to the cubic $4(t + 1)^3 - 27 J t^2 = 0$ with unique real root $t_1 < -\tfrac{1}{4}$ and Vieta identity $|t_2 + \tfrac{1}{4}| = (2 - t_1)/(-4 t_1)$, giving the exact closed form
     $$S_D(J) = \frac{1}{6}\log\!\left(\frac{(1 - 2 t_1)^3}{3\sqrt{3}\,t_1^2}\right), \qquad \frac{dS_D}{dt_1} = \frac{-2(1 + t_1)}{6\,t_1(1 - 2 t_1)}.$$
     Hence $R_{\mathrm{arch}}(\beta)$ is strictly increasing in $|\beta|$ on $(-\infty, 0]$, and IVT bracketing of $t_1$ at the single endpoint $\beta = -b$ certifies $R_{\mathrm{arch}}(-1) \le 0.642502$, $R_{\mathrm{arch}}(-2) \le 0.690938$, $R_{\mathrm{arch}}(-12) \le 0.830552$, $R_{\mathrm{arch}}(-\tfrac{1}{2}) \le 0.599104$, and $R_{\mathrm{arch}}(-\tfrac{1}{12}) \le 0.513636$.
4. **Exact $p = 2, 3$ local bounds (via $A_{\mathrm{inf}}/(\xi^2)$ derivation and Cover $D$ factorization):**
   - $p = 2$: ($2 \mid A$, $m \ge 2$) $\delta_2 = 0$, $\ell = 1$; ($2 \mid B_\infty$, $m \ge 5$) $\delta_2 = \tfrac{1}{6}$, $\ell = \max(0, \frac{14 - m}{6})$; ($2 \mid B_0$, $m \ge m_0$) $\delta_2 = 0$, all 6 flags have $c = m/2$, $d = m/2 - (1 \text{ if } 2 \mid m \text{ else } 2)$.
   - $p = 3$: ($3 \mid A$ or $3 \nmid ABC$) $\delta_3 = 0$, $\ell = \tfrac{1}{2}$; ($3 \mid B_\infty$, $m \ge 5$) $\delta_3 = 0$, $\ell = \tfrac{2}{3}$ ($m = 5$) and $\ell = \tfrac{1}{2}$ ($m \ge 6$); ($3 \mid B_0$, $m \ge m_0$) $\delta_3 = \tfrac{1}{4}$, short flags $c = (m - 3)/2, d = (m - 5)/2$, long flags $c = (m - 1)/2, d = (m - 3)/2$.

### Exhaustive Case Partition for Primitive $(2, 5, k)$-Full Sums ($k \ge 6$)
Let $A + B + C = 0$ be primitive with $A$ $2$-full, $B$ $5$-full, $C$ $k$-full ($k \ge 6$), $M = \max(|A|, |B|, |C|)$, and switch $b_{\max} \in (0, 1]$. With $B_0 - B_\infty = A_{\mathrm{cov}}$ ($\beta = B_\infty / B_0$, so $F_{12}(v) = 1/\beta$):
- **Case I ($|B| = M$):** $F_{12}$ (2A: $B_0 = B$, $B_\infty = -C$, $A_{\mathrm{cov}} = -A$, $\beta = -C/B \in (-1, 1) \setminus \{0\}$; in particular $\beta \in (0, 1)$ when $A, C$ share sign and $\beta \in (-1, 0)$ when $B, C$ share sign), zero off-flag loss on all three terms.
- **Case IIa ($|A| = M$ and $|B|/|C| \ge b_{\max}$):** $F_{12}$ (2A: $B_0 = B$, $B_\infty = -C$, $\beta = -|C|/|B| \in [-1/b_{\max}, 0)$).
- **Case IIb ($|A| = M$ and $|B|/|C| < b_{\max}$):** $F_{12}$ (2B: $B_0 = C$, $B_\infty = -B$, $\beta = -|B|/|C| \in (-b_{\max}, 0)$), accounting for the off-flag loss $\mathrm{loss}_5 = \frac{1}{30}\frac{\mu(\{a=2\})}{R(a)}$ on primes $p \parallel y$ with $v_p(B) = 5$ and the exact identity $\log|B| = \log|C| + \log|\beta|$.
- **Case IIIa ($|C| = M$ and $|B| < b_{\max} M$):** $F_{12}$ (2B: $B_0 = C$, $B_\infty = -B$, $\beta = |B|/|C| \in (0, b_{\max})$).
- **Case IIIb ($|C| = M$ and $|B| \ge b_{\max} M$):** Since $B$ and $C$ have opposite signs and $|C| = M$, Cover $D_2$ ($B_{\mathrm{cover}} = C$ at $S = 0$, $C_{\mathrm{cover}} = B$ at $S = \frac{1}{2}\log 2$) applies with penalty $G_C(-\log b_{\max})$ only.

| Signature (all 3 orientations, all $(2, 5, k)$-full sums) | Switch $b_{\max}$ | $H_{D_2}$ | $H_{F_{12},\,2\mathrm{A}}$ | $H_{F_{12},\,2\mathrm{B}}$ | Certified $M < 2^H$ |
|---|---:|---:|---:|---:|---:|
| $\{2, 5, k\}$, $k \ge 11$ | $1$ (pure $F_{12}$) | — | $88.31$ | $76.17$ | **$H \le 89$** |
| $\{2, 5, k\}$, $k \ge 9$ | $1/2$ | $29.49$ | $96.21$ | $85.48$ | **$H \le 97$** |
| $\{2, 5, k\}$, $k \ge 7$ | $1/12$ | $85.95$ | $119.40$ | $124.95$ | **$H \le 125$** |
| $\{2, 5, k\}$, $k \ge 6$ | $1/12$ | $294.09$ | $119.40$ | $377.77$ | **$H \le 378$** |

---

## 3. Extension 4a: Minus-Sign $x^2 - 2^a 3^b = z^k$ and $\{2, 3\}$-Twisted $(2, 3, k)$

As recorded in the prior-work search for the paper, plus-sign $x^2 + 2^a 3^b = y^k$ ($y^k > x^2$, coprime, $k \ge 3$) is already completely determined unconditionally by Luca (2002) and Bennett–Siksek (2023, `arXiv:2109.09128v2`, Theorem 2). By contrast, minus-sign $x^2 - 2^a 3^b = z^k$ (including $x^2 - 2 = z^p$, open for $17 \le p \le 911$, $p \not\equiv 1,5,7,11 \pmod{24}$ in Katz–Pratt `arXiv:2507.12397v3`) and general $\{2, 3\}$-twisted $(2, 3, k)$ equations ($2^a 3^b x^2 \pm y^3 = z^k$, $x^2 \pm 2^a 3^b y^3 = z^k$, arbitrary $a, b \ge 0$) remain open.

Factoring $\Gamma(2) \cap \Gamma_0(3)$ through $\lambda = -v(v - 2)^3/(2v - 1)^3$ uses two exact SymPy-verified derivative identities:
$$G'(v) = \frac{2(v - 2)^2(v + 1)^2}{2v - 1}, \qquad F_D'(\lambda) = \frac{4 C (\lambda - 2)(\lambda + 1)(2\lambda - 1)(\lambda^2 - \lambda + 1)^2}{\lambda(\lambda - 1)}.$$
Because $2^a 3^b$ is a unit at all $p \ge 5$, the archimedean enclosure $R_{\mathrm{sgn}} \le 0.712989$ (for $|Y| \le z^k, z^k > 0$) and rate $G_z$ are unchanged; the complete $p \in \{2, 3\}$ local losses (including all odd/wild valuations in $A_{\mathrm{inf}}/(\xi^2)$) are:
- $p = 2$, $v_2(A) = m \ge 2$ (odd or even): $\delta_2 = 0$, $\ell = \tfrac{3}{2}$; $v_2(A) = 1$: $v_2(\partial\sqrt{-27A/C}) = -\tfrac{3}{2}$, $v_2(K) = 1$, $v_2(H') = \tfrac{3}{2} \implies \delta_2 = 0$, $\ell = 2$.
- $p = 2$, $v_2(Y) = 2$: $F_D/4 \equiv (\lambda^3 + \lambda + 1)(\lambda^3 + \lambda^2 + 1) \pmod{2}$ is separable, giving $\delta_2 = \tfrac{1}{12}$, $\ell = 1$ (strictly better than $v_2(Y) \ge 3$).
- $p = 2$, $v_2(Y) = 1$: $\delta_2 = \tfrac{1}{24}$, $v_2(\partial \lambda) \ge -1$, $v_2(G'(v)) = \tfrac{5}{4} \implies \ell = \tfrac{9}{4}$.
- $p = 3$, $v_3(Y) \ge 3$ (or $3 \nmid Y$ and $v_3(A) \ne 1$): $\delta_3 = 0$, $\ell = \tfrac{1}{2}$.
- $p = 3$, $v_3(Y) \in \{1, 2\}$: wild cube root in $4 C w^3 = 27 Y (t - 1)^2 (t - 2)^2$ ($w = t^2 - 3t + 3$) gives $v_3(\partial w) = -\tfrac{2}{3}$, $v_3(\partial t) = -\tfrac{7}{6} \implies \delta_3 = 0$, $\ell = \tfrac{7}{6}$ at $v_3(Y) = 1$ (and $\ell = \tfrac{5}{6}$ at $v_3(Y) = 2$).
- $p = 3$, $v_3(A) = 1$: Cover $D$ slope $\tfrac{2}{3}$, $v_3(\partial \lambda) \ge -1$, fiber slopes $\tfrac{7}{9}$ (18 roots) and $\tfrac{2}{3}$ (6 roots) $\implies \delta_3 = 0$, $\ell = 1$.

| Exponent | $x^2 - 2^a = z^k$ ($b = 0$, $2^a \le z^k$) | $x^2 - 2^a 3^b = z^k$ ($a, b \ge 0$, $2^a 3^b \le z^k$) & Full $\{2, 3\}$-twist ($|Y| \le z^k$) |
|---:|---:|---:|
| $k \ge 11$ | $H_{\mathrm{sgn}} \le 167.87$ (`168`, $z \le 39255$) | $H_{\mathrm{sgn}} \le 217.67$ (`218`, $z \le 905143$) |
| $k \ge 13$ | $H_{\mathrm{sgn}} \le 136.22$ (`137`, $z \le 1426$) | $H_{\mathrm{sgn}} \le 176.11$ (`177`, $z \le 11966$) |
| $k \ge 15$ | $H_{\mathrm{sgn}} \le 122.05$ (`123`, $z \le 281$) | $H_{\mathrm{sgn}} \le 157.74$ (`158`, $z \le 1464$) |
| $k \ge 17$ | $H_{\mathrm{sgn}} \le 113.73$ (`114`, $z \le 103$) | $H_{\mathrm{sgn}} \le 147.36$ (`148`, $z \le 406$) |
| $k \ge 19$ | $H_{\mathrm{sgn}} \le 108.54$ (`109`, $z \le 52$) | $H_{\mathrm{sgn}} \le 140.89$ (`141`, $z \le 170$) |

---

## 4. Extension 4c: Genus-0 Congruence Subgroup Census & Order-3 ($I_3$) Crossover

`certify_ext.py` (Step 4) and `certified_ext.json` record a programmatic census of 20 torsion-free genus-$0$ congruence subgroups of $\mathrm{PSL}_2(\mathbb{Z})$ up to index 48 ($\Gamma_0(N)$, $\Gamma_1(N)$, $\Gamma(N)$, and intersections), verifying index $D = 6(N_{\mathrm{cusps}} - 2)$, cusp width partitions, cusp rationality, and interval-certified rates $D \cdot G_z(k)$ under the benchmark order-$2$ profile $a_2 = 2\cdot\mathbf{1}_{[1, 14/5)} + \mathbf{1}_{[14/5, 9/2)}$ and order-$3$ ($I_3$, `extensions/ext2_I3/I3_LEMMA.md`) profile $a_3 = 3\cdot\mathbf{1}_{[1, 8/5)} + 2\cdot\mathbf{1}_{[8/5, 3)} + \mathbf{1}_{[3, 5)}$, using the hexagonal-shell cusp-height model $(S_{H0}^3, S_{H1}^3, S_{H2}^4)$ (exact on $\Gamma(2) \cap \Gamma_0(3)$ and idealized on higher-cusp subgroups):

- **Highest-rate all-$\mathbb{Q}$-cusp cover for $k = 7 \dots 19$:** Among all 7 torsion-free genus-$0$ congruence subgroups in the census whose cusps are all $\mathbb{Q}$-rational ($\Gamma(2)$, $\Gamma_0(4)$, $\Gamma_0(6)$, $\Gamma_0(8)$, $\Gamma(2) \cap \Gamma_0(4)$, $\Gamma(2) \cap \Gamma_0(3)$, $\Gamma_0(12)$; note $\Gamma(2) \cap \Gamma_0(8) \cong_{\mathbb{Q}} X_0(16)$ via conjugation by $\mathrm{diag}(2, 1)$ has two $\mathbb{Q}(i)$-conjugate cusps), $\Gamma(2) \cap \Gamma_0(3)$ ($D = 24$, widths $2^3, 6^3$) achieves the unique maximum $D \cdot G_z(k)$ under $a_2$ across $k = 7 \dots 19$. Higher-index groups such as $\Gamma_1(10)$ ($D = 36$) and $\Gamma_1(12)$ ($D = 48$) have higher idealized rates for $k \ge 11$, but possess non-rational cusps (over $\mathbb{Q}(\sqrt{5})$ or $\mathbb{Q}(\sqrt{3})$, incurring the degree-$[F:\mathbb{Q}]$ coefficient-field penalty of Paper 4 Theorem 10.9).
- **Certified order-3 ($I_3$) benchmark crossover:** On $\Gamma(2) \cap \Gamma_0(3)$, the benchmark profile $a_2$ outperforms $a_3$ at $k = 11$ ($1.1987 > 0.9720$), whereas the order-$3$ benchmark profile $a_3$ strictly outperforms $a_2$ by **$k = 19$** (smallest odd/prime $k$: $1.3194 > 1.3009$, with benchmark crossover already at even $k = 18$), widening to $1.3926 > 1.3326$ at $k = 31$. On $\Gamma_1(12)$ ($D = 48$, idealized hexagonal-shell cusp heights), $a_3$ outperforms $a_2$ by $k = 25$ ($1.5900 > 1.4851$).

---

## 5. Extension 3: Structural Obstruction for Small-$z^k$ $(2, 3, k)$ / Effective Hall

We establish why `[P4, Thm 3.3]` (at orders $a \in \{1, 2\}$ and with order-$3$ $I_3$) does not yield a single-exponential power-saving bound for $|x^2 - y^3|$ (or small-$|z^k|$ $\{2, 3, k\}$) via standard genus-$0$ Belyi covers:

1. **Universal single-branch ceiling and sharp height cutoff:** Define $B(a) := \int_0^\infty \frac{a(u)}{u}\,du$ and $B_1(a) := \int_{\{a=1\}} \frac{du}{u}$. At every order $a \ge 1$ (verified explicitly for $a = 1, 2, 3$ in Step 5 of `certify_ext.py`), the isolated jet function satisfies $I_a(x; c, \dots) \le \min(\frac{a}{2} x, a c - \frac{a}{2} x) \le \frac{a}{2} c$, so every branch of ramification $e$ over an $m$-full fiber satisfies $\frac{e}{m} g_v(c, d_1, \dots, S) < \frac{1}{2}$, and by concavity at $w = 0^+$, $g_v(c, d_1, \dots, S) \equiv 0$ whenever $S \ge B(a)/2$.
2. **Torsion-free modular obstruction:** On any torsion-free modular cover $X(\Gamma)$, ramification over $x^2$ is $(2^{D/2})$ and over $y^3$ is $(3^{D/3})$, giving $(c, d_1, d_2) = (1, 0, -1)$ on both measured fibers. Hence $I_2(x) \le 0$ and $I_3(x) \le 0$ identically, so only the $\{a = 1\}$ layer can be positive, vanishing for all $S \ge B_1(a)/2$ (e.g., $B_1(a_2)/2 = \frac{1}{2}\log(45/28) \approx 0.237$ on the benchmark profile $a_2$, while $I_1(x) \le \tfrac{1}{2}$ pointwise).
3. **Rigidity and CM obstruction on unramified branches:** Beating $1/D$ without measuring $C = x^2 - y^3$ requires multiple unramified ($e = 1$) low-height $\mathbb{Q}$-rational flags over $y^3$ (or $x^2$) with ramification $\le 2$ over $x^2$ and $\le 3$ over $y^3$. By Riemann–Hurwitz ($r + s + t = D + 2$), polynomial covers with $\alpha = (2^{D/2})$, $\beta = (1^{\nu_3}, 3^{(D - \nu_3)/3})$, $\gamma = (D)$ satisfy $\nu_3 = (D + 6)/4$:
   - At $D = 6$ ($\nu_3 = 3$), the unique polynomial cover up to scaling is $v^3(v^3 + 2r) = (v^3 + r)^2 - r^2$, which has only $1$ rational simple root (the other two lie in $\mathbb{Q}(\zeta_3)$).
   - At $D = 10$ ($\nu_3 = 4$), the unique even rigid polynomial cover is $t(t^2 + \tfrac{10}{3}t + 5)^2 + \tfrac{64}{9} = (t + 1)^3(9t^2 + 33t + 64)/9$ ($t = v^2$), whose simple-root factor $9v^4 + 33v^2 + 64$ has discriminant $-1215 < 0$ and zero real roots.
   - On modular covers $X_0(N)$ with $\nu_3 > 0$, order-$3$ elliptic points correspond to CM curves with $j = 0$ and lie over imaginary quadratic/ring class fields (e.g., $X_0(7)$ has factor $t^2 + 13t + 49$, discriminant $-27 < 0$), incurring the degree-$[F:\mathbb{Q}]$ coefficient-field penalty of Paper 4 Theorem 10.9.
