---
title: "In every primitive solution of $x^2+y^5=w^3$ in nonzero integers, some prime divides $w$ exactly once (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "23 December 2026 · doi: 10.5281/zenodo.25557885 · Preprint, not peer reviewed"
fontsize: 11pt
geometry: margin=1in
colorlinks: true
linkcolor: black
urlcolor: blue
monofont: Menlo
monofontoptions: Scale=0.8
header-includes:
 - \usepackage{microtype}
 - \usepackage{tikz}
 - \usepackage{array}
 - \usetikzlibrary{arrows.meta}
 - \usepackage{xurl}
 - \usepackage{newunicodechar}
 - \newunicodechar{∣}{\ensuremath{\mid}}
 - \setlength{\emergencystretch}{4em}
---

## Abstract

Let $x,y,w$ be nonzero integers, of any signs, with $\gcd(y,w)=1$ and $x^2+y^5=w^3$. We prove that some prime divides $w$ exactly once. Equivalently, $|w|$ is never squarefull (a positive integer is squarefull when every prime dividing it divides it at least twice; $1$ counts as squarefull). In particular $x^2+y^5=\pm z^{3t}$ has no such solution for any $t\ge2$, since $|z^t|$ is squarefull. The cases $w=\pm z^2$ follow from theorems of Bennett and Chen and of Bennett, Chen, Dahmen and Yazdani, and an unrefereed record of Jaswal treats $w=\pm z^3$; a squarefull $|w|$ that is not a perfect power, such as $108=2^2\cdot3^3$, is not covered by these results. The proof has two steps. An explicit height inequality bounds every coprime solution of $x^2+b+c=0$ with $b$ 5-full and $c$ 6-full by $\max(|b|,|c|)<2^{420}$; it applies the spectral height comparison of the `openai/math` Lean library to one ratio on the 5-full side and a pair of ratios on the 6-full side, with separate local estimates at the primes 2 and 3. A descent through the reduced degree-12 binary forms of the same library then leaves finitely many parameter pairs, and a kernel-checked search shows that in each of them the candidate value of $|w|$ has a prime of exponent one, using trial division and Lucas primality certificates. An effective but tower-sized bound of this type already follows from OpenAI's unrefereed effective abc theorem, and the author's earlier record gives a smaller explicit bound for $x\ne0$ under hypotheses taken from two unrefereed OpenAI preprints; the bound here is unconditional, and it is what makes the finite search possible. The whole argument is formalized in Lean 4 (version 4.34.1, mathlib `d13f23b7`) on top of the `openai/math` library at commit `d8a83e95`; no statement of that library is assumed as a hypothesis, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. An independent Python enumeration reproduces the finite region. This preprint has not been peer reviewed.

## 1. Introduction and prior work

The equation
$$
x^2+y^5=w^3 \tag{1}
$$
has signature $(2,5,3)$. Since $\tfrac12+\tfrac15+\tfrac13>1$ it has infinitely many solutions in coprime integers, for example $3^2+(-1)^5=2^3$ and $10^2+3^5=7^3$. Edwards [Edw04] parametrized all primitive solutions of $X^2+Y^3+Z^5=0$ by finitely many binary forms; the `openai/math` Lean library [OAI] formalizes the reduction of such solutions to reduced degree-12 binary forms that this paper uses. (We did not read [Edw04]; it is cited as in the file `Edwards/Form.lean` of [OAI].) The question here is how the cube base $w$ can factor. In a primitive solution of (1) a prime dividing two of $x,y,w$ divides the third, so $\gcd(y,w)=1$ is the same as $\gcd(x,y,w)=1$.

**Theorem 1.** *Let $x,y,w$ be nonzero integers with $\gcd(y,w)=1$ and $x^2+y^5=w^3$. Then there is a prime $p$ with $p\mid w$ and $p^2\nmid w$.*

Both hypotheses are needed. With $x=0$ the triple $(0,1,1)$ is a coprime solution with $w=1$. Without coprimality, multiplying $(3,-1,2)$ by $(2^{15},2^6,2^{10})$ gives the solution $(3\cdot2^{15},-2^6,2^{11})$ with $|w|=2^{11}$ squarefull.

If $w=\pm z^t$ with $t\ge2$ and $z\ne0$ then every prime of $w$ occurs at least $t$ times, so Theorem 1 gives the following.

**Corollary 2.** *For nonzero integers $x,y,z$ with $\gcd(y,z)=1$ and every integer $t\ge2$, $x^2+y^5\ne z^{3t}$ and $x^2+y^5\ne-z^{3t}$.*

By changing signs and moving terms, Corollary 2 also excludes coprime positive solutions of $x^2+z^{3t}=y^5$ and $y^5+z^{3t}=x^2$.

**Earlier results.** Table 1 lists what we know of earlier results on squarefull cube bases in (1). Bennett and Chen [BC12, Theorem 1] prove that $a^2+b^6=c^n$ has no solution in positive integers with $\gcd(a,b)=1$ for $n\ge3$; with $n=5$ this excludes $w=-z^2$ in (1) (put $a=|x|$, $b=|z|$, $c=-y$). Bennett, Chen, Dahmen and Yazdani [BCDY15, Theorem 1] prove that $a^p+b^q=c^r$ has no solution in coprime nonzero integers for $(p,q,r)=(2,n,6)$ with $\tfrac1p+\tfrac1q+\tfrac1r<1$; with $n=5$ this excludes $w=z^2$. Jaswal [Jas26, Theorem 1.1], in an unrefereed Zenodo record that we did not check, states that $x^2+y^5=z^9$ has only the trivial solutions with $\gcd(x,y,z)=1$; this would exclude $w=\pm z^3$. The author's earlier records [Pul26a, Pul26b] treat coprime positive solutions of $x^2+y^j=z^k$ in any arrangement of the three terms, including the exponent sets $\{2,6,5\}$ [Pul26a] and $\{2,5,k\}$ for $k\ge7$ [Pul26b], but only under hypotheses taken from two unrefereed OpenAI preprints of 14 December 2026, [AS] and [BP]. Since every sign pattern of $x^2+y^5=\pm z^{3t}$ can be rewritten as such a positive arrangement, these records give Corollary 2 under those hypotheses. They do not contain Theorem 1 for cube bases that are not perfect powers. [Pul26b, Theorem E(1)] with $k=6$ gives, under its hypothesis taken from [AS] and [BP], the bound $\max(x^2,|b|,|c|)<2^{377.766}$ in the setting of Theorem 3 with $x\ne0$. Theorem 3 is the unconditional form, with a larger constant. Theorem 1 is unconditional, covers every sign pattern and every squarefull $|w|$, and contains the cube-base cases of all these results.

\begin{table}[h]
\centering\small
\begin{tabular}{>{\raggedright\arraybackslash}p{2.6cm}>{\raggedright\arraybackslash}p{4.6cm}>{\raggedright\arraybackslash}p{2.6cm}>{\raggedright\arraybackslash}p{4.2cm}}
\hline
Source & Statement used & Status & Cube bases $w$ excluded in (1) \\
\hline
{[BC12, Thm 1]} & $a^2+b^6=c^n$, $n\ge3$, positive $a,b,c$, $\gcd(a,b)=1$ & peer reviewed & $w=-z^2$ \\
{[BCDY15, Thm 1]} & $a^2+b^n=c^6$, coprime nonzero $a,b,c$ & peer reviewed & $w=z^2$ \\
{[Jas26, Thm 1.1]} & $x^2+y^5=z^9$, $\gcd(x,y,z)=1$, only trivial solutions & unrefereed, not checked here & $w=\pm z^3$ \\
{[Pul26a, Pul26b]} & $x^2+y^j=z^k$ in coprime positive integers, several ranges of $j,k$ & conditional on two unrefereed preprints & $w=\pm z^t$, $t\ge2$ \\
This paper, Thm 1 & (1) with $x,y,w\ne0$, $\gcd(y,w)=1$, all signs & Lean 4, no extra hypothesis & every $w$ with $|w|$ squarefull, e.g.\ $|w|=108$ \\
\hline
\end{tabular}
\caption{Results that exclude squarefull cube bases in $x^2+y^5=w^3$. The last column translates each statement into the notation of (1), as explained in the text. For [Pul26a, Pul26b] the case $t=2$ is in [Pul26a] and $t\ge3$ in [Pul26b].}
\end{table}

**Method and credit.** The proof follows the two-step pattern of the Edwards exclusion in [OAI]: a height bound from the spectral comparison, then a descent to reduced binary forms and a finite search checked by the Lean kernel. We take from [OAI] the spectral inequality `OAI.NumberTheory.Beal.Spectral.inequality`, the global comparison `global_of_spectral` with `localBridge`, the real lift `lift_real`, the size estimate `size_low`, the sieve proofs and the descent and search framework, which [OAI] uses for a different equation. New here are the ratio on the 5-full side, the pair of ratios on the 6-full side and their local estimates in Theorem 3, the enlarged descent box, the replacement of the search's rejection test by a certified test for a prime of exponent one, and the prime certificates. The list of upstream files and declarations, with their SHA-256 values, is `lean/UPSTREAM.md` of the archive.

**Relation to the OpenAI preprints.** The Lean development of [OAI] accompanies OpenAI's unrefereed preprints of 14 December 2026: [AS] states absolute spectral height inequalities on the projective line (Theorems 2.1 and 3.3), using the product formula of [EMW, Theorem 6.6], and [BP, Sections 3 and 4] applies them to two covers of the projective line. The Lean guide of [OAI] (`lean/docs/385.md`) lists these papers and states that the Lean proof of Beal's conjecture differs from the proof in [BP] and that the formalization does not cover the main results of the other papers. The declarations `Spectral.inequality`, `global_of_spectral` and `localBridge` are the Lean form of the spectral comparison that we use; we do not claim that their statements coincide with particular theorems of [AS], [BP] or [EMW]. [Pul26a, Pul26b] assumed statements of [AS] and [BP] as hypotheses. Here those papers enter only through Lean theorems proved in [OAI] at commit `d8a83e95`, which no statement of this paper assumes. This is why the present results are unconditional, relative to the correctness of the Lean kernel and of the compiled library.

**Effective abc.** OpenAI's unrefereed preprint [ABC, Theorem A] states that coprime positive integers with $a+b=c$ satisfy $c\le\max\{\mathrm{tow}_6(10^{15}N),\operatorname{rad}(abc)^{1+\varepsilon}\}$ with $N=1+\lceil1/\varepsilon\rceil$. In Theorem 3 the three terms $x^2,b,c$ are pairwise coprime and, for $x\ne0$, form such a sum after moving terms (for $x=0$ coprimality forces $|b|=|c|=1$); since $x^2=|b+c|\le2T$ with $T=\max(|b|,|c|)$, we have $\operatorname{rad}(x^2bc)\le\sqrt2\,T^{1/2+1/5+1/6}=\sqrt2\,T^{13/15}$, and a small $\varepsilon$ gives an effective bound on $T$ of tower size. So the finiteness in Theorem 3 is not new, and neither is an explicit bound under hypotheses (see [Pul26b, Theorem E(1)] above). What is new is the unconditional explicit bound $2^{420}$, which is small enough for the finite search of Proposition 4 to be carried out, and the completed search.

**Search.** We found no earlier proof of Theorem 1, of Corollary 2 for general $t$, or of an unconditional explicit bound as in Theorem 3. We searched arXiv, OpenAlex, TheoremSearch, Zenodo and GitHub (pull requests, issues, repositories and code, including `google-deepmind/formal-conjectures`) for the equation, for squarefull (2-full) values in it, for Edwards' parametrization and for the signatures $(2,5,6)$ and $(2,5,9)$, on 23 December 2026. zbMATH Open did not respond and OpenAlex was rate-limited for three of the eight queries, so we added web searches by hand. The log and our reading of the hits are in the archive. This is not a claim of priority.

## 2. Results

Write $\operatorname{Full}_k(n)$ for the property that every prime $p$ dividing the natural number $n$ divides it at least $k$ times (the definition `Full` of [OAI]). Thus $\operatorname{Full}_2(n)$ says that $n$ is squarefull, and $\operatorname{Full}_2(1)$ holds.

Theorem 1 and Corollary 2 are stated above. Their Lean forms, in `lean/CubeBase.lean`, read as follows; `w.natAbs.factorization p = 1` says that $p$ divides $|w|$ exactly once.

```
theorem CubeBase.simple (x y w : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (cop : y.gcd w = 1) (eqn : x^2+y^5=w^3) :
    ∃ p : ℕ, p.Prime ∧ w.natAbs.factorization p = 1

theorem CubeBase.scaled (x y z : ℤ) (t : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (cop : y.gcd z = 1) (ht : 2 ≤ t) :
    x^2+y^5 ≠ z^(3*t) ∧ x^2+y^5 ≠ -z^(3*t)
```

**Theorem 3 (height bound).** *Let $x,b,c$ be integers with $b,c\ne0$, $\gcd(b,c)=1$, $\operatorname{Full}_5(|b|)$, $\operatorname{Full}_6(|c|)$ and $x^2+b+c=0$. Then $|b|<2^{420}$ and $|c|<2^{420}$.*

In Lean:

```
theorem CubeBase.cap (x b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : b.gcd c = 1)
    (left : ∀ p : ℕ, p.Prime → p ∣ b.natAbs → 5 ≤ b.natAbs.factorization p)
    (right : ∀ p : ℕ, p.Prime → p ∣ c.natAbs → 6 ≤ c.natAbs.factorization p)
    (eqn : x^2+b+c=0) :
    b.natAbs < 2^420 ∧ c.natAbs < 2^420
```

Theorem 3 allows $x=0$ and arbitrary signs, and assumes nothing about $b$ or $c$ being perfect powers.

**Proposition 4 (finite region).** *Let $x,y,w$ be nonzero integers with $\gcd(y,w)=1$, $x^2+y^5+w^3=0$ and $\max(|y|^5,|w|^3)<2^{420}$. Then $|w|$ is not squarefull.*

This is the Lean theorem `OAI.NumberTheory.Beal.Edwards.Simple.finite2` in `lean/HxCert.lean`, whose conclusion is `False` under the extra hypothesis `Full 2 w.natAbs`.

**Computational result 5 (independent enumeration).** *A second program, sharing no code with the Lean search, enumerates the reduced degree-12 forms of the descent and all coprime parameters in the box of Section 3.3. It finds 33 distinct reduced forms (two of them from the chart $z=0$) and 493,911 choices of form and parameters, of which 205,921 give nonzero coprime values with a positive square and 81,705 lie below the height bound. These give 59,411 distinct absolute values for the cube base, and each of them has a prime of exponent one.*

Computational result 5 is a check on the finite part of the Lean proof, not a step of it.

## 3. Proofs

Figure 1 shows how the statements fit together.

\begin{figure}[h]
\centering
\begin{tikzpicture}[font=\small,box/.style={draw,rounded corners,align=flush center,inner sep=5pt,text width=10.2cm},arr/.style={-{Stealth[length=2.2mm]},thick}]
\input{figures/fig1.tex}
\end{tikzpicture}
\caption{Proof map for Theorem 1 (exact numbers, drawn by \texttt{paper/figures/make\_fig1.py} from \texttt{verify/counts.json} and \texttt{lean/primes.json}). A hypothetical solution with squarefull $|w|$ is bounded by Theorem 3 and then excluded by the finite check of Proposition 4. The dashed box is the independent enumeration of Computational result 5, which is not part of the proof.}
\end{figure}

### 3.1 Theorem 1 and Corollary 2 from Theorem 3 and Proposition 4

Suppose $x,y,w$ satisfy the hypotheses of Theorem 1 and every prime dividing $w$ divides it at least twice. Put $b=y^5$ and $c=(-w)^3$. Then $x^2+b+c=0$, $\gcd(b,c)=1$, every prime of $|b|$ occurs at least $5$ times, and every prime of $|c|=|w|^3$ occurs at least $6$ times. Theorem 3 gives $\max(|y|^5,|w|^3)<2^{420}$. Proposition 4, applied to $(x,y,-w)$, says that $|w|$ is not squarefull, a contradiction. So some prime $p$ divides $w$ with $p^2\nmid w$, which is Theorem 1. In Lean these steps are `cube_full`, `noFull` and `thin235` in `lean/HxMain.lean`, and `CubeBase.simple` restates the conclusion with the exponent of $p$ in $|w|$ equal to $1$.

For Corollary 2, if $x^2+y^5=\pm z^{3t}$ then $w=\pm z^t$ satisfies (1), $\gcd(y,w)=1$, and every prime of $|w|=|z|^t$ occurs at least $t\ge2$ times, contradicting Theorem 1 (Lean: `noScaled` in `HxMain.lean`, restated as `CubeBase.scaled`).

### 3.2 Outline of the proof of Theorem 3

The proof is in `lean/HxBase.lean` through `lean/HxHeight.lean`, built on the earlier files `Ed9*.lean`; we describe its structure. Write $T=\max(|b|,|c|)$, $H=\log T$, and rename so that $x^2+B=C$ with $B=-c$ 6-full and $C=-b$ 5-full; both are nonzero and coprime and the signs are arbitrary.

*Two comparisons.* Choose $r$ with $r^2=C$. For the 5-full side take the single ratio $t=(x+r)/(x-r)$, which satisfies $B(t-1)^2+4Ct=0$. For the 6-full side choose $a^2=r$ and $u_\pm^2=(r\pm x)/(2r)$, and take the pair of ratios $t_\pm=(1+u_\pm)/(1-u_\pm)$, which satisfy $B(t_\pm+1)^4=16Ct_\pm(t_\pm-1)^2$. No ratio is $0$, $1$ or $\infty$. The hexagonal comparison of [OAI] is applied to both square roots of each ratio, with inverses added so that the sets are stable under conjugation. `HxFamily.lean` and `HxOrbit.lean` show that these sets have at most $4$ and $8$ elements.

*Local estimates.* At each prime $p$, with $e=[p=2]$ and $f=[p=3]$, `HxFirst.lean` bounds the average gain of the single ratio below by $0.3716\,\alpha/2-4e/3-0.501f$ with $\alpha=v_p(C)$, and `HxRise.lean` and `HxPacket.lean` bound the mean gain of the pair of ratios by $0.4003\,\alpha/4-3e/2-0.501f$ with $\alpha=v_p(B)$, before a finite content term; `HxFinite.lean` adds the content terms and leaves a common loss of at most $4e/3+0.501f$. The 5-full and 6-full hypotheses enter here: they make $\alpha$ either $0$ or at least $5$, respectively $6$.

*Combining.* `Ed9Height.lean` assembles the global comparison from `Spectral.inequality`, `global_of_spectral` and `localBridge` of [OAI], and `HxArch.lean` bounds the archimedean terms. `HxHeight.lean` assumes $H\ge 420\log2$ and splits into the case $T\le512|C|$, handled with the single ratio, and the case $T=|B|>512|C|$, handled with the pair of ratios; in each case the resulting linear inequality in $H$ fails at $H=420\log 2$. Hence $T<2^{420}$. The verifier `verify/stress.py` recomputes both inequalities in ball arithmetic and checks that they fail with $419$ in place of $420$.

### 3.3 Outline of the proof of Proposition 4

*Reduction.* Given a counterexample, put $Z=y$, $Y=w$ and $U=|x|$, so that $Z^5+Y^3+U^2=0$, $U>0$, $ZY\ne0$, $\gcd(Z,Y)=1$, $|Y|$ is squarefull and $\max(|Z|^5,|Y|^3)<2^{420}$ (the structure `Bad` in `lean/HxSpec.lean`). `lean/HxDescent.lean` lifts the solution to a real point and represents it as $R=mP+nQ$ in a reduced frame of a degree-12 binary form, following the descent of [OAI]. The estimate `size_low` of [OAI] gives $10^{12}N(R)^{30}\le\operatorname{size}(R)\le2^{420}$, hence $N(R)\le 6523$, and the frame bounds give coprime $(m,n)$ with $|m|\le 142$ and $0\le n\le 86$ after a common sign change. At such a point the fifth-power base is the value of the form and the cube base is, up to sign, the value of its normalized Hessian.

*Search.* `lean/HxSearch.lean` enumerates the reduced frames by their invariants $z,y,x$ with $|z|\le 768$, treating the chart $z=0$ separately and the charts $z\ne0$ with an exact modular sieve whose coverage is proved in `lean/HxSound.lean`. For each frame and each coprime $(m,n)$ in the box, the rejection test checks coprimality, nonvanishing, positivity of the square, the height bound, and the existence of a prime of exponent one in the cube base. The test for that prime first takes the least divisor above $1$ among $2,\dots,1025$, found through a binary tree of products, and tests whether its square divides the value. Otherwise it reads a hint from a table of 24,257 entries; the hinted prime must divide the value exactly once and must come with a Lucas certificate. `lean/HxPrattOk.lean` proves that a certificate checked by the program implies primality, using `lucas_primality` of mathlib, for primes up to $2^{140}$. The table is untrusted: its order, uniqueness and origin play no role in the proof. The search over the indices $1,\dots,768$ of the charts $z\ne0$ is split into 21 intervals, each evaluated with `decide +kernel`, and joined by an interval lemma that does not depend on where the cuts are.

## 4. Verification

**Lean.** The archive's `lean/` directory holds 81 source files of the proof and the interface `CubeBase.lean`. The proof imports the compiled `openai/math` library [OAI] at commit `d8a83e95` (Lean 4.34.1, mathlib commit `d13f23b7`; full identifiers in `lean/UPSTREAM.md`) and copies seven of its files with changes (six by the script `adapt.py`, and `Cyclic/FiberGlobal.lean`, adapted by hand in `Ed9Orbit.lean` and `HxOrbit.lean`); `lean/UPSTREAM.md` lists the modules imported, the declarations used and the SHA-256 values of the upstream files. With that library built, set `LEAN_PATH` to the compiled library directories, `EDWARDS` to `lean/OAI/NumberTheory/Beal/Edwards` of the upstream source, put `lean` and `leanchecker` of version 4.34.1 on `PATH`, and run

    cd lean && python3 replay.py

The script regenerates the 28 adapted sources from the six script-adapted upstream files after checking their hashes (it does not check the hash of `Cyclic/FiberGlobal.lean`, which is listed with its SHA-256 value and git blob id in `lean/UPSTREAM.md`) and compares them byte for byte with the archived ones, generates the hint modules from `primes.json`, rejects any source containing `sorry`, `axiom`, `admit`, `native_decide`, `unsafe` or `run_tac`, compiles all 82 modules in a new temporary directory, requires that compilation prints no warning or error, replays each module with `leanchecker`, and requires, for each of the following declarations, the report `'NAME' depends on axioms: [propext, Classical.choice, Quot.sound]` (saved in `lean/axioms.log`):

    OAI.NumberTheory.Beal.Cyclic.Nine.Simple.height56
    OAI.NumberTheory.Beal.Cyclic.Nine.Simple.thin235
    OAI.NumberTheory.Beal.Cyclic.Nine.Simple.noFull
    OAI.NumberTheory.Beal.Cyclic.Nine.Simple.noScaled
    OAI.NumberTheory.Beal.Edwards.Simple.finite2
    CubeBase.simple
    CubeBase.scaled
    CubeBase.cap

The full run took 906.07 seconds of wall time on an Apple M5 Max with 12 parallel workers; the log is `lean/replay.log`. Since `native_decide` is absent, the compiler is not trusted; the kernel's arithmetic on natural-number literals is. The statements of Theorem 1, Corollary 2 and Theorem 3 in Section 2 are copied from `CubeBase.lean`.

**Python.** With Python 3.12, `python-flint` 0.9 and `joblib` (and SymPy for `scan.py`), run from the unpacked directory

    shasum -a 256 -c SHA256SUMS
    cd verify && python3 stress.py

(set `PYTHON` to such an interpreter to use the archived command `${PYTHON:-python3} stress.py`). The expected output is

    59411 absolute Hessians, 24257 hints, 8 optimized refusals, 12 mutations rejected

It took 70.35 seconds on an Apple M5 Max with WORKERS=2 worker processes (the environment variable WORKERS sets the number; default 16), on a machine shared with other jobs. `stress.py` rebuilds the forms in a new directory from the charts of the descent, traverses all choices without the Lean code, checks every value against the hint table with FLINT and every Lucas tree by direct modular powers, recomputes the two budget inequalities of Theorem 3 in ball arithmetic, tests the boundary cases of Section 1, and rejects 12 mutations: a weaker height (419), two raised gain constants, a lowered loss constant at 3, three false claims that a prime divides a number exactly once, two altered counts, two corrupted Lucas certificates and a false hint. It also checks that the 8 Python scripts refuse to run under `python -O`. It does not check the Lean proof or the local estimates of Section 3.2.

## 5. Scope and limits

- Theorem 1, Corollary 2, Theorem 3 and Proposition 4 are proved in Lean. Sections 3.2 and 3.3 are outlines of the Lean proof, not independent proofs on paper.
- The Lean check uses Lean 4.34.1, the version pinned by the upstream library. It has not been replayed on a Lean kernel of version 4.35 or later, nor by an independent checker other than `leanchecker`. The optional command `FRESH=1 python3 replay.py` replays the whole import closure from scratch with `leanchecker --fresh`; it was not run for this record. The compiled upstream library is trusted to have been built from the pinned sources.
- The proof relies on the `openai/math` Lean library [OAI] (Apache License 2.0), which has not been peer reviewed. It is used as checked Lean code, not as an assumed statement. Its spectral comparison belongs to the development accompanying the unrefereed preprints [AS], [BP] and [EMW]; no statement of these preprints is assumed here, and their prose proofs were not checked by us. Files that copy or adapt it remain under its licence and say so in their first lines.
- We did not read [Edw04] or check the claims of [Jas26] and [ABC]; of [AS], [BP], [EMW] and [ABC] we read the title pages, the repository descriptions and the cited theorem statements only. We read the cited theorems of [BC12] in a copy from the first author's web page and of [BCDY15] in the journal version.
- Theorem 1 says nothing about solutions with $x=0$ or $\gcd(y,w)>1$, and does not concern the other bases: a squarefull $|y|$ or $|x|$ is not excluded.
- The proof has been checked by AI referees, not by human experts.

## 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## References

- **[ABC]** OpenAI, *The abc conjecture*, preprint, 11 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf>. [unrefereed; Theorem A read]
- **[AS]** OpenAI, *Absolute spectral height inequalities on the projective line*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf>. [unrefereed]
- **[BP]** OpenAI, *Beal's conjecture and primes of order three*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf>. [unrefereed]
- **[BC12]** M. A. Bennett and I. Chen, *Multi-Frey $\mathbb{Q}$-curves and the Diophantine equation $a^2+b^6=c^n$*, Algebra Number Theory **6** (2012), no. 4, 707–730. doi:10.2140/ant.2012.6.707.
- **[BCDY15]** M. A. Bennett, I. Chen, S. R. Dahmen and S. Yazdani, *Generalized Fermat equations: a miscellany*, Int. J. Number Theory **11** (2015), no. 1, 1–28. doi:10.1142/S179304211530001X.
- **[EMW]** OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in \mbox{power}ful progressions*, preprint, 14 December 2026, <https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf>. [unrefereed]
- **[Edw04]** J. Edwards, *A complete solution to $X^2+Y^3+Z^5=0$*, J. Reine Angew. Math. **571** (2004), 213–236. doi:10.1515/crll.2004.043. Not read; cited as in the file Edwards/Form.lean of [OAI].
- **[Jas26]** M. Jaswal, *The generalized Fermat equation $x^2+y^5=z^9$*, Zenodo (2026), doi:10.5281/zenodo.23004660. [unrefereed; not checked]
- **[OAI]** OpenAI, *math* repository, Lean library `lean/OAI/NumberTheory/Beal`, commit `d8a83e95f2784780115951f4e26343f0de305676`, <https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal>. Apache License 2.0.
- **[Pul26a]** A. R. Pullagurla, *No coprime positive solutions to $x^2+y^j=z^k$ (any arrangement) for $j,k\ge6$ or even $j\ge6$, $k\ge5$, or to $x^2\pm y^3=z^k$ with $y^3\le z^k$ for $k\ge13$, assuming two OpenAI preprints (computer-assisted)*, version 2, Zenodo (2026), doi:10.5281/zenodo.25246359.
- **[Pul26b]** A. R. Pullagurla, *No coprime positive solutions to $x^2+y^5=z^k$ ($k\ge7$) or $x^2+y^3=z^{11}$, assuming two unrefereed OpenAI preprints of 14 December 2026*, Zenodo (2026), doi:10.5281/zenodo.25249813.
