# Sets in {1,…,N} with no subset summing to odd t∈[N+6,3N/2], or odd t∈(N,2N) for even N≥10, have at most ⌊N/2⌋ elements (Lean-verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-20 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25426042.svg)](https://doi.org/10.5281/zenodo.25426042)

- **Read:** [erdos361-odd-targets.pdf](erdos361-odd-targets.pdf) · [web page](https://decomposition.ai/papers/erdos361-odd-targets/) · [Zenodo record](https://zenodo.org/records/25426042)
- **Cite:** [doi:10.5281/zenodo.25426042](https://doi.org/10.5281/zenodo.25426042) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** subset sums, forbidden subset sum, Erdős problem 361, extremal combinatorics, additive combinatorics, Lean 4, formal verification

## Abstract

For positive integers $N$ and $t$ let $F(N,t)$ be the largest size of a set $A\subseteq\{1,\dots,N\}$ such that $t$ is not a sum of distinct elements of $A$. We prove $F(N,t)=N/2$ for every even $N$ and every odd $t$ with $N<t\le 3N/2$, and $F(N,t)=(N-1)/2$ for every odd $N$ and every odd $t$ with $N+6\le t\le (3N-1)/2$; the even numbers attain the value. New in version 2: for every even $N\ge 10$ and every odd $t$ with $N<t<2N$, $F(N,t)=N/2$; an exhaustive computation gives the same for $N=8$, and the statement fails for $N=4$ ($t=7$) and $N=6$ ($t=11$). For odd $N$ the targets $t=N+2$ and $t=N+4$ are exceptions: explicit sets with $(N+1)/2$ elements avoid them. As a consequence, Conjecture 9.4 of Matijasevick (arXiv:2611.17205v1), that $f_c(n)=F(\lfloor cn\rfloor,n)=\lfloor\lfloor cn\rfloor/2\rfloor$ for all large odd $n$, holds for every $2/3<c<1$, with the explicit threshold $n>4/(1-c)$, $n\ge 2/(3c-2)$; the case $c=1$ is Theorem 1.1 of that paper. For $1/2<c<1$, the new theorem gives $f_c(n)=\lfloor cn\rfloor/2$ for every odd $n\ge\max(1/(2c-1),8/c)$ with $\lfloor cn\rfloor$ even. For $1/2<c\le 2/3$ this covers only the odd $n$ with $\lfloor cn\rfloor$ even, so Conjecture 9.4 is not proved here for any $c\le 2/3$. The three theorems are formalised in Lean 4 (standard axioms only); the consequences for the conjecture are proofs on paper that apply the formalised theorems and, for $N=8$, the computation. Preprint, not peer reviewed.

**Background.** The problem is Erdős Problem #361 (Erdős and Graham, 1980; erdosproblems.com/361). Matijasevick (arXiv:2611.17205v1, Theorem 1.1) determined $F(N,t)$ for $t\le N$, proved $f_c(n)/n\to c/2$ along odd $n$ (Theorem 1.4(i)), and stated Conjecture 9.4 from 528 computed values. Zhuang, Li, Cai and Yang (arXiv:2612.28414v1) proved $f_c(n)=n\Gamma_n(c)+o(n)$ in Lean 4. Two unrefereed repository manuscripts state Conjecture 9.4 for every $0<c\le 1$ for all sufficiently large odd $n$, with no explicit threshold: C. Davis's project (github.com/1337isnot1337/solved-conjectures, results/erdos-361, commit d169ea9, 12 December 2026), whose Theorem 1 also gives $F(N,t)=\lfloor N/2\rfloor$ for odd $t\in[(1+\eta)N, N(\log N)^2]$ and large $N$, and Plasma AI (github.com/plasma-ai/erdos-361, commit 06781f7, Lean 4). We have not checked their proofs. If they are correct, the eventual conclusions of both corollaries, including the range $1/2<c\le 2/3$, were stated before this record. What this record adds is the exact value for every $N$ in the stated ranges, including targets $t=N+u$ with $u$ fixed, explicit thresholds, and a short elementary proof. We found no earlier statement of the three theorems or of an explicit threshold (arXiv, OpenAlex including citing works, zbMATH Open, Zenodo/DataCite, GitHub repositories, code and formal-conjectures pull requests, the problem page and its discussion thread, searched 19 and 20 December 2026). This is not a claim of priority.

**Method.** Pairing $y$ with $t-y$ gives the result when the largest element $M$ of $A$ exceeds $t/2$. When it does not, removing one element turns the target into a smaller one, by induction on $t$; for odd $M$ the target $2M+1$ needs a separate argument by contradiction: with $h=(M+1)/2$, a set avoiding $2M+1$ would have to consist of $M$ and $\{1,h\}\cup[h+1,2h-2]$, but $h+(h+1)+(2h-2)=2M+1$. For odd $N$ the first two steps force a hypothetical avoiding set into a rigid structure, one element from each pair $\{y,t-y\}$; its part below $t/2$ is then closed under adding its small elements, so it contains an interval, and three of its elements sum to $t$. Figure 1 of the paper shows the three ranges against exact values of $F(N,t)$ for $N\le 30$.

**Verification.** Lean 4.37.0 with Mathlib d9b52be3: `theoremE`, `theoremO`, `theoremE2`, `evens_avoid` and the lemmas compile, and `#print axioms` lists only propext, Classical.choice and Quot.sound. `verify/check.py` runs exhaustive C searches (every subset of $\{1,\dots,22\}$ for Theorem E and its lemmas; odd $N\le 61$ for Theorem O; the structured case for odd $N\le 341$; all 50,469,888 sets of size $N/2+1$ for even $N\le 28$ for the new theorem; the new lemma for $M\le 34$) and checks the arithmetic of both corollaries; `verify/independent_check.py` and `verify/independent_check_E2.py`, written by an AI referee agent, recompute $F(N,t)$ exactly by a different method (odd $N\le 31$; even $N\le 30$); `verify/stress.py` recomputes $F(N,t)$ against $\lfloor N/2\rfloor$ for $N\le 30$ by a separate program, checks the boundary cases and rejects 21 mutations. Each runs in at most about a minute and a half on an Apple M5 Max laptop (18 CPU cores, arm64), and all refuse to run under `python3 -O`.

**Scope and limits.** Odd $t>(3N-1)/2$ for odd $N$, $t\ge 2N$ for even $N$, and Conjecture 9.4 for $c\le 2/3$ are not covered. The corollaries and the sharpness sets are proved on paper and checked by code, not formalised; the case $N=8$ rests on computation. The paper proofs were read by AI referees, not by a human expert. The monograph of Erdős and Graham was not read and is cited as on the problem page.

**Changes in version 2.** Adds the theorem for even $N$ and $N<t<2N$ (Theorem 5) with its lemmas and Lean file, the case $N=8$ (Proposition 6), Corollary 7, new checkers and mutation tests, a second dated search for earlier work, and the matching changes to the title, Figure 1 and Tables 1–2. The statements, proofs and Lean file of version 1 (10.5281/zenodo.25423405) are unchanged.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [erdos361-odd-targets.pdf](erdos361-odd-targets.pdf) | 191,184 | `502747557a3fef09365bcd7e321e4541` |
| [erdos361-odd-targets.zip](erdos361-odd-targets.zip) | 306,429 | `f54a6348d04dd04df1b97006df842cf5` |

## How to cite

```bibtex
@misc{pullagurla_erdos361_odd_targets,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Sets in {1,…,N} with no subset summing to odd t∈[N+6,3N/2], or odd t∈(N,2N) for even N≥10, have at most ⌊N/2⌋ elements (Lean-verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25426042},
  url          = {https://doi.org/10.5281/zenodo.25426042}
}
```
