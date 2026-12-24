# Sets in {1,…,N}, N≥15, with no subset summing to a given odd t∈[N+6,2N−1] have at most ⌊N/2⌋ elements (Lean-verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v3 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570451.svg)](https://doi.org/10.5281/zenodo.25570451)

- **Read:** [erdos361-odd-targets.pdf](erdos361-odd-targets.pdf) · [web page](https://decomposition.ai/papers/erdos361-odd-targets/) · [Zenodo record](https://zenodo.org/records/25570451)
- **Cite:** [doi:10.5281/zenodo.25570451](https://doi.org/10.5281/zenodo.25570451) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** subset sums, forbidden subset sum, Erdős problem 361, extremal combinatorics, additive combinatorics, Lean 4, formal verification

## Abstract

For positive integers $N$ and $t$ let $F(N,t)$ be the largest size of a set $A\subseteq\{1,\dots,N\}$ such that $t$ is not a sum of distinct elements of $A$. The even numbers give $F(N,t)\ge\lfloor N/2\rfloor$ for every odd $t$. We prove that $F(N,t)=\lfloor N/2\rfloor$ for every $N\ge 15$ and every odd $t$ with $N+6\le t\le 2N-1$. This combines four theorems: $F(N,t)=N/2$ for even $N$ and odd $t$ with $N<t\le 3N/2$, and for even $N\ge 10$ and odd $t$ with $N<t<2N$; $F(N,t)=(N-1)/2$ for odd $N$ and odd $t$ with $N+6\le t\le (3N-1)/2$, and, new in version 3, for odd $N\ge 15$ and odd $t$ with $(3N+1)/2\le t\le 2N-1$. The new theorem holds for $N=13$ by exhaustive computation and fails for $N=11$. For odd $N$ the targets $t=N+2$ and $t=N+4$ are exceptions: explicit sets with $(N+1)/2$ elements avoid them. As a consequence, Conjecture 9.4 of Matijasevick (arXiv:2611.17205v1), that $f_c(n)=F(\lfloor cn\rfloor,n)=\lfloor\lfloor cn\rfloor/2\rfloor$ for all large odd $n$, holds for every $1/2<c<1$ with an explicit threshold: for every odd $n$ with $(2c-1)n\ge 1$, $(1-c)n>4$ and $cn\ge 16$. With the case $c=1$ (Theorem 1.1 of that paper) it holds for every $c\in(1/2,1]$. The four theorems, their lemmas, the exact value for $N\ge 15$ and this consequence for $c<1$ are formalised in Lean 4 (standard axioms only). The earlier consequences for $2/3<c<1$ and for $\lfloor cn\rfloor$ even are kept. Preprint, not peer reviewed.

**Background.** The problem is Erdős Problem #361 (erdosproblems.com/361). Erdős and Graham (1980, p. 59, as cited there and in arXiv:2612.28414v1, §1.1) asked it for a fixed integer $k$ and the cutoff $n/k$; the problem page states it for real $c>0$ as the behaviour of $f_c(n)$. Matijasevick (arXiv:2611.17205v1, Theorem 1.1) determined $F(N,t)$ for $t\le N$, proved $f_c(n)/n\to c/2$ along odd $n$ (Theorem 1.4(i)), and stated Conjecture 9.4 from exact values for 528 pairs $(c,n)$ with $n$ odd. Zhuang, Li, Cai and Yang (arXiv:2612.28414v1) proved $f_c(n)=n\Gamma_n(c)+o(n)$ in Lean 4. Two unrefereed repository projects cover the formula of Conjecture 9.4 for every fixed $c$ and all sufficiently large odd $n$, with no explicit threshold. C. Davis's project states the conjecture for every $0<c\le 1$ (github.com/1337isnot1337/solved-conjectures: a written proof first posted on 11 December 2026, commit bb85c95, and cited at commit d169ea9, 12 December 2026, whose Theorem 1 also gives $F(N,t)=\lfloor N/2\rfloor$ for odd $t\in[(1+\eta)N, N(\log N)^2]$ and large $N$; and a Lean 4 formalisation for $0<c<1$, commits 7d1cfb9 and f38d0b8, 20 December 2026, which assumes the sparse case of Freiman's $3k-3$ lemma as a hypothesis), and the Plasma AI Lean 4 project (github.com/plasma-ai/erdos-361, commit df9e8f8) states a Lean proof of an exact formula for $f_c(n)$ for every $c>0$ and all large $n$ that gives $\lfloor\lfloor cn\rfloor/2\rfloor$ at odd $n$ for $0<c\le 1$. We have not checked their proofs. If they are correct, the eventual conclusion of Corollary 10 was stated before this record. What this record adds is the exact value for every $N$ in the stated ranges, including targets $t=N+u$ with $u$ fixed, an explicit threshold, short elementary proofs, and a Lean proof of the consequence without additional hypotheses. We found no earlier statement of the four theorems or of an explicit threshold (arXiv, OpenAlex including citing works, TheoremSearch, zbMATH Open, Zenodo, the Hexagon preprint server, GitHub repositories, code and formal-conjectures pull requests and issues, the problem page and its discussion thread, searched 19, 20 and 23 December 2026). This is not a claim of priority.

**Method.** Pairing $y$ with $t-y$ gives the result when the largest element $M$ of $A$ exceeds $t/2$. When it does not, removing one element turns the target into a smaller one, by induction on $t$; the targets $2M+1$ and $2M+3$ need separate arguments by contradiction. For odd $N$ and a set containing $N$, a hypothetical avoiding set must contain one element from each pair $\{y,t-y\}$; its part below $t/2$ is then closed under adding its small elements, so it contains an interval, and a few explicit elements sum to $t$ in every case. For a set without $N$ the only remaining target is $t=2N-1$, handled by two lemmas on the largest element $N-1$ or $N-2$. Figure 1 of the paper shows the four ranges against exact values of $F(N,t)$ for $N\le 30$.

**Verification.** Lean 4.37.0 with Mathlib d9b52be3: `theoremE`, `theoremO`, `theoremE2`, `theoremOH`, `exact_value`, `conj94`, `evens_avoid` and the lemmas compile, and `#print axioms` lists only propext, Classical.choice and Quot.sound for all 23 printed declarations. `verify/check.py` runs exhaustive C searches (every subset of $\{1,\dots,22\}$ for Theorem 1 and its lemmas; odd $N\le 61$ for Theorem 2; the structured case for odd $N\le 341$; all 50,469,888 sets of size $N/2+1$ for even $N\le 28$; Lemma R for $M\le 34$; every set of size $(N+1)/2$ for odd $N\le 45$ and every odd $t\le 2N-1$ for the new theorem) and the lemmas of the new section, and checks the arithmetic of the three corollaries on $c$; `verify/independent_check.py` and `verify/independent_check_E2.py`, written by an AI referee agent, and `verify/independent_check_OH.py` recompute $F(N,t)$ exactly by a different method (odd $N\le 31$; even $N\le 30$; odd $N\le 37$ up to $t=2N-1$); `verify/stress.py` recomputes $F(N,t)$ against $\lfloor N/2\rfloor$ for $N\le 30$ by a separate program, checks the boundary cases and rejects 30 mutations. Each runs in at most about a minute and a half on an Apple M5 Max laptop (18 CPU cores, arm64), and all refuse to run under `python3 -O`.

**Scope and limits.** Odd $t\ge 2N$ and Conjecture 9.4 for $c\le 1/2$ are not covered. Corollaries 4 and 7 and the sharpness sets are proved on paper and checked by code, not formalised; the cases $N=8$ and $N=13$ rest on computation. The paper proofs, including those added in version 3, were read by AI referees, not by a human expert. The monograph of Erdős and Graham was not read and is cited as on the problem page and in arXiv:2612.28414v1.

**Changes in version 3.** Adds Theorem 8 (odd $N\ge 15$, $(3N+1)/2\le t\le 2N-1$), Corollary 9 (every $N\ge 15$, $N+6\le t\le 2N-1$), Corollary 10 (Conjecture 9.4 for $1/2<c<1$ with an explicit threshold), five lemmas and a self-contained Lean file, new checkers and mutation tests, a third dated search for earlier work, and the matching changes to the title, Figure 1 and Tables 1–2. The last sentence of Corollary 7 now points to Corollary 10. The other statements, all proofs and both Lean files of version 2 (10.5281/zenodo.25426042) are unchanged; the lemmas of version 2 are renumbered. DOI of this version: 10.5281/zenodo.25570451.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [erdos361-odd-targets.pdf](erdos361-odd-targets.pdf) | 236,990 | `0b5accf501a43407a42675defd17c81b` |
| [erdos361-odd-targets.zip](erdos361-odd-targets.zip) | 336,187 | `48a5a17c39e9232fcedad09c6e866be1` |

## How to cite

```bibtex
@misc{pullagurla_erdos361_odd_targets,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Sets in {1,…,N}, N≥15, with no subset summing to a given odd t∈[N+6,2N−1] have at most ⌊N/2⌋ elements (Lean-verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v3},
  doi          = {10.5281/zenodo.25570451},
  url          = {https://doi.org/10.5281/zenodo.25570451}
}
```
