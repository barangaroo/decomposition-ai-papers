# Prior-work search, 26 December 2026

Question: are Theorem 1 / Corollary 2 of the paper (Green's Problem 12 inequality $m^{15} \le N^5 L$ for every finite abelian group at density at least $4/39$, weighted form with ceiling $39/4$), Theorem 3 (the inequality for regular bipartite graphs with parts of size $N \le 800$ and $39m < 4N$) or Corollary 4 (every subset of every abelian group of order at most $800$), or stronger statements, already known or claimed?

## 1. Automated search

Date: 26 December 2026. 423 hits, no channel reported an error.

- Queries: "Green Problem 12"; "Mobius ladder density 4/39 abelian group"; "Mobius ladder Sidorenko abelian group order 800"; "K_{5,5} minus C_10 Sidorenko Cayley sum graph". Citing works and later works of the first author of: doi:10.5281/zenodo.25032663 (Peng–Wu).
- Channels: arXiv; OpenAlex (with Crossref fallback), including citers of the work above; TheoremSearch (theorem statements); zbMATH Open; Zenodo; DataCite (Figshare and others); Palomar registry; Hexagon; GitHub repositories, code, issues and pull requests, including google-deepmind/formal-conjectures, lefttosolve2/open-math-agents and 1337isnot1337/solved-conjectures; and a local copy of public research repositories (OpenAI, Google DeepMind, Anthropic and others).
- Two earlier searches on the same day (queries "Mobius ladder density 2/19 1/10", "abelian Cayley Mobius ladder", "Mobius ladder finite abelian group order 800", "Cayley sum graph Sidorenko 4/39"; 361 and 368 hits, no channel error) found the same relevant works.
- No hit proves the inequality for all abelian groups at a density threshold below $2/19$, or for every subset at an order above $788$.

## 2. Reading of the relevant works (at source, on 26 December 2026)

| Work | Relation to this paper |
|---|---|
| B. Green, *100 open problems*, version of 30 January 2026, Problem 12, p. 9 | States the question; comments that it is closely related to the Cayley-graph case of Sidorenko's conjecture for the Möbius ladder $K_{5,5} \setminus C_{10}$. |
| G. H. Liu, GitHub GaryHaoyuLiu/green-12, commit 44746c01779e37bc6073c5ad88e73d5c6dc2fb18 (17 December 2026; the latest commit on 26 December 2026): README, `research/green-2of19.md` and `research/green-4of35.md` read | Lean theorems (as stated in the README) for density at least $1/7$, $10/77$, $1/8$, $16/129$, $4/33$, $3/25$, $5/43$, $4/35$, $1/9$ and $2/19$, and for every abelian group of order at most $480$ and $640$. The $2/19$ note supplies the operator chain used for Theorem 1 (fold, shifted tests, positive spectral tests, trial vectors, cross-block bound, second-block estimate with a two-sided shift); Section 1.2 of the paper lists what is taken; the $4/35$ note (§4) has the per-momentum tangent of which Mode C is a variant. Our Corollary 2 lowers the threshold from $2/19$ to $4/39$. Lean projects not rebuilt. |
| A. R. Pullagurla, doi:10.5281/zenodo.25425806, v1 (20 December 2026) | The author's earlier record: sparse range $19m < 2N$ for $N \le 788$; every subset for $N \le 788$ assuming Liu's $2/19$ theorem. Theorem 3 specializes its operator chain and local bound to shift zero; Corollary 4 extends the order to $800$ without the assumption. |
| Q. Peng, P. Wu, doi:10.5281/zenodo.25032663, v1.0.0 (PDF read) | Theorem 3.1 (rectangle positivity $3T + M_h \succeq 0$), used as Lemma 3(1); Theorem 4.4 ($W \le 13/5$, density $5/13$ for biregular simple hosts); Theorem 5.1 (sparse extreme). |
| C. Davis and contributors, 1337isnot1337/solved-conjectures, commit 8effb73c, `results/green-12-abelian-mobius-ladder/QUARTER.md` (read) | Quarter-density theorem ($W \le 4$) for biregular kernels; the quadratic test with $T^2 - DT/6$ adapted in Liu's note. |
| Y. Yu, doi:10.5281/zenodo.24740272 and doi:10.5281/zenodo.24894846 (record titles read) | Density thresholds $10/17$ and $9/20$ (or a Fourier condition). |
| Issue 1337isnot1337/solved-conjectures#1414 (comments to 26 December 2026) | Tracking issue for the problem; latest comments credit a Lean theorem at density $1/7$ (M. Bimrose, Palomar record of 25 December 2026); no threshold below $2/19$ and no order above $788$. |
| Open pull requests lefttosolve2/open-math-agents #289955, #269660, #316820 (descriptions read) | Lean reductions and intermediate steps for the problem (a reduction file; an intermediate-energy step via common rectangles; a count with the closure condition dropped); none claims the inequality itself in a new range. |

Outcome: no work found proves Theorem 1, Corollary 2, Theorem 3 or Corollary 4, and none contradicts them. This is not a claim of priority.
