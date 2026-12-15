# Exact Motzkin densities for four missing differences in ℤ²: the set {(1,0), (0,1), (a,a), (a,−a)} gives a/(2a+2), every generating set in [−3,3]² attains the character bound (computer-assisted), and odd dilations of rank-two relation lattices

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-12 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25118332.svg)](https://doi.org/10.5281/zenodo.25118332)

- **Read:** [motzkin-rank-two-densities.pdf](motzkin-rank-two-densities.pdf) · [web page](https://decomposition.ai/papers/motzkin-rank-two-densities/) · [Zenodo record](https://zenodo.org/records/25118332)
- **Cite:** [doi:10.5281/zenodo.25118332](https://doi.org/10.5281/zenodo.25118332) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Additive Combinatorics
- **Keywords:** Motzkin problem, sets with missing differences, independence ratio, Cayley graphs of abelian groups, character bound, graph homomorphisms, lattices, computer-assisted proof

## Abstract

For every integer $a \ge 1$, the maximal upper density of a set $A \subset \mathbb{Z}^2$ no two elements of which differ by $\pm(1,0)$, $\pm(0,1)$, $\pm(a,a)$ or $\pm(a,-a)$ is $a/(2a+2)$, attained by $\{(x,y) : (ax+(a+1)y) \bmod (2a+2) < a\}$; for $a = 1$ this is the value $1/4$ for the king graph. More generally we study the Motzkin density $\delta$ of $\mathbb{Z}^r/L$, with the images of the unit vectors as forbidden differences, for lattices $L$ of rank two. We prove: an exact formula for the relation lattices with basis $(A,A,p,0)$, $(B,-B,0,q)$, $p, q$ odd; a comparison inequality for unit-step maps between quotients, additive or not, that reduces upper bounds to problems with two or three generators, where $\delta$ equals the character bound $\kappa$; that two integer directions determine $\kappa$; that for a rank-two relation matrix $M$ with an odd relation, $\delta(gM) = \kappa(gM) = (1-\rho/g)/2$ for every sufficiently large odd $g$ under a slack condition (explicit cutoff), and for every odd $g$ when a determining pair of directions has determinant two, where $gM$ multiplies the relation lattice by $g$; further certificates from nested floor maps; a finite test for three signed words; and, under explicit hypotheses, that no comparison from a source with at most three generators is sharp unless a determinant $D$ divides $g$ (a limit of the method, not a strict inequality). Computer-assisted: for each of the 1,437 classes of generating sets of four vectors in $[-3,3]^2$, $\delta = \kappa$, certified by odd walks, bipartiteness or integer-weighted windows; and for 1,424 of these classes $\delta(gM) = (1-\rho/g)/2$ for every odd $g$, with four classes having one undecided $g$ each and nine decided at $g = 1$ and at the odd multiples of their $D$ (none for two classes with $D = 10$). We also show that whenever $\delta = \kappa$ an optimal set lies in one parity class of the representatives for a suitable complement and adapted basis, and that with a freely chosen basis of $L \oplus S$ the parity condition of Candela–Chamizo–Córdoba's Question 4.7 can be made vacuous in every infinite quotient. The theorems are proved on paper; the computational results are replayed in exact arithmetic. Preprint, not peer reviewed.

**Background.** Candela, Chamizo and Córdoba (arXiv:2408.09301v4; Acta Math. Hungar. 177 (2025), 297–325) show that Motzkin densities of finite sets of missing differences in compact abelian groups are exactly the numbers $\delta(L)$ (their Theorem 2.5) and give the value when $L$ has rank one (Theorem 4.1). Equality $\delta = \kappa$ is known for two differences (Davis and GPT-6.2 Astra, unrefereed, Nov. 2026) and for three differences generating an infinite subgroup (our preprint doi:10.5281/zenodo.25078174, building on their proof of Haralambis's conjecture). The same Cayley graphs, described by Heuberger matrices, are studied for their chromatic numbers by Cervantes and Krebs (arXiv:2303.06262, arXiv:2303.06272) and Krebs and Leyva (arXiv:2511.03028), who use graph homomorphisms from row operations; our comparison inequality is an instance of the no-homomorphism lemma of Albertson and Collins (1985). Whether $\delta = \kappa$ for every set of four differences generating $\mathbb{Z}^2$ is open. We found no earlier statement of the results above. Searched on 12 December 2026: arXiv, OpenAlex (partly rate-limited), Zenodo, GitHub and the web; logs in the archive. This is not a claim of priority.

**Method.** The diamond bound maps the midpoints of the $2a(a+1)$ edges of an $a \times a$ grid to $\mathbb{Z}^2$ by $(s,t) \mapsto (s+t+\frac12, s-t+\frac12)$ and injects any admissible selection into the $a^2$ unit squares; averaging gives the bound. The rectangle formula adds odd paths and charges fully selected lines to them. Comparison maps are built from repeated signed words or from two nested floor functions. The two-direction lemma is a parity analogue of the Doignon–Bell–Scarf theorem, proved through residues modulo 4. Odd dilations use a three-direction decomposition with an excess that is monotone on residue classes of $g$ modulo $2D$. The limit of the method lifts any comparison map, shows its period matrix is unimodular, and uses shortest-path rigidity to force $D \mid g$.

**Verification.** From the archive root: `sh verify/replay.sh` (45 s on an Apple M5 Max) and `sh verify/mutation.sh`; Python 3.9+, standard library only, exact integer and rational arithmetic. It enumerates the 9,158 generating sets and checks every census certificate exactly, recomputes the panel of certificates and the extension records byte for byte, replays them with separate implementations, checks 133 finite quotients exhaustively, and computes the exact independence number $a^2$ of the diamond window for $a \le 5$. Five mutation tests (a changed $\rho$, a lowered cutoff, a wrong diagonal, a changed window weight, a changed floor record) are rejected. The scripts do not check the proofs of the theorems.

**Scope and limits.** Nothing is formalized in a proof assistant and no outside expert has checked the proofs. The rank-two results depend on the two- and three-difference equalities above, one of them our own unrefereed preprint. The cutoffs are sufficient, not optimal. Papers by Albertson–Collins, Doignon, Bell and Scarf are cited for general statements without having been read in full. All code is the author's (MIT licence); text CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [motzkin-rank-two-densities.pdf](motzkin-rank-two-densities.pdf) | 162,292 | `54434797529f1c726edf08736291de00` |
| [motzkin-rank-two-densities.zip](motzkin-rank-two-densities.zip) | 288,443 | `41edc0879bf958fb93fa0f435390cf26` |

## How to cite

```bibtex
@misc{pullagurla_motzkin_rank_two_densities,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Exact Motzkin densities for four missing differences in ℤ²: the set {(1,0), (0,1), (a,a), (a,−a)} gives a/(2a+2), every generating set in [−3,3]² attains the character bound (computer-assisted), and odd dilations of rank-two relation lattices},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25118332},
  url          = {https://doi.org/10.5281/zenodo.25118332}
}
```
