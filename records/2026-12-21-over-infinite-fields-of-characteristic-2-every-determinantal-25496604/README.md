# Over infinite fields of characteristic ≠ 2, every determinantal representation of the n×n permanent has size ≥ 4n+1 for 5≤n≤7

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-21 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25496604.svg)](https://doi.org/10.5281/zenodo.25496604)

- **Read:** [perm-regular-dc-4n-plus-1.pdf](perm-regular-dc-4n-plus-1.pdf) · [web page](https://decomposition.ai/papers/perm-regular-dc-4n-plus-1/) · [Zenodo record](https://zenodo.org/records/25496604)
- **Cite:** [doi:10.5281/zenodo.25496604](https://doi.org/10.5281/zenodo.25496604) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** permanent, determinantal complexity, regular determinantal representation, algebraic branching program, permanent versus determinant, positive characteristic, computer-assisted proof

## Abstract

We prove that for $n\in\{5,6,7,8\}$ and every infinite field $\mathbb{F}$ of characteristic different from $2$, every regular determinantal representation of the $n\times n$ permanent has size at least $4n+1$, that is $21$, $25$, $29$ and $33$; by a theorem of von zur Gathen (1987) every representation over such a field is regular, so the determinantal complexity satisfies $\mathrm{dc}_{\mathbb{F}}(\mathrm{perm}_n)\ge4n+1$ (new for $n=5,6,7$: for $n=5$ only in odd characteristic, and not over subfields of $\mathbb{R}$ for $n\ge6$). A determinantal representation of size $m$ is an $m\times m$ matrix $A_0+A_1(X)$ with $A_0$ constant and $A_1$ linear in the entries of $X$ whose determinant is $\mathrm{perm}_n(X)$; it is regular if $\mathrm{rank}\,A_0=m-1$. Consequences: every algebraic branching program (edges labelled by affine linear forms) computing $\mathrm{perm}_n$ over such a field has at least $4n+2$ vertices. The case $n=8$ is not new (see Background); our proof of it is only an independent recheck. The new bounds are those for $n=5,6,7$, and for $n=5$ only in odd characteristic. The proof is computer-assisted. Preprint, not peer reviewed.

**Background.** For regular representations, Hofmann (arXiv:2612.23453, machine-checked in Lean 4) proved $20$, $23$, $26$ for $n=5,6,7$ over the same fields. An affine-restriction lemma of Xu (hexagon:2612.04673v1, 20 December 2026, Theorem 2.2) applied at the identity matrix, where the Hessian of the permanent has rank at least $n^2-1$, gives $14$, $19$, $26$, $33$ for $n=5,\dots,8$ ($25$ for $n=7$ in characteristic $3$); so our bound $33$ for $n=8$ is not new; in characteristic $0$ the latter also follows from a public Lean proof of $\mathrm{dc}(\mathrm{perm}_n)\ge\lceil n^2/2\rceil+1$ (Dugongue/MathProofs, September 2026). For all representations, Mignon and Ressayre proved $n^2/2$ in characteristic $0$ ($32$ for $n=8$), Cai, Chen and Li a quadratic bound $(n-3)(n-4)/2$ in odd characteristic for certain $n$, and Yabe $(n-1)^2+1$ over $\mathbb{R}$, which is larger than ours for $n\ge6$, so our bounds are not new over subfields of $\mathbb{R}$ for $n\ge6$. Public Lean developments (November 2026, unrefereed) state $\mathrm{dc}(\mathrm{perm}_5)\ge21$ in characteristic $0$ for all representations, so our $n=5$ bound is new only in odd characteristic, and maximum Hessian rank $n^2$ (or $n^2-1$ when $p\mid n-1$) at smooth rational zeros over infinite fields of odd characteristic, which through the Mignon–Ressayre argument gives about $n^2/2$. We found no earlier statement of our bounds for $n=5,6,7$ ($n=5$ in odd characteristic; we claim nothing over formally real fields such as $\mathbb{R}(t)$, where Yabe's bound may extend) (arXiv, OpenAlex, TheoremSearch, Zenodo, GitHub; searched 21 December 2026). This is not a claim of priority.

**Method.** We follow Hofmann's framework, restated with proofs: a Schur-complement normal form, a totally isotropic subspace, and a torus degeneration of the space $K$ of matrices on which the permanent and its gradient vanish to a set $S$ of cells. A Hessian minor of the permanent at a $0/1$ matrix supported in $S$ bounds the size from below; at points of the span of $S$ the cubic term of $\mathrm{perm}_n(z_0+\lambda y)$ vanishes on a subspace of small codimension. We prove the rank inequality for every $n\ge5$ (an abstract form of it is in Hofmann's Lean code of 20 December 2026), a lemma on the cubic term on blocks of ones in all characteristics not dividing $2(m-2)(m-3)!$, certificates over $\mathbb{F}_3$ and $\mathbb{F}_5$ for characteristics $3$ and $5$ where needed ($m\le8$), and a case analysis on $|S|$. Figure 1 of the paper shows which argument closes each case.

**Verification.** `verify/check.py` runs three scripts that compute, in exact arithmetic over $\mathbb{Z}$, $\mathbb{Q}$ and prime fields, all determinants, ranks, case enumerations and certificates used in the proof (Gröbner bases in Singular), and asserts the arithmetic of the case table. `verify/stress.py` recomputes them by other routes (Hessian minors and full Hessians with Ryser permanents, the Hessian at the identity, interpolated cubic terms, fresh evaluation ranks, Gröbner bases in Macaulay2) and rejects 48 mutated inputs. Both refuse to run under `python3 -O`.

**Scope and limits.** Theorem 1 concerns regular representations over infinite fields; the extension to all representations rests on Theorem 3.1 of von zur Gathen (Linear Algebra Appl. 96 (1987)), which we read in the published version but did not re-derive. Finite fields are not covered. We do not treat $n\ge9$ (where $n^2/2$ exceeds $4n+1$) or characteristic $2$. The proofs were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [perm-regular-dc-4n-plus-1.pdf](perm-regular-dc-4n-plus-1.pdf) | 254,133 | `d78952e79d877334e1186627e5274d82` |
| [perm-regular-dc-4n-plus-1.zip](perm-regular-dc-4n-plus-1.zip) | 365,557 | `c81d12af2dd1ad03077de5b6361696ac` |

## How to cite

```bibtex
@misc{pullagurla_perm_regular_dc_4n_plus_1,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Over infinite fields of characteristic ≠ 2, every determinantal representation of the n×n permanent has size ≥ 4n+1 for 5≤n≤7},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25496604},
  url          = {https://doi.org/10.5281/zenodo.25496604}
}
```
