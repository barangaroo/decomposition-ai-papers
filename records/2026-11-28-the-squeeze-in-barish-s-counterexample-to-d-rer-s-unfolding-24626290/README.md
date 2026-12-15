# The squeeze in Barish's counterexample to Dürer's unfolding conjecture: independent checks, and a kernel-checked bound 2⁻⁵³⁸ in place of 2⁻³²⁷⁶⁸

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24626290.svg)](https://doi.org/10.5281/zenodo.24626290)

- **Read:** [durer-squeeze-538.pdf](durer-squeeze-538.pdf) · [web page](https://decomposition.ai/papers/durer-squeeze-538/) · [Zenodo record](https://zenodo.org/records/24626290)
- **Cite:** [doi:10.5281/zenodo.24626290](https://doi.org/10.5281/zenodo.24626290) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** Dürer's conjecture, edge unfolding, convex polyhedra, nets, Lean 4, computer-assisted proof, SAT, independent verification

## Abstract

On 27 November 2026 R. D. Barish registered a Lean 4 proof (Palomar registry entry PALOMAR-2026-11-27-000021) that a convex polyhedron with $276$ vertices and $548$ triangular faces has no edge unfolding after every vertical squeeze by a factor $0 < s \le 2^{-32768}$, which refutes Dürer's unfolding conjecture. The counterexample and its proof are his. This record contains three checks of that work.

- **The central finite lemma, re-derived.** Two separately written programs of ours read only the coordinates of the $71$-vertex template and confirm that every cut forest has a first-order witness: unsatisfiable after $258$ proposed forests and $1141$ learned clauses, confirmed by three SAT solvers.
- **A smaller squeeze bound.** A $9$-file modification of the Lean proof shows the same statement for every $0 < s \le 2^{-538}$. The upstream exponent comes from a common-denominator bound ($2^{-34236}$) on the margin of a witness; we take the margin $2^{-596}$ from the tolerance version of the lemma that the repository already proves. The modified theorem is accepted by the Lean kernel, by con-ron ($30874$ declarations) and by NanoDa ($32485$ declarations), with the three standard axioms only.
- **How much squeeze is needed.** A direct search finds nets of the unsqueezed solid and of its squeezes by $2^{-8}$ and $2^{-16}$; the six cut sets are included. From $2^{-24}$ on the search found none within $40$ minutes per case.

**Version 2** adds a supplement, `draft_squeeze_64/`, and an addendum section in the note: an **unreviewed draft** of a hand proof that the squeezed solid has no net for every $0 < s \le 2^{-64}$. Nobody has reviewed it and it is not formalised; the bound checked by a proof kernel remains $2^{-538}$. The draft comes with a certificate at error allowance $2^{-100}$ ($3140$ edge and $8$ hub clauses, re-derived by a separately written program and unsatisfiable under three SAT solvers), an exact check of its constants, and numerical tests of its lemmas ($870$ and $3 \times 283$ cut edges for the error bound; $495$ of $495$ and $9$ of $9$ witnesses for the overlap lemmas). The patch, the nets and the kernel export are unchanged from version 1.

How to verify: `python3 verify/verify.py` (standard library, about $32$ s) checks the data, the $1141$ clauses and the six nets; the README gives the Lean and external-checker commands.

What this does not show: it adds nothing to the mathematics of the counterexample, and neither its author nor any specialist has seen it. The modified proof covers the fixed-axis solid and its cap, not the upstream theorem for every axis. Comparator was not run on it. The nets and the search results are numerical (decimal arithmetic with a tolerance), not proofs, and nothing is established between $2^{-538}$ and $2^{-24}$: the version 2 argument for $2^{-64}$ is a draft, not a result.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [durer-squeeze-538.pdf](durer-squeeze-538.pdf) | 84,273 | `89c3d261a3705b0ec0098121473ccc61` |
| [durer-squeeze-538-kernel-export.zip](durer-squeeze-538-kernel-export.zip) | 43,936,256 | `f3d45dd365db709f1f90711541dead2d` |
| [durer-squeeze-538-v2.zip](durer-squeeze-538-v2.zip) | 810,603 | `e3acaceefa0fdc8683f7675b4976527a` |

## How to cite

```bibtex
@misc{pullagurla_durer_squeeze_538,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The squeeze in Barish's counterexample to Dürer's unfolding conjecture: independent checks, and a kernel-checked bound 2⁻⁵³⁸ in place of 2⁻³²⁷⁶⁸},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24626290},
  url          = {https://doi.org/10.5281/zenodo.24626290}
}
```
