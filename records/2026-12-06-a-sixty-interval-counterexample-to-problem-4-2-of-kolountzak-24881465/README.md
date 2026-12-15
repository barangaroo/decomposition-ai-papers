# A sixty-interval counterexample to Problem 4.2 of Kolountzakis–Lev–Matolcsi on weak tiling (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24881465.svg)](https://doi.org/10.5281/zenodo.24881465)

- **Read:** [weak-tiling-problem-4-2.pdf](weak-tiling-problem-4-2.pdf) · [web page](https://decomposition.ai/papers/weak-tiling-problem-4-2/) · [Zenodo record](https://zenodo.org/records/24881465)
- **Cite:** [doi:10.5281/zenodo.24881465](https://doi.org/10.5281/zenodo.24881465) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Harmonic Analysis & Fuglede
- **Keywords:** weak tiling, Fuglede conjecture, Coven-Meyerowitz conditions, cyclic groups, Lean 4, computer-assisted proof, counterexample

## Abstract

**Preprint, not peer reviewed; Lean 4 verified.** We give an explicit union $\Omega\subset\mathbb{R}$ of $60$ strictly separated open unit intervals with integer endpoints and a $1800$-periodic, locally finite, positive pure point measure $\nu$ with $\mathbf{1}_\Omega * \nu = \mathbf{1}_{\Omega^c}$ almost everywhere, such that no $T\subseteq\mathbb{R}$ properly tiles $\Omega^c$ by $\Omega$. This answers Problem 4.2 of Kolountzakis–Lev–Matolcsi negatively, in the form stated as `WeakTiling.problem_4_2` in google-deepmind/formal-conjectures. The same residue set $A_0\subset\mathbb{Z}_{1800}$ answers Problems 1.1 and 1.2 of Kiss–Londner–Matolcsi–Somlai negatively.

**Background.** Problem 4.2 is stated in Kolountzakis–Lev–Matolcsi, *Geometric implications of weak tiling* (arXiv:2506.23631), where weak tiling implies tiling for $n\le 2$ intervals. Known positive results include $n=3$ unit intervals (Chen–Fan–Kolountzakis–Lai, arXiv:2609.34852), the groups $\mathbb{Z}_{p^nq}$ and $\mathbb{Z}_{pqr}$ (De Luca, doi:10.5281/zenodo.24666987) and periodicity of integer weak tilings (Li–Shi, arXiv:2611.35390). Searches of arXiv, OpenAlex, Zenodo, GitHub and the web dated 5–6 December 2026 found no earlier counterexample; this is not a claim of priority.

**Method.** Two $30$-element product sets in $\mathbb{Z}_{900}\cong\mathbb{Z}_4\times\mathbb{Z}_9\times\mathbb{Z}_{25}$ with disjoint prime-power cyclotomic signatures share one positive-definite rational weak complement. Interleaving them into even and odd residues mod $1800$ gives a $60$-element set whose weak complement is positive definite but which violates the Coven–Meyerowitz condition (T1), hence tiles neither $\mathbb{Z}$ nor $\mathbb{Z}_{1800}$.

**Verification.** `bash ./reproduce.sh` in the archive runs exact rational checks (Python standard library), `lake build` with Lean v4.33.1 and Mathlib v4.33.1, a static cleanliness check, a kernel check that the proved statement equals the negation of `WeakTiling.problem_4_2` from Challenge.lean, and SHA-256 checks. Fresh-unzip replay: about 55–70 s on an Apple M5 Max. Axioms: propext, Classical.choice, Quot.sound.

**Scope and limits.** Spectrality of $\Omega$ and minimality of $n=60$ and of the period are not decided. The journal versions of Kolountzakis–Lev–Matolcsi and Kiss–Londner–Matolcsi–Somlai were not read; theorem numbers are from the arXiv versions. The Lean statement is the formal-conjectures statement; its fidelity to the prose problem was checked by us only. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [weak-tiling-problem-4-2.pdf](weak-tiling-problem-4-2.pdf) | 137,198 | `f914db5523e4abf830798e4193ef3d22` |
| [weak-tiling-problem-4-2-v1.zip](weak-tiling-problem-4-2-v1.zip) | 210,494 | `b9fff9d07ad7b6a9bee60b0546cee0ba` |

## How to cite

```bibtex
@misc{pullagurla_weak_tiling_problem_4_2,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A sixty-interval counterexample to Problem 4.2 of Kolountzakis–Lev–Matolcsi on weak tiling (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24881465},
  url          = {https://doi.org/10.5281/zenodo.24881465}
}
```
