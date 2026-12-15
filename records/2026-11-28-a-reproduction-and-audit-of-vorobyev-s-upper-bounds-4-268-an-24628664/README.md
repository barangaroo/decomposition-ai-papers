# A reproduction and audit of Vorobyev's upper bounds 4.268 and 4.266785 for the random 3-SAT threshold

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24628664.svg)](https://doi.org/10.5281/zenodo.24628664)

- **Read:** [x107-3sat-audit.pdf](x107-3sat-audit.pdf) · [web page](https://decomposition.ai/papers/x107-3sat-audit/) · [Zenodo record](https://zenodo.org/records/24628664)
- **Cite:** [doi:10.5281/zenodo.24628664](https://doi.org/10.5281/zenodo.24628664) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** random 3-SAT, satisfiability threshold, interpolation method, survey propagation, Lean 4, computer-assisted proof, independent verification

## Abstract

F. Vorobyev (arXiv:2610.10599, 6 Oct 2026) proves in Lean 4 that random 3-SAT with $n$ variables and $\lfloor 4.268\,n\rfloor$ clauses is unsatisfiable with probability tending to one; his repository (release v2.0.1, 20 Oct 2026, no manuscript) proves the same at $\lfloor 4.266785\,n\rfloor$. Before Vorobyev the best rigorous upper bound was $4.4898$ (Díaz–Kirousis–Mitsche–Pérez-Giménez 2009); the cavity prediction is $4.26675 \pm 0.00015$ (Mertens–Mézard–Zecchina 2006). The theorems and proofs are his. This record contains our checks of both versions.

- **Lean.** Both developments build (Lean 4.24.0) and use only `propext`, `Classical.choice`, `Quot.sound`. A second kernel, NanoDa, accepts the v2 final theorem with its full dependency closure ($44338$ declarations).
- **The statement.** We restated the probability model in our own Lean definitions and proved it equal to the author's: $M=\lfloor \alpha n\rfloor$ independent clauses, each a uniform ordered triple of distinct variables with fair signs, repeats allowed.
- **The certificates.** For each version two separately written programs with directed rounding recompute the inequality the Lean proof needs: v1 gives $\Psi_{128} \le -1.1202545\times 10^{-5}$ (needed: $\le -10^{-5}$); v2 gives $-714809047867817/2^{80} \le \Psi \le -714808969086315/2^{80} \approx -5.91276\times 10^{-10}$.
- **The argument.** A line-by-line referee report on the v1 manuscript found no mathematical error, only three steps stated briefly.

We also note that the certificate functional equals the zero-energy survey-propagation complexity, so under the 1RSB conjecture this method cannot go below the cavity threshold; $4.266785$ lies $7/200000$ above it.

How to verify: `python3 -I verify/v1_fraction/v1_certificate.py` and `SAT_REPO=<clone>/bound-4266785 python3 -I verify/v2_fraction/psi_v2.py` (standard library, seconds); the PDF gives the Lean commands.

What this does not show: it adds no new bound; the k = 4–7 extension is Pei's (Zenodo 10.5281/zenodo.24122329). All checks were made by AI agents of one lab and no human specialist has read them. v2 has no manuscript, so its continuous-law argument was read through the Lean statements only; NanoDa was run on v2 only; the transfer to the model without repeated clauses and monotonicity in the number of clauses are not formalized.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [x107-3sat-audit.pdf](x107-3sat-audit.pdf) | 45,123 | `0dc66fcf298bf44195d06e85198b8ae4` |
| [x107-3sat-audit-v1.zip](x107-3sat-audit-v1.zip) | 2,322,756 | `052bbe315ed48b215e89adcb9810209c` |

## How to cite

```bibtex
@misc{pullagurla_x107_3sat_audit,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A reproduction and audit of Vorobyev's upper bounds 4.268 and 4.266785 for the random 3-SAT threshold},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24628664},
  url          = {https://doi.org/10.5281/zenodo.24628664}
}
```
