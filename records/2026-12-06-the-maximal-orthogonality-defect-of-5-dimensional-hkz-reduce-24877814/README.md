# The maximal orthogonality defect of 5-dimensional HKZ-reduced bases is 328125/32768 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877814.svg)](https://doi.org/10.5281/zenodo.24877814)

- **Read:** [hkz-d5-exact-orthogonality-defect.pdf](hkz-d5-exact-orthogonality-defect.pdf) · [web page](https://decomposition.ai/papers/hkz-d5-exact-orthogonality-defect/) · [Zenodo record](https://zenodo.org/records/24877814)
- **Cite:** [doi:10.5281/zenodo.24877814](https://doi.org/10.5281/zenodo.24877814) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** HKZ reduction, Korkine-Zolotarev basis, orthogonality defect, lattice basis reduction, geometry of numbers, computer-assisted proof, Lean 4

## Abstract

Let $D_n$ be the supremum of the squared orthogonality defect $\Delta(B) = \prod_i \|b_i\|^2/\det(\Lambda(B))^2$ over $n$-dimensional Hermite–Korkine–Zolotarev (HKZ) reduced bases. We prove $D_5 = 328125/32768 = 3 \cdot 5^6 \cdot 7/2^{15} = 10.013580322265625$ (so $\sqrt{D_5} = 125\sqrt{42}/256 \approx 3.1644241691$), and that the maximising lattice is unique up to similarity. The proof is computer-assisted; the lower bound is also proved in Lean 4. Preprint, not peer reviewed.

**Background.** Porter, Dable-Heath and Ling (Res. Number Theory 10:65, 2024, Theorem 3) gave $D_5 \le 78175/5184 \le 15.080055$; the classical lower bound is $\gamma_5^5 = 8$, and the dual root lattice $D_5^*$ gives $625/64 = 9.765625$. They also proved $D_2 = 4/3$ and $D_3 = 25/12$. Zhixing Li (arXiv:2608.22943v2, Theorem 1.2) proved $D_4 = 4375/1024$. We searched arXiv, OpenAlex (including works citing these papers), Zenodo and the web on 3 December 2026 and found no earlier determination of $D_5$; this is not a claim of priority.

**Method.** The extremal basis joins Li's $4$-dimensional maximiser to an $A_3$ tail through one interior Gram–Schmidt coefficient $\mu_{5,4} = -1/3$. The upper bound follows Li's $4$-dimensional method (compactification, rational box covering, local maximality at sharp vertices). It adds an exact elimination of $d_5$, rational multiplier identities proving local maximality on explicit boxes around the eight optimal bases, and a closed-form lower bound for $d_5$ from the $3$-dimensional suffix. Consequences: $D_6 \le 18484375/524288$, $D_7 \le 3345671875/18874368$, $D_8 \le 645714671875/603979776$, and explicit HKZ-reduced bases giving $D_6 \ge 7551193/262144$, $D_7 \ge 339803685/3670016$, $D_8 \ge 84611117565/244056064$.

**Verification.** The upper bound uses a binary certificate ($15{,}586{,}392$ bytes) partitioning the compact parameter region into $2{,}383{,}620$ boxes, each closed by a lemma proved in the paper. A C++20 verifier, written separately from the prover and sharing no code with it, replays every box with integer and outward-rounded fixed-point arithmetic (no floating point): `c++ -std=c++20 -O3 -pthread -o vc exact_d5_verify/verify_cert_cleanroom.cpp && ./vc exact_d5_cpp/cert_d5_exact`, 9 s on an Apple M5 Max; check that it prints `Target : 328125/32768`. A Python verifier (standard library `fractions` only, 15 s) checks the local-maximality identities and boxes exactly and replays a sample of $4{,}731$ boxes. The lower bound `HKZ5.exists_hkz_basis_5d_literal` is proved in Lean 4 (v4.34.1, Mathlib; no `sorry`, no `native_decide`; axioms `propext`, `Quot.sound`, `Classical.choice`). The programs check the identities and finite inequalities; they do not check the prose proofs of the lemmas. Logs of a run from a fresh unzip of this archive are in `logs/`.

**Scope and limits.** Only the lower bound is formalised; the analytic lemmas behind the upper bound are proved in the paper and the included technical report, and have not been checked by specialists. The proof uses $D_2$, $D_3$ (Porter–Dable-Heath–Ling) and $D_4$ (Li, an arXiv preprint) without re-proving them. Korkine–Zolotareff (1873), Schnorr (1987, 1994) and Conway–Sloane (1999) were not read and are cited as stated in papers we read. $D_6$, $D_7$, $D_8$ remain open. Paper CC BY 4.0; code, certificate and Lean sources MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hkz-d5-exact-orthogonality-defect.zip](hkz-d5-exact-orthogonality-defect.zip) | 2,497,076 | `a778bb9fd30c07d5964c88a83ca77e2a` |
| [hkz-d5-exact-orthogonality-defect.pdf](hkz-d5-exact-orthogonality-defect.pdf) | 134,863 | `16229578b2464137bbab31ae8bb12f37` |

## How to cite

```bibtex
@misc{pullagurla_hkz_d5_exact_orthogonality_defect,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The maximal orthogonality defect of 5-dimensional HKZ-reduced bases is 328125/32768 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24877814},
  url          = {https://doi.org/10.5281/zenodo.24877814}
}
```
