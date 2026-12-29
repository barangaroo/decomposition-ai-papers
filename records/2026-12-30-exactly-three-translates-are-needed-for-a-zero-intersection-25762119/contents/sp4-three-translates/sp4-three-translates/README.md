# Exactly three translates are needed for a zero intersection: two infinite families of subspaces in irreducible representations of Sp₄(ℂ)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. DOI 10.5281/zenodo.25762119. Preprint, not peer reviewed.

## What this archive contains

Let E = ℂ⁴ with symplectic basis e1, e2, f1, f2 and G = Sp(E). For integers M ≥ B ≥ 1 (B even in the second family) take the irreducible G-module V of highest weight Mω1 + Bω2 (node 1) or Bω1 + Mω2 (node 2), and the subspace S generated, under the opposite unipotent radical of a maximal parabolic, by the explicit vector v_F of the paper (Section 2.1, Table 2), which is fixed by its derived Levi subgroup.

- Theorem 1: for fixed integers m, d ≥ 1 (d is the order of the polar derivative), a dimension formula for the intersection of the polar-derivative spaces of every nonempty finite list of admissible (isotropic) labels along isotropic flags, in symplectic spaces of even dimension at least 4 and orthogonal spaces of dimension at least 5.
- Theorem 2: in both families, translates h1 S, ..., hk S have zero intersection exactly when the vectors h1 a, ..., hk a span at least three dimensions (a = f1 at node 1, a = f1∧f2 at node 2). Every two translates share at least M+1 dimensions. The map g: e1 → e2 → f1 → f2 → −e1 gives S ∩ gS ∩ g²S = 0, so exactly three translates are needed. A repeated step succeeds at the third copy or never; g² never does.
- Theorem 3: four fixed elements I, g, h, k of Sp₄(ℂ) work for every starting translate, and four is the least number; for rational (node 1) or real (node 2) starting labels I, g, g² works.
- Theorem 4: every nonzero subspace of codimension r in S with 2r < M+1 still needs three translates; the covering ratio of the annihilator of S (Jezernik and Špenko, arXiv:2609.03882v1, Definition 3.6) is 3/2 for B ≥ 2 and 1 for B = 1.
- Proposition 1: bar counts for the intersections of a sequence of subspaces on all intervals.

The proofs are in the paper. Theorem 3 also uses an exact computation of two integer determinants (Lemma 7). These results concern particular subspaces; they give no upper bound for the covering complexity over all subspaces and do not answer Question 7.9 of arXiv:2609.03882v1.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/pencil.py` | Matrices of the top transverse degree in the proof of Lemma 2. |
| `verify/charts.py` | Full derivative spaces in chart coordinates, integer elimination (Theorem 1). |
| `verify/tensors.py` | Theorem 2 in 20 cases against two constructions of S in tensor models; uses `flags.py`, `opposite.py`, `opposite_blocks.py`, `sp4_tensor.py`, `sp4_audit.py`. |
| `verify/stress.py` | Ten intervals for 15 symplectic moves at three inputs against explicit coefficient spaces; bar counts; rejected inputs. |
| `verify/moves.py`, `verify/moves_check.py`, `verify/moves_certificate.json` | Lemma 7 modulo 2 and over the integers; the selected rows. |
| `verify/covering.py` | Theorem 4 in six small cases. |
| `verify/controls.sh` | One deliberate error per program, and the refusal of `python -O`. |
| `verify/barcode.py` | Calculator: intersection dimensions and bars for powers of a rational symplectic step. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with `python-flint`. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 pencil.py
python3 charts.py
python3 tensors.py
python3 stress.py
python3 moves.py
python3 moves_check.py
python3 covering.py
bash controls.sh
python3 barcode.py 1 6 3
```

On Apple M5 Max, Python 3.12.13, python-flint 0.9.0 the programs take 1.09, 2.22, 16.16, 3.22, 0.03, 0.08, 10.51 and 0.91 seconds. Their last lines, printed only after all checks hold, are

```
1152 pencils passed, including both boundary degrees. Order-zero controls passed.
56 distinct charts and degrees checked. Single and adjacent dimensions at the base cases: [(9, 4), (29, 3), (31, 7)]
2 6 4 | 280 7 0 7 7
450 intervals checked against exact matrices. Sample sizes and rejected inputs agree.
Full coefficient ranks modulo two: [160, 56] [45, 35]
Odd signed determinants: 20951 9366465
176 subspaces checked at both steps. Full dimensions: [9, 19, 31, 29, 34, 54]
controls: all 7 mutations rejected by assertions
```

## What is not checked by code

The programs check the formulas of Theorems 1, 2 and 4 in finitely many cases, in exact arithmetic. Lemma 7 (two integer determinants) is proved by computation: `moves_check.py` computes both signed values, and `moves.py` checks full rank modulo 2, which shows they are odd. The proofs for all parameters are in the paper and have not been formalized. Background results on Lie algebras are cited from P. Etingof's lecture notes (223-page edition).
