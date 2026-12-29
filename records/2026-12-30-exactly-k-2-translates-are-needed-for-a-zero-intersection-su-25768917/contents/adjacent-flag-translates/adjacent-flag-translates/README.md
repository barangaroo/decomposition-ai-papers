# Exactly k+2 translates are needed for a zero intersection: subspaces built from k-planes inside (k+1)-planes in representations of GL, Sp and SO

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. DOI 10.5281/zenodo.25768917. Preprint, not peer reviewed.

## What this archive contains

Fix integers k, m, d ≥ 1. Let V be the irreducible representation of GL_N(ℂ) of highest weight mω_k + dω_{k+1}, or the analogous representation of Sp_N(ℂ) or SO_N(ℂ), realized by functions on flags of a k-plane inside a (k+1)-plane (totally isotropic for Sp and SO). Each nonzero vector a of the standard representation (isotropic for SO) gives a subspace S_a of V, defined in Section 2 of the paper. These are the group translates of one subspace.

- Theorem 1: for GL_N with N ≥ k+2, Sp_N with N ≥ 2k+4 and SO_N with N ≥ 2k+3, translates have zero intersection exactly when their vectors span at least k+2 dimensions. Exactly k+2 translates are needed. At span k+1 the intersection has dimension binom(m+k, k). The main content is Sp and SO with k ≥ 2; for GL_N the paper also gives a short proof close to Proposition 5.9 of arXiv:2609.03882v1.
- Corollary 1: a repeated step gives zero at copy k+2 or at no copy.
- Proposition 1: for GL_N with k and N fixed and m = d large, the covering ratio of the annihilator (Jezernik and Špenko, arXiv:2609.03882v1, Definition 3.6) is (k+2)/2, which is below the bound their Theorem 5.2 gives with other subspaces.
- Proposition 2: for Sp_6, k = 2, m = d = 1, which is outside the range of Theorem 1, four independent vectors can leave a two-dimensional intersection.

The results concern particular subspaces. They give no upper bound for the covering complexity and do not answer Question 7.9 of arXiv:2609.03882v1.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/identity.py` | The linear system of Lemma 3 over the rationals. |
| `verify/exact.py` | Proposition 2 and five small cases of Theorem 1, exact integer ranks. |
| `verify/finite_field.py` | Theorem 1 in 11 modules modulo a prime. |
| `verify/stress.py` | Random label lists with spans of every dimension from 1 to N modulo a prime, containment of the explicit intersection space, and the exceptions outside the range. |
| `verify/spaces.py` | Shared module of the last two programs and of the figure script. |
| `verify/controls.sh` | Five deliberate errors, at least one per program, and the refusal of `python -O`. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with `numpy` and `python-flint`. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 identity.py
python3 exact.py
python3 finite_field.py
python3 stress.py
bash controls.sh
```

On Apple M5 Max, Python 3.12.13, python-flint 0.9.0 the programs take 0.09, 10.35, 5.11, 28.52 and 0.83 seconds. Their last lines, printed only after all checks hold, are

```
2536 systems nonsingular for k <= 5 and m, d <= 8
Exact ranks agree: 5 modules in range; Sp6 middle case leaves 2 and 0
30 label lists in 11 modules agree with the theorem
1376 initial segments agree, 465 of them zero; the statement fails outside the range at Sp4 and Sp6 as described
controls: all 5 mutations rejected by assertions
```

## What is not checked by code

The programs check finitely many cases of Theorem 1. The runs modulo a prime are evidence, not proof. Proposition 2 is proved by the integer ranks of `exact.py` together with Lemma 1 and the Weyl dimension formula. The proofs for all parameters are in the paper and have not been formalized.
