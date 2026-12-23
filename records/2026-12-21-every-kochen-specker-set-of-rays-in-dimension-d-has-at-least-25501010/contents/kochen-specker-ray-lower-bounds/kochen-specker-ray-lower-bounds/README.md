# Every Kochen–Specker set of rays in dimension d has at least 3d+1 rays

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: reserved at upload. Preprint, not peer reviewed.

## What this archive contains

A Kochen–Specker (KS) set in ℝᵈ or ℂᵈ is a finite set of rays with no 0/1 assignment that gives orthogonal rays at most one 1 and every orthonormal basis in the set exactly one 1. The paper proves that every KS set of rays in ℝᵈ or ℂᵈ has at least 3d+1 rays (Theorem 1), by a weighted form of Hajnal's clique inequality and Parseval's identity. The strongest earlier general bound we found is ⌊3d/2⌋+11 for d ≥ 6 (from the argument of Bu, Wu and Xu, arXiv:2612.27917v1, an unrefereed preprint); 3d+1 exceeds it for d ≥ 7 and is weaker than the known lower bounds for 3 ≤ d ≤ 6. In ℂ⁵, every KS set with maximum orthogonality degree at most 7 has at least 20 rays (Theorem 2, computer-assisted). With Appendix D of Bu, Wu and Xu, which uses their computer classification of ten-ray GHZ proofs, this gives 20 ≤ m₅ ≤ 29 (Corollary 3(2), conditional); using only the ten-ray GHZ bound of Xu, Chen and Gühne (2020) it gives m₅ ≥ 19 (Corollary 3(1)).

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (computed by `verify/check.py`); `paper/table_hard.tex` is Table 3, generated from the output of `verify/check.py`. |
| `verify/check.py` | Exact checks: the argument of Theorem 1 (Lemmas 4–6 and the Parseval count) on the known KS sets CEG18 in ℝ⁴ and LBPC21 in ℂ⁶; the clique configurations of Lemma 7; the component enumeration and certificates of Theorem 2 (Lemmas 8–10). |
| `verify/stress.py` | Random tests of Lemma 5 (574 families), brute force over all 2¹⁸ assignments of CEG18, recomputations, exhaustive and random tests of Lemma 10 (33,598 graphs), and 9 mutations rejected by `check.py`. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 0.2 s and `stress.py` 1.0 s. Their last lines, printed only after all assertions hold, are

```
check: all assertions held: Theorem 1 argument on CEG18 and LBPC21, Lemma 7, Theorem 2 enumeration (Lemmas 8-10)
stress: all assertions held: 574 Hajnal families, 19 hard components, 33598 selection graphs, 9 mutations rejected
```

## What is not checked by code

Theorem 1 is proved on paper; the programs test its argument on two examples. Theorem 2 is proved on paper with a finite enumeration that `check.py` performs. The programs do not check the computer classification of Bu, Wu and Xu on which Corollary 3(2) depends, nor the ten-ray bound of Xu, Chen and Gühne used in Corollary 3.
