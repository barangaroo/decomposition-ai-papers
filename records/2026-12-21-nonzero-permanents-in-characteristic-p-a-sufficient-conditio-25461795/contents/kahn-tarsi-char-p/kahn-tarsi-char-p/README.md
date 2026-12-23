# Nonzero permanents in characteristic p: a sufficient condition for the Wu–Yang theorem, with a uniform proof of small cases of Kahn's conjecture

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: 10.5281/zenodo.25461795. Preprint, not peer reviewed.

## What this archive contains

The paper shows (Theorem 1) that the proof by Wu and Yang (arXiv:2612.29378v1, an unrefereed preprint) of their weighted coefficient theorem for products of linear forms works over every field of prime characteristic p, provided every nonempty proper flat F of the list (x₁,…,xₙ,L₁,…,L_r) has excess m_F⁺ − m_F⁻ ≤ p for a Hall pairing; the bound p cannot be raised to p+1 (Proposition 2). Consequences in characteristic p (Corollaries 3–6): an r×n matrix in which any k rows have nonzero entries in at least 2k columns has an r×r submatrix with nonzero permanent when r ≤ ⌊p/2⌋ (false for every r ≥ p); for odd p and invertible A, [A A] has an n×n submatrix with nonzero permanent when n ≤ (p+1)/2, and when n = (p+3)/2 and every column of A⁻¹ has a zero entry; [A B] has one for invertible A, B when n ≤ ⌊p/2⌋; the version with 2k−1 columns holds for r ≤ ⌊p/4⌋. These matrix statements are consequences of Theorem 1 with one uniform proof; no novelty is claimed for them. Many of their cases follow from Yu (1999, Theorem 2.3 and the reported check n ≤ 4), Kirkup (2008, Lemma 21, Proposition 5, Corollary 6) and Yu (2026, Corollary A6.1), and we found no case those results do not cover. Theorem 1 repeats the steps of Wu and Yang that need no change; we checked them in characteristic p but did not re-derive them.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (sequences computed by `verify/check.py`). |
| `verify/check.py` | Exact finite tests over 𝔽_p, p ∈ {2, 3, 5, 7, 11, 13, 17}: the ordering lemma (Lemma 9) for p ≤ 13 and by brute force for small cases; Proposition 2 (p ≤ 7); Corollaries 3–6 on exhaustive and random matrices (Corollary 6 at p = 13, 17), with flat excesses computed from all flats; Theorem 1 in weighted form on random instances (p = 3, 5, 7); the identity perm = (∏ αⱼ!)[x^α]P; a p-adic run of the exchange construction of Wu and Yang for one 3×3 matrix and a Hall pairing (p = 5, 7); two matrices over 𝔽₁₁ compared with Kirkup's Lemma 21 and Proposition 5 (T10). |
| `verify/stress.py` | Recomputation by other routes (brute-force permanents, flats by closedness of every subset, the excess formula of Corollary 4(3), the ordering threshold by a state search), a calibration over 𝔽₃ for [A B] with n = 3 (already a consequence of Yu's theorem), boundary cases, and 9 mutation tests (altered copies of `check.py` rejected by its own assertions). |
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

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 16 s and `stress.py` 10 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Theorem 1 (weighted), Lemma 9, Proposition 2, Corollaries 3-6, the p-adic run and the Kirkup comparison (T10) on every tested case
stress: all assertions held: 720 permanent comparisons, 52 flat lists, 1360 ordering thresholds, 23184 calibration pairs, 9 mutations rejected
```

## What is not checked by code

Theorem 1, Proposition 2 and Corollaries 3–6 are proved on paper; the programs test them on finite cases. They do not check the proof of Wu and Yang, on whose unchanged steps Theorem 1 depends.
