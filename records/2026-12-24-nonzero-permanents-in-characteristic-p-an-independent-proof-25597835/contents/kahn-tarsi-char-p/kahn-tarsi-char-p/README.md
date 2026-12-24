# Nonzero permanents in characteristic p: an independent proof of special cases of results of Jafari and Moghaddamzadeh

Aditya Reddy Pullagurla (decomposition.ai). Version 2, 24 December 2026. DOI of version 2: 10.5281/zenodo.25597835
(version 1: 10.5281/zenodo.25461795, 21 December 2026). Preprint, not peer reviewed.

## Correction (version 2)

Version 1 said that we had found no earlier statement of its Theorem 1. That was wrong.
A. Jafari and M. J. Moghaddamzadeh, "On the support of a product of linear forms, weighted
permanents and additive bases" (hexagon:2612.05078v1, dated 20 December 2026, one day before
version 1; an unrefereed preprint), prove Theorem 1 in a stronger form: over every field, with
the excess bound required only for proper connected flats (their Theorem 4.3, proved in full in
all characteristics in their Section 8), with the same sharpness example (their Example 4.4).
Their Corollaries 4.6 and 4.8 and Theorem D(i) contain our Corollaries 3, 4(1), 4(2), 5 and 6.
Earlier still, Q. Peng and P. Wu (doi:10.5281/zenodo.25056221, 10 December 2026, Lemma 4.2)
and P. Wu and Q. Peng (doi:10.5281/zenodo.25063292, 11 December 2026, Theorem 2.1) proved
Kahn's conjecture for n ≤ 4 in every characteristic other than 2 and 3, and for n ≤ 6 over 𝔽₅
and n ≤ 5 over 𝔽₇; version 1 did not cite them.

Nothing of substance in this record is new. It is kept as an independent proof, written without
knowledge of these preprints, of special cases of their results. Table 1 of the paper matches
every numbered statement with its earlier source. The mathematics, the statement numbering and
the verification programs are unchanged from version 1; the paper's correction section lists
what changed in the text.

## What the paper proves

The paper shows (Theorem 1) that the proof by Wu and Yang (arXiv:2612.29378v1, an unrefereed
preprint) of their weighted coefficient theorem for products of linear forms works over every
field of prime characteristic p, provided every nonempty proper flat F of the list
(x₁,…,xₙ,L₁,…,L_r) has excess m_F⁺ − m_F⁻ ≤ p for a Hall pairing; the bound p cannot be raised
to p+1 (Proposition 2). Consequences in characteristic p (Corollaries 3–6): an r×n matrix in
which any k rows have nonzero entries in at least 2k columns has an r×r submatrix with nonzero
permanent when r ≤ ⌊p/2⌋ (false for every r ≥ p); for odd p and invertible A, [A A] has an n×n
submatrix with nonzero permanent when n ≤ (p+1)/2, and when n = (p+3)/2 and every column of A⁻¹
has a zero entry; [A B] has one for invertible A, B when n ≤ ⌊p/2⌋; the version with 2k−1
columns holds for r ≤ ⌊p/4⌋. All of these are contained in the results cited above. Our proof
of Theorem 1 repeats the steps of Wu and Yang that need no change; we checked them in
characteristic p but did not re-derive them.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (sequences computed by `verify/check.py`). |
| `verify/check.py` | Exact finite tests over 𝔽_p, p ∈ {2, 3, 5, 7, 11, 13, 17}: the ordering lemma (Lemma 9) for p ≤ 13 and by brute force for small cases; Proposition 2 (p ≤ 7); Corollaries 3–6 on exhaustive and random matrices (Corollary 6 at p = 13, 17), with flat excesses computed from all flats; Theorem 1 in weighted form on random instances (p = 3, 5, 7); the identity perm = (∏ αⱼ!)[x^α]P; a p-adic run of the exchange construction of Wu and Yang for one 3×3 matrix and a Hall pairing (p = 5, 7); two matrices over 𝔽₁₁ compared with Kirkup's Lemma 21 and Proposition 5 (T10). Unchanged from version 1. |
| `verify/stress.py` | Recomputation by other routes (brute-force permanents, flats by closedness of every subset, the excess formula of Corollary 4(3), the ordering threshold by a state search), a calibration over 𝔽₃ for [A B] with n = 3 (already a consequence of Yu's theorem), boundary cases, and 9 mutation tests (altered copies of `check.py` rejected by its own assertions). Unchanged from version 1. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-24.md` | Dated search for earlier work (version 2), with the relevant hits and verdicts. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 25 s and `stress.py` 17 s. Their last lines, printed only after all assertions hold, are

```
all assertions held: Theorem 1 (weighted), Lemma 9, Proposition 2, Corollaries 3-6, the p-adic run and the Kirkup comparison (T10) on every tested case
stress: all assertions held: 720 permanent comparisons, 52 flat lists, 1360 ordering thresholds, 23184 calibration pairs, 9 mutations rejected
```

## What is not checked by code

Theorem 1, Proposition 2 and Corollaries 3–6 are proved on paper; the programs test them on
finite cases. They do not check the proof of Wu and Yang, on whose unchanged steps our proof of
Theorem 1 depends, and they do not check the preprints cited in the correction above.
