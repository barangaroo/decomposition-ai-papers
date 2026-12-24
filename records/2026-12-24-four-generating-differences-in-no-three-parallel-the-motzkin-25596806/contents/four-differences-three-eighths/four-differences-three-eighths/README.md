# Four generating differences in ℤ², no three parallel: the Motzkin density equals the character bound when this bound is at most 3/8

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25596806. Preprint, not peer reviewed.

## What this archive contains

Let D = {t₁, t₂, t₃, t₄} ⊂ ℤ² \ {0} generate ℤ². The Motzkin density δ(D) is the largest upper density of a set A ⊂ ℤ² no two elements of which differ by an element of ±D. Every character θ gives δ(D) ≥ κ(D) = max_θ min_i ‖θ·tᵢ‖, where ‖·‖ is the distance to the nearest integer.

- **Theorem 1.** If no three elements of D are parallel and κ(D) ≤ 3/8, then δ(D) = κ(D), and a periodic set attains it. There is no bound on the coordinates of D.
- **Corollary 11.** For a four-element set D′ ⊂ 𝕋 (no two elements equal up to sign) whose relation lattice equals that of such a D with κ(D) ≤ 3/8, Md_𝕋(D′) = κ_𝕋(D′) = κ(D), i.e. the lower bound (6.1) of Candela, Chamizo and Córdoba is an equality there.
- **Computational result 2.** After the reductions proved in the paper (repeated differences, relations of length three, a finite bound on a shortest relation and a second basis vector), 1,568,906 relation bases remain to be examined. They fall into 198 classes with κ ≤ 3/8, and each class is certified by a character and an integer-weighted window giving δ = κ.

Propositions 6 and 7, Lemmas 3, 4, 5 and 8, Theorem 1 and Corollaries 9 and 11 are proved in the paper. The programs check Computational result 2.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figures 1 and 2 are TikZ code inside the LaTeX file. |
| `verify/certificates_38.jsonl` | One line per class: a generating set D, a character a modulo N, the value M, window points and positive integer weights. |
| `verify/motzkin38.py` | Exact helper functions: relation lattice, defect formula (2.1), shortest relation length, class key. |
| `verify/check_three_eighths.py` | Primary check: certificates (κ = M/N, character residues, maximum window weight by branch and bound) and the enumeration of Computational result 2. |
| `verify/check_witness.py` | Second, separately written check: every discarded basis gets an exact witness (a short relation, a zero column, a minor gcd above 1, or a rational z proving κ > 3/8); Hermite-normal-form keys; window maxima by a memoised recursion; characters by exhaustive search modulo N. |
| `verify/stress.py` | Refusal of `python -O`, the defect formula against brute-force characters, the inequalities of Lemma 8 on random bases, the case J = 1 of Proposition 7, and mutation tests that must be rejected. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code and data). |

## How to verify

Needs Python 3.9 or later, standard library only. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_three_eighths.py
python3 check_witness.py
python3 stress.py
```

On one core of the development machine (Apple silicon) these take about 41, 335 and 700 seconds. Their last lines, printed only after all assertions hold, are

```
OK: 198 classes from 1568906 pairs, each matched by a certificate with an exact window bound
OK: 198 classes, each with a certificate; every discarded basis has an exact witness
stress: all checks passed and all mutations rejected
```

## What is not checked by code

The programs check the finite statement of Computational result 2. They do not check the written proofs: the character and window lemmas, the reduction of repeated differences, the treatment of relations of length three, and the finite reduction (Lemma 8) that bounds the enumeration. The case of three parallel differences is not part of Theorem 1.
