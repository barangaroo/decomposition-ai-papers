# An independent set of size 325 in the fourth strong power of the 9-cycle, one more than the product construction

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25592477. Computer-assisted. Preprint, not peer reviewed.

## What this archive contains

The n-th strong power of the 9-cycle has vertex set Z_9^n; two distinct words are adjacent (confusable) when every coordinate differs by 0 or ±1 modulo 9. Its independent sets are the zero-error codes of length n for the 9-cycle channel. The file `verify/c9_power4_325.json` lists 325 words of Z_9^4, no two of them adjacent (SHA-256 240bfbe152172763983550de698c7243699bb65cbbf910197791459bab795a05). The paper proves:

- **Theorem 1 (computer-assisted).** The 325 words form an independent set of the fourth strong power of C_9, so α(C_9^{⊠4}) ≥ 325. The best lower bound found in the literature was the product 4·81 = 324 (Baumert et al. 1971). Combined with the upper bound 352 of an earlier record of the author (doi:10.5281/zenodo.25557889, not peer reviewed, not proved here), 325 ≤ α(C_9^{⊠4}) ≤ 352.
- **Lemma 1.** Two distinct words are adjacent exactly when the cubes of side two at those words share a cell of the 9×9×9×9 torus (proved by hand; tested by code).
- **Proposition 2 (computer-assisted).** The set is maximal, has exactly 10 outside words adjacent to only one of its words, is mapped to itself by no automorphism of the graph other than the identity, and shares at most 35 words with any image of the product code.

The result does not improve the lower bound 81^{1/3} on the Shannon capacity of C_9, because 325^{1/4} < 81^{1/3}.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figure 1 is TikZ code inside the LaTeX file. |
| `verify/c9_power4_325.json` | The certificate: 325 words of Z_9^4. |
| `verify/check_pairs.py` | Theorem 1, first check: all 52,650 pairs against the definition. |
| `verify/check_cubes.py` | Theorem 1, second check: the 325 cubes of 16 cells are disjoint in the torus (Lemma 1); shares no code with the first. |
| `verify/check_structure.py` | Proposition 2: slices, neighbour counts, stabilisers in the automorphism group, overlaps with the images of the product code. |
| `verify/stress.py` | Third independent check, tests of Lemma 1, boundary cases, 46 corrupted certificates and 6,236 one-word extensions that must be rejected, random group elements, refusal of `python -O`. |
| `search/ls_mis.cpp`, `search/runs/` | The local-search program that found the set, and the logs and best sets of the runs described in Section 5 of the paper. The runs use wall-clock budgets and random seeds and are not reproducible step by step. Not part of the evidence for Theorem 1. |
| `search/summarize_runs.py` | Checks the statements about our runs in Section 5 against the saved logs and sets. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_pairs.py
python3 check_cubes.py
python3 check_structure.py
python3 stress.py
cd ../search
python3 summarize_runs.py   # optional: the search record
```

On the development machine the four checks take about 0.03, 0.02, 5 and 6 to 9 seconds (see `logs/`). Their last lines, printed only after all assertions hold, are

```
independent set of size 325 in the 4th strong power of C_9 (pairwise check)
independent set of size 325 in the 4th strong power of C_9 (cube packing check)
structure checks passed: slices, maximal with 10 private neighbours, trivial stabiliser, overlap <= 35
stress: all false inputs rejected
```

`check_pairs.py` and `check_cubes.py` also accept another certificate file as their argument.

## What is not checked by code

The upper bound 352 is taken from the earlier record and is not re-checked here. Lemma 1 is proved in the paper; the code tests it on all residue pairs and on random word pairs. The search runs cannot be reproduced exactly (wall-clock budgets); the claim rests only on the certificate and the checks.
