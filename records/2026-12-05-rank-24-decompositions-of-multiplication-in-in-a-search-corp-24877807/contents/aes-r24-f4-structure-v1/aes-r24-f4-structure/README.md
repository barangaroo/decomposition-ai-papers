# Rank-24 decompositions of multiplication in F_{2^8} in a search corpus: all 322 factor through F_4 and reduce to 17 block structures

Aditya Reddy Pullagurla, Independent researcher, Sydney, Australia (ORCID 0009-0005-2870-4637).
5 December 2026. Preprint, not peer reviewed.

Paper: `paper/aes-r24-f4-structure.pdf` (LaTeX source beside it).

## What is claimed

**Computational result 1.** The lab corpus holds 333 raw files that are 322 distinct (by term
multiset) rank-24 bilinear decompositions over F_2 of multiplication in
F_256 = F_2[x]/(x^8+x^4+x^3+x+1) (AES, `0x11b`): 317 flip-graph schemes, 2 literature-construction
seeds and 3 Frobenius-C_8 SAT witnesses. Every one is exact (all 8x8 basis products and all
256x256 products). In every one the 24 terms split into blocks that are F_4-bilinear:

- (a) 61 schemes (56 flip + 2 lit + 3 C_8): 8 three-term blocks, each with F_2-dims (2,2,2),
  i.e. an F_4-rank-1 product done with 3 F_2-multiplications;
- (b) 261 schemes (all flip): 5 such blocks plus one 9-term block with F_2-dims (4,4,4),
  F_4-bilinear with F_4-invariant spans, no zero divisors outside its kernels (all 65,536 pairs),
  and an explicit Albert isotope on its 16-element image that is commutative, associative,
  unital and without zero divisors, so it is F_16 (276/276 files certified).

The maximum packing of F_4-bilinear (2,2,2) triples is unique in every file.

**Computational result 2.** In all 347 rank-24 files of the archive, every block tensor is
nonzero and the blocks partition the terms; in the 341 files in the AES basis (all corpus files
among them) the block tensors sum to the GF(2^8) product. The F_2-spans of the u's (and of the
v's, and of the w's) of different blocks meet only in 0, and no two terms have an equal u, v or
w, so no flip move applies to any of these schemes. The 322 distinct corpus schemes have only 17
distinct sets of block tensors: 15 of shape (a) (10 flip, 2 lit, 3 C_8) and 2 of shape (b) (flip);
no set occurs in two sources. The 322 schemes are therefore not independent evidence. Flips keep
block tensors, so shape (a) cannot reach shape (b) by flips; according to the search logs the
walks moved through longer decompositions (plus moves and reductions), which we did not re-check.

**Reading.** In case (a) the scheme is the F_2-expansion of an F_4-bilinear algorithm of length
8 (= mu_4(4)) for F_{4^4}/F_4. In case (b) only the block tensors form such an algorithm (after
writing the F_16 block with mu_4(2) = 3 products over F_4); the 9-term block itself contains no
F_4-bilinear triple, so the scheme is not the F_2-expansion of an F_4-algorithm. In both cases the
scheme factors through F_4^8 or F_4^5 x F_16 **as a bilinear algorithm, not as an algebra
homomorphism**.

Also checked: the 14 other rank-24 F_256 files (8 in the AES basis, 6 for `0x11d`, normal or
self-dual bases) have the same structure; the 86 rank-26 files and the rank 27 (flipped), 33, 34,
64 files have 0 F_4-bilinear (2,2,2) triples.

## Not claimed

- Anything about rank-24 decompositions of F_256 in general. The flip-graph corpus descends from
  F_4-tower seeds; the result describes that search basin. Only the 3 C_8 SAT witnesses come from a separate search (they are shape (a)).
- Anything about the walk histories, plus moves or reductions of the search (only saved schemes checked).
- Any explanation of why no decomposition shorter than 24 was found; any lower bound.
- "No zero divisors" alone does not give F_16 (there are proper semifields of order 16; control
  C1). The F_16 conclusion rests on the explicit isotopy certificate.
- External rank-24 decompositions (e.g. from the polytof repository) were not tested.

## Contents

| Path | What |
|---|---|
| `paper/` | paper (tex, pdf) |
| `data/aes-field-exact-rank/...` | the 438 scheme JSON files (fields `U`, `V`, `W`; see the paper, Section 3) |
| `data/input_files.txt`, `data/SHA256SUMS.txt` | file list and sha256 sums |
| `verify/gate_f4_partition_verifier.py` | exactness, basis-free field and omega, all F_4-bilinear (2,2,2) triples, exact maximum packing, residual block checks |
| `verify/gate_summarize.py` | groups files by term multiset; corpus-level counts |
| `verify/gate_isotopy_f16_check.py` | explicit isotopy certificate that each 9-term block is F_16 |
| `verify/gate_controls.py` | controls C1 (isotopy test separates F_16 from proper semifields), C2 (basis-free detection), C3 (tamper) |
| `verify/block_structure.py` | block tensors nonzero and summing to the product; cross-block spans meet only in 0; distinct sets of block tensors (added after review) |
| `verify/check_expected.py` | compares a fresh run with `results/` and asserts the headline numbers |
| `results/` | archived outputs of the review run (paths made relative) |
| `logs/rerun_unzipped/` | log and outputs of `run_verify.sh` run from a fresh unpacking of this archive |
| `logs/gate_review/` | commands and outputs of the review, including re-runs of earlier lab verifiers (not included as code) |
| `run_verify.sh` | runs everything |

All verifier code is Python 3 standard library with exact bit arithmetic. After review (5 Dec 2026) the verifier's associativity test was made complete (all 512 basis
triples instead of a sample) and `verify/block_structure.py` was added; the archived results are
unchanged by the first change (checked by `check_expected.py`).

## How to verify

```
bash run_verify.sh
```

About 7 minutes on one core of an Apple M5 Max (Python 3.9) on an idle machine. Expected end of
output: `ALL CHECKS PASSED`. Expected summary: 333 raw corpus files, 322 distinct, verdicts
61 `F4^8` + 261 `F4^5 x F16` (flip: 56 + 261), isotopy 276/276, controls C1-C3 PASS, block
structure 347 files, 341 AES-basis block sums, 17 distinct sets (15 + 2; lit 2, C_8 3, flip 12). The log of a run from a fresh unpacking of this
archive is in `logs/rerun_unzipped/`.

## Logs from earlier lab verifiers

`logs/gate_review/rerun_verify_earlier.log`, `rerun_crosscheck_earlier.log` and `rerun_run_aes_census.log`
are re-runs of two C++ programs and one Python census written earlier in the lab (code not in this
archive). They agree with the result (317 unique, 261 + 56, 188/188 controls, byte-identical
output sha256 `2dc5f07b...`; 327/327 matched; census 56 + 261, 0 escapes). Lines in those logs
about F_3 schemes and 4x4x4 matrix multiplication are outside the scope of this record and are
not claimed here. Local absolute paths were removed from all logs, and internal project labels in them were replaced by neutral words ("earlier", "F_3 study", "F_3 record"); nothing else in the logs was changed.

## Credits and license

The F_4-tower route to rank 24 is due to Cenk and Özbudak (J. Complexity 2010); see the paper for
all references. Text and code were produced with substantial help from AI systems (Google Gemini,
Anthropic Claude, OpenAI ChatGPT); the author directed the work. See `LICENSE`.
