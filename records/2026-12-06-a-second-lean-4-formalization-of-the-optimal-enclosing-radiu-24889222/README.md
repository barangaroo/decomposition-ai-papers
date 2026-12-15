# A second Lean 4 formalization of the optimal enclosing radius for 15 equal circles in a circle, without native_decide

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · MIT-LICENSE

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889222.svg)](https://doi.org/10.5281/zenodo.24889222)

- **Read:** [web page](https://decomposition.ai/papers/a-second-lean-4-formalization-of-the-optimal-enclosing-radiu/) · [Zenodo record](https://zenodo.org/records/24889222)
- **Cite:** [doi:10.5281/zenodo.24889222](https://doi.org/10.5281/zenodo.24889222) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Keywords:** circle packing, equal circles in a circle, Lean 4, Mathlib, formal verification, formal-conjectures, decide, kernel-checked

## Abstract

A Lean 4 formalization of a known result: the least radius of a circle containing 15 non-overlapping unit circles is $R_{15}=1+\sqrt{6+2/\sqrt5+4\sqrt{1+2/\sqrt5}}\approx 4.5214$ (Pirl's 1969 packing), stated as `least_fifteen_circle_packing_in_circle` in `FormalConjectures/Wikipedia/SquarePacking.lean`. No new mathematical result is claimed, and this is not the first formal proof of the statement. Software record, not peer reviewed.

**Prior work (searched 6 December 2026).** Optimality for $N=15$ was announced in October 2026 by nor (computer-assisted, exact arithmetic; blog post of 11 October 2026 and paper at nor-git.pages.dev/circle-packing). Lean 4 proofs with `native_decide` and custom statements are in the GitHub repositories peleg773/circle-packing-lean and ziifave/unequal-circle-proof (October 2026; their use of `native_decide` is taken from their own documentation, not checked by us). A Lean proof of the formal-conjectures statement itself, without `native_decide`, was merged on 5 December 2026 in the third-party registry lefttosolve2/open-math-agents (pull request 176398, `SP15.isLeast_packing_15`); we built it with Lean v4.33.1 against formal-conjectures commit b1ab51f and found it compiles with axioms `propext`, `Classical.choice`, `Quot.sound` only, but we have not read it line by line. As of that date nothing is merged for $N=15$ in formal-conjectures. The OpenAlex and Zenodo searches were rate-limited or returned nothing, so absence of other work is not established.

**What this package adds.** A second proof of the same statement, with a different structure from what we know of the others (we did not read their proofs line by line): the finite case analysis is a certificate (1,815 canonical compositions, 23,200 leaves) whose Lean shards are generated from a certificate file and closed by `decide` in the Lean kernel, and the same certificate is replayed by three exact checkers outside Lean (a zero-float C99 program, and two Python programs using SymPy and 40- or 50-digit interval arithmetic). All three read the same certificate; the C99 checker rejects 14 of 14 mutated certificates and the second Python checker 6 of 6. The archive has 25 Lean files and the replay scripts.

**Statement and trust.** The package re-declares `Circle`, `UnitCircle` and `Packing` and restates the two theorems in its own files, copied from formal-conjectures commit b1ab51f67039b7e5a8a2836ebc23b9bb90705369, and does not import that library; its theorem is therefore a different constant from the upstream one, and the match is textual plus elaborated `example`s. Upstream's `.answer` is `sorry`; here it is $R_{15}$. `#print axioms` on both main theorems gives `propext`, `Classical.choice`, `Quot.sound`. The Lean kernel, Mathlib (0df444a3) and the copied definitions are trusted; the C99 and Python checkers are outside the Lean trust chain.

**Replay.** Lean v4.33.1, built against a formal-conjectures checkout; see the README. A replay from a fresh unzip of this archive, rerun on the exact uploaded zip (clean Lean build 143 s wall-clock on an Apple-silicon Mac (memory use not measured), all three checkers passing, regenerated shards byte-identical) is logged in the separate file REPLAY_FINAL_2026-12-06.log. Code MIT, except the copied definitions and statements (Apache-2.0, see NOTICE).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [circles15-lean-v1.zip](circles15-lean-v1.zip) | 522,684 | `c97b3daadf6d8efa5a6bcd01bab3d076` |
| [REPLAY_FINAL_2026-12-06.log](REPLAY_FINAL_2026-12-06.log) | 3,778 | `50ea11f2de320a6ec28e94dd44a6ab08` |

## How to cite

```bibtex
@misc{pullagurla_a_second_lean_4_formalization_of_the_optimal_enclosing_radiu,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A second Lean 4 formalization of the optimal enclosing radius for 15 equal circles in a circle, without native_decide},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889222},
  url          = {https://doi.org/10.5281/zenodo.24889222}
}
```
