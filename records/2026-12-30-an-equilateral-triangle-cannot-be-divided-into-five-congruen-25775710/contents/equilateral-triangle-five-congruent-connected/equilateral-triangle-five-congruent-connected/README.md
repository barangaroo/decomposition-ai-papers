# An equilateral triangle cannot be divided into five congruent connected open sets (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. Preprint, not peer reviewed.

## What this archive contains

**Theorem 1.** No closed equilateral triangle is the union of the closures of five pairwise disjoint, congruent, connected open subsets of the plane. Congruences of both orientations are allowed, and nothing is assumed about the boundaries of the pieces.

This answers Problem 2 of M. A. Patrakeev, Amer. Math. Monthly 124(6) (2017), p. 547 (https://doi.org/10.4169/amer.math.monthly.124.6.547), in the negative for connected open pieces. Corollary 2 gives the same for closed pieces with connected, pairwise disjoint interiors. Pieces that are connected only through point contacts, so that their interiors are disconnected, are not covered.

The proof is computer-assisted. A corner argument reduces every hypothetical dissection to four families of placements, G, E, H and I. A limiting measure gives centroid and displacement bounds. Each family is then excluded over its whole continuous parameter space by finite certificates, with 124,646,360 terminal nodes in total. Each certificate is checked by two independently written programs in exact integer arithmetic. The topological and measure-theoretic steps are proved in the paper and are not checked by code.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/angles`, `verify/rotation`, `verify/cyclic` | Scalar identities and constants used in the proofs. |
| `verify/mirror` | Family E: certificates and two checkers. |
| `verify/tangent`, `verify/coupled` | Computational results 21 and 22 (turns near five triangle symmetries): certificates and two checkers each. |
| `verify/cover` | Families G and H: two checkers, the construction program, plans and compressed certificates; `streams.json` gives the SHA-256 digest and counts of each decompressed stream. |
| `verify/turn` | Family I: twelve groups, same layout as `cover/`. |
| `verify/solution` | Drivers and additional checks: sample paths, polynomial checks of whole angular intervals, discarded half-spaces, point-word coefficients, angle hypotheses, the `L` rule, extreme turns, controls; `full_replay.py`, `stress.py`, `check_logs.py`. |
| `logs/` | Output of the short checks from a fresh unpacking (`stress.log`, `short.log`, `full-logs.log`). |
| `logs/full/` | One log for each of the 71 jobs of the complete check, run from a fresh unpacking of the `verify/` tree (see below). |
| `PRIOR_WORK_SWEEP_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later (standard library), the `zstd` command, Boost headers and a C++20 compiler with 128-bit integers (the reference build used Apple Clang 21 on arm64; set `CXX` to override). Do not pass `-O` to Python: every driver refuses to run.

```bash
shasum -a 256 -c SHA256SUMS
cd verify/solution
python3 -B stress.py              # about 1 minute
python3 -B verify.py --short      # about 37 seconds
python3 -B full_replay.py --jobs 12 --logs ../../logs/full   # the complete check
python3 -B check_logs.py ../../logs/full
```

`stress.py` runs seven sample checks, in which the programs of each part must accept a sample and reject every one of a list of altered versions of it (eleven for family I, sixteen for G and H). It also checks that 15 further mutations of an input or a rule are rejected, and that every Python file refuses `-O`. `verify.py --short` checks the root lists, the case split, arithmetic, the sample paths and both full checks of family E. Neither of these certifies all the angular and translation intervals.

The complete check runs both programs on every certificate of all four families and both small-turn lemmas, and every additional check. On an Apple M5 Max with 12 parallel jobs it took 2.6 hours of wall time and 9.1 hours of summed job time. The archived `logs/full/` come from such a run on a fresh unpacking of the `verify/` tree. `check_logs.py` reads those logs and the two manifests and checks that every job passed, that both programs reported the manifest counts for every group, and that the whole-tree checks cover all 65,700 roots. Its last line is

```
All 71 jobs of the complete check passed, with the manifest counts for all 14 certificates of G, H and I
```

Certificates for G, H and I are cached as compressed streams under `certificates/`. If a cache file is removed, the programs regenerate the stream from its plan. That regeneration uses floating point and may produce a different stream on another platform. In that case `--full --regenerate --alternate` accepts the new stream only if both programs check it in full with matching counts. A failed construction is inconclusive.

## What is not checked by code

The corner reduction (Lemmas 4–6, Lemma 8, Proposition 9), the limiting measure (Lemma 7) and centroid bounds (Lemma 10), the displacement bounds (Lemma 13, Theorem 14, Lemmas 15–17), and the soundness of each certificate rule (Lemmas 11, 12, 18–20 and Appendices B–E) are proved in the paper. They were checked by the author and by independent AI referees (Claude); each of Lemma 8, Proposition 9, Theorem 14 and Lemmas 15–20 was followed line by line, with its constants recomputed, by a referee asked to check only that part. They have not been peer reviewed or formalised in a proof assistant.
