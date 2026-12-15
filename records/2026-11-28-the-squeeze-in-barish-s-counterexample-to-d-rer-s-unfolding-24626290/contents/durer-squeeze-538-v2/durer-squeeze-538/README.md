# The squeeze in Barish's counterexample to Dürer's unfolding conjecture

Independent checks of R. D. Barish's Lean 4 counterexample (registry entry `PALOMAR-2026-11-27-000021`,
repository `RBarish-UTokyo/Durer-Counterexample-Lean4`, commit `5f383e1`), and a modification of his
proof in which the squeeze bound is `2^-538` instead of `2^-32768`.

The counterexample and its proof are Barish's. This package contains checks of them, one sharper
constant, and nets found by search. Start with `paper/durer-squeeze-538.pdf` (4 pages).

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, `.pdf`) |
| `data/template.json`, `data/solid.json` | the 71-vertex template and the 276-vertex solid, copied from the upstream `Coordinates.lean` |
| `data/template_lemma_clauses.json` | our SAT instance for the template lemma: 52440 structural and 1141 learned clauses, each learned clause with the facts that justify it |
| `nets/` | six cut sets that unfold without overlap: cap at squeeze `1`, `2^-16`, `2^-20`; solid at `1`, `2^-8`, `2^-16` |
| `verify/verify.py` | standard-library verifier (data, clause validity, control, nets) |
| `verify/cegar_template.py`, `verify/verify_sat.py` | the search that produces the clause file, and the separately written checker (need `python-sat`) |
| `verify/cegar_direct.py`, `verify/solid_direct.py`, `verify/unfold.py` | direct net search for the cap and the solid (need `python-sat`) |
| `lean/mild-squeeze.patch` | the modification of the upstream Lean proof (9 files, one of them added) |
| `lean/MildMargin.lean` | the added file, for reading |
| `lean/nanoda.json` | configuration used for NanoDa |
| `draft_squeeze_64/` | **version 2 supplement, unreviewed:** a draft hand proof for squeeze `2^-64` (`DRAFT_PROOF_squeeze_64.md`), its certificate at allowance `2^-100`, the search and the separately written checker, the exact constants check, and numerical tests of its lemmas |
| `logs/` | outputs of every check reported in the note |

The export of the modified theorem with all dependencies (`export.ndjson`, 278 MB) is the separate
file `durer-squeeze-538-kernel-export.zip` of this record.

## How to verify

```
python3 verify/verify.py
```
Expected last line: `ALL CHECKS PASSED in … s` (32 s on an Apple laptop). No packages needed.

```
pip install python-sat
python3 verify/cegar_template.py     # UNSAT after 258 iterations, 1141 learned clauses
python3 verify/verify_sat.py         # three numbered lines, no assertion error
```

Lean (toolchain `leanprover/lean4:v4.35.0-rc2`):
```
git clone https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4 && cd Durer-Counterexample-Lean4
git checkout 5f383e1251875a72b6193643fa701d662382e451
patch -p1 < ../lean/mild-squeeze.patch
lake exe cache get && lake build FlatDurer.Final
```
The theorem is `FlatDurer.Final.final_fixedAxisClosed`; it should depend only on `propext`,
`Classical.choice`, `Quot.sound`.

External checkers (both ship with that toolchain, under `bin/`):
```
unzip durer-squeeze-538-kernel-export.zip
con-ron --verified export.ndjson       # accepted 30874 declarations
nanoda_bin lean/nanoda.json            # Checked 32485 declarations with no errors (run where export.ndjson is)
```

## Version 2

Version 2 adds `draft_squeeze_64/` and an addendum section in the note. Nothing else changed; the patch,
the nets and the kernel export are those of version 1. The draft is a hand proof that nobody has
reviewed. The kernel-checked bound is still `2^-538`.

```
cd draft_squeeze_64
python3 check_constants.py       # ALL CONSTANT CHECKS PASSED
python3 cegar_pen2.py 100        # UNSAT after 604 iterations, 3148 learned clauses (needs python-sat, 3 min)
python3 verify_pen2.py 100       # clauses valid; UNSAT under Glucose4 and Minisat22
python3 remainder_test.py 64 12  # error law, flat cell
python3 lemma_tests.py 64 25     # error law on a tilted cell; overlap lemmas
```

## What this does not show

- Nothing here adds to the mathematics of the counterexample. Neither the author nor any specialist has seen this package.
- The modified proof covers the fixed-axis solid and the cap, not the upstream every-axis theorem.
- The analytic step of the proof is not re-derived; it rests on the Lean proof and the three checkers. Comparator was not run on the modified proof.
- Between `2^-538` (proved) and `2^-20` to `2^-24` (where the search stops finding nets) nothing is established. The `2^-64` argument in `draft_squeeze_64/` is an unreviewed draft, not a result.
- The nets are checked in decimal arithmetic with a tolerance, not interval arithmetic.

## Licence

The patch and `MildMargin.lean` are derived from the upstream repository (Apache-2.0, see `LICENSE`);
the coordinate data in `data/` are copied from it. The scripts and the remaining files are released
under the same licence.

Produced with substantial help from AI assistants, including Claude (Anthropic).
