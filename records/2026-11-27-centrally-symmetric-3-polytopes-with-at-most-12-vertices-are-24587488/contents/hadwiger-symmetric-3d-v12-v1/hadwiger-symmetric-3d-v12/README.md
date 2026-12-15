# Centrally symmetric 3-polytopes with at most 12 vertices are illuminated by three pairs of opposite directions

Paper, Lean file, programs and data for the note of the same name (A. R. Pullagurla, 2026).

## Result

c(K) is the illumination number of a convex body K; c±(K) is the least even number 2k such
that k pairs of opposite directions ±u_1, …, ±u_k illuminate K (c± = 2·X, X the X-ray number).

- **Theorem.** Every centrally symmetric convex 3-polytope P with at most 12 vertices that is
  not a parallelepiped is illuminated by three pairs of opposite directions and by no two:
  c(P) ≤ c±(P) = 6.
- **Conjecture (not proved).** c±(K) = 6 for every centrally symmetric convex body K in R^3
  that is not a parallelepiped. Evidence only: 106 symmetric benchmark polytopes checked by two
  independent exact programs, and a search over 55,341 polytopes with 8 to 28 vertices (one
  program), with no exception.
- **Open.** 14 or more vertices.

## What is machine-checked, and what is not

The proof in `paper/main.pdf` is a written proof. It reduces the theorem to four finite case
tables (T1–T4; a fifth, T5, is a consistency check). Only these tables are machine-checked:
in the Lean 4 kernel (`lean/X60Lean.lean`, `decide +kernel`, no `sorry`, no `native_decide`,
no Mathlib) and by three independent enumerations in Python. Lean defines no polytope, facet
or illumination number; the geometric lemmas are not formalised. The written proof has not
been refereed.

## Files

| Path | Contents |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `lean/X60Lean.lean` | Five `decide +kernel` theorems = tables T1–T5 (`lakefile.lean`, `lean-toolchain`: Lean 4.34.1) |
| `verify/run_verify.sh` | One command that runs every check below |
| `verify/enum_v12_dual.py` | Two enumerators for the tables |
| `verify/referee_check.py` | Third recount of the tables, written from the paper's definitions; exact tests of the paper's lemmas on 607 polytopes |
| `verify/verify_x60_py.py` | Verifier V1 (Python, rationals): computes c and c± of a rational polytope |
| `verify/verify_x60_cpp.cpp` | Verifier V2 (C++20, big integers): the same by different algorithms |
| `verify/crosscheck.py` | Compares V1 and V2 outputs |
| `verify/search_x60_cpm.cpp` | Deterministic search for a symmetric polytope with c± = 8 (finds none) |
| `verify/build_and_crosscheck_suite.py` | Provenance only: how the benchmark suite was assembled. It reads files that are not in this package and is not run by `run_verify.sh` |
| `data/x60_benchmark_suite.json` | 109 benchmark polytopes (rational coordinates) |
| `data/v1_verified_results.json`, `data/v2_verified_results.json` | Stored outputs of V1 and V2 on the suite |
| `data/v12_combinatorial_audit.json` | Stored counts for the tables |
| `data/search_x60_results.json` | Stored output of the search |
| `logs/run_verify.log` | Output of a complete run of `verify/run_verify.sh`, Lean step included |

## Running the checks

```bash
bash verify/run_verify.sh
```

Needs `python3` (standard library only) and a C++20 compiler (`c++`; set `CXX` to choose
another). The Lean step runs if `lake` is on the PATH or in `~/.elan/bin`, and is skipped
with a message otherwise. The script writes nothing into the package; it takes about three
minutes. To run the Lean check alone: `cd lean && lake build`.

Code is MIT-licensed (`LICENSE`). The paper is CC BY 4.0.
