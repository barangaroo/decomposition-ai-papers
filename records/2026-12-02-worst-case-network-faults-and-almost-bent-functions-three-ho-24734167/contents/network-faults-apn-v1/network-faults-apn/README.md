# Worst-case network faults and almost bent functions

Three-hop fault thresholds of Cayley graphs built from APN maps. Start with
`paper/network-faults-apn.pdf` (7 pages).

## What is claimed

Setting: odd `n >= 3`, `q = 2^n`, `f` an APN map on `F_{2^n}` with `f(0) = 0`, `S = {(x, f(x))}`,
`D = S \ {0}`, `G_f = Cay(F_2^{2n}, D)` (`q^2` vertices, degree `q - 1`). The three-hop threshold `T`
is the least number of deleted vertices after which two surviving vertices are more than three steps apart.

- **Theorem A (proved).** (i) For every target `z` outside `S` the exact three-hop vertex cut is
  `3m(z) - i(z)` (`m` = triples of distinct points of `S` summing to `z`, `i` = 1 if `z` is a sum of two
  points of `D`). (ii) The largest threshold over all graphs `G_f` is `q/2 - 2` (2, 14, 62 at n = 3, 5, 7).
  (iii) It is attained exactly when `f` is almost bent. (iv) Every non-AB APN map gives at most `q/2 - 4`.
  (v) Edge-only and mixed vertex/edge thresholds take the same values.
  Uses, as prior work, the characterization "AB <=> constant exclude multiplicity"
  (van Dam - Fon-Der-Flaass 2003; Thornburgh arXiv:2407.11783 Thm 2.5; Mihaila - Thornburgh Thm 4.1).
  Example: the 7-bit Gold graph (16,384 vertices) survives any 61 failures, the inverse-function graph any 52.
- **Computational result B.** Inverse function, odd `n`: `T / e_min` = 65,172 / 21,724 (n = 17),
  261,420 / 87,140 (n = 19), 1,047,126 / 349,042 (n = 21). Rows n = 3..15 reproduce Table 4 of
  Mihaila - Thornburgh. The new rows equal their Theorem 6.3 lower bound; the content is that the bound
  is attained there.
- **Theorem C (proof outline; depends on Waterhouse's and Voloch's existence theorems).** For the
  reciprocal graph `Cay(F_q^2, {(u, 1/u)})` and every prime power `q >= 13`:
  `-7/2 <= T(q) - (q/2 - sqrt q) < 11/2`.
- **Theorem D (proved, standard Janson/Harris method).** For reciprocal graphs, AB graphs and the
  affine-plane base graph, with vertex retention `v` and `q v^2 = 3 log q + log log q + c`, the number of
  surviving pairs at distance more than three converges to `Poisson(1.5 e^{-c})`; the diameter is 3 or 4
  with probability tending to 1.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the note (`.tex`, `.pdf`) |
| `verify/verify.py` | standard-library verifier for parts A-D (see below) |
| `data/expected.json` | values the verifier must reproduce (copied from the clean-room outputs) |
| `data/lab/*.csv` | earlier lab tables, read only by `cleanroom/compare_formulas.py` for comparison |
| `cleanroom/` | the referee's clean-room programs (numpy, scipy) and their outputs `*.out` |
| `logs/verify.log` | `verify/verify.py` run in a fresh unpacked copy of this zip |
| `logs/verify_full.log` | `verify/verify.py --full` |
| `logs/rerun/` | re-run of the lab's original verifiers (`run_all.sh`, `run_all.log`, outputs, sha256 of sources) |

Local absolute paths in the logs are replaced by `<lab>`, `<gate>`, `<tmp>`, `<home>`.

## How to verify

```
python3 verify/verify.py
```
Python 3.9 or newer, no packages. Expected last line: `ALL CHECKS PASSED` (about 4 minutes on an
Apple M5 Max laptop; most of the time is the reciprocal sweep to q = 400 and the n = 21 transforms).

- Part A: n = 3, 5 every outside target, n = 7 one target per orbit of the automorphisms
  `(x, y) -> (l x, l^d y)` (coverage of all 16,256 outside targets is checked): Konig cut = 3m - i; the
  disjoint path family and the vertex and edge cuts of size 3m - i are built and checked on the physical
  graph; adjacent targets; AB test by Walsh spectrum; thresholds.
- Part B: odd n = 3..21 by three exact Walsh transforms, brute force for n <= 9; the Thm 6.3 bound.
- Part C: T(q) for every prime power q <= 400; the bound; the exact families; the Tate-normal-form identity.
- Part D: the block law `B(f) = 2f^3 + 3f^4 - 6f^5 + 2f^6`, `A(f) = f^2` against a physical brute force
  (4192 exact tests); E[X] at c = 0 (24.346, 4.2323, 1.5900, 1.5146 at n = 7, 15, 31, 255); E[X] = 8.4891e-5
  for the 7-bit Gold graph at f = 1/2.

`--full` adds all eight 7-bit APN power maps, brute force up to n = 11 and q = 529, 625, 729.
Values for q up to 1331 come from `cleanroom/recip_cuts.py` (`cleanroom/recip_cuts.out`, run as
`python3 recip_cuts.py 2 400 529 625 729 841 961 1024 1331`); the verifier checks those recorded values
against the bound and the exact families.

Clean-room programs (need numpy, scipy >= 1.9 for HiGHS): from `cleanroom/`,
`python3 apn_cuts.py 3 5`, `python3 apn_cuts.py 7`, `python3 milp_cuts.py 5 3,inv vertex,edge,mixed`, `python3 milp_cuts.py 7 3 edge,mixed`, `python3 milp_cuts.py 7 inv edge,mixed`,
`python3 inverse_table.py 3 4 5 6 7 8 9 10 11` and `13 15 17 19 21`, `python3 mt_bound.py`,
`python3 recip_cuts.py 2 400 529 625 729 841 961 1024 1331`, `python3 compare_formulas.py`, `python3 reliability_check.py`.
`compare_formulas.py` is the only file edited after the run: its two absolute paths to the lab tables
were replaced by `../data/lab/...`; its output is unchanged. `reliability_check.out` shows an
overflow in the naive E[X] loop at n = 63; the stable values were computed separately
(`EX_c0_stable` lines) and are the ones used.

`logs/rerun/` re-runs every original lab verifier, including some for results that are not part of this
record (edge-failure model, codes, moments, six-bit census); those results are not claimed here.

## What this does not show

- Theorem A concerns graphs `G_f` from normalized APN maps in odd dimension only.
- Theorem C is a proof outline; Waterhouse's and Voloch's existence theorems are cited, not re-derived.
- Theorem D is asymptotic and covers three hops only; at c = 0 the finite E[X] approaches 3/2 slowly.
- The six-bit quadratic APN census is not claimed: it was published by Budaghyan, Carlet, Helleseth
  and Kaleyski (IEEE TIT 2020).
- No outside specialist has reviewed these results.

## Licence

Text and data: CC BY 4.0. Code: MIT. See `LICENSE`.

Produced with substantial help from AI assistants, including Claude (Anthropic).
