# Exponential rate for spherical polars and constant-width illumination

Internal proof draft, v1, 2 December 2026. Not externally reviewed. Start with
`paper/spherical-polar-illumination.pdf` (7 pages).

## What is claimed

Let `F` be a nonempty compact subset of the unit sphere `S^{n-1}` with chord diameter at most
`1 + 1e-9`, and `F^+` its open positive polar. All statements are asymptotic, with constants `c`
and `n0` that are not made explicit.

| | Statement | Compared with |
|---|---|---|
| A | `sigma(F^+) >= c n^{-5/2} C_*^{-n}` for `n >= n0`, uniformly in `F`; `C_*^4 = X^2/[4q(1-q)] = 19270714761/9170560000` (`X = 1.38819`, `q = 0.356`), `1.203997240 < C_* < 1.203997241 < 1.204` | uniform polar base `sqrt(9536/6375) = 1.2230466619...`, note 2610-01v1 (Prop. 1.2, Thm. 1.1) |
| B | Shorter route (chord diameter `<= 1 + 1e-8`): `C^4 = 196756729/92115136`, `1.208925808 < C < 1.208925809` | as above |
| C | `limsup I_cw(n)^{1/n} <= C_*` for the illumination number of constant-width bodies | Schramm's `sqrt(3/2) = 1.22474...`; 2610-01v1 implies `1.22305` by the same reduction but states its theorem for `b(n)` only |
| D | `limsup b(n)^{1/n} <= C_*` (Borsuk partition number) | improves the curator-checked `1.22304666...` of 2610-01v1; **weaker** than the unverified claim `1.166373221598...` of 2610-02v1. Not a Borsuk record. |
| E | `liminf sigma_n(2pi/3) >= C_*^{-1}/sin(pi/3) = 0.95905580...` (raw area rate `C_*^{-1} = 0.83056668...`) | `sqrt(8/9) = 0.942809...`, Hall–Prymak–Sujsuntinukul arXiv:2606.30960v2, Remark 5.5; 2610-01v1 would give `0.944118...` |

Taken from 2610-01v1 and credited there: the gnomonic projection, the antipodal outer-shell pairing
and the one-coordinate lift. New here: the estimate of the projection event by conic intrinsic
volumes (McCoy–Tropp Steiner beta mixture), the integration over the extra lifted coordinate, and
the latitude-dependent pairing threshold.

## Contents

| Path | What it is |
|---|---|
| `paper/spherical-polar-illumination.{tex,pdf}`, `paper/latitude-bound.tex` | the note (compile with `tectonic spherical-polar-illumination.tex`) |
| `certificates/latitude/check_latitude.py` | exact check of inequality (6), 586 latitude intervals of width 1/2000 (Theorem 2) |
| `certificates/latitude/replay_latitude.py` | second exact check of Theorem 2, 4872 latitude/coordinate boxes |
| `certificates/check_averaged.py`, `certificates/replay_averaged.py` | two exact checks of Theorem 1 |
| `certificates/latitude/proof.md` | the latitude argument written out |
| `verify/gate_verify.py` | a separately written exact verifier of Theorems 1 and 2 (adaptive intervals, sign tests and exact squaring, no square roots evaluated) |
| `verify/run_all.py` | runs the five exact checks |
| `verify/gate_falsify.py` | floating-point counterexample search for the pointwise inequalities (needs numpy, scipy; not a proof) |
| `logs/` | `run_all.log` (exact checks), `float_falsification.log` |

## How to verify

```
python3 verify/run_all.py
```
Standard library only. Expected last line: `ALL FIVE EXACT CHECKS PASSED`. About 4 s on an Apple M5 Max.

The scripts check the scalar inequalities in exact rational arithmetic: the pairing threshold, the
acuteness of the lifted cones, inequalities (2) and (6), and the constant identities and brackets.
The conic-probability, cap-integration and partition steps are proved in the text, not by the
scripts.

## Limits

- Asymptotic only: `c` and `n0` are not explicit, and the Stirling, beta-tail and cap-integration
  steps are sketched. No finite-`n` bound for `b(n)` is claimed. The campaign versions of the two
  `replay_*` scripts printed explicit finite-`n` bounds for `b(n)`; those rest on constants not
  proved in the text and were removed from this archive.
- `replay_averaged.py` uses chord diameter `1 + 1e-7`, a weaker hypothesis than the `1 + 1e-8` of
  Theorem 1 (its checks imply those at `1 + 1e-8`); `check_averaged.py` and `gate_verify.py` use `1 + 1e-8`.
- At the corner `(.707, 1)` the acuteness kernel is exactly `0`; acuteness is used in the non-strict sense.
- `proof.md` uses `1/(n+2)` where the paper uses `1/(n+1)`; both are valid.
- Literature search (1–2 December 2026): the aiomn list curated by A. Prymak, HPS arXiv:2606.30960v2,
  Tolmachev arXiv:2611.16775, arXiv listings for "Borsuk" and "constant width" through November 2026,
  arXiv:2304.10418 and arXiv:2305.04485, the teorth/optimizationproblems table and the openai/math
  preprint list. We found no stronger uniform polar base, constant-width illumination base, or
  `sigma(2pi/3)` lower bound. The only stronger asymptotic claim found is the unverified,
  Borsuk-only 2610-02v1.
- No external referee has read this draft.

## Licence

See `LICENSE`: text CC BY 4.0, code MIT.

Produced with substantial help from AI assistants, including Claude (Anthropic); the author directed the work.
