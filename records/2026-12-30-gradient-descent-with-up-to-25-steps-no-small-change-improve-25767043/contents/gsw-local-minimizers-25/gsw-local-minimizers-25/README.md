# Gradient descent with up to 25 steps: no small change improves the best Grimmer–Shu–Wang step sizes for the final gradient (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. DOI 10.5281/zenodo.25767043. Preprint, not peer reviewed.

## What this archive contains

N steps of gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with fixed step sizes h = (h_0, ..., h_{N−1}) on convex functions f on ℝ^d with 1-Lipschitz gradient. The worst case Ψ(h) of ‖∇f(x_N)‖² / (2(f(x_0) − min f)) is a function of h. Grimmer, Shu and Wang (arXiv:2410.16249) build schedules for this criterion by joining shorter ones and conjecture that every optimal schedule is of this kind.

**Theorem 1** (computer-assisted). Let 1 ≤ N ≤ 25 and d ≥ N+1, and let h be one of their basic g-composable schedules of length N with the smallest worst case. Then h is a strict local minimizer of Ψ: there are κ, ε > 0 with Ψ(h') ≥ (1 + κ‖h' − h‖) Ψ(h) whenever ‖h' − h‖ < ε.

There are 251 such schedules for N = 1, ..., 25, ties included. The statement is local. It does not show that these schedules are global minimizers for N ≥ 6. For N ≤ 5 it follows from the author's earlier record doi:10.5281/zenodo.25759359, which determines all global minimizers. For the other standard criterion, the objective gap, strict local optimality for N = 3, 4, 5 is in doi:10.5281/zenodo.24586801, and global results for four and five steps are in doi:10.5281/zenodo.25593072 and doi:10.5281/zenodo.25751327.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/first.py` | First verifier: 2N points per schedule, proposed by a semidefinite solver at run time, checked in ball arithmetic. |
| `verify/second.py` | Second verifier: one stored point per schedule, own enumeration and formulas, no solver. |
| `data/points.json` | The 251 stored points: coordinates P_ij (i ≤ j, row by row), then f_0, ..., f_N, for each schedule. |
| `verify/make_points.py` | The program that proposed the stored points. Its output is not trusted. |
| `verify/stress.py` | Comparison of the two programs, exhaustive enumeration for N ≤ 7, corruption tests, tests at nearby schedules. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with numpy, scipy, python-flint 0.9 and, for `first.py` and `stress.py`, clarabel 0.11. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 second.py
python3 stress.py
python3 first.py
```

On an Apple M5 Max these take about 13, 8 and 226 seconds (`first.py` with four worker processes; set `WORKERS` for another number). Their last lines, printed only after all checks hold, are

```
SECOND VERIFIER: all 251 schedules pass
stress: all checks passed
FIRST VERIFIER: all 251 schedules pass
```

`second.py` alone suffices for the computer part of the theorem.

## What is not checked by code

The interpolation theorem of Taylor, Hendrickx and Glineur (Theorem 4 of arXiv:1502.05666v6) and the composition theorems of arXiv:2410.16249v2 are cited. The criterion that turns the finite checks into a local statement (Proposition 4) is proved in the paper.
