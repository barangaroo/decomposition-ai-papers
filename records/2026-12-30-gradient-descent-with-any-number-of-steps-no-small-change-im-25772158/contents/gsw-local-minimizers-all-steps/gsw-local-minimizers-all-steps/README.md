# Gradient descent with any number of steps: no small change improves a best Grimmer–Shu–Wang schedule for the final gradient (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. DOI 10.5281/zenodo.25772158. Preprint, not peer reviewed.

## What this archive contains

N steps of gradient descent x_{k+1} = x_k − h_k ∇f(x_k) with fixed step sizes h = (h_0, ..., h_{N−1}) on convex functions f on ℝ^d with 1-Lipschitz gradient. The worst case Ψ(h) of ‖∇f(x_N)‖² / (2(f(x_0) − min f)) is a function of h. Grimmer, Shu and Wang (arXiv:2410.16249) build schedules for this criterion by joining shorter ones and conjecture that every optimal schedule is of this kind.

**Theorem 1** (computer-assisted). For every N ≥ 1 at least one of the best schedules h_N of their family (basic g-composable schedules) is a strict local minimizer of Ψ for every d ≥ N+1: there are κ, ε > 0, depending on N, with Ψ(h') ≥ (1 + κ‖h' − h_N‖) Ψ(h_N) whenever ‖h' − h_N‖ < ε. The schedule h_N joins blocks that are built by splitting as evenly as possible.

The statement is local. It does not show that h_N is a global minimizer for N ≥ 6, and for N ≥ 26 it does not treat the other best schedules of the family. For N ≤ 25 it follows from the author's earlier record doi:10.5281/zenodo.25767043, which treats all best schedules. That even splitting is best is due to Liu, Chen, Jiang and Wang (arXiv:2609.11788).

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/first.py` | The computer part of the proof, in ball arithmetic. |
| `verify/second.py` | Direct check from the definitions for 67 values of N up to 300, in ball arithmetic. |
| `verify/crosscheck.py` | A separately written version of the finite checks, in double precision, over larger ranges. |
| `verify/stress.py` | Brute-force comparisons, tests of the lemmas on random schedules, nearby schedules, corrupted programs. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with numpy, python-flint 0.9 and, for `stress.py`, sympy. The figure script also needs matplotlib. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 first.py
python3 second.py
python3 crosscheck.py
python3 stress.py
```

On an Apple M5 Max these take about 11, 7, 8 and 4 seconds. Their last lines, printed only after all checks hold, are

```
FIRST PROGRAM: tree, rate, chain, region and hand all hold
SECOND PROGRAM: the matrix is admissible for all 67 values of N
CROSS-CHECK: blocks, chains and region agree with the paper (double precision)
stress: all checks passed
```

`first.py` alone is the computer part of the theorem.

## What is not checked by code

The proofs in the paper that lead from the finite checks to all N. The criterion for local minimality is proved in doi:10.5281/zenodo.25767043; the worst-case values of the schedules (arXiv:2410.16249v2) and the interpolation theorem of Taylor, Hendrickx and Glineur (Theorem 4 of arXiv:1502.05666v6) are cited.
