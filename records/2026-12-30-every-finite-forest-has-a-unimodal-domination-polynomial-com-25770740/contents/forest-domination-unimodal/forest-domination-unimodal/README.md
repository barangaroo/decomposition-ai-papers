# Every finite forest has a unimodal domination polynomial (computer-assisted proof)

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. DOI 10.5281/zenodo.25770740. Preprint, not peer reviewed.

## What is proved

A set of vertices of a graph dominates if every vertex is in the set or has a neighbour in it. Let d_j be the number of dominating sets with j vertices.

**Theorem 1.** For every finite simple forest on n vertices, the positive values among d_0, ..., d_n increase strictly up to a maximum attained at one index or at two consecutive indices, and then decrease strictly. In particular the domination polynomial is unimodal.

This proves the case of trees, which M. Schaller (arXiv:2612.35698) describes as open "to our knowledge", of the conjecture of Alikhani and Peng that every domination polynomial is unimodal; the conjecture is reported to fail for some graphs with cycles. The proof combines a written argument with finite certificates checked in exact arithmetic by two independent programs each, and two independent enumerations of all trees with at most 24 vertices. No earlier enumeration is used.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file, PDF, Figure 1 and its script. |
| `verify/run.sh` | Runs every check in the order of the paper. |
| `verify/tilt.py`, `facets.py` | Proposition 1: tilt certificate, by elimination and by facet enumeration. |
| `verify/laplace.py`, `laplace_second.py`, `tilt.json`, `laplace.json` | Proposition 2: exponential estimate, stored weights and fresh weights. |
| `verify/variance/` | Proposition 3: variance induction, centred and raw moments, quadratic-form coefficients in `potentials.json`. |
| `verify/large.py`, `large_second.py` | Proposition 4: scalar inequalities for orders at least 800. |
| `verify/finite/` | Proposition 5: 1,487 certificates in `boxes.txt` for orders 40 to 799, coverage and two interval programs. |
| `verify/small/` | Propositions 6 and 7: certificates for orders 25 to 39, and two enumerations of all trees through order 24. |
| `verify/mixtures.py`, `stress.py` | Literal comparison of the marked construction on small trees; corruption and mutation tests. |
| `logs/` | Output of a full run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later with python-flint, SymPy, NumPy, SciPy and NetworkX; a C++17 compiler with signed 128-bit integers; GMP with its C++ interface (set GMP_PREFIX if it is not found; set PYTHON for another interpreter). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
sh run.sh            # full proof, about 634 seconds on one core of an Apple M5 Max
sh run.sh --short    # quick subset, about 15 seconds
```

The full run ends with

```
All checks of the proof passed
```

and stops with an assertion error at the first failed check.

## What is not checked by code

The written argument of the paper: the reductions in Propositions 1 to 7 and the assembly in Section 8. The programs check the finite certificates those reductions require.
