# Four-dimensional sets of diameter one with squared circumradius between 0.3655 and 0.3665 split into five pieces of smaller diameter (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 24 December 2026. DOI: 10.5281/zenodo.25596676. Preprint, not peer reviewed.

Borsuk's problem in dimension four, whether every bounded set in ℝ⁴ of diameter 1 is a union of five sets of smaller diameter, is open. Write r for the squared radius of the smallest ball containing the set. This archive proves:

- Theorem 1 (computer-assisted): every set of diameter 1 in ℝ⁴ with 731/2000 ≤ r ≤ 733/2000 is a union of at most five sets of squared diameter below 0.999998.
- Corollary 2 (conditional on Theorem 1.1 of Xiang, doi:10.5281/zenodo.25246007, a preprint that gives five pieces for r ≥ 0.36635): five pieces suffice for every r ≥ 0.3655.

The window 0.30922 < r < 0.3655 and the general question remain open. See paper/borsuk-4d-circumradius-band.pdf or the Markdown source beside it.

## How to verify

Use Python 3.10 or later with assertions enabled (standard library only) and a C++17 compiler (`c++`, or set `CXX`).

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 replay.py a        # replay A: double description, outward grid
    python3 replay.py b        # replay B: vertices from plane triples, separate expansion
    python3 replay.py stress   # 23 corrupted certificates, coefficient cross-check, -O refusals

`replay.py` compiles four small native helpers into `verify/.build` and `verify/chambers`, checks the SHA-256 of the certificate `verify/chambers/pilot.json` and asserts the result. The last lines printed are, in order,

    PASS replay A
    PASS replay B
    PASS stress

preceded by the band [731/2000, 733/2000], 107 parameter boxes, 424 chamber comparisons and the largest squared diameter bounds 36028325629965503/36028797018963968 (replay A) and 72057412812354803/72057594037927936 (replay B). The three commands took about one minute in total on an Apple M5 Max (Python 3.15.3). Every Python entry point refuses to run under `python3 -O`. The logs in logs/ come from a run on a fresh unzip of this archive.

The programs check finite inequalities: coverage of the parameter range, the deficit-mass bound for each box, the tangent and rounding steps, the vertex enumeration and the distance bounds. The geometric reductions (Lemmas 1–4, the polar-frame inequalities, the four-anchor reduction and the choice of compared pairs) are proved in the paper and are not machine checked.

## Contents

- `paper/`: the paper (Markdown source and PDF) and the script that draws Figure 1 from the certificate.
- `verify/chambers/pilot.json`: the certificate. For each of 107 boxes: seven integers l, u, a, b, L, U, S in units of 10⁻⁸ (squared radius, height of the four retained contacts, height of the omitted contact, deficit-mass bound), a branch code (0 direct score, 1 tilted rule), an option code (0) and the scores (Section 4 of the paper).
- `verify/chambers/verify_a.py`, `compare_a.py`, `cross_a.cpp`, `verify/polar/polar_a.py`, `sorted_a.cpp`: replay A. `verify/lib/fast_poly_dd.cpp`: its exact double-description clipper.
- `verify/chambers/verify_b.py`, `compare_b.py`, `cross_b.cpp`, `verify/polar/polar_b.py`, `sorted_b.cpp`: replay B. `verify/lib/ridges.cpp`: its plane-triple clipper.
- `verify/chambers/stress.py`: mutations and cross-checks; `verify/replay.py`: build and assertions.
- `PRIOR_WORK_SEARCH_LOG_2026-12-24.md`: the dated literature search.

The text is licensed CC BY 4.0; the code is MIT licensed (see LICENSE). The polar coefficient and height routines in `verify/polar/polar_a.py` are adapted from Chucheng Xiang's MIT-licensed release https://github.com/xccElephant/borsuk-4d-bounds (revision 769a466e0ec39f24f7e12fab6e4c1cf7fb309b04); its license is in `verify/polar/LICENSE.xiang`. The reduction follows Xiang's paper (Hexagon 2612.02070v1, Sections 2–4), which uses the polar frame and labels of Peng and Wu. Text and code were produced with substantial help from AI systems; the author directed the work.
