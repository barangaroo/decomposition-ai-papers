# An exact rational lower bound for the spin-1/2 pyrochlore Heisenberg antiferromagnet

Version 1, 2026-11-28. Aditya Reddy Pullagurla. Not refereed.

## Result

For H = J Σ_<ij> S_i·S_j (spin 1/2, nearest neighbours, J > 0), the ground-state energy per site in the thermodynamic limit satisfies

- pyrochlore: e0/J ≥ −54599/100000 = −0.545990 (prior best rigorous bound we found: −0.549832(8), Kránitz & Penc, Z. Naturforsch. A 2026, arXiv:2601.07800; gain +0.003842 against the central value);
- kagome (second test of the method, **not an improvement**): e0/J ≥ −46453/100000 = −0.464530. This is weaker than e0/J ≥ −0.454976 of Misguich & Bernu, Phys. Rev. B 71, 014417 (2005), Sec. III (stated there as −0.909952 for H = 2 Σ S_i·S_j, from a 24-site cluster).

The pyrochlore baseline was computed by its authors in floating point. Numerical estimates of e0 for pyrochlore are near −0.49, so most of the gap remains.

Method: an Anderson-type bound on one cluster (18-site "Crown*" for pyrochlore, 12-site star of David for kagome) whose operator also contains two- and four-spin terms that cancel over the lattice. Positivity of O − λI is certified in exact rational arithmetic in every SU(2) × symmetry block (pyrochlore: 232 blocks, largest 374 × 374, total dimension 2^18).

## Contents

- `paper/`: the note (LaTeX and PDF).
- `data/x82_spin_bounds.json`: eight certificates (tetrahedron, hourglass, Crown* two-spin, Crown* two- and four-spin; triangle, bowtie, star of David two-spin, star of David two- and four-spin).
- `verify/verifier_v1_py.py`: Python, integers and fractions only. Recomputes symmetry groups, term orbits, the lattice cancellation conditions, the block bases and block matrices, and checks every block certificate; rejects 8 corrupted certificates.
- `verify/verifier_v2_cpp.cpp`: C++20 re-implementation of V1 by the same team (same design, so not an independent method).
- `verify/run_verify.sh`: runs V1, V2 and the Lean build and audit.
- `lean/`: Lean 4.34.1, no Mathlib. Proves that the diagonal-dominance certificate implies x^T M x ≥ 0 for every integer vector x (positive semidefiniteness then follows by scaling and density, not formalised), and checks with `decide +kernel` the integer block certificates of the small clusters, the kagome star of David (36/36 blocks) and 137 of the 232 Crown* blocks, plus the integer sums of the cancellation conditions. **Lean does not connect these integer matrices to the spin operator or the lattice; that is checked only by V1 and V2.**
- `tools/reproduce_kranitz_penc_gate0.py`: floating-point recomputation (numpy, scipy) of the Kránitz–Penc Crown values from their published parameters.
- `logs/`: logs of our runs.

## How to verify

```
bash verify/run_verify.sh    # expected last line: == ALL CHECKS PASSED ==   (285 s on an Apple M5 Max)
```

## Notes on wording in the code

Comments and printed messages in the programs and Lean files come from the lab's first version and use some stronger or inexact wording ("RDM-SDP", "beating", "100%", "d_b <= 60"). The note and this README state what is shown: the certificate is an Anderson-type cluster bound with zero-sum counterterms; V1 runs the extra exact LDL^T check on blocks with d_b ≤ 52. In the certificate file, the description of `pyro_crown18_star_kp2` cites "Kránitz & Penc Eq. 57"; the value −0.550158(2) is in their Table 1 ("Crown*"), not Eq. 57. The highest-weight condition S+v = 0 is checked on every basis vector when the sector dimension is at most 512 and on the first vector otherwise.

## AI use

The certificates, programs, Lean development and a first report were produced by AI agents (Gemini, Google) in the author's lab. An independent review with Claude (Anthropic) re-ran the verifiers, rebuilt the space-group and cancellation checks with separate code, compared the claims with the literature, corrected several statements, and wrote the note and this README.

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
