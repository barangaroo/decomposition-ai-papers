# Four-dimensional sets of diameter one lying close to a plane split into five smaller pieces: partial cases of Borsuk's problem (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI: 10.5281/zenodo.25570324. Preprint, not peer reviewed.

Borsuk's problem in dimension four, whether every bounded set in ℝ⁴ of diameter 1 is a union of five sets of smaller diameter, is open. This archive proves five pieces for two classes of sets lying close to a two-dimensional plane:

- Theorem 1: every set of diameter 1 within distance 1607/4000 of some affine two-plane. This follows from a planar five-part bound listed as previously known by Tolmachev, Protasov and Voronov (arXiv:2210.12394v1, Table 1), which Lemma 6 reproves in exact arithmetic.
- Theorem 2 (computer-assisted): every set of diameter 1 whose closure contains three points at mutual distance 1 and which lies within 11/25 of the plane of those points.

Propositions 3 and 4 show that the product of a regular hexagon of width 1 with a disc of radius t has a five-piece cover of diameter less than 1 for t < 0.391337 and none for t ≥ 1/√6. These are partial cases; the general four-dimensional question is not decided here. See paper/borsuk-4d-near-plane.pdf or the Markdown source beside it.

## How to verify

Use Python 3.10 or later with assertions enabled; only the standard library is needed.

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 triangle_check.py data/triangle_cert.json   # Theorem 2, exact fractions
    python3 triangle_check2.py data/triangle_cert.json  # Theorem 2, exact semidefinite tests
    python3 triangle_replay.py                          # Theorem 2, integer replay
    python3 hexagon_split.py                            # Proposition 3, two vertex methods
    python3 hexagon_replay.py                           # Proposition 3 by areas; Proposition 4
    python3 product_obstruction.py                      # Proposition 4
    python3 planar_fans.py                              # Lemma 6 and Theorem 1, exact in Q(sqrt3)
    python3 planar_outer.py                             # Lemma 6, case enumeration and rational outer bounds
    python3 stress.py                                   # cross-checks, boundary cases, 30 mutations

The last lines printed are, in order,

    PASS zeta 11/25 boxes 1817 every squared diameter <= 0.999996 (rounded up)
    PASS2 zeta 44/100 boxes 1817
    Maximum times 10^15, rounded down: 999995170438130
    PASS zeta 391/1000 planar maximum 225523632237427/582116479702572 squared diameter 36343864398191414983/36382279981410750000 = 0.998944
    12-point product obstruction at h^2 = 1/6. All 220 triples checked.
    PASS: a set of diameter < 1 holds at most two of the twelve points, five hold at most ten
    At thickness 1607/4000 squared diameter below 49999717/50000000
    All five outer polygons pass at 1607/4000.
    Stress tests passed: 30 mutations rejected.

All programs together took about ten seconds on an Apple M5 Max (Python 3.15.3, one process). Every program refuses to run under `python3 -O`. The logs in logs/ come from a run on a fresh unzip of this archive.

The programs check finite inequalities: the certificate of Theorem 2, the vertex distances and areas of the hexagon split, the twelve-point count and the planar fans. The geometric reductions (Lemma 5, the case reduction of Lemma 6, the lifting step and the cone and Lagrangian arguments of Section 3.6) are proved in the paper and are not machine checked.

## Contents

- `paper/`: the paper (Markdown source and PDF) and the script that draws Figure 1 from exact vertices.
- `verify/data/triangle_cert.json`: five affine scores, 1817 dyadic direction boxes and the Lagrangian multipliers for Theorem 2.
- `verify/data/hexagon_walls.json`: the five affine scores of the hexagon split (the last two coefficients of each row are zero; the header value 354/1000 is a thickness used in an earlier auxiliary test and is not used by the proofs).
- `PRIOR_WORK_SEARCH_LOG_2026-12-23.md`: the dated literature search.

The text is licensed CC BY 4.0; the code is MIT licensed (see LICENSE). Cases 2, 11, 121 and 123 and the fans in `planar_fans.py` and `planar_outer.py` follow four of the five covering sets of Tolmachev and Protasov (Doklady RAN 499 (2021) 44–48, Table 1), whose partitions are published at https://github.com/Vosatorp/Partitions. Their fifth set has no published partition; the extra case here takes its place (see Section 3.2 of the paper). No file from that repository is included. Text and code were produced with substantial help from AI systems; the author directed the work.
