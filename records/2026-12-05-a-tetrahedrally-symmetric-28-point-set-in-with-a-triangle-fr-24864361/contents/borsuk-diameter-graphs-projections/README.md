# A tetrahedrally symmetric 28-point set in ℝ³ with a triangle-free 4-chromatic diameter graph, and covers of the hyperplane projections of the real projector set in ℝ⁹ by nine sets of smaller diameter

Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. Preprint, not peer reviewed.

## Contents
- `paper/borsuk-diameter-graphs-projections.tex`, `.pdf`: the paper (statements, proofs, verification, scope).
- `verify/tetra_verify.py`: exact check of the 28-point set: parameter enclosures, the 54 diameter pairs as exact identities, rational upper bounds below 1 for the other 324 pairs, no triangle, and chromatic number 4 by exhaustive search.
- `verify/tetra_cube_check.py`: independent exact check through the cubical model: builds the quotient graph from cube coordinates, identifies each edge with a unit expression by polynomial coefficients, bounds all other squared distances below 1 with separate enclosures, checks an explicit 4-colouring and the absence of triangles.
- `verify/proj_replay.py`: Proposition 4.2 of the paper: vertex enumeration of the polar polytope by integer Cramer's rule, block-norm bounds with integer square roots rounded up, and the strip estimate on dyadic squares. Also the spatial bound of Remark 4.3 (not used in the proof).
- `verify/proj_independent.py`: independent replay of Proposition 4.2 by rational Gauss–Jordan elimination, exact comparison of sums of square roots, and a concavity certificate on 160 triangles.
- `verify/rows.json`: the only stored data: nine rational planar row pairs, nine spatial rows, eight weight triples.
- `verify/run_all.sh`: runs the four verifiers. `verify/mutation_test.py`: runs corrupted copies and requires failure.
- `logs/`: logs of a run from a fresh unzip of this archive.

## How to verify
Python 3 standard library only. From the unzipped folder:

    sh verify/run_all.sh
    python3 verify/mutation_test.py

Expected: each verifier exits with status 0 and prints
- `28 vertices; exact diameter edges by type: {'AB': 12, 'BB': 6, 'BC': 24, 'CC': 12}`, `Other squared distances <= 8331704233 / 10000000000`, `No triangles. Exact chromatic number 4.`
- `Unit edges by polynomial: [12, 6, 24, 12]`, `All other squared distances bounded by 839721 / 1000000`
- `planar 72 distinct polar vertices checked`, `spatial 40 distinct polar vertices checked`, `375 dyadic squares separated on the closed strip`
- `planar 72 different polar vertices`, `spatial 40 different polar vertices`, `strip 160 triangles with mesh 12`

and the mutation test reports that both corruptions are rejected. Total runtime is under one second on an Apple M5 Max laptop (one thread). The scripts refuse to run with Python assertions disabled (`-O`).

## What is and is not checked by code
Every success line is printed after the assertions it reports. No saved verdicts are read; vertices, bounds and covers are recomputed each run. The code does not check the hand-written parts of the proofs: the three-colour obstruction in the cube model (the search in `tetra_verify.py` is an independent check of the chromatic number), Lemma 4.1, the small-middle-gap case of Theorem 2, the reduction of the large-gap case to Proposition 4.2, and Theorem 3.

## Licence
See `LICENSE`.
