# A second proof that the maximal rank of complex 4 × 4 × 4 tensors is eight

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25570053. Preprint, not peer reviewed.

Every tensor in ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴ is a sum of at most 8 simple tensors, and multiplication in the exterior algebra on two generators needs 8. So the maximal ordinary rank of complex 4 × 4 × 4 tensors is 8.

This result is not new. It was first stated and proved by K. Josefsson in the public GitHub repository github.com/kejace/maxrank-444: a manuscript dated 13 December 2026 and a Lean 4 formalization of the complex statement, both present in its first commit (1c26e55, 13 December 2026, 10:33 UTC). That manuscript proves the value over every algebraically closed field of characteristic zero. Atkinson and Lloyd (Linear Algebra Appl. 31 (1980), p. 21) reported 8 ≤ r(4,4,4) ≤ 9 over ℂ from unpublished work of Lloyd, and their Theorem 2 (rank at most 2n for an n × n × 4 tensor with nonzero squarefree slice determinant) is the criterion this proof uses. Open Math Results posted a proof of 8 ≤ r(4,4,4) ≤ 9, with the same exterior-algebra example, on 7 December 2026.

This archive contains a second proof, over ℂ, that reaches the upper bound by a different route: four rank-one terms covering a pencil of slices, the squarefree criterion applied to the adjusted complementary pencil, a reduction of all failures to one explicit tensor, and an eight-term rational decomposition of that tensor. By the author's account the argument was completed before the author read the earlier manuscript; its earliest dated record is from 16 December 2026, after that manuscript, and the archive contains no evidence of the order. Section 11 of the paper lists what the proofs share and what differs. We claim no priority.

## Contents

- `paper/maximal-rank-444-second-proof.pdf` and its Markdown source: the proof (Sections 2–8 and 10), the application to unambiguous local discrimination with 3 shared three-qubit GHZ states (Section 9), the comparison with the earlier proofs (Section 11), verification and limits (Section 12).
- `verify/check.py`: Python 3 with SymPy. Symbolic checks of the exterior multiplication and the substitutions in Proposition 2, the coefficients used in Lemmas 9 and 11, the normalization in Proposition 14, the eight-term decomposition of Proposition 15 and its two cubic determinants.
- `verify/stress.py`: Python 3 integers and fractions, independent of `check.py`. Recomputes both constructions, tests boundary cases, rejects 60 mutations of the decomposition, and checks that optimized Python is refused.
- `PRIOR_WORK_SWEEP_2026-12-23.md`: the dated prior-work search.
- `logs/`: output of a run from a fresh unzip of this archive.

## How to verify

From the unpacked directory, with Python 3 and SymPy installed (assertions enabled):

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 check.py
    python3 stress.py

Expected output:

    Exterior multiplication and both substitution parameters in each slice checked
    Bordered determinant and its constant, linear and mixed coefficients checked
    Two-slice companion and discriminant coefficient checked
    Nilpotent identity, shear, determinant and final normalization checked
    Eight rational terms and the two squarefree cubic pencils checked

    Both constructions recomputed independently, 60 mutations rejected, -O refused

On an Apple M5 Max each run took under one second. Do not run Python with `-O`: every check is an assertion, and both scripts refuse to run that way. SHA256SUMS covers every other file in the archive, including the logs. No network access is needed.

The scripts check the finite identities only. They do not check the case analysis, which is on paper, has not been formalized and has not been peer reviewed.

Licence: text CC BY 4.0, code MIT (see LICENSE). Text and code were produced with substantial help from AI systems; the author directed the work.
