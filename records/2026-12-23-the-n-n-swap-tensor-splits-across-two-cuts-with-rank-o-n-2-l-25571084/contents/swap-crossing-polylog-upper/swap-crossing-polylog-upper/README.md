# The N × N swap tensor splits across two cuts with rank O(N^√2 (ln N)^(√2−1/2)) over every field

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25571084. Preprint, not peer reviewed.

Let P_K(N) be the least total rank of a decomposition of the N × N swap tensor into a summand of low rank across the cut (ij | kl) and a summand of low rank across the cut (il | kj), over a field K. Theorem 2 of the paper proves P_K(N) ≤ (C + o(1)) N^√2 (ln N)^(√2−1/2) over every field, with C = 2^(−3/4) π^(−(1+√2)/2) e^(√2/2) ≈ 0.302836, and the same bound times 2 for the complex Hurwitz sum-of-squares rank. Theorem 1 is the exact construction over the integers, Theorem 3 composes it along a binary tree for 2^r identity wires, and Theorem 4 gives a decomposition with entries in {−1, 0, 1} for M = 2. The construction combines Bulgaru's multi-color Neveu–Schwarz fermion lattice (Hexagon 2612.00814) with Pokutta's restriction of both alphabets to exact energy shells (Lemmata 2611.00018). The residue identity (Lemma 1) and the local limit estimates (Lemma 3) are re-proofs of Steps 1 and 2 of Bulgaru's proof of his Theorem 19.3. Step 2 there already contains a ratio estimate for consecutive shell dimensions and an upper bound, up to an absolute constant, for the sum of the shell dimensions of even energy, and his rank bounds already restrict the intermediate shells to even energy. New are the shell collapse (Theorem 1), the parity-sum estimate (3.6) as an asymptotic with constant 1 + o(1), which the constant C needs, a sharper error term in the ratio estimate, and Theorems 2–4. All proofs are in paper/swap-crossing-polylog-upper.pdf (Markdown source beside it).

## Contents

- paper/: the paper (PDF and Markdown source) and paper/figures/make_fig1.py, which regenerates Figure 1 (fig1.tex) from exact integer counts.
- verify/check.py: exact checks of Theorems 1, 3(1) and 4 on finite cases and the values of Tables 1 and 2.
- verify/stress.py: an independent recomputation that shares no code with check.py, with boundary cases and mutation tests.
- PRIOR_WORK_SEARCH_2026-12-23.md: the dated prior-work search.
- logs/: output of every command below from a fresh extraction of this archive.

## How to verify

From the unpacked directory, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/check.py --base
    python3 verify/check.py --mutate
    python3 verify/stress.py

The last lines of the four programs are

    [EXACT_VERIFICATION_OK]
    [BASE_CONTROL_OK] P(2) <= 2 and P(3) <= 4 at M = 1; P(4, 6) <= 8 (exterior algebra); single-species SOS at N = 2^64 has log2 = 102.459 with h = 803, as published.
    [ALL_MUTATIONS_CAUGHT] 4/4
    [STRESS_OK]

The full expected output is in logs/check.log, logs/base.log, logs/mutate.log and logs/stress.log. `python3 -O verify/check.py` stops with "Verification requires assertions"; logs/optimized_refused.log records this. Each program ran in under 20 seconds on an Apple M5 Max with one process. SHA256SUMS covers every other file in the archive, including the logs.

check.py builds the matrices of Theorem 1 and checks the identity (1.1) of the paper over the integers, and the complex sum-of-squares identity, for 20 parameter triples (d, M, V). It checks Theorem 4 for d = 2, ..., 7, the 4-wire case of Theorem 3(1) exhaustively for alphabets of size 2 and 3, and computes every value in Tables 1 and 2. stress.py rebuilds the operators as sparse matrices on bit-mask states with a different normal-ordering recursion, checks the operator identity (3.2) and identity (1.1) over Z, F_2 and F_101 for 14 triples, checks part (1) of Theorem 4 directly, recomputes all table values by another method and rejects five deliberate errors. Its last check is a floating-point sanity check of the asymptotic constant, not a proof. The programs do not check Lemmas 2 and 3 or the asymptotic statements of Theorems 2 and 3(2), which rest on the written proofs.

## Licence and disclosure

The text is licensed CC BY 4.0. The Python sources are MIT licensed (see LICENSE). Text and code were produced with substantial help from AI systems; the author directed the work.
