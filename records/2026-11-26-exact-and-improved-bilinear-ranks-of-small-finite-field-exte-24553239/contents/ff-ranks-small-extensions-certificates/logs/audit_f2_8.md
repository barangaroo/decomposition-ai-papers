# Audit verdict: R_{F2}(D) >= 22 for 8-dimensional division algebras over F_2 (AES field F_{2^8})

Auditor: independent skeptical audit, 2026-11-26. Material audited (read-only):
the swarm folder `aes-field-exact-rank/` (REPORT.md, track_b_lb22/THEOREM_LB22.md,
verify_lb22_theorem.cpp, all_21_8_8_codes.txt, aut_groups.txt, verify/AUDIT_LOG.md, lit/).

## Verdict

**Main claim (R >= 22, hence R_{F2}(F_{2^8}) in [22,24]): PROVED (computer-assisted), with one caveat below. NEW.**

- Logic of the reduction: sound (checked line by line, see section 1).
- Their C++ verifier re-run here (3 threads): exit 0, every assertion passes, same counts as claimed.
- My own solver, written from scratch with no shared code, independently confirms the decisive final step.
  It finds all 7,776 MI copies for the AG(2,3) self-pair, tests all 30,236,976 unordered pairs of those copies
  with no Aut(C1) orbit reduction, and finds 0 MI triples. Positive controls pass.
- **Caveat (how far I re-derived it):** I did NOT re-derive the 77 UNSAT verdicts of the 2-mode step (Step 4)
  myself. My simple forward-checking solver could not finish most of the 91 class pairs within a 40 s limit
  (results in section 3). For Step 4 the evidence is their C++ run (reproduced here) plus the swarm's separate
  pure-Python verifier and one SAT+DRAT certificate (not re-run by me). The swarm built these checks with
  different code and different symmetry reductions, but the same agent swarm wrote all of them. For publication
  I would add one truly external check of Step 4, for example a SAT/DRAT certificate for every pair or a
  solver written by a third party.

**Secondary claims (C_8-Frobenius-invariant rank = 24; C_24/C_12 twisted-cyclic ranks >= 25):** meaningful and
correctly argued. The C_8 lower bound 24 needs no computation: a hand proof by phi^4-descent gives it (checked
below). A verified explicit invariant rank-24 decomposition gives the matching upper bound. The DRAT
certificates for C_24/C_12 were checked by the swarm's own checkers. I did not re-run them. These are side results
about restricted decomposition classes. They say nothing about whether R = 22, 23 or 24.

## 1. Logic check

1. **Codes, d >= 8, dimension exactly 8.** For x != 0, L_x is bijective and is a sum of wt(Phi_1(x)) rank-one maps,
   so wt >= 8 > 0. Hence Phi_1 is injective and dim C1 = 8. The same holds for C2. For C3 = im(Phi_3) with
   Phi_3(l)_r = l(c_r): the form l(xy) is nondegenerate, so wt >= 8 and dim 8. Correct (Lemma 2 of the published
   paper). A rank below 21 can be padded with zero terms (zero coordinates), so ruling out rank exactly 21 is
   enough. This is why B_1 > 0 codes must be handled, and they are.
2. **Mutual intersection (MI) is necessary for all three pairs.** (C1,C2): disjoint supports give xy = 0.
   (C1,C3): disjoint supports give l(xD) = 0, which forces l = 0. (C2,C3) is symmetric. Correct. Only condition (i)
   is used. The Schur-product condition is not needed.
3. **d = 8 exactly.** No [21,8,9]_2 code exists (Griesmer g(8,9) = 23 > 21).
4. **Completeness of the 13 classes.** Araya–Harada (arXiv:1807.03525; Cryptogr. Commun. 2020) **Table 12** lists
   "[21, 8, 8]  N = 13" (fetched and read here). Their classification covers *unrestricted* codes: the
   shortening method explicitly handles zero coordinates (their §3). So 13 includes the zero-coordinate code
   C20+0, consistent with the swarm's list (1 code with B_1 = 1 and 12 with B_1 = 0). Table 11 of the same paper
   gives [20,8,8] N = 1 (Dodunekov–Encheva), which the B_1 > 0 step uses.
   I checked all 13 supplied codes independently: each has rank 8, d = 8, and weight and dual distributions match
   THEOREM_LB22.md. They are pairwise inequivalent. The only pair with equal weight enumerators, file #1 and #5,
   differs in the invariant cov3 (1306 vs 1309) and in its weight-8 degree profile (`inv13.log`). So the swarm's
   list has 13 distinct classes and Araya–Harada say there are exactly 13, which means the list is complete. The
   swarm also re-derived the count from scratch (47 [13,7,>=4] residuals, then 13).
5. **B_1 > 0 step.**
   - Puncturing C1 = C20+0 at its zero coordinate gives C20. Puncturing C2 there gives a [20,8,>=7] code.
   - If the dual of that [20,12] code had d >= 5, a [20,12,5] code would exist. It cannot: shortening twice gives
     [18,10,5], and codetables.de gives d_max(18,10) = 4 (checked online). Their exhaustive search agrees.
   - So the dual contains a word f with 1 <= wt(f) <= 4. Every 4-set lies in a weight-8 word u of C20 (all 4,845
     4-sets are covered, checked by their verifier).
   - Then C2 restricted to supp(u) has rank <= 7, giving a nonzero v in C2 disjoint from u. The argument is
     correct and works for any pair, not only (C1,C2).
6. **Symmetry reductions.** In the 2-mode step, A is a fixed class representative and B = pi(B_rep). Relabelling
   A by Aut(A) on the left, or B by Aut(B) on the right, is lossless. It is a re-indexing of one global
   coordinate permutation, never an independent permutation per code.
   - The odd–odd reduction is sound. They branch on pi^{-1}(c_A) over Aut(B)-orbit representatives. The branch
     pi(c_B) = c_A reduces to "C20 vs a codim-1 subcode E" on 20 coordinates, which is a valid necessary
     condition, and all 4 orbits of E are covered. The other branches keep the left Aut(A) action because Aut(A)
     fixes c_A.
   - In the 3-mode step they fix C1 = rep with a single global relabelling. C2 and C3 range over *all* MI copies
     relative to C1, and C2 = C3 is allowed. This is complete, because every pair of classes other than
     (AG(2,3), AG(2,3)) is 2-mode UNSAT.
7. **Pruning rules.** Three rules are used. A weight-8 word needs 8 independent partner columns. A weight-9 word
   allows nullity at most 1. A dual word of weight <= 4 of B means those columns are dependent, so no weight-8
   word of A may contain their preimage. All three are valid necessary conditions.

No logical gap found.

## 2. Re-run of their verifier

`verify_lb22_theorem.cpp` was compiled here with `clang++ -std=c++20 -O3 -march=native -Wall -Wextra -pthread` and
run with 3 threads: **exit 0, 590 s** (log: `their_cpp_run.log`).
- Part 1: [17,9,5] found, and [18,10,5] does not exist (11,630,486 nodes).
- Part 2: 47 residual codes give 13 codes, with Aut orders as claimed.
- Part 3: positive control SAT, and all 4 codim-1 subcode orbits UNSAT.
- Part 4: 15 pairs excluded by cov2/cov3, 62 by search, 1 SAT ((#7,#7), 7,776 leaves).
- Part 5: 7,776 copies in 22 orbits, and 0 surviving triples.

The swarm's pure-Python verifier (`independent_verify_lb22.py`, about 10+ min of heavy parts) was not re-run.

## 3. My independent code (`mi_audit.cpp`, no shared code)

The solver is a backtracking search over bijections sigma: positions(A) -> columns(B).
- Pruning is sound forward checking: for every nonzero word of either code, the nullity of the assigned partner
  columns must stay <= wt - 8. I cross-checked it against a slow reference propagator and got identical node
  counts.
- Optional symmetry breaking uses only automorphisms that I verify myself.

Results:
- **AG(2,3) self-pair, full copy enumeration** (`own_enum_AG23_symB.log`): **7,776 distinct MI copies**, all MI
  with C1. Breaking used left Aut(B) only, which leaves the set of copies unchanged.
- **3-mode test, no orbit reduction:** all **30,236,976** unordered pairs (C2,C3) of copies, including C2 = C3,
  were tested and **0 are MI**. This independently confirms Steps 4 (survivor) and 5.
- **Positive controls** (`controls.log`):
  - F_{2^4} rank-9 decomposition codes [9,4,4]: 224 MI copies, and the triple test finds 5,896 MI (C2,C3) pairs,
    so the method does find triples when they exist. All pairs are SAT.
  - F_{2^5} rank-13 codes [13,5,5]: all 3 pairs SAT.
  - AES rank-24 decomposition codes [24,8,8]: pairs SAT.
- **2-mode sample** (`pairs_45s.log`, 40 s limit per pair): see the appendix. Most pairs timed out. My naive
  solver is much weaker than theirs, which uses double-sided stabilizer chains and D2–D4 propagation. No pair
  returned SAT except where expected. Every pair that finished agrees with their result.

## 4. Literature

- **Prior interval [20,24]:** Dumas–Lia–Sheekey, "Computational Explorations on Semifields", arXiv:2602.09577
  (Feb 2026), Table 1 entry F_{2^8} in [20,24]. The lower bound 20 is the code bound N_2(8,8) = 20 from Grassl's
  tables. The upper bound 24 is from Cenk–Özbudak, "On multiplication in finite fields" (J. Complexity 2010).
- **The user's own record R >= 21:** Zenodo 10.5281/zenodo.24528655 (no MI pair of [20,8,8] codes).
- **Novelty:** web searches found no claim of mu_2(8) >= 22. Nothing newer than DLS improves the lower end. The
  reference-lookup MCP was unavailable (hosted server busy). So the result is NEW as far as I can tell, and it
  supersedes the user's [21,24].
- **Upper bound:** I spot-verified an explicit rank-24 decomposition by running the MI pair test on its codes. The
  swarm verified 317 such decompositions. No rank-23 decomposition was found (Track A).

## 5. Secondary claims

- **C_8-invariant rank 24:**
  - Lower bound: tau = phi^4 is an involution with Im(1+tau) = ker(1+tau) = F_16. A tau-fixed rank-one term
    vanishes on F_16 x F_16, and each tau-orbit of size 2 collapses to one term of a decomposition of F_16
    multiplication. So 4 k_8 >= R(F_16) = 9, which gives k_8 >= 3 and R >= 24. The argument is correct and needs no
    computer.
  - Upper bound: an explicit invariant rank-24 decomposition was verified by the swarm. So the claim is "exact"
    and correct, but its content is modest.
- **C_24/C_12 >= 25:** this follows from the same descent argument plus SAT/DRAT on the few remaining splits.
  The swarm reports RUP-only DRAT checks with two checkers of its own. I did not re-run them. Plausible.

## Files

`their_cpp_run.log`, `mi_audit.cpp` (binaries mi_audit2/3/4), `own_enum_AG23_symB.log`, `controls.log`,
`inv13.py`/`inv13.log`, `mkctrl.py`, `ctrl_*.txt`, `pairs_45s.log`, `run_pairs.sh`,
`lit_dl/araya_harada.pdf` (+ `ah.txt`).

## Appendix: own 2-mode sample (file IDs of all_21_8_8_codes.txt; #4 = AG(2,3), #11 = C20+0)

There are 91 class pairs: 78 among the 12 codes with B_1 = 0, plus 13 pairs involving #11. With a 40 s limit per
pair and naive one-sided Aut(B) breaking, **20/91 were decided and 71 timed out**:
- **SAT:** only (#4,#4), the AG(2,3) self-pair. This is the swarm's unique survivor (their verifier ID #7).
- **UNSAT, 11 B_1 = 0 pairs:** (4,2), (4,7), (4,10), (4,12), (5,0), (5,2), (5,4), (5,7), (5,9), (5,12), (9,2).
  This covers every AG(2,3)-vs-other pair except (#4,#6), (#4,#8) and (#4,#0)/(#4,#1)/(#4,#3), which timed out.
- **UNSAT, zero-coordinate code #11 vs every even code** (#0, #1, #2, #3, #4, #5, #7, #9): trivial (1 node).
  Every coordinate of an even code lies in a weight-8 word, and the zero column of #11 cannot sit inside one.
  The pairs of #11 with the odd codes #6, #8, #10, #12 and with itself timed out. They rely on the swarm's
  [20,12,5]-nonexistence argument, which I checked by hand (section 1.5).

All decided results agree with the swarm's. None contradicts them. The 71 undecided pairs are covered only by the
swarm's own verifiers.
