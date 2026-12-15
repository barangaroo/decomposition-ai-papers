# Second-round audit, Target A: full independent exhaustion of R_{F5}(D) >= 13 for 6-dim division algebras over F_5

**Auditor:** second-round independent auditor, 2026-11-26. At most 8 threads; about 4 h wall clock on a shared machine (load average 20–28 from other users).
**Inputs used:**
- the 31 generator matrices `G31.txt`, copied from the first-round audit folder;
- for the M19 cell only, the first-round auditor's own pair enumeration (`../cell19_pairs_part*.bin`, `../cell19_sigmas.bin`);
- the first-round auditor's slow direct-determinant solver `../solver.h`, used as the reference in validation.

**Swarm material:** read only. Nothing in the swarm folder was modified. No swarm code was used. The only swarm number used is the per-row triple counts in `s3_exact_triple_counts.txt`, and only to *compare* against my own counts.
**Nothing was downloaded, installed, sent or uploaded.**

*[Packaging note: the auditor's VERDICT.md contained an unfilled placeholder `__RESULTS__` at this point. It has been replaced by the table that the auditor's own `summarize.py` produces from its logs (`logs/f5_6/audit/full/row*.log`); no numbers were edited.]*

| u | class | MI cosets (mine / swarm) | triples (mine / swarm) | match | solved | solutions | leaves | dead | avg nodes | solve s |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | M_30 | 3825878 / 3825878 | 8685791 / 8685791 | yes | 8685791 | 0 | 0 | 0 | 626.1 | 55.0 |
| 1 | M_28 | 2311576 / 2311576 | 10634015 / 10634015 | yes | 10634015 | 0 | 0 | 0 | 578.4 | 67.9 |
| 2 | M_27 | 1735776 / 1735776 | 6245383 / 6245383 | yes | 6245383 | 0 | 0 | 0 | 572.0 | 38.5 |
| 3 | M_2 | 2097850 / 2097850 | 18447132 / 18447132 | yes | 18447132 | 0 | 0 | 0 | 571.6 | 126.3 |
| 4 | M_16 | 3519256 / 3519256 | 88543130 / 88543130 | yes | 88543130 | 0 | 0 | 0 | 585.9 | 567.4 |
| 5 | M_1 | 1324016 / 1324016 | 9839358 / 9839358 | yes | 9839358 | 0 | 0 | 0 | 549.3 | 66.9 |
| 6 | M_6 | 1266960 / 1266960 | 11200039 / 11200039 | yes | 11200039 | 0 | 0 | 0 | 564.1 | 77.0 |
| 7 | M_25 | 3356708 / 3356708 | 109163683 / 109163683 | yes | 109163683 | 0 | 0 | 0 | 587.1 | 713.5 |
| 8 | M_8 | 1016016 / 1016016 | 9717348 / 9717348 | yes | 9717348 | 0 | 0 | 0 | 568.5 | 68.9 |
| 9 | M_23 | 872560 / 872560 | 7129315 / 7129315 | yes | 7129315 | 0 | 0 | 0 | 575.0 | 50.9 |
| 10 | M_0 | 1002971 / 1002971 | 12845403 / 12845403 | yes | 12845403 | 0 | 0 | 0 | 559.6 | 92.5 |
| 11 | M_9 | 1199828 / 1199828 | 19220919 / 19220919 | yes | 19220919 | 0 | 0 | 0 | 545.3 | 148.6 |
| 12 | M_15 | 1614904 / 1614904 | 32894438 / 32894438 | yes | 32894438 | 0 | 0 | 0 | 558.1 | 301.3 |
| 13 | M_26 | 837718 / 837718 | 8195490 / 8195490 | yes | 8195490 | 0 | 0 | 0 | 573.7 | 60.1 |
| 14 | M_29 | 1169210 / 1169210 | 16082413 / 16082413 | yes | 16082413 | 0 | 0 | 0 | 579.8 | 125.8 |
| 15 | M_21 | 1441014 / 1441014 | 30439382 / 30439382 | yes | 30439382 | 0 | 0 | 0 | 548.1 | 233.5 |
| 16 | M_3 | 913676 / 913676 | 13837386 / 13837386 | yes | 13837386 | 0 | 0 | 0 | 564.7 | 107.6 |
| 17 | M_4 | 1248392 / 1248392 | 26301147 / 26301147 | yes | 26301147 | 0 | 0 | 0 | 544.4 | 203.1 |
| 18 | M_11 | 954208 / 954208 | 14063966 / 14063966 | yes | 14063966 | 0 | 0 | 0 | 556.9 | 109.2 |
| 19 | M_12 | 1036720 / 1036720 | 15068364 / 15068364 | yes | 15068364 | 0 | 0 | 0 | 554.4 | 133.0 |
| 20 | M_13 | 786096 / 786096 | 8595352 / 8595352 | yes | 8595352 | 0 | 0 | 0 | 567.3 | 81.5 |
| 21 | M_14 | 901888 / 901888 | 12181844 / 12181844 | yes | 12181844 | 0 | 0 | 0 | 558.1 | 93.6 |
| 22 | M_5 | 463844 / 463844 | 3859685 / 3859685 | yes | 3859685 | 0 | 0 | 0 | 559.6 | 30.4 |
| 23 | M_7 | 526183 / 526183 | 5230402 / 5230402 | yes | 5230402 | 0 | 0 | 0 | 569.8 | 40.2 |
| 24 | M_17 | 520796 / 520796 | 4963631 / 4963631 | yes | 4963631 | 0 | 0 | 0 | 568.3 | 39.1 |
| 25 | M_22 | 459592 / 459592 | 3881305 / 3881305 | yes | 3881305 | 0 | 0 | 0 | 563.3 | 30.1 |
| 26 | M_24 | 594776 / 594776 | 6409031 / 6409031 | yes | 6409031 | 0 | 0 | 0 | 559.1 | 51.8 |
| 27 | M_10 | 458798 / 458798 | 5344402 / 5344402 | yes | 5344402 | 0 | 0 | 0 | 574.7 | 44.2 |
| 28 | M_20 | 413110 / 413110 | 4328862 / 4328862 | yes | 4328862 | 0 | 0 | 0 | 565.1 | 35.5 |
| 29 | M_18 | 335028 / 335028 | 4729851 / 4729851 | yes | 4729851 | 0 | 0 | 0 | 570.3 | 42.8 |
| 30 | M_19 | 201026 / 201026 | 4255516 / 4255516 | yes | 4255516 | 0 | 0 | 0 | 574.1 | 41.0 |

Triples solved to completion: 532333983 of 532333983 (100.00%)


## 1. The solver (`fs.h`, `fsfast.h`)

**Criterion (*).** This is the criterion of the first-round solver. Given generator matrices G1, G2, G3 (6×12), count the projective d ∈ (F5^*)^12 such that

  det( G1 · diag(d∘w) · G2^T ) ≠ 0  for every nonzero w ∈ C3 = rowspace(G3).                 (*)

### Method

- **Search space.** The DFS runs over e = d^{-1} (entrywise), with one coordinate fixed to 1. This loses nothing: (*) is invariant under d → λd, because each determinant scales by λ^6.
- **Variable order.** It is greedy per triple and bit-parallel. It maximises the number of constraints completed early.
- **Pruning.** The constraints are the weight-7 Cauchy–Binet constraints from **all three modes**, applied by forward checking: at each node, every constraint whose last active variable is the current one removes at most one value.
- **Leaves.** Every leaf that survives is checked with the exact criterion (*). This uses direct 6×6 Gaussian determinants over all 3,906 projective words of C3, the same check as the first-round solver.

### Pruning rules and their proofs

**Lemma 1 (Cauchy–Binet).** Let A, B be 6×12 and x ∈ F5^12. Then det(A diag(x) B^T) = Σ_{|T|=6} det A_T · det B_T · Π_{i∈T} x_i.

Let x = d∘w, where w is a codeword with support S, |S| = 7, and d is a vector of units. Factor out the nonzero Π_{i∈S} d_i w_i:

  det(A diag(d∘w) B^T) = (Π_{i∈S} d_i w_i) · Σ_{i∈S} β_i e_i,  with β_i = det A_{S∖i} · det B_{S∖i} · w_i^{-1}.

So this slice is singular **iff** Σ_{i∈S} β_i e_i = 0. This is a linear form in e.
- I derived this myself; it is the textbook Cauchy–Binet formula. It is mathematically the same identity that the swarm calls the "weight-7 lemma", but no swarm code or statement is used.
- **Checked numerically.** `validate.c` part B compares the direct determinant with the Cauchy–Binet value word by word: 12,150,000 checks, covering weights 7 and 8, all three modes, and random d on random M19-cell triples. **0 failures.**

**Lemma 2 (all three slicings are equivalent).** Let T = Σ_j d_j g1_j ⊗ g2_j ⊗ g3_j. Its slices are:
- mode 3: M3(z) = G1 diag(d∘G3^T z) G2^T;
- mode 1: M1(x) = G2 diag(d∘G1^T x) G3^T;
- mode 2: M2(y) = G1 diag(d∘G2^T y) G3^T.

Then: all M3(z), z ≠ 0, are nonsingular ⟺ all M1(x) are nonsingular ⟺ all M2(y) are nonsingular.

*Proof.* For square n×n matrices, "right kernel trivial" ⟺ "left kernel trivial". Write P_{12}, P_{13}, P_{23} for "T(u,v,·) ≠ 0 for all nonzero u, v" and its analogues for the other two pairs of modes.
- All M3(z) nonsingular ⟺ P_{23} (right kernels) ⟺ P_{13} (left kernels).
- All M1(x) nonsingular ⟺ P_{12} ⟺ P_{13}.
- All M2(y) nonsingular ⟺ P_{12} ⟺ P_{23}.

All three conditions are therefore equivalent. ∎

**Consequence.** Let w be a weight-7 word of C1, C2 or C3, and A, B the other two generator matrices. If its linear form vanishes at e, then by Lemma 1 a slice in that mode is singular. By Lemma 2, (*) then fails for this d. So removing such e loses no solutions.

**Lemma 3 (forward checking).** Suppose all active variables of the linear form except e_v are assigned. Then Σ β_i e_i = 0 holds for exactly one value e_v = −s/β_v, where s is the sum of the assigned terms. Deleting that value from the domain of e_v therefore removes exactly the assignments that Lemma 1 kills.

Two edge cases:
- A form with **all β = 0** is identically zero, so the triple is impossible. It is counted as "dead".
- A form with a **single nonzero β** never vanishes on units, so it is skipped.

**Completeness.** Every e that is never pruned reaches a leaf. Every leaf is tested with the exact criterion (*). So the count returned is exactly the number of projective solutions of (*).

### Validation

Logs are in `logs/` unless noted.

| Test | Result |
|---|---|
| `validate.c` part A: 600 random instances (n = 3..5, R up to 12, random G's) | slow first-round solver and fast solver agree for all 4 pruning configurations: 600/600, including 63 instances with >0 solutions (`validate.log`) |
| `validate.c` part B: Cauchy–Binet identity | 12,150,000 word checks with 0 failures. Of 6,000 random d, 6,000 were killed by pruning and 6,000 by the exact criterion; no pruning kill contradicted the exact criterion |
| `validate.c` part C: 60 random M19-cell triples | fast count = slow count on 60/60 (all 0) |
| `cmp_fast.c`: table-driven front end `fsfast.h` vs direct-minor front end `fs.h`, on 533 M19-cell triples | identical constraint multisets, identical DFS node counts, identical solution counts; sign-trick coset minor tables equal direct minors on all 924 subsets (`cmp_fast.log`) |
| `cmp_fast2.c`: the same comparison on 1,500 random class triples (a,b,c) with random σ, τ | 0 constraint mismatches, 0 node-count mismatches, 0 solution mismatches (`cmp_fast2.log`) |
| `leafcheck.c`: leaf data path of `fsfast.h` (τ-mapped words, σ-mapped G2) vs `fs.h`, 1,000 random (classes, σ, τ, d) | the number of nonsingular slices among all 3,906 words, and the leaf verdict, agree in 1,000/1,000 cases (`leafcheck.log`) |
| **Positive controls, sped-up solver** (`ctrl2.c`, `make_poscontrol2.py`, `logs/controls_fast.log`): genuine CRT/Karatsuba algorithms for F_{5^n} with C1, C2, C3 rescaled at random and a common random permutation. The planted scaling is recorded, and every pruning configuration is run | Counts are n = 2 (R=6): 640, n = 3 (R=6): 160, n = 4 (R=9): 96, n = 5 (R=12): 80, **n = 6 (R=15): 44**. These equal the first-round slow solver's counts exactly. **The planted scaling is among the solutions found, for every n, every seed (3 seeds) and every configuration.** |
| Negative controls (one column of C3 perturbed; n = 4, 5, 6 including R=15; 3 seeds; plus the first-round negative instances) | 0 solutions in every configuration |

### Speed

| Solver | Time per M19-cell triple, single core |
|---|---|
| First-round solver | about 40 ms (13.5k nodes) |
| `fs.h` generic front end | 1.1 ms (574 nodes; most of the time is minor computation) |
| `fsfast.h` table-driven | 36 µs, of which: build 12 µs, order 7 µs, DFS 17 µs. Coset minor tables are computed once per coset. |

## 2. M19 cell (priority 1)

`cellrun_generic.c` was run on 8 processes over the first-round auditor's own pair files: **4,255,516 triples**, solved by `fs.h`.
- **0 division algebras.**
- **0 leaves reached:** the 3-mode weight-7 constraints empty every search tree.
- 0 dead.
- On average 574 nodes per triple, 567 CPU-s per job (`logs/cell19_generic_job*.log`).

`rowrun` (u = 30) then re-enumerated the cell independently: 201,026 MI cosets and 4,255,516 triples. It re-solved the cell with `fsfast.h` and got the same results (0 solutions, avg 574.1 nodes).

## 3. My own reduction (`rowrun.c`) and its proof

For row u, let a be the class at rank u. Ranks order the classes by |PAut| decreasing, then id increasing.

1. **Automorphisms.**
   - Aut(S6(M_x)) is computed by DFS over S_12, preserving the family of weight-6 supports.
   - PAut_mon(M_x) is the set of those permutations p for which G_p · D · H^T = 0 has a solution D with all entries units (linear algebra over F5).
   - |Aut(S6)| = |PAut| for all 31 classes. The values match the first-round table: 660, 120, 96, 48, 48, 32, 24, 24, 16, 16, 12×5, 10, 8×6, 6×5, 4, 4, 2, 1.
2. **MI coset lists L_x = MI(a, x).**
   - A plain DFS over all σ ∈ S_12 keeps the σ for which no σ-image of a weight-6 support of M_x is the complement of a weight-6 support of M_a.
   - Leaves are deduplicated by the set of weight-6 supports of σ(M_x). This is valid because the support set determines σ·PAut(M_x), since Aut(S6) = PAut.
   - Check: the number of DFS leaves equals |L_x| · |PAut(M_x)| exactly, for every list.
3. **Orbits.**
   - PAut(M_a) acts on L_b by ρ·σ. Orbits are found by BFS with a generating set whose closure was checked to be the whole group.
   - σ runs over orbit representatives. τ runs over **all** of L_c that are compatible with σ, meaning σM_b and τM_c are MI, tested with 924-bit bitsets.
   - *Proof.* Given a triple (M_a, σ'M_b, τ'M_c), apply ρ ∈ PAut(M_a) with ρσ' = rep. Then ρM_a = M_a·diag, which is absorbed into d, and ρτ' ∈ L_c.
4. **b = c.** Only τ with orb(τ) ≥ orb(σ) is used.
   - *Proof.* If orb(τ') < orb(σ'), swap modes 2 and 3 (Lemma 2: the condition is S_3-symmetric). Then move the new σ to its representative. The image of the other code stays in an orbit with a larger or equal index.
5. **b = a ≠ c.** σ runs only over representatives of ⟨PAut-orbits, inversion⟩.
   - *Proof.* Swapping modes 1 and 2, then applying σ^{-1}, maps (M_a, σM_a, τM_c) to (M_a, σ^{-1}M_a, σ^{-1}τM_c).
   - Inversion is well defined on PAut(M_a)-orbits of L_a, because (ρσπ)^{-1} = π^{-1}σ^{-1}ρ^{-1} and π^{-1} ∈ PAut(M_a) acts on the left.
   - τ still runs over all of L_c.
   - This is the same scheme the swarm describes, but I wrote and proved it myself. Without rule 5 (column "noinv" in `logs/rowUU_cells.txt`) the counts are larger; those are also recorded.
6. **Validity of the canonical form.**
   - Any rank-12 algorithm gives pairwise-MI [12,6,6]_5 codes (first round, re-proved there).
   - Permute the modes so the class ranks are sorted.
   - Apply the monomial map that sends C1 to M_a. Its diagonal parts, and those of C2 and C3, are absorbed into d via G1 D1 diag(w) D2 G2^T = G1 diag(D1 D2 w) G2^T.
   - Row operations on any G_i change basis in that mode, so nonsingularity is unchanged.

**Recount against the swarm.** Every row run prints its MI-coset total and its reduced triple count. Both are compared with the swarm's `mi_ge_u` and `s3_triples` in the table above.
- High-symmetry row u = 0 (M30, |PAut| = 660): my count gives **3,825,878 MI cosets and 8,685,791 triples, both exactly equal to the swarm's.**
- My PAut-orbit count for that row is 6,634, against the swarm's "s3_orbit_tasks" 6,654. Their task unit evidently differs slightly from a plain orbit (e.g. how inversion pairs are split). The triple counts agree exactly.

## 4. Files

| Kind | Files |
|---|---|
| Solver | `fs.h` (generic core and front end), `fsfast.h` (table-driven front end) |
| Drivers | `rowrun.c` (my reduction plus solve, one row), `run_all.sh`, `cellrun_generic.c` (M19 cell) |
| Validation | `validate.c`, `cmp_fast.c`, `cmp_fast2.c`, `leafcheck.c`, `ctrl2.c`, `make_poscontrol2.py` |
| Control instances | `pos2_seed*.txt`, `neg2_seed*.txt`, `pos2_seed*_planted.txt` |
| Logs | `logs/row*.log`, `logs/row*_cells.txt` (per-cell counts), `logs/row*_solutions.txt` (empty = no solutions), `logs/cell19_generic_job*.log`, `logs/controls_fast.log`, `validate.log`, `logs/cmp_fast*.log`, `logs/leafcheck.log` |
| Summary | `summarize.py` produces the table above from the logs |
