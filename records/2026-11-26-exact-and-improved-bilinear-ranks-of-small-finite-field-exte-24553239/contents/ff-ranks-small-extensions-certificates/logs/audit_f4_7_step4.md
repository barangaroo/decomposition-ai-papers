# Step 4 audit: 2-mode MI permutation search for the four [15,7,7]_4 classes

> Bundle note: copy of the auditor's VERDICT.md with absolute paths removed. In this bundle the swarm verifiers are in `verify/f4_7/swarm/`, the auditor's code in `verify/f4_7/audit/` (`mine/` -> `audit/round1/`, `step4/` -> `audit/step4/`), and their inputs in `data/f4_7/`.

**Verdict: Step 4 is independently confirmed.** My own exact search, which has sound symmetry breaking and is written from scratch, finds:
- (M0,M0) = **252** MI permutations;
- (M1,M1) = **7,920** MI permutations;
- **0** for every other pair. I ran all 16 *ordered* pairs, so each of the 8 off-diagonal unordered pairs was searched in both directions.

The full lists are **identical as sets** to the swarm-derived lists (`../mine/mine_X0.txt`, `../mine/mine_X1.txt`). Feeding *my* lists through the existing independent 3-mode reduction and sieve gives:
- 1,176 + 216,000 valid pairs, 3 + 5 gauge orbits, 32 representative triples;
- **0 survivors in all 192 sieve runs** (32 representatives and 160 random gauge checks; 4,782,969 scalings each).

With Steps 1–3 and 5 already independently confirmed in `../VERDICT.md`, **R_{F4}(D) ≥ 16 for every 7-dimensional division algebra D over F_4 is now independently verified end to end** (modulo the caveats at the bottom).

Note on the swarm's "8,172 MI permutations": 252 + 7,920 = 8,172. That is the total over the two diagonal pairs only, and my result agrees with it.

All files are in this directory. The swarm folder was not touched. No network access was used, and nothing was installed.

## 1. Exact reduction of "MI" to a k-set criterion (proved)

Let C_a and C_b be [15,7,7]_4 codes. Set C2 = π(C_b), meaning column j of G_b becomes column π(j). C_a and C2 are **mutually intersecting (MI)** when there are no nonzero u ∈ C_a and v ∈ C2 with disjoint supports.

**Lemma.** C_a and π(C_b) are *not* MI ⟺ there is a 7-set U of C_b-coordinates such that either
- U ∈ S7(C_b) and π(U) ∈ NI(C_a), or
- U ∈ NI(C_b) and π(U) ∈ S7(C_a).

Here S7 = supports of weight-7 codewords, and NI = 7-sets of coordinates whose generator columns are linearly dependent (non-information sets).

*Proof.*
- (⇒) Suppose u and v are nonzero with disjoint supports. Then wt(u), wt(v) ≥ d = 7 and wt(u) + wt(v) ≤ 15. So one of them has weight exactly 7 (both ≥ 8 would sum to 16).
  - Say wt(u) = 7 and T = supp u ∈ S7(C_a). Write v = xG2 with x ≠ 0, vanishing on T. So x is orthogonal to the 7 columns of G2 indexed by T, and those columns are dependent: T ∈ NI(C2) = π(NI(C_b)).
  - The case wt(v) = 7 is symmetric.
- (⇐) Suppose T ∈ S7(C_a) and the columns T of G2 are dependent. Pick x ≠ 0 orthogonal to them. Then v = xG2 ≠ 0 (since G2 has full rank), v vanishes on T, and v is disjoint from the weight-7 word with support T. ∎

Only weights (7,7), (7,8) and (8,7) can ever be disjoint, and the lemma packages all of them. The same lemma holds for any [n,k,d=k] codes with n ≤ 2d+1, which I use in the positive control (n = 8, k = d = 4).

**The lemma is not trusted blindly.** Every MI permutation reported is re-verified with the *definitional* test (`expand_verify.py`): all 4^7 − 1 codewords of both codes, all weights, a table "some codeword support ⊆ mask". `lemma_check.py` also compares the two predicates on 4,540 + 4,540 + 14×300 permutations, including all transposition-neighbours of 40 solutions per diagonal pair: **100% agreement** (`logs/lemma_check.log`). Tables (`prep.py` → `tables15.txt`):

| class | A_7 | \|S7\| | \|NI\| | weight distribution matches ../VERDICT |
|---|---|---|---|---|
| M0 | 336 | 112 | 1148 | yes |
| M1, M2, M3 | 405 | 135 | 1215 | yes |

## 2. Search algorithm and symmetry breaking (`mi.c`)

**Backtracking.**
- Assign π on the C_b-coordinates one at a time in a greedy order, choosing at each step the coordinate that completes the most relevant 7-sets (S7_b ∪ NI_b; 1,204 sets for M0 and 1,335 for M1–M3).
- When a relevant 7-set U becomes fully assigned, test π(U) against the codomain flags (S7_a, NI_a) by lookup in a 2^15 table, and prune if the lemma's forbidden pattern occurs.
- Every relevant U is tested exactly once, at the depth where its last element is assigned. So a leaf is reached iff π is MI.

**Symmetry group used.** G_a is the group of all permutations g of the 15 coordinates with g(S7_a) = S7_a and g(NI_a) = NI_a.
- I compute it with the same engine (`./mi aut`): |G| = 14, 60, 8, 120 for M0..M3.
- These groups are **identical as sets** to the auditor's PAut_semi groups (permutation parts), which were computed independently in `../mine/classes_check.py`.

**Soundness of the reduction.**
- If π is MI and g ∈ G_a, then g∘π is MI. The lemma's condition only involves membership of π(U) in S7_a and NI_a, and g preserves both families.
- The search restricts the image of the first ordered coordinate o_0 to orbit minima of G_a. It restricts the image of o_1 to orbit minima of Stab_{G_a}(π(o_0)), and so on down the point-stabiliser chain: value v is allowed iff g(v) ≥ v for every g in the current stabiliser.
- Standard argument: for any MI σ, pick g_1 ∈ G_a moving σ(o_0) to its orbit minimum. Then pick g_2 in the stabiliser of that point moving g_1σ(o_1) to its orbit minimum, and so on. The resulting gσ is found by the search.
- Hence **{all MI π} = G_a ∘ F**, where F is the set found.
- `expand_verify.py` forms G_a∘F, deduplicates, and verifies every element definitionally.

**Ordered pairs.** (a,b) and (b,a) are related by π ↦ π^{-1}, so the counts must agree. Running all 16 ordered pairs is therefore a built-in consistency check, and the 6 off-diagonal pairs of distinct classes are each verified twice with different groups G_a.

**Independent check of the symmetry breaking.** (M1,M1) was rerun with **no symmetry breaking at all** (`./mi nosym`, split over 2 cores by the depth-2 branch index). Result: see §4.

## 3. Results (all 16 ordered pairs; `logs/search_q*.log`, `raw/`, `X/`)

| ordered pair (a,b) | \|G_a\| | raw found | expanded \|X\| (verified MI) | nodes | swarm |
|---|---|---|---|---|---|
| (0,0) | 14 | 18 | **252** (0 non-MI) | 7.1e8 | 252 ✓ |
| (1,1) | 60 | 132 | **7,920** (0 non-MI) | 1.1e8 | 7,920 ✓ |
| (2,2) | 8 | 0 | 0 | 1.06e9 | 0 ✓ |
| (3,3) | 120 | 0 | 0 | 7.2e7 | 0 ✓ |
| (0,1) / (1,0) | 14 / 60 | 0 / 0 | 0 | 6.2e8 / 1.1e8 | 0 ✓ |
| (0,2) / (2,0) | 14 / 8 | 0 / 0 | 0 | 7.7e8 / 8.5e8 | 0 ✓ |
| (0,3) / (3,0) | 14 / 120 | 0 / 0 | 0 | 7.9e8 / 5.7e7 | 0 ✓ |
| (1,2) / (2,1) | 60 / 8 | 0 / 0 | 0 | 1.4e8 / 8.4e8 | 0 ✓ |
| (1,3) / (3,1) | 60 / 120 | 0 / 0 | 0 | 1.5e8 / 5.6e7 | 0 ✓ |
| (2,3) / (3,2) | 8 / 120 | 0 / 0 | 0 | 1.09e9 / 7.1e7 | 0 ✓ |

- In both diagonal cases raw × |G_a| = |X| exactly (18·14 = 252 and 132·60 = 7,920). So G_a acts freely on the left.
- Total MI permutations: 252 + 7,920 = **8,172** (swarm: 8,172 ✓).
- **Set equality:** `X/X_00.txt` = `../mine/mine_X0.txt` (252 = 252) and `X/X_11.txt` = `../mine/mine_X1.txt` (7,920 = 7,920). Those files are the swarm's 5 double-coset representatives expanded by the auditor's groups.
- Wall time: about 20 s (|G_a| = 120) to 6 min (|G_a| = 8) per ordered pair on one core. Total about 1 h of CPU.

## 4. Cross-checks and positive controls

- **No-symmetry rerun of (M1,M1):** this run searches all of S_15 with no group reduction. It took 6.75e9 nodes, about 20 min on each of 2 cores, and found 3,983 + 3,937 = **7,920** permutations. That set is **identical** to G_a∘F from the symmetry-broken run (`logs/nosym_11_compare.log`, `nosym/`). This independently confirms the symmetry reduction and the expansion on the pair that has solutions.
- **Genuine positive control** (`posctl.py`):
  - I built a rank-8 bilinear multiplication algorithm for F_{4^4}/F_4: evaluation at 0, 1, ω, ω², ∞ plus one degree-2 place via Karatsuba, then CRT and reduction mod f = x⁴ + ωx³ + x² + 1.
  - It is **verified exhaustively on all 65,536 products**.
  - Its mode codes C1 = C2 are [8,4,4]_4. Since a division algebra has no zero divisors, (C1, id·C2) must be MI.
  - Four methods all give **6,596 MI permutations of S_8**, identical lists (same md5), with **π = id among them**:
    1. my search without symmetry breaking;
    2. my search with G_a symmetry breaking and expansion (|G| = 2);
    3. the definitional SAT encoding (below);
    4. brute force over all 8! permutations with the definitional test.
- **(M0,M0) and (M1,M1) as positive controls on length 15:** the search finds all of the known MI permutations, the exact same sets as the swarm's.

## 5. SAT route (coordinator's suggestion): encoding validated, certification not feasible in the time box

- **Encoding** (`sat_mi.py`, `sat_cubes.py`):
  - variables x(i,j) ⇔ π(i) = j, with pairwise exactly-one constraints on rows and columns;
  - definitional MI clauses for every support pair (A ⊂ C_a, B ⊂ C_b) with |A| + |B| ≤ 15, namely ⋁_{i∈B, j∈A} x(i,j) ("π(B) meets A");
  - this needs no lemma: weights 7/8 suffice since 7 + 9 > 15.
- `sat_cubes.py` splits S_n into the n(n−1) cubes {π(0) = r, π(1) = s}. Within each cube it enumerates models with blocking clauses, then checks the final UNSAT's DRAT proof with `drat-trim` against the cube CNF, including the blocking clauses.
- **On the positive control** (n = 8): 56/56 cubes are DRAT **VERIFIED** and give 6,596 solutions, identical to the other methods. drat-trim correctly reports `s NOT VERIFIED` on a satisfiable formula with an empty proof.
- **On n = 15 it is far too slow:**
  - the uncubed (M3,M3) instance did not finish in 12 min;
  - a *single* depth-2 cube of (M3,M3) did not finish in 15 min (cadical195);
  - a depth-3 cube with the lemma-based encoding did not finish in 5 min (cadical195; kissat also unfinished).
  - Full certification would need on the order of 2,000 such cubes, so I stopped.
- **So there are no DRAT certificates for the 15-length pairs.** The trusted evidence is the exact search (§2–3), which:
  - agrees with two prior swarm implementations;
  - agrees with my own no-symmetry rerun;
  - is validated against brute force and a SAT/DRAT-verified positive control.

## 6. End to end: 3-mode reduction and sieve fed with *my* lists (`threemode_run/`, `logs/threemode.log`, `logs/sieve_all.log`)

- **Inputs:** `X/X_00.txt` and `X/X_11.txt` copied to `threemode_run/mine_X{0,1}.txt`, a classes JSON built from `../mine/classes.txt`, and the auditor's `threemode.py` and `sieve.c` (copied, recompiled).
- **3-mode reduction:**
  - class M_0: |X| = 252, valid 3-mode pairs = **1,176**, gauge orbits = **3**;
  - class M_1: |X| = 7,920, valid 3-mode pairs = **216,000**, gauge orbits = **5**;
  - in total 8 orbits × 4 Frobenius choices = 32 triples, plus 160 random gauge-check triples. The 192 generated sieve inputs are byte-identical to the auditor's earlier inputs.
- **Sieve:** **192/192 runs report sieve_survivors = 0 and exact_division_survivors = 0** (3^14 = 4,782,969 scalings each).
- Only classes M0 and M1 enter the 3-mode step. All three codes must be pairwise MI, and §3 shows every MI pair is (M0,M0) or (M1,M1), so the three modes are in the same class. Frobenius twists do not change MI, because MI depends only on supports and column-rank (matroid) data, which Frobenius preserves.

## Caveats

1. No machine-checkable certificate (DRAT) exists for the 15-length search. Correctness rests on my C code plus the cross-checks above. The symmetry reduction is used in the main runs, but the no-symmetry rerun of (M1,M1) checks it on the case with solutions. The 0-pairs were checked only *with* symmetry breaking, in both orientations with different groups.
2. The 3-mode reduction and sieve reuse the previous auditor's code (`../mine/threemode.py`, `../mine/sieve.c`), not new code. That was the requested design: "feed your own list into the existing independent 3-mode check and sieve".
3. The overall proof still relies on Steps 1–3 and 5 as confirmed in `../VERDICT.md`, including the classification into exactly 4 classes.

## Files
- `prep.py`: tables (S7, NI)
- `mi.c` / `mi`: exact search (modes `mi`, `nosym`, `aut`)
- `mi_fc.c`: forward-checking variant (used only for the aut cross-check, where it gave identical groups; slower for MI)
- `expand_verify.py`: expansion plus definitional verification
- `lemma_check.py`: lemma vs definition agreement
- `aut{0..3}.txt`: groups
- `raw/`, `X/`: lists
- `posctl.py`, `posctl/`, `brute.py`: positive control
- `sat_mi.py`, `sat_cubes.py`, `sat_lemma_test.py`: SAT route
- `threemode_run/`: end-to-end rerun
- `logs/`: all outputs
