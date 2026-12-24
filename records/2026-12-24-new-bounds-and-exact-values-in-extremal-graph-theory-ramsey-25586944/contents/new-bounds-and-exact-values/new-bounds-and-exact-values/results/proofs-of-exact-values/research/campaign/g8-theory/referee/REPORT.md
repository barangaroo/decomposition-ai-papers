# Referee report: g8-theory (upper bounds for ex(m,n;{C4,C6}))

## Verdict
**The method and the code at commit 29b493e: sound. I found no counterexample and no missing profile.**
**The ledger as a stored artefact: not reproducible as it stands.** 14 of its lines (0-based 14,19,21,25,27,29,35,37,41,43-47) carry CNF
hashes of older encoders. I re-proved those 14 lines with the current encoder, so no bound is in doubt, but the ledger must be regenerated.
The README proof is incomplete for the committed code: `joint` and `row_splits` are used and not described (derivations below).

What this verdict rests on: a line-by-line reading (A) and tests (B). It is not a formal verification. I trust CaDiCaL/cake_lpr and PySAT's
cardinality encodings. I did not re-run the refutations of ledger lines 49-63; I only rebuilt their CNFs and compared hashes.

## Versions
The live files changed at least four times while I worked. Frozen copies used:
- **C** = commit 29b493e (prof 7c73a8ec, penc b8e441b1, climb 3db9058c). All results marked C are for this version.
- **E** = the working files of 07:29-07:31 (prof 1dac0e76, penc 9c621538). Read by diff: C differs from E in prof/penc only by the `deadline`
  option and a variable name (`f_`) with the same value, so E results carry over; they are still listed separately.
- An earlier exhaustive run (489 graphs, 16,706 checks, 0 failures) was on the 07:16 files, before joint/row_splits; not counted below.
- At 07:58:31 the live prof.py and penc.py briefly had other contents (sha 29edbd0f, 3ae44dea) and seconds later were back. I did not see
  that content. A process started in that moment would have loaded it. Do not edit or mutate the live files while a certifying run can import them.
- Commit b0d8fd7 ("implication runs with recorded assumptions, discharge step") appeared later. **It is NOT refereed.**

## A. Mathematics against the code (C)
| item | result |
|---|---|
| Star bound, m*n, min-degree deletion in `Bounds` | OK. Replace each column by a star on its rows: the union is a triangle-free graph, so sum(d-1)^+ <= floor(m^2/4). b - floor(b/m) is nondecreasing, so the while loop is valid. |
| `Bounds` uses only earlier lines; equal m+n in parallel | OK. For cell (m,n) every use of U is at a smaller m+n, or at (m,n) itself, which only its own thread changes. Checked by replay. |
| K > U(M-1,N), K > U(M,N-1) | OK, enforced by `assert` (lost under `python -O`; use an explicit raise). |
| Lemma 1, j-smallest test, balanced claim | OK, also with some column degrees known and the unknown ones balanced (j-smallest of a union = min over the split, each part maximal when balanced). |
| Lemma 2 / dmax, transposed use dmax(N,M,b,a) | OK |
| Lemma 3 (1), (2), (3), rule d with t = max-1, max = a | OK. (2): code also uses n2 <= M-1 and w <= N, both true, not in README. |
| `joint` (new) | OK, derivation below |
| `profiles`: branch list, pruning (minrow, minlev), multiset order, w0, `compatible` | OK in both rules |
| `ok_final`: rem bounds, dp over tree subsets | OK. A chosen column adds len+1-j-z edges; level-3 columns meet exactly one tree row; edges are not counted twice. |
| `row_splits` (new) | OK, derivation below |
| `need(P,s,c)`, forced parents, key (branch, degree), limits p+s<=M, q+c<=N, default 0 | OK. The key is sufficient only because parents in Q lie in different branches; `build` guarantees this. |
| colmin; column with z<=3 rows; row with z=2,3 columns; parent in S0 or not | OK. If a further chosen column has its parent in S0 the true count is smaller than the left side, so the clause stays true. Restricting z only loses strength. |
| C4/C6 clauses, branch rule, sibling rule | OK |
| Degree flags | OK: rows exact, columns one-directional, and columns are only used in the direction that is forced. |
| `lights`, qr, qc, Dm = a, Cm = b cases | OK |
| w-bound: rule w; rule d with G; tree rows | OK. deg >= D forces G; skipped cases (w >= number of literals, C < D-1) are trivially true. A tree row without children satisfies the bound automatically. |
| Lex-leader with degree prefix | OK. One preorder (degree vector, then entries); column moves fix the degree vector; an adjacent row swap changes only two entries of it; skipping the second position of a pair is valid. |
| `rows=` argument | OK: the maximal representative has non-increasing row degrees. |
| Early returns [[1],[-1]] | OK: each is a true contradiction |
| climb: timeout -> split, all parts must verify, CELLTIME, `Late` | OK. No partial list can be returned; an exception leaves the ledger unchanged. |

**joint.** Put L_c = sum_{r~c} mu_r. The first and second part of Lemma 3(3) together equal sum_c [(t-1) L_c (d_c-1) + L_c^2] - sum mu_r^2 d_r.
Here b <= d_c <= Cm, sum d_c = K = bN+y, sum L_c = s, and 0 <= L_c <= g d_c with g = D-t >= max mu. `joint` minimises over exactly these
data, a relaxation of the real case, so the bound is valid. s <= xD since mu_r <= d_r-a. An infeasible minimum means that no graph has that
multiset. Taking the max with the old bound is valid.

**row_splits.** The true row-degree multiset is in `degseqs`, has W <= w, has maximum D in rule d and contains the tree rows. The difference is the
multiset of the outside rows, whose sum is the number of edges of H. So the splits cover all cases.

### Gaps in the written proof (none breaks the theorem)
1. `joint` is not in README.
2. `row_splits` and the `rows=` sub-case CNFs are not in README, and neither is the rule for reading ledger entries with `rows`.
3. Lemma 3(2) omits n2 <= M-1 and the discard of w > N. If no n2 is left, the degree is impossible.
4. "K > U(M-1,N) and K > U(M,N-1)" is assumed without saying that the driver takes K = U(m,n) and stops if this fails.
5. The Induction section omits the trivial bound m*n used in the code.
6. penc.py's docstring cites "Lemma 6"; it is Lemma 5.
7. The parallel use of cells with equal m+n needs the one-line argument in the table.
8. `need` relies on parents in different branches; this should be stated.
9. "Every CNF can be regenerated" (climb.py docstring) is false for the current ledger. A final ledger should record the code commit in each line.

Remark: such a graph is always connected. Otherwise identify one row of each of two components: girth >= 8 is kept and
K <= ex(M-1,N) follows. So the "disconnected graphs" test requested is vacuous.

## B. Tests (own code: rlib.py, t0-t7, replay, recert)
Method for B1/B3: take a real graph and a valid root, compute its profile independently, demand membership in `profiles`. Then move its residual matrix
to a maximal representative and demand that the CNF is satisfiable **with all edge variables fixed to that graph**. This is stronger than
plain satisfiability. Also demand that its outside degree vector is in `row_splits`, and test the split CNF on about 30% of cases.
U: true values (own SAT values, `own_ex.json`, 120 cells, all m+n <= 21), star bound only, and random non-monotone valid bounds.

| test | version | size | failures |
|---|---|---|---|
| B1 all graphs (up to iso; dedupe by an invariant, so a rare class could be skipped), m+n 4 to 16, stopped at (8,8), K=19 | C | 758 graphs, 26,534 root checks and CNF solves, 13,267 split memberships, 4,043 split CNFs | 0 |
| B1 random walks, m+n 16-21 | C | 233 graphs, 17 cells, 3,348 checks, 1,689 split memberships, 513 split CNFs | 0 |
| B2 full decision vs own ex, true U, m+n 4-20, all legal K up to ex+1, 4 configurations | C | 692 decisions (368 yes, 324 no), 13,884 profiles | 0 |
| B2 same, star U | C | 536 decisions (264/272), 9,998 profiles | 0 |
| Split equivalence: unsplit SAT = some split SAT, true U, m+n 4-19 | C | 11,683 profiles (8,047 SAT), 15,251 split CNFs | 0 |
| Split equivalence, star U | C | 7,809 profiles (5,925 SAT), 7,997 split CNFs | 0 |
| B3 witnesses and moved graphs, m+n 34-47, U = first 61 ledger lines | C | 20 graphs, 88 checks; 8 configurations timed out | 0 |
| rule-d w-bound, targeted: outside row with w > w(root) | C | 6 graph/side pairs, 10 checks | 0 |
| `joint` vs brute force; Lemma 3(3) with joint on real graphs | C | 648 parameter sets; 443 inequalities, 84 tight | 0 |
| B1 all graphs, m+n 15-17, complete | E | 586 graphs, 20,150 checks | 0 |
| B1 random, m+n 16-21 | E | 584 graphs, 27 cells, 8,111 checks | 0 |
| B2 true U, m+n 19-21 / star U, m+n 4-20 | E | 224 / 536 decisions | 0 |
| B3, m+n 34-43 | E | 38 graphs, 168 checks, 14 timeouts | 0 |
| B3, second half of the witnesses, m+n 26-43, stopped by the time limit (no final count) | E | 25 witness cells, 53 graphs | 0 |

SAT models in B2 were decoded and checked for size, K edges and girth. B2 "no" cases show completeness, not soundness.

**B4 mutations (C): 35 broken copies, 34 caught by the B1 test.** The miss was "w-bound unconditional in rule d": graphs that show it are rare.
The targeted test catches it on 6 of 6 cases. "No prefix" is caught only because my test picks the degree-sorted representative; that
mutant is itself a valid encoding, so this is not evidence of power. The 34 include off-by-one errors in Lemma 3, joint, row_splits, compatible, dmax, minrow,
rem, dp, need, colmin, both star inequalities, w, G, lights and the edge count.

**Ledger replay (64 lines; identical to the committed interim_ledger.jsonl).** With an independent U: K, a, b, order, verdict fields, profile cover
and completeness of splits agree on all lines. In lines 35, 46, 54, 55 the ledger lists more profiles than the current code produces (harmless superset).
Hashes: all 157 CNFs of lines 48-63 match. In lines 14-47 every CNF sampled (first 1 per line with current code, 14 of 14) mismatches.
**Re-proof:** all 48 current CNFs of those 14 lines are `s VERIFIED UNSAT` (version E, 42 s; see logs/recert.txt).
No ledger bound is below an own exact value (120 cells) or a known lower bound.

## Not covered
- Large-cell tests are few (B3), and slow configurations timed out there. Sizes above 21 rest on the reading, not on exhaustive tests.
- cake_lpr, CaDiCaL and PySAT were not audited. The true values above m+n = 21 used as U in comparisons come from the project's table.
- Ledger lines after the 64th and everything in b0d8fd7.

## Required before publication
1. Regenerate the whole ledger with one frozen commit and store the commit hash in it.
2. Add `joint`, `row_splits` and gaps 3-8 to README.
3. Referee b0d8fd7 separately if its implication runs are used.
