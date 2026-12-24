# Independent certificates for values that were already known or already claimed

**Scope.** Everything in the main table below is **NOT NEW**. Each value was already
published or claimed by someone else (credited below). We rebuilt each one ourselves and
checked it with code written from scratch. The value of this package is that second check:
witnesses that are verified exactly, and for the upper bounds either formally checked LRAT
refutations or an exact computation inside a hand proof.

One cell, R(C4, K_{2,19}) = 29, first looked new. A later referee found it was already claimed by Basmaci
(Zenodo 10.5281/zenodo.25023491, 9 Dec 2026, with a Lean proof) and by Stevanovic–Stankovic (Zenodo 25480691,
21 Dec 2026), so it is NOT-NEW. The section below is kept as an independent confirmation.

All checks were re-run on 2026-12-22 with the fresh checker in this directory (`check.py` and
`fastcheck.c`). The full output is in `CHECK_OUTPUT.txt`.

## The problems and why they matter

* **R(C4, K_{1,n}).** This is the Ramsey number of the 4-cycle against a star.
  * Equivalent form: R(C4, K_{1,n}) > N iff some C4-free graph on N vertices has minimum degree at
    least N − n.
  * It is a classical Parsons problem, tied to polarity graphs of projective planes.
  * Values and bounds: Radziszowski's dynamic survey *Small Ramsey Numbers* (DS1, rev. 18, Table
    IVa, §3.3.2) and Boza, arXiv:2409.12770.
  * f(39) was the only non-exact entry of Table IVa.
* **Zarankiewicz numbers z(m, n; 3, 4).** This is the most 1s in an m × n 0/1 matrix with no
  all-ones 3 × 4 submatrix (3 rows, 4 columns).
  * OEIS A006615 is the square case, a(n) = z(n, n; 3, 4) + 1.
  * The rectangular values m × 16 are the rungs of the row-deletion ladder used for the current
    bound on z(16, 16; 3, 4).
* **The discrete Heilbronn problem, OEIS A248866.** Place n points of the n × n grid so that the
  smallest triangle is as large as possible; a(n) is twice that area. OEIS lists a(3..13).
* **R(C4, B_n) and R(C4, K_{2,n}).** These are the 4-cycle against books B_n = K_2 + nK_1 and
  against K_{2,n}. The data are in DS1 rev. 18, §3.3.2(f) and §4.4. The upper bounds come from
  Boza–Radziszowski (arXiv:2311.13582, Cor. 10), Li–Lin–Peng, and Harborth–Mengersen (Australas. J.
  Combin. 13 (1996) 119–128).

## Results: NOT NEW, independent certificate

Every row in this table is **NOT NEW** (classification: NOT-NEW, independent certificate).

| value | previous best (published) | source of previous best / earlier claim | our certificate |
|---|---|---|---|
| R(C4, K_{1,39}) = 46 | 46–47 | DS1 rev. 18 Table IVa (WuSR / DyDz2). **= 46 claimed 2026-08-01 by GitHub `zach7036/c4-star-ramsey`** (unrefereed; spectral argument plus SAT) | 45-vertex witness; written reduction to 32 cubes; 32 LRAT refutations checked by cake_lpr, lrat-trim and our own `fastcheck lrat` |
| z(9, 16; 3, 4) = 86 | ≤ 86 (LRAT); ≥ 86 implicit in his 18 × 18 witness | Fan Ye: upper bound in Zenodo 24974938 (2026-12-08) / 24690390. A 9 × 16 submatrix with 86 ones of his z(18,18) ≥ 172 witness (Zenodo 24671075, 2026-11-30) gives the lower bound; he did not state it | 86-one witness; 1 LRAT refutation of k = 87 |
| z(10, 16; 3, 4) = 94 | ≤ 94 (LRAT); ≥ 94 implicit in his witnesses | Fan Ye: upper bound in Zenodo 24974938 / 24690390. For the lower bound, delete a degree-9 row of his 103-one 11 × 16 witness, or take a 10 × 16 submatrix of his 18 × 18 witness (Zenodo 24671075) | 94-one witness (Fan Ye's 11 × 16 witness minus a degree-9 row); 23 LRAT refutations of k = 95 (case split checked) |
| z(12, 16; 3, 4) = 112 | 111–112 as stated; = 112 implicit | Fan Ye: ≤ 112 in Zenodo 24974938. A 12 × 16 submatrix with 112 ones of his z(20,20) ≥ 206 witness (Zenodo 24671075) gives ≥ 112 | our own 112-one witness (found by SAT); upper bound by row deletion from z(11, 16; 3, 4) = 103 (Fan Ye) |
| R(C4, K_{1,51}) = 59 | 59–60 | Boza arXiv:2409.12770 (lower), Parsons (upper). **= 59 claimed by `zach7036/c4-star-ramsey`** (unrefereed; spectral) | 58-vertex witness; our re-derivation of the spectral proof, with ψ_d(7) recomputed by a second exact method |
| A248866(14) = 6 | not in OEIS (data end at a(13)) | claimed earlier by **lrspeiser / Invaria** and by **axiom-archivist** (Palomar registry) | our own 14-point witness; exhaustive searches at T = 7 (two different search schemes, one of them implemented twice), a CaDiCaL refutation checked by cake_lpr, and kissat |
| A248866(15) = 6 | not in OEIS | same earlier claimants | our own 15-point witness; exhaustive searches at T = 7 (two different search schemes, one of them implemented twice) |
| R(C4, B_17) = 28 | 27–28 | DS1 rev. 18; ≤ 28 by Boza–Radziszowski Cor. 10 and Li–Lin–Peng. **= 28 claimed 2026-12-21 by C. Hamilton** (ramseygraphs.org write-up 10; GitHub `hamiltoneyeinc/book-and-c4-ramsey`; Zenodo 10.5281/zenodo.25504249) | 27-vertex witness (found independently) |
| R(C4, B_19) = 30 | ≤ 30 (BoRa Cor. 10 with R(C4, K_{1,19}) = 24) | **= 30 claimed 2026-12-21 by C. Hamilton** (same preprint) | 29-vertex witness |
| R(C4, B_20) = 31 | ≤ 31 (BoRa Cor. 10 with R(C4, K_{1,20}) = 25) | **= 31 claimed 2026-12-21 by C. Hamilton** (same preprint) | 30-vertex witness |
| R(C4, B_15) ≥ 25 | 24–26 | **Hamilton (2026-12-21) claims the exact value R(C4, B_15) = 25**, upper bound by Lean 4 plus SAT/cake_lpr. Only our lower bound is independent; we did not attempt the upper bound | 24-vertex witness |

## R(C4, K_{2,19}) = 29: NOT-NEW (Basmaci, Zenodo, 9 Dec 2026); independent confirmation

* **Value: R(C4, K_{2,19}) = R(K_{2,2}, K_{2,19}) = 29.**
* Previous best: 28–29, from DS1 rev. 18 §3.3.1(f) [HaMe4].
* Our certificate is the 28-vertex witness `c4-small/k2_19_N28.txt`. It is C4-free, and in its
  complement every pair of vertices has at most 18 common neighbours, so the complement has no
  K_{2,19}. That gives ≥ 29. The upper bound ≤ 29 is Harborth–Mengersen [HaMe4], as listed in DS1.
* Proposed classification: **NEW-WEAK** (a gap-1 cell closed by an explicit witness; the upper bound
  is 30 years old). It has **not** been refereed. The coordinator should decide whether it moves
  into its own results directory.

**Prior-art check, done 2026-12-22. Nothing found.**

* **ramseygraphs.org:**
  * The Lookup, All Numbers and What's New pages cover classical R(s,t) only.
  * The Write-ups page lists 12 write-ups. None mentions K_{2,n}.
  * Hamilton's two C4 write-ups (no. 10 of 2026-12-21 and no. 12 of 2026-12-22) cover books only.
    We read their PDFs as text and searched them.
* **Leaps in Bounds:** our local copy of the repository (last commit 2026-12-21) has a Zarankiewicz
  family and a book-Ramsey family, but no C4 versus K_{2,n} family.
* **arXiv** (API search: "K_{2,n}" with Ramsey; quadrilateral with Ramsey):
  * The only 2026 hits are on K_{2,n} versus long cycles, for large n (arXiv:2604.02086 and
    2605.06253).
* **GitHub** (code search for K_{2,19} with C4 and Ramsey, and the list of recently updated Ramsey
  repositories):
  * The only hit is unrelated. It is in `eliottcassidy2000/math` and is about planarity.
  * `chrispbsmolen/ramsey-witnesses` re-checks survey Table IV but has no row beyond the survey's
    small cells.
* **DS1 rev. 18 §3.3.2(f)** (April 2026) still lists 28/29 for n = 19.
* **Dybizbański, JCMCC 87 (2013)** settles n = 14, 15, 18 only.
* **Limits of the check.**
  * We could not read the table of [HaMe4], which is an image in the scanned PDF.
  * We did not read every journal issue of 2026.
  * A lower bound of 29 is not implied by any of the book witnesses: B_n-freeness constrains only
    the complement's edges.

## Method

* **R(C4, K_{1,39}) ≤ 46** (`c4-star-39/reductions_note.md`).
  * A hypothetical C4-free graph on 46 vertices with δ ≥ 7 is shown, by hand, to be 7-regular with
    exactly 3 triangles at every vertex (Boza's argument for t_v = 3).
  * Labelling vertex 0 and its 2-ball gives a fixed set of unit clauses.
  * The coverage pattern of the two far vertices splits the problem into 32 orbit representatives
    (the cubes).
  * Each cube CNF has three parts: the C4-freeness clauses (one per 4-cycle of K_46), a Sinz
    sequential counter for deg ≥ 7, and the normalisation units.
  * CaDiCaL 3.1.1 produced an LRAT proof for each cube.
* **z(m, 16; 3, 4)** (`zarankiewicz/NOTE.md`).
  * Encoder `zenc.py` (pysat cardinality encodings). The symmetry breaking is lossless: row degrees
    are non-increasing, equal-degree rows are lex-ordered, and columns are lex-ordered.
  * A row-minimum argument (z(9,16) ≤ 86 gives every row of a 95-one 10 × 16 matrix degree ≥ 9)
    leaves 7 degree profiles. The tightest profile (10^5, 9^5) is split on the overlap of rows 0
    and 1.
  * z(11,16) and z(12,16) follow by deletion: a 113-one 12 × 16 matrix has a row of degree ≤ 9.
* **R(C4, K_{1,51}) ≤ 59** (`c4-star-51/SPECTRAL.md`).
  * The graph is 8-regular, and A² = 7I + J − D with D 2-regular.
  * A commutes with D, so θ² = 7 − μ.
  * Galois bookkeeping reduces the d ≥ 3 case to ψ_d(7) being a perfect square, which fails for
    3 ≤ d ≤ 59. The trace then gives −8 = 3(a − b), which is impossible.
* **A248866(14), (15).**
  * The witnesses were found by search; the minimum doubled area of each is 6.
  * The upper bound is an exhaustive search for n points with every |det| ≥ 7. Points go row by
    row, at most 2 per row and per column. A cell survives only if every triangle it forms with a
    chosen pair has |det| ≥ 7. Rows and columns give capacity bounds for pruning.
* **Books and K_{2,19}.** The witnesses come from SAT. The encoder has one variable per edge, C4
  clauses, and a counter on common non-neighbours. The upper bounds are cited.

## What the fresh checker verifies (`CHECK_OUTPUT.txt`)

`check.py` uses the Python standard library only. It compiles `fastcheck.c`, which holds a new LRAT
checker and the Heilbronn search. Neither shares code with the tools that produced the results.

1. **f(39).**
   * The witness is C4-free (codegree ≤ 1, plus a brute-force scan of all 4-sets) with δ = 6.
   * The 729 patterns form exactly 32 orbits, whose representatives are exactly the 32 cubes.
   * For every cube:
     * the SHA-256 matches `SHA256SUMS`;
     * every clause of the stored CNF falls into one of three classes, and each class equals our own
       specification written from the note: the units (538), the two binary clauses, the full set of
       489,555 four-cycles of K_46, and a textbook Sinz counter (AtMost-38 of the non-edges at each
       vertex), whose generator is self-tested exhaustively on small sizes;
     * the LRAT proof is accepted by `fastcheck lrat`.
2. **Zarankiewicz.**
   * All four witnesses are checked from both sides (3-row intersections and 4-column intersections).
   * The checker finds the 86-, 94- and 112-one m × 16 submatrices inside Fan Ye's square witnesses.
   * The degree-profile coverage of the z(10,16) split is re-enumerated.
   * The deletion arithmetic is checked.
   * All 24 LRAT proofs (z9 and z10) match `ALL_SHA256.txt` and are accepted by `fastcheck lrat`.
3. **f(51).**
   * The witness is checked.
   * ψ_d(7)² is recomputed as ∏_{e|d} (L_e − 2)^{μ(d/e)}, where L_e = r^e + r^{−e} and r + 1/r = 7.
     This is a different exact method from the resultant computation in Q(√5) used in
     `SPECTRAL.md`. It matches the logged ψ_3(7) = 8, ψ_4(7) = 7 and ψ_5(7) = 55, and a
     floating-point product for every d.
   * No value is a perfect square.
4. **Heilbronn.**
   * Both witnesses are checked.
   * `fastcheck heil` reproduces all OEIS values a(3..13).
   * It finds no 14- or 15-point set with all |det| ≥ 7.
5. **Books and K_{2,19}.** All five witnesses are checked: C4-free, and the largest book, or the
   largest K_{2,s}, in the complement is below the target.

## How to verify

    python3 check.py                      # witnesses, coverage, spectral norms, Heilbronn searches (~20 min)
    python3 check.py --quick              # everything except the Heilbronn searches (seconds)

To re-check the big proofs, add `--c4star DIR --zar DIR`. DIR is a directory holding the
`cnf/*.cnf.xz` and `proofs/*.lrat.xz` files, or the Zarankiewicz `*.cnf` and `*.lrat` files.

## Proof sizes (not in the repository)

* **R(C4, K_{1,39})**: 32 LRAT files.
  * Size: 1,028 MB uncompressed, 228 MB xz.
  * Twenty cubes need fewer than 2,000 lemmas each (0.1 MB). The largest proof (XXXYXY) is 142 MB.
  * The 32 CNFs are 24 MB each (1.2 MB xz).
* **Zarankiewicz**: 24 LRAT files in the logical chain, 2,258 MB uncompressed in total.
  * The z(9,16) refutation is 504 MB.
  * The largest z(10,16) case is 831 MB.
* Both sets are **available on request**. They can also be regenerated:
  * Re-encode with `c4-star-39/encode2.py PATTERN out.cnf` or with `zarankiewicz/zenc.py` (job
    lines in `jobs_z10.txt`). The SHA-256 of every CNF is recorded.
  * Run CaDiCaL 3.1.1 with `--lrat --binary=false`. The hardest cube takes about 1 minute; the
    hardest z10 case takes about 5 minutes.

## Caveats

* **f(39), f(51) and Zarankiewicz rest partly on hand reductions.** These are the structure lemma
  and normalisation, the rdlex completeness lemma and the row-minimum lemma, and the spectral
  argument. They are written out in the copied notes and were refereed by independent subagents,
  but they are not formalised.
  * For f(39), the checker ties the CNFs to an independent specification of the clauses.
  * For Zarankiewicz, the CNF semantics, including the symmetry-breaking encoding, are certified
    only by the original audit (regeneration from `zenc.py` with identical SHA-256; see `NOTE.md`).
    Our fresh checker re-checks hashes, LRAT proofs, case coverage and witnesses, not the encoder.
* **f(51) has no LRAT certificate.** The cube-and-conquer route was abandoned (see the c4-family
  write-up). The upper bound is a hand proof with one exact computation, which we did twice by
  different methods.
* **Heilbronn.**
  * The upper bounds rest on exhaustive-search programs. There is no stored proof object.
  * There are two search schemes:
    * row by row with row and column capacity pruning (`bt.c` in the attack session, and our
      `fastcheck heil`, written separately);
    * cell order with only the row cap (`hs.c`, verify session).
  * `fastcheck heil` uses the same scheme as `bt.c`. It was written separately after reading the
    description, and it visits exactly the same number of nodes (1,236,258,332 for n = 14). That
    cross-validates the two implementations, but it is **not** an algorithmically independent
    method. `hs.c` is the algorithmically different check.
  * For n = 14 there is also a CaDiCaL proof streamed into cake_lpr ("s VERIFIED UNSAT", proof
    SHA-256 73e23e6d…). It was not stored, and its CNF has no symmetry breaking.
* **z(9,16) = 86, z(10,16) = 94 and z(12,16) = 112 are implicit, not stated, in Fan Ye's data.**
  * His report (Zenodo 24974938, 2026-12-08) states z(9,16) ≤ 86, z(10,16) ≤ 94 and
    111 ≤ z(12,16) ≤ 112. It lists the matching lower bounds as open.
  * The lower bounds are already in his earlier square-case witnesses (Zenodo 24671075, CC-BY 4.0,
    copied verbatim as `zarankiewicz/fanye_zenodo24671075_witnesses_z_nn_34.txt`). Every m × 16
    submatrix of a K34-free matrix is K34-free, and:
    * his 18 × 18 witness contains 9 × 16 and 10 × 16 submatrices with 86 and 94 ones;
    * his 20 × 20 witness contains a 12 × 16 submatrix with 112 ones.
  * `check.py` finds these submatrices and prints the row and column indices.
  * The exact values therefore follow from data he published, so we classify them NOT-NEW. Our 9 ×
    16 and 12 × 16 witnesses are not taken from his data; the 12 × 16 one was found by CaDiCaL.
    They are an independent certificate, not a priority claim.
* **Book values** are lower-bound witnesses combined with cited upper bounds. Hamilton's preprint
  appeared one day before ours and claims the same four book values. R(C4, B_15) = 25 is his claim;
  we have only ≥ 25.

## Credit and competing claims

* **R(C4, K_{1,39}) = 46 and R(C4, K_{1,51}) = 59:** GitHub `zach7036/c4-star-ramsey`
  (f(39) claimed 2026-08-01; marked "not yet peer-reviewed"). It also sketches the spectral proof
  we re-derived for f(51). We copied no code from it. The 7-regularity and triangle structure
  follow Boza (arXiv:2409.12770, Thm. 4). Hamilton's 2026-12-22 preprint (ramseygraphs.org
  write-up 12) cites the zach7036 proof of f(39) = 46.
* **Zarankiewicz:** Fan Ye, Zenodo 24671075 (square-case lower bounds, 2026-11-30, whose witnesses
  already imply the three lower bounds above), 24690390 and
  24837112/24837201 (LRAT deposits), and 24974938 (report: z(9,16) ≤ 86, z(10,16) ≤ 94,
  z(11,16) = 103, 111 ≤ z(12,16) ≤ 112). `wit_11x16_103_fanye.txt` is his witness.
* **A248866:** lrspeiser / Invaria and axiom-archivist (Palomar registry) claimed a(14) = a(15) = 6
  first. The OEIS entry is by Gordon Hamilton, with a(10)–a(13) by Hiroaki Yamanouchi.
* **Books:** C. Hamilton, "Exact Quadrilateral-Book and Even-Gap Book Ramsey Values with
  Pure-Kernel Lean 4 Proofs" (2026-12-21; ramseygraphs.org write-up 10; GitHub
  `hamiltoneyeinc/book-and-c4-ramsey`). Upper bounds are by Boza–Radziszowski (Cor. 10),
  Li–Lin–Peng, and Wu–Sun–Radziszowski (star values).
* **Tools:**
  * CaDiCaL (A. Biere et al.);
  * cake_lpr (CakeML verified LRAT checker, Tan, Heule, Myreen);
  * lrat-trim (A. Biere).

## Files

* `check.py`, `fastcheck.c`: the fresh checker.
* `CHECK_OUTPUT.txt`: its output on 2026-12-22, with all proof sets present.
* `c4-star-39/`: `reductions_note.md`, witness `g45.txt` (edge list), encoder `encode2.py`, and
  `SHA256SUMS` of the 32 CNFs and proofs.
* `zarankiewicz/`:
  * `NOTE.md`;
  * witnesses `wit_*.txt`;
  * Fan Ye's square-case witness file (CC-BY 4.0, unchanged) `fanye_zenodo24671075_witnesses_z_nn_34.txt`;
  * encoder `zenc.py`;
  * case list `jobs_z10.txt`;
  * `ALL_SHA256.txt`, which also lists the hashes of 4 exploratory z(12,16) k = 112 refutations
    (P1–P4) that are not part of the logical chain.
* `c4-star-51/`: witness `g58_n51.txt` and `SPECTRAL.md`.
* `heilbronn/`: witnesses (as `x y` pairs).
* `c4-small/`: the four book witnesses and the K_{2,19} witness (edge lists).
