# Referee report, g8-a: ex(13,16)<=40, ex(12,17)<=40, ex(14,17)<=44, ex(14,18)<=46, ex(14,19)<=48

All five confirmed. No error found that affects them.

Refereed: encode_root.py sha256 d29e16ea.., driver.py fdb74365.., README 0198cbfd.. (copies in snap/). These files changed during
the review (encoder now 8c99fbb4.., options --edgesum/--rcr/--ball). All 195 CNFs of the three main cells and their g8-a
dependencies regenerate from the snapshot and do not use the new options.

- a_cubes.py: own closure and cube list. 43/33/21 cubes needed, all have verified records, none missing or extra; same for all 16 cells.
- b_sound*.py: 28849 (graph, max root) tests with x fixed to an own canonical labelling, 0 failures; plus 78 at real size.
  4 deliberate encoder mutations were all detected. v2 options: 6862 tests, 0 failures.
- c_iso.py: ex on 23 oriented tiny cells agrees; iso classes agree on 10 cells.
- d_lb.py: 40, 40, 44, 46, 48 edges, girth 8.
- e_rerun.py / rerun.jsonl: all 97 cubes of the three cells and all 98 cubes of the g8-a cells they use rerun: CNF sha, proof sha, verdict all match.
- f_base.py: old ledger rows. Not rerun with a proof: (9,15)<=31 and (10,14)<=31 (CNF sha matches).
- g_own.py: own encoder with weaker symmetry breaking, bare solver: UNSAT on 33/33 (12,17), 21/21 (14,17), 41/43 (13,16)
  (not finished: 2,2,1,1 and 2,1,1,1,1), and on all cubes of (9,15) k=32, (10,14) k=32.

# Round 2 (snapshot snap2/: encode_root.py 8c99fbb4.., driver.py 4415f5c4.., README 77ef7145..)

All 30 cells of cells.jsonl confirmed; certified.csv, deps.csv and lb.json consistent for 3<=m<=14, n<=28. No error affecting a bound.
- a2_cells.py: own closure, cube list with the degree-sum lemma, option bounds; ledger files checked.
- b_sound_v2.py (6862 tests, round 1) and b3_pipeline.py (770 real-size tests of live cubes()/extra() plus encoder): 0 failures.
- e2.py, rerun2_*.jsonl: with rerun.jsonl, every needed cube of all 30 cells and every crosscheck cube rerun; all hashes and verdicts match.
- f_base2.py: old rows (9,13), (10,12) rerun, match. h_base.py/h2.py: nothing depends on old rows (9,15), (10,14), (11,13), (15,16)
  once the second proofs are used; those four old proofs were not rerun.
