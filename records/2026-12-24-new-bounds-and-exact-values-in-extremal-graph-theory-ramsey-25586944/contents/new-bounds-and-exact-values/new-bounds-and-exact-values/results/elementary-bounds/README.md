# Elementary upper bounds that settle "new" rectangular values (23 Dec 2026)

After the star-bound finding from the paper session, a two-lens sweep looked for classical or elementary upper bounds equal to `ex` on the rows marked **new** in the three rectangular tables. The two lenses were a literature search and our own derivations. An adversarial verifier then re-derived every hit. `check.py` is a third, independent recomputation. It uses no new table value and does not rely on the Afzaly–McKay lists being complete.

| Bound | Proof sketch | Rows settled |
|---|---|---|
| Star bound: ex(m,n) ≤ n + f_k(m), or with m and n swapped | Replace each column by a star on its neighbourhood. A cycle of length L ≤ k in the star graph lifts to a non-tree-like closed walk of length 2L. f_3 = ⌊m²/4⌋ (Neuwirth 2001, arXiv:math/0102210, Thm 1(ii)). f_4 = OEIS A006856 (Garnick–Kwong–Lazebnik). | girth 8: (6,12), (7,14), (8,17). girth 10: 18 rows, listed in CHECK_OUTPUT.txt |
| Integer Reiman bound + min-degree deletion z(m,n) ≤ ⌊z(m−1,n)·m/(m−1)⌋ | Σ_cols C(d,2) ≤ C(m,2), with balanced integer degrees. Deleting a minimum-degree row loses at most ⌊e/m⌋ edges. | Zarankiewicz (25,28)=141, (26,28)=146, (27,29)=155. The lower bounds are in Borsik 2025, so these values follow from print plus an elementary argument: **NOT-NEW**. |
| Afzaly–McKay totals E(N) + deletion | E(N) is stated as exact on the Afzaly–McKay page. This uses only E(N), not list completeness. | girth 8: (17,23), (18,22), (20,26), (20,27), (22,31), (22,32), (22,33), (24,36) |
| Star bound + deletion + 3-path count + distance-3 lemma | See `chk_8_14.py`; the verifier checked each step | girth 8: (8,14)=28 |

Every hit is ≥ ex for every table row (sanity check in `check.py`). No girth-10 row beyond the 18 star-bound rows is settled. Each remaining new row is 1 above every bound we tried: E(N), Neuwirth Thm 1(i), Hoory 2002, Reiman, and the full DP. The per-row margins are in `remaining_rows_bounds.csv`.

**Effect on the counts** (relabelled ELEMENTARY or NOT-NEW, no longer counted as new):
- girth 8: 3 + 1 + 8 = 12 rows. Unconditional new 17 → 13. Conditional new 54 → 46.
- girth 10: 18 rows. Unconditional new 42 → 24. Conditional new stays 31.
- Zarankiewicz: 3 rows. Conditional new 5 → 2, namely (23,25)=121 and (24,26)=129.

Later (girth-10 round 2, 23 Dec): (19,25), (19,27) and (20,29) were certified. None is elementary (best elementary bound is ex+1 in remaining_rows_bounds.csv), so girth-10 unconditional new is now 27 and conditional new 28.

Our SAT certificates for the affected rows agree with these bounds and remain valid as redundant proofs.

Reproduce: `python3 check.py` (output in CHECK_OUTPUT.txt) and `python3 chk_8_14.py`.

Note (24 Dec 2026): CHECK_OUTPUT.txt was written before `zarankiewicz-rect/exact_table.csv` relabelled (25,28), (26,28) and (27,29)
as not new (23 Dec); a fresh run therefore reports 0 new Zarankiewicz rows settled instead of these 3. The girth-8 and girth-10 lines are unchanged.
