# Scaling the column-type method to m >= 16 (benchmark, no new cells claimed)

**(16,16) at 48 edges.** All 229 column types are `s VERIFIED UNSAT` with `colmin 2 --rowmin 2`, both from ex(15,16) <= 46. That took 65 s of summed solver time.
The slowest type is 3x16 (13.4 s, 81 MB proof). The ledger is `types_16_16_48.csv`; `audit.py` checks its cover and CNF hashes, and the independent
`referee_encode.py` also refutes all 229 (bare UNSAT, no row bound). The cell belongs to g8-d, which certified it separately, so it is not in `certified.csv`.
No counting filter and no sub-splitting were needed.

**What matters, in order**
1. *Deletion first.* If colmin * n > e, or the same on the row side, the cell needs no SAT at all.
2. *Both degree bounds.* Always pass `--rowmin e-ex(m-1,n)`. It cuts single-run times (bare solver, one run each):
   (16,16) 3x16 from 12.1 s (rowmin 0) to 7.7 s (rowmin 2); (17,17) at 52, type 4x1,3x16, from 9.3 s (rowmin 0) to 0.05 s (rowmin 3).
3. *Orientation.* Swapping the sides can change the number of types a lot.

`plan.py AMIN AMAX BMAX` does this bookkeeping. **It is a plan, not a proof**: it assumes the published values as goals, so each printed step may be cited only
once everything before it is certified. Outputs: `plan_16_20.txt`, `plan_21_29.txt`. "No table value" marks cells where only a deletion bound is known.

Not tested: run times beyond (17,17). Cells with colmin 2, such as (17,18) with 295 types or (18,23) with 383, are the likely hard ones for m <= 20.
