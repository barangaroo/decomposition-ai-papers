# Unconditional certification by SAT

The new exact values in `../bipartite-girth8-rect` and `../zarankiewicz-rect` had upper bounds that rested on Afzaly–McKay's statement that their lists are complete. This directory removes that dependence for every cell we could reach, using checked SAT proofs.

## Result

- **17 of the 71 new values for bipartite girth ≥ 8, ex(m,n;{C4,C6}), are now unconditional:**

  (6,12)=21, (8,11)=23, (7,14)=26, (8,13)=26, (8,14)=28, (9,13)=28, (10,12)=28, (9,15)=31, (10,14)=31, (8,17)=33, (9,16)=33, (10,15)=33, (11,14)=33, (11,15)=35, (12,15)=37, (12,16)=39, (13,15)=39.

- **53 values listed by Afzaly–McKay are independently certified:** 29 for girth 8 and 24 for C4-free z(m,n;2,2).
- **353 smaller cells** (m+n ≤ 31, outside the table range) are certified as well. These form the chain the larger cells depend on.
- **Not reached:** the other 54 new girth-8 values and all 5 new Zarankiewicz values. Those need m+n ≥ 31 (girth 8) or m+n ≥ 48 (Zarankiewicz), where solves exceed 20 minutes even with pruning. They stay conditional.

There are 423 certified cells in total, listed in `certified_cells.csv`. Each row records:
- the CNF hash, proof size and proof hash;
- the checker output, "s VERIFIED UNSAT";
- the solve time;
- the values it depends on.

Proofs were deleted after checking because they are large. They can be regenerated from `encode.py`.

## Method

`encode.py m n E fam [rowdeg coldeg]` writes a CNF stating that an m×n 0/1 matrix exists with:
- no C4 (fam 4), or no C4 and no 6-cycle (fam 46), as direct clauses;
- at least E ones (sequential counter);
- rows and columns in non-increasing lexicographic order;
- optionally, every row with degree ≥ rowdeg and every column with degree ≥ coldeg.

`bottomup.py` works through the cells in order of increasing m+n:
- For each cell it refutes value + 1 with CaDiCaL 3.1.1 (`--lrat=true`) and checks the proof with cake_lpr.
- Degree bounds come only from cells certified earlier in the same run: rowdeg = E − V(m−1,n) and coldeg = E − V(m,n−1). Deleting a sparser row would leave more ones than V(m−1,n) allows.
- Lower bounds come from the certificate graphs in the table directories, which were verified independently, or from SAT models for small cells.
- `pass1_no_pruning.tsv` is the earlier run without pruning. It certified 12 of the same cells and timed out from m+n = 25.

Binaries: `cadical` and `cake_lpr` come from branch `claude/stoic-pasteur-l7fg7w` (`research/f42-work/bin`), with SHA-256 values in `SHA256SUMS`, checked before use.

## Referee (`verification/`)

An independent agent with its own encoder (no pysat) checked the method and re-derived 51 cells:
- **Lex symmetry breaking is sound.** It is Lubiw's doubly lexical ordering turned 180°. The referee proved this and also tested it exhaustively.
- **Degree pruning is sound.**
- **The dependency chain is consistent:** all 784 references resolve, it is well-founded, and there are no mismatches.
- **Re-proofs:** all 51 cells re-proved UNSAT and checked by cake_lpr, including all 17 new cells. All 51 are SAT at their value, which rules out an encoding that is trivially UNSAT.
- **Certificates:** all 17 new-cell certificates were checked.

Log: `REFEREE.txt`.
