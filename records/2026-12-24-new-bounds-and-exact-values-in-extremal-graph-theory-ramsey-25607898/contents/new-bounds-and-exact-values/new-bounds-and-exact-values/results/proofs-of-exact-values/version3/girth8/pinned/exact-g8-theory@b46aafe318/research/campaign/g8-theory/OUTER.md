# Girth-8 cells just outside the table (planning, 23 Dec 2026)

Lower bounds: Afzaly-McKay graphs (b46_all.tar.gz, sha256 0d704770...), each checked here for girth >= 8, edges and sides, plus deletion and pendant vertices. Only graphs are used, no completeness claim.
Upper bound before work: deletion from the table values and (22,26)<=78, (23,25)<=78. Refuting k edges gives the exact value, **as an implication**. Nothing below is audited.

| cell | best graph | refute k | profiles (best rooting) | degree pairs | left after LP |
|---|---|---|---|---|---|
| (26,36) | 109 | 110 | 3 | 5482 | 0, audit pass (`outer/`) |
| (25,34) | 102 | 103 | 3 | 1520 | 1, closed by one SAT step, audit pass (`outer/`) |
| (29,34) | 112 | 113 | 10 | running | |
| (27,32) | 102 | 103 | 12 | running | |
| (26,33) | 102 | 103 | 14 | running | |
| (30,33) | 112 | 113 | 17 | running | |
| (26,35) | 106 | 107 | 19 | running | |
| (31,32) | 112 | 113 | 68 | running | |

If all three 63-vertex cells (29,34), (30,33), (31,32) fall, then (30,34)=115, (31,33)=115 and (32,32)=115 follow by deletion.
