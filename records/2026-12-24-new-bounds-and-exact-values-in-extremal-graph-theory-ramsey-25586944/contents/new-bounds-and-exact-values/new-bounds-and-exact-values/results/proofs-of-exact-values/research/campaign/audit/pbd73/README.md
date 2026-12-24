# PBD(73,{3,4}) with exactly eight triples

**Result.** There is a pairwise balanced design on 73 points with 434 quadruples and 8 triples, the triples forming the configuration 8_3; equivalently, K_73 minus K_{2,2,2,2} decomposes into copies of K_4.
Three designs: `pbd73_3_22.json`, `pbd73_1_739.json`, `pbd73_2_455.json`. `check73.py` (no code shared with the search or the construction): all 2628 pairs lie in exactly one block, for each of the three. Not refereed yet.

**Construction** (sketch by the coordinator and the second searcher in `coordinator-checks/pbd_referee/family_M_minus_4/PRIOR_ART.md`; pairs and counts verified here).
1. TD(4,17) - 2 TD(4,2): four groups of 17 points, two disjoint holes H1, H2 with 2 points in each group; 281 blocks; every pair of points of different groups is in one block, except the pairs inside H1 and inside H2, which are in none.
2. Add 5 points Q. On each group plus Q (22 points) put a (22,7;{4}) incomplete design with hole (H2 in this group) + Q: 35 blocks, from a Kirkman system on 15 points with one hole point added to each of its 7 parallel classes.
3. On H2 + Q (13 points) put the projective plane of order 3: 13 blocks. It covers the pairs of H2 and all pairs of the four 7-point holes.
4. The pairs of H1 between groups are left: K_{2,2,2,2}, which is 8 triples.
Points 4*17 + 5 = 73, quadruples 281 + 4*35 + 13 = 434.

**The new ingredient** is step 1. `itd.py` prescribes a group and solves the exact cover of the pair orbits by block orbits with CaDiCaL. A group of order 12 worked within seconds: a group of order 4 on the 17 points of each group (one fixed point,
the 4 hole points as one orbit, three further orbits of 4), times a rotation of three of the four groups. `compact_3_22.txt`: generators and base blocks; `itd17_*.json`: all 281 blocks.

**Consequence**, together with what the campaign records elsewhere (Colbourn, Rosa and Stinson 1991 for the other orders; designs for 28 and 37 and the nonexistence at 25 from other threads of this project; 85 from 28): for v = 1, 4 (mod 12),
v >= 13, a PBD(v,{3,4}) with exactly eight triples exists if and only if v is not 13, 16, 25. Only the order 73 was checked here.

**Prior art.** v = 73 is listed as open in the two sources the coordinator's notes cite (CRS 1991; Chee and Ling 2007), and those notes found no later source. I made no new search, and none for TD(4,17) - 2 TD(4,2) itself, which may be in tables of
incomplete Latin squares that the notes name as not read.

Files: `itd.py` search, `build73.py` construction, `check73.py` check, `compact.py` base blocks.
