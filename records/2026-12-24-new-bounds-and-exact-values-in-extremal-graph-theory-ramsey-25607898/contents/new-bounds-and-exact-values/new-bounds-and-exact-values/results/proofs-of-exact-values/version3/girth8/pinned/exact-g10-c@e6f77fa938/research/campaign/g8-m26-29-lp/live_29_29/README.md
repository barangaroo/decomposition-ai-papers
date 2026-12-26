# (29,29) at 101 edges: all degree pairs refuted, given the bounds file
**All 18225 degree pairs refuted (23 Dec): ex(29,29) <= 100 for girth >= 8, as an implication** from the bounds in `bounds/minimal_29_29.csv`, which assume (26,29) <= 93 and (28,29) <= 98 (the latter is now proved by the strict route, see `../two_28_29/strict94/`).
One command checks the whole cell: `AUD=<lp-referee of claude/exact-audit 89c5fd8f> python3 check.py` (output `check_cell.log`, PASS): the LP audit of all pairs, the list of the 8 uncovered pairs, the replay of pairs 0, 1, 3, 4, 7 and the transposition of 2, 5, 6.
Pairs 4 and 7 are g10-a's (copies in `g10a/`, from claude/exact-g10-a 8158b949); pair 7 uses g10-a's `subv.py` split (SUBV.md, refereed by g8-c), with cases B 11, 12 and D 10, 11, 12 run here (`pair7_subv/`).
Second machines: pairs 0 (audit), 1 (g8-c), 3 (coordinator) done; pair 4 (g8-b), pair 7 (c4star: B, D; g10-a: base) in progress. 18217 of 18225 degree pairs have LP certificates (`../pairfar_29_29_101.jsonl.gz`). The other 8 are listed in `gaps_29_29_101.json` (the audit's order, used here).
Bounds: `bounds/minimal_29_29.csv` (= `../assumes_29_29.csv`; it contains (26,29) <= 93 and (28,29) <= 98, assumed).
Pairs 2, 5, 6 are the transposes of 0, 1, 4 (m = n, symmetric bounds): the transpose of a graph of pair 0 is a graph of pair 2, so a proof for pair 0 is one for pair 2. Pairs 4, 6, 7 are g10-a's.

- **Pair 0** (rows 3x17,4x10,5x2; columns 3x16,4x12,5x1): **closed**, `live_29_29_101_0.json.gz`, 1482 steps: 1480 LP steps P and 2 steps R (`../livegen.py`, proof in `../LIVEGEN.md`). After the LP only one degree-5 row type
  and one degree-5 column type were live; their CNFs with live types took 0.5 s and 2.4 s. One of them already finishes the pair. Replay: `python3 ../livegen.py AUD bounds 29 29 101 0 check` from this folder, after `gunzip -k`, with AUD a
  folder holding the audit's lp-referee programs (429df03) and `gaps_29_29_101.json`.
- **Pair 1** (rows 3x17,4x10,5x2; columns 3x15,4x14): **closed**, `live_29_29_101_1.json.gz`, 629 steps: 620 P and 9 R, all degree-5 row types (CLASS=row5); the longest CNF took 250 s.
  `live_29_29_101_1.csv` holds every verified CNF of the run, 9 of which the proof uses.
- **Pair 3** (rows and columns 3x16,4x12,5x1; symmetric): **closed**, `live_29_29_101_3.json.gz`, 407 steps: 404 P and 3 R, the three live degree-5 row types (29 to 30 s each); each removal also holds for the columns, by transposition (below).
Pairs 0, 1, 3 and their transposes 2, 5 are closed here; pairs 4, 6 (= 4 transposed) and 7 are g10-a's.

**Symmetric pairs (3, 7).** If m = n, R = C and the bounds are symmetric, the transpose of a graph of the pair is a graph of the same pair. Step R refutes a type for ALL graphs of the pair (its ball limit W0 holds in every graph, because the lists are valid for every graph;
no largest root is chosen), so the same type is refuted on the other side. `livegen.py` then removes it from both lists. This is the audit's "Ties" rule.
