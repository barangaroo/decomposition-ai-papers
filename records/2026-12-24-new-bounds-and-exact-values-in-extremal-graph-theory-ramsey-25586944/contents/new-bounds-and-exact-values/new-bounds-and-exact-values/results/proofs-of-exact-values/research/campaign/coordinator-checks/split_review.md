# Review of split.py (case split of one root, girth-10 configuration method)

Outside review, 23 Dec 2026, of the version in g10-theory 2fec906. **Verdict: sound with conditions.** No root closed by the split counts until defects 1 to 3 are fixed.

## Argument
VERDICT. The case split and the solving loop are sound: I found no lost graph and no way for certify_split to return "refuted" with an open case. The conditions concern the stored record. split.check() and referee_check.py do not yet enforce what a split record needs, so no split root should enter a cell file until defects 1-3 are fixed. At the time of the review no file in cells/ had a 'leaves' field, and only split.py and its identical copy split_new.py mention certify_split.

(1) COVERAGE. For each distance-3 column j, enc.cpp creates choice variables y_{j,0..nq-1} and one clause (y_{j,0} or ... or y_{j,nq-1}).
- A case adds only unit clauses "not y_{j,z}" for z != q. They are written as forbidden pairs (j,z,j,z), which enc turns into the clause {-y,-y}.
- The choices are NOT exclusive. y_{j,q} only forces "at least min(3,mult)" rows of each type, so one column can satisfy two choices. A model of the root CNF with two y's of one column true lies in no case. So the docstring's "the nq cases cover everything" is false for assignments but true for graphs.
- Argument for graphs: y_{j,z} occurs positively only in its at-least-one clause. Everywhere else (count implications, forbidden pairs) it occurs negatively. Take any model of the root CNF, keep one true y per column and set the others false. It is still a model, with the same graph. Now walk down the case tree, taking the child of the kept choice at each node. This ends in a leaf whose CNF the model satisfies. If every leaf is UNSAT, the root is UNSAT.
- The tree is complete because certify_split pushes all z in range(cols[j]). The forbidden-pair table only chooses which column to split next and never drops a child.

I checked the positive-occurrence property, the at-least-one clause and "case = root + units" on the generated CNFs (see tests).

(2) SYMMETRY. No conflict. The lex-leader clauses are already in the root CNF, and the cases divide the models of that CNF, lex clauses included. If a graph exists, README section 5 gives a lex-maximal labelling that satisfies the root CNF, and that labelling lies in some case. The split uses no further symmetry: sibling columns are not merged and no case is skipped as "equivalent". An error could arise only if someone later drops cases by symmetry. Then the lex order and the case order would have to be shown compatible.

This relies on the unsplit CNF being sound for the root, including its lex clauses and distance-3 lists. I read that argument and found no error, but I did not re-prove it.

(3) RUN-TIME CHECKS.
- A leaf is accepted only with solver rc 20, checker rc 0 and an output line exactly equal to "s VERIFIED UNSAT".
- A timeout or solver crash makes the program split that leaf further. When the budget or the columns run out it returns rc 0, "split unfinished".
- UNSAT with a refusing checker stops the root as unfinished. SAT returns rc 10.
- An encoder crash raises an exception, so all finished leaves of that root are lost, but nothing false is claimed.
- certify_split itself never compares a case CNF with the root CNF and never calls covers(). Completeness holds by construction of the stack. check() later tests the tree and regenerates the hashes, but it uses the same case() function.

(4) RECORD. A second person needs all of these:
- the cell, side, config and 'after' (the live set), to rebuild the root spec;
- the root CNF hash and the full list of leaves with their choices and CNF hashes;
- a verdict per leaf;
- the proof, or its hash plus solver/checker versions and time limits.

Stored by certify_split: root hash, choices, leaf CNF hash, proof hash, proof size, seconds. Side, config and 'after' must be added by the caller, and no caller exists yet. NOT stored: per-leaf verdict and return code (they are popped), leaf time limit, heap size, binary hashes, proofs. Solving again is therefore the only real recheck. It is possible from the record, but no existing script does it.

## Defects
- 1. (must fix before use) referee_check.py ignores 'leaves'. It looks only at the top-level verdict and the root cnf_sha. I put a split record into a copy of cells/20_22.json, once with one of its two leaves deleted and once with false leaf hashes. Both 'cell' and 'sha' modes accepted both files. Fix: if a record has 'leaves', call split.check on the rebuilt spec and require True.
- 2. (must fix) split.check() does not look at any verdict. It returned True for a record with verdict 'split unfinished' and rc 0, for a changed proof_sha, for proof_bytes=0, for a leaf marked 'not verified', and for a fabricated record in which nothing was ever solved. The cause is partly that certify_split deletes 'rc' and 'verdict' from each leaf. Fix: keep both per leaf, and have check() require the exact verdict on the root and on every leaf. Even then check() tests only consistency; it is no proof that anything was solved.
- 3. (must fix) No re-proof path for split roots. coordinator-checks/g10_theory_reprove.py solves the unsplit root CNF with a 600 s limit, so a root that needs splitting would be reported 'bad' (a safe failure, but not a recheck). Fix: for records with 'leaves', rebuild each leaf CNF, compare its hash, solve it again and run cake_lpr.
- 4. The top-level string 's VERIFIED UNSAT' of a split record is written by split.py. cake_lpr never printed it for the root CNF. Use a different word, such as 'all leaves verified', so that old tools reject split records instead of accepting them by mistake.
- 5. The documentation is wrong or missing. The docstring cites README section 4, 'Splitting', but README.md has no such paragraph. 'The nq cases of a column cover everything' needs the extra argument that choices may overlap and that surplus y's can be set to false. That argument depends on enc.cpp never using y positively elsewhere, so add a comment there.
- 6. Nothing at run time asserts that the case CNF is the root CNF plus the intended unit clauses. It held in every case I compared, but a small independent text comparison in check() would remove the reliance on case()/sections() parsing the spec by line position.
- 7. Robustness, not soundness: check() raises KeyError on an unknown column or on missing 'leaves' instead of returning False. An encoder crash loses all finished leaves. There is no partial save or resume. A checker failure on one leaf (for example too small a heap) abandons the whole root instead of splitting or retrying. The budget is tested only between leaves, so a run can exceed it by one certify() call.

## Tests
- Setup: all runs used a scratch copy (scripts common.py, t1.py, t1b.py, t2.py to t5.py; most logs t*.log). I pinned my scripts to one core and capped each run below 3 minutes. The enc binary has the same sha256 as a fresh compile, and cadical and cake_lpr match SHA256SUMS.
- CNF structure (t1, t1b): 16 refuted roots from 19_24, 20_22, 25_30, 21_21, 23_24 and 24_30. All 16 root hashes were reproduced. For 348 one-column cases the CNF was the root CNF plus exactly nq-1 negative units, with the same variable count. Those variables formed an at-least-one clause of the root and occurred positively nowhere else. 48 random cases of 1 to 4 columns also contained the whole root CNF plus the right number of extra clauses. The first t1 run hit its 175 s limit after two cells; t1b sampled fewer roots and columns per cell.
- Real graphs, exact planting (t2, two seeds, 'loose' hypotheses): 100 root/live-set pairs from 15 cell sides, 163 block moves needed to reach lex order. I worked out each graph's true column types with my own parser, fixed the graph in lex-sorted form and fixed all column choices to the true ones. SAT in 100 of 100. The 72 that had a column with more than one choice were also run with one wrong choice: UNSAT in 72 of 72.
- Real graphs, graph not fixed: for those 72, all cases of one random column were solved (258 cases). At least one case was SAT every time.
- certify_split on satisfiable planted roots (t5): 5 roots, each with splitting forced to depth 1 and to depth 2. All 10 runs ended with rc 10 and never 'verified', in one run after 23 other leaves had been refuted.
- Agreement with unsplit refutations (t3): four easy roots split at depth 1 (19_24 configs 419 and 417, 20_22 config 251, 21_21 config 1115) and three at depth 2 (20_22/251, 25_30/32, 19_24/419, with 4, 4 and 12 leaves). All were verified, the root hash equalled the stored one, and check() was True. For the three depth-2 records every choice vector lay in exactly one leaf, and 4 leaves of each were solved again with equal CNF and proof hashes. These roots are easy, so I forced the split by faking a timeout above the chosen depth.
- Damage noticed by check(): leaf removed, all leaves removed, leaf duplicated, leaf replaced by a copy of another, choice changed, leaf hash changed or copied from another leaf, root hash changed. Unknown column and missing 'leaves' gave a KeyError. Damage NOT noticed: see defects 1 and 2.
- Failure injection (t4): every call timing out, every call crashing, solver killed, checker killed, checker exiting 0 without a verdict, checker printing the phrase inside a longer line, solver returning 20 with an empty proof, checker refusing. All gave 'split unfinished'. An encoder crash gave an exception. A simulated timeout of the root and one leaf led to a further split and a complete tree of 6 leaves.

## Not checked
- No hard root was split. Every agreement test used roots that solve unsplit in under 1 s, with the split forced to depth 1 or 2. Deep natural trees, long budgets and memory limits on large proofs are untested.
- 22_33 was tried twice and hit the time limit both times, so nothing is claimed for it. 24_28 was not reached. The large one-sided cells 23_30 and 24_32 were not tried with the split.
- I did not re-prove the soundness of the unsplit method: lemmas, configuration lists, LP certificates, the lex-leader argument of README section 5, the distance-3 lists. I read them and relied on them. The planting tests support them for real graphs but are no proof. I did not run referee_check.py's own 'sound', 'plant', 'symtest' or 'enctest' modes; t2 is my own variant of 'plant'.
- CNF structure was checked on a sample of 16 roots, not on all roots. The code reading says it holds in general.
- cadical and cake_lpr were trusted as binaries; I compared only their hashes with SHA256SUMS. I did not test how cake_lpr treats the doubled literal {-y,-y} separately, only that it accepted proofs on CNFs containing such clauses.
- In t2, cells where local.Cell was too big were skipped without being counted.
- I did not test several split jobs sharing one work directory, a full disk, or a change of the enc binary during a run.
- Other jobs loaded the machine, so my timings say nothing about whether splitting is faster.

## Follow-up (12:05 UTC)
g10-theory 4ccf42e answers defects 1 to 5; I read the diff. `referee_check.py` calls `split.check` for every split root, `check` requires rc 20 and cake_lpr's exact line for every leaf, the root has its own verdict text, and `split.py reprove CELLFILE` solves every leaf again. The thread reports that seven kinds of tampered record are now rejected; I did not repeat that test.
**A split root may now count, provided that `reprove` is run on it here and prints the expected number of roots** (it skips cells stored with `sat_steps` in place of `sat`, so a printed 0 means that nothing was checked).
