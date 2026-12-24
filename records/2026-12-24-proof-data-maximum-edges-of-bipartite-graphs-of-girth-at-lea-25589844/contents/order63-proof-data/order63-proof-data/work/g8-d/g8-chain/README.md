# g8-chain: master check of the girth-8 table

`python3 chain.py` fetches the thread branches, reads every certified girth-8 ledger, and works out which of the 182 cells of
`exact_table.csv` are proved with no assumption left, and which refutations are still missing. It takes about 30 s, and exits 1 on any defect.

| option | effect |
|---|---|
| `--hashes all` | regenerate every CNF and compare the sha256. **Only this mode, without `--cache`, prints a total to quote**; every other run prints PROVISIONAL |
| `--hashes N` | the same for N random CNFs per ledger |
| `--cache FILE` | remember CNFs already regenerated, so that a run can be resumed. Key: hash, command, ledger row, every local file the encoder imports, library versions |
| `--work DIR`, `--no-fetch` | keep the checkouts in DIR; use the branches as already fetched |
| `--pin REGEX --by REPORT [--cell m,n ...]` | record the present files of a ledger as refereed |

## What counts as refereed
`refereed.csv` lists (file, sha256, referee report). An implication is *strict* only if **every** file it rests on is pinned at its present
content: records, encoders, generators. The list is not written by hand: an audit hook (`adapters.traced`, `trace/sitecustomize.py`) records every file below `research/` that the adapter, or any
Python process it starts, opens for reading. Encoders that are only run for `--hashes` are added with the local files they import (found by parsing). The one exception is a thread's own list of claimed
cells (`certified.csv`, `conditional.csv`), which can only restrict what is used. `refereed_counts.csv` holds the number of cases per cell seen by the referee; a different number removes the status. A row added or changed later loses the status until someone pins it again.
A thread's file is used at all only if that thread claims the cell in its own `certified.csv` (`conditional.csv` for g8-b's pairs; g8-m14 has only a README).
The 11 pair cells common to g8-b and g8-d are pinned because both runs agree row by row, proof hashes included (`crosscheck.py`).

## Status, 23 Dec 2026
**182 of 182 table cells, all 71 marked new**, on refereed files only, at the commits below; no unrefereed file adds a cell. Of the 71, 29 are one-line consequences of a neighbouring table cell by vertex deletion (elementary ones included), 42 are not.
Newest: (26,30)=95 and (29,32)=107, marked new (`REPORT_26_29.md`, `REPORT_29_32.md` in `../g8-d/lp-referee/`), and (28,30)=100, (29,31)=105, (29,33)=110, (30,30)=105, (30,32)=110, (31,31)=110 (`REPORT_28_30.md`, `REPORT_28_32.md`, `REPORT_ORDER63.md`). Before them: (26,29)=93, marked new (`../g8-d/lp-referee/REPORT_26_29.md`). Also (29,29)=100 (`../g8-d/lp-referee/REPORT_29_29.md`) and (30,31)=108 (`../g8-d/lp-referee/REPORT_STRICT_LP.md`). Before it: (27,27)=91, marked new (`../g8-d/maxroot-referee/REPORT.md`), and, not marked new, (28,28)=96 and (27,31)=100 (`../g8-d/lp-referee/REPORT_28_28.md`) with (27,28)=94 and (28,31)=103 by vertex deletion. Then (26,31)=98, (27,33)=105 (`lp/README.md`) and (28,33)=108 by vertex deletion, from proved bounds only. Also from proved bounds only: (27,29)=96, (27,30)=98, (28,29)=98, (28,32)=105, (29,30)=103 (`../g8-d/lp-referee/REPORT_STRICT_LP.md`). Outside the table: (25,34)=102 and (26,36)=109 (`../g8-d/lp-referee/REPORT_OUTER.md`).
Before them: (24,26)=82, (24,27)=84 (g8-b, mixed routes, with g8-e's `col4`), (25,28)=89, (25,30)=93 (g8-theory), (25,29)=91 (g8-b), (26,27)=89 (g10-c), (26,34)=104 (thread zar), all marked new, and (25,26)=85, (25,27)=87, (25,31)=96, (26,28)=92 by vertex
deletion, (26,32)=100 (thread zar, certificates only), (25,32)=98, (25,33)=100 (g8-theory), (26,26)=87 (g10-c), not marked new. Every SAT step of (24,26) was proved twice with equal hashes, and the audit thread has a second proof of (24,26), (24,27) and (26,26) with its own case split
and encoder (`claude/exact-audit` bc01ed6, `research/campaign/audit/lp-referee/MAXROOT.md`). Referee reports: `../g8-d/lp-referee/`.
**Hash check.** The total that can be quoted without reserve is **182 of 182 cells, all 71 marked new**: run with `--hashes all` and no cache on commit 39e92db8, 23 Dec, 22:36 to 23:58 UTC, 0 defects, 42,826 of 42,826 CNFs regenerated with the recorded sha256. Log with the commits of all branches: `logs/nocache_39e92db8.txt`.
Not in the 42,826: CNFs of root types in LP+SAT ledgers and of the live-type and largest-root proofs, which the check programs rebuild in every run, and the 257 root cases of (26,26) in g8-m26-29, whose hashes were regenerated separately (`../g8-d/lp-referee/resample_26_26.log`). The SAT solver and `cake_lpr` are not run again; second runs are listed in the referee reports.
A second run of this kind on b239a0a4 (23 Dec 23:58 to 24 Dec 01:24 UTC) gives the same total, 0 defects, 42,826 of 42,826 CNFs regenerated, none from a cache, and also has (27,36), (28,35), (29,34), (30,33), (31,32) <= 112 in strict mode. So these five bounds can be quoted without reserve as well. They add no CNFs to the count: their certificates are LP proofs and cases that the check programs rebuild. Log: `logs/nocache_b239a0a4.txt`.

**Next.** No table cell is open. The upper bound 112 for (29,34), (30,33), (31,32), (27,36), (28,35), used for 63 and 64 vertices, is pinned too (`../g8-d/lp-referee/REPORT_ORDER63.md`).

The commits that a run reads are fixed in `sources.csv`, so work on other branches cannot change a total; `--heads` moves them. The table below is an older copy for reading.

| branch | commit | ledger |
|---|---|---|
| claude/exact-g8-a | a9c791d14c | g8-a |
| claude/exact-g8-b | 8ef4da3995 | g8-b |
| claude/exact-g8-c | 524007f50d | g8-c |
| claude/exact-g8-d | bf3d79958f | g8-d |
| claude/exact-g8-e | 059a30e549 | g8-e |
| claude/exact-g8-theory | 76e2da2e69 | g8-theory |
| claude/exact-g10-c | 4d1fe4ebe8 | g8-m26-29 g8-row24 g8-m26-29-lp |
| claude/stoic-pasteur-l7fg7w | b13b398591 | g8-m14 |
| claude/exact-audit | 8462924030 | audit |
| claude/exact-zar | 05f279c781 | g8-hard |

`status.csv` has one line per cell: proved bound, rule and the missing refutations. `derivation.csv` has every bound with the exact values it uses.

## Method
Each ledger row becomes an implication "ex(a,b) <= v for the listed inputs => ex(m,n) <= g" (`adapters.py`). Cells are processed in order of
m+n. An implication fires only if every input is already proved. An input with m+n not smaller than the cell's aborts the run, so a circular argument is impossible.
Rules T, S, D, M, C (docstring of `chain.py`) are re-derived here for every cell and never read from a ledger. Rule C applies multi-deletion (up to 4 rows and 4
columns) and the distance-3 count to all pairs of degree sequences; Lemma M is the special case of minimum degree 3.

What is recomputed per ledger:
- **Every CNF record**: a 64-hex CNF hash, a 64-hex proof hash and the verdict `s VERIFIED UNSAT`.
- **Degree types and pairs**: own enumeration. For types the minimum column degree is read off the list itself and turned into the input it needs.
  For pairs the surviving list is recomputed from the *proved* bounds, so a list made with a bound that is not proved does not fire.
- **g8-a, g8-c, g8-e, g8-theory, g8-m26-29**: the case list is defined by the thread's written proof, so the thread's own generator is run and compared with the ledger.
- **g8-hard** (thread zar), **g8-b lp**, **g8-row24** (g10-c) and **g8-d-hard** (same method): only the thread's data files are used (for g8-row24 also g10-c's `star_lp.py` and `nbhd_lp.py`, whose small patch its certificates need and the audit thread read). The checker is `audit.py` with its modules as reviewed (88d2be5, kept in `../g8-d-hard/`), put together with the data in the private checkout (`g8-hard-data`, `g8-b-lp`). The g8-e files used as lemmas are frozen copies in `lemmas/`. (26,32) uses g10-c's reviewed patch of the two model files (`g8-hard-data-patched`). Cells whose ledger uses class or root caps (options `k`, `r`, added in 91ef6e2) are run with the thread's own code. For (26,34) that code is pinned as of c409aa4: caps reviewed in `g8-hard/REFEREE.md` (rounds 3 and 4) and, with its own programs, by the audit thread. It is run on the inputs of `minimal_m_n.csv` only (exact integer check of every certificate, every degree pair, every CNF hash of a used SAT step). Needs `scipy`. Its cache is keyed by cell, bound and content; the input file must have exactly the header `m,n,ex_at_most`. Test: `selftest_hard.py` (9 attacks).
- **(26,29) at 94 and (26,30) at 96** (`assembly`, `adapters.assembled`): LP certificates and root types from g8-b's `assembly/m_n`, checked with zar's `audit.chk`; every other degree pair needs a complete case split of g8-e (`col4/PROOF4.md`, `PROOF5.md`). Which split may close which pair is decided by own code (`split_fits`); g8-b's and g8-e's
  `assemble.py` are not used. A SAT row or two different CNF hashes for one case make a split unusable. The (26,29) split uses Lemmas D0, D6, D7 and D8 of `PROOF5.md`; Lemma D6's case list was checked by brute force (`../g8-d/maxroot-referee/ref_d6.py`), D8 is counted by own code. Both cells are pinned. Test: `selftest_assembly.py` (21 fit questions, 12 attacks).
- **(27,27) at 92** (`g8-m26-29-lp + audit split`): 3131 of 3136 degree pairs by g10-c's certificates, the other five by the audit thread's largest-root splits (`adapters.audit_split`, method in the audit's `lp-referee/MAXROOT.md`): its `maxcheck.py` is run on the
  cell's own input list; pairs 2 and 3 are the transposes of 0 and 1. Pair 4 (R = C) is closed by the replay of `maxties.py`, section "Ties" of the same file. Types split into cubes (`maxcube.py`) count if all 2^k cubes are verified. Test: `selftest_audit.py` (14 attacks on the finished splits of (24,27), three of them on cubes) and `selftest_ties.py` (16 attacks on the proof of pair 4). The same source takes (28,29) at 99 and (29,29) at 101 when their proofs are complete: route "Two sets", replayed by the audit's `maxtwo.py` (test: `selftest_two.py`, 15 attacks). Also (28,30) at 101: pairs 0 to 4 by g8-theory, pair 5 by g8-c's `maxlive.py` (step Q, `selftest_live.py`, 13 attacks), which (28,29) uses too. Both cells are accepted and wait for (26,29).
- **g8-d**: the two root covers are fixed in `adapters.py`, with their arguments.
- **Lower bounds**: all 182 witness graphs (sides, edges, girth), own code. No proved bound lies below a known graph.

`selftest.py WORK` damages the ledgers in 12 ways (missing case, blanked hash, changed verdict, wrong option, ...) and tests circular use, unproved
inputs, false bounds and incomplete pair lists. It also tests altered and invented files, incomplete ball sets, symbolic links, claim files read by child processes and non-Python programs. All 32 are caught.

## How much of this is new
**Table cells.** Of the 67 cells marked new that are proved, 12 are elementary (`results/elementary-bounds/` and `RESULTS.md`, "Follow-up sweep": (24,36)=104 is the twelfth, by deletion from the published totals E(N)). Of the other 55, 19 are one-line consequences: min-degree deletion from the *table value* of a
neighbouring cell gives them. Last column of `status.csv`. (Our proof still does more than that line, since it does not take the neighbour from the Afzaly-McKay lists.)

**Outside the table.** `outside.py` (output `outside.csv`) lists proved exact values of cells that are not in `exact_table.csv`, each with an explicit, re-checked graph. **None is to be quoted as new.** Most are implied
by print: star bound, the totals E(N), the complete Afzaly-McKay lists (no graph with these sides), and deletion. The rest is listed as "not implied by the lists", which is no novelty claim: of (15,21)=53, (15,24)=58,
(22,26)=78 and (23,25)=78 the first and the last have short arguments found by the coordinator's reviewers, and the cells with m <= 14 are probably known or easy.
What our proofs add is that they do not assume that the lists are complete.

## Limits
- `cake_lpr` is not rerun. The proofs were streamed and not stored; verdicts are as recorded by the threads.
- For the generator-based ledgers above, a fault in a thread's own generator would not be seen here. That is what their referees are for.
- "Missing refutations" follows the cheapest deletion route towards the table values. Another route may exist. The pair counts printed for each
  job assume its inputs hold and only indicate size.
- The audit thread refereed the logic at a03b597 (claude/exact-audit, `audit/chain-referee/REPORT.md`): PASS. Pinning, the claim rule and the hash cache were added afterwards at its request and are not refereed.
- A forged verdict next to a correct CNF hash cannot be detected without rerunning `cake_lpr`.
