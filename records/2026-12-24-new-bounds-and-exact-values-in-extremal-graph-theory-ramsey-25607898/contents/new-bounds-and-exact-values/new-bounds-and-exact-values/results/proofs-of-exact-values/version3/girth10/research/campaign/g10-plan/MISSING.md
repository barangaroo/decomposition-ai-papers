# Girth 10: master list of missing refutations (10:27 UTC, 23 Dec 2026)

Made by `master.py` from the inputs that each thread **recorded**, read from its branch. A result counts only when everything it assumes
is reached from the shared ledgers, g10-theory's cell files, the star bound (A006856) and minimum-degree deletion. Bookkeeping, not a proof:
it trusts each thread's record and does not say whether it was refereed.

| target | smallest sets of cells still to be proved |
|---|---|
| (23,30)=72 | (23,30) |
| (23,31)=74 | **none** |
| (24,30)=74 | (23,30) or (24,30) |
| (22,33)=75 | **none** |
| (23,32)=75 | (23,32) |
| (23,33)=77 | (23,32) |
| (24,32)=77 | (23,30)+(23,32) |
| (24,33)=79 | (23,30)+(23,32) |
| (25,32)=79 | (23,30)+(23,32) |
| (26,32)=81 | (23,30)+(23,32)+(26,29) |
| (27,31)=81 | (27,31) |
| (27,32)=83 | (27,31) |
| (29,30)=83 | (29,30) |

All 13 targets: **5** cells: (23,30)+(23,32)+(26,29)+(27,31)+(29,30)

| implication record | thread | unproved inputs it reads (now proved bound in brackets) |
|---|---|---|
| (25,25)<=68 | g10-plan @here | none |
| (23,29)<=71 | g10-plan @here | none |
| (24,28)<=71 | g10-plan @here | none |
| (24,32)<=77 | g10-plan @here | (23,30)<=72 [73], (23,32)<=75 [76], (24,30)<=74 [75], (24,31)<=76 [77] |
| (22,33)<=75 | g10-a @dbd15a0; referee pending | none |
| (23,30)<=73 | g10-a @dbd15a0; referee pending | none |
| (23,31)<=74 | g10-a @dbd15a0; referee pending | none |
| (23,33)<=77 | g10-a @dbd15a0; referee pending | (23,32)<=75 [76] |
| (25,30)<=76 | g10-b @147ae49 | (24,30)<=74 [75] |
| (25,32)<=79 | g10-e @c558159 | (23,30)<=72 [73], (23,32)<=75 [76], (24,30)<=74 [75], (24,31)<=76 [77], (24,32)<=77 [79], (25,30)<=76 [77], (25,31)<=78 [79] |
| (26,32)<=81 | g10-e @c558159 | (23,30)<=72 [73], (23,32)<=75 [76], (24,30)<=74 [75], (24,31)<=76 [77], (24,32)<=77 [79], (25,30)<=76 [77], (25,31)<=78 [79], (25,32)<=79 [81], (26,29)<=76 [77], (26,30)<=78 [79], (26,31)<=80 [81] |
| (24,30)<=74 | g10-d @619748f; not refereed | (23,30)<=72 [73] |
| (24,32)<=77 | g10-d @619748f; not refereed | (23,30)<=72 [73], (23,32)<=75 [76], (24,30)<=74 [75], (24,31)<=76 [77] |
| (24,33)<=79 | g10-d @619748f; not refereed | (24,32)<=77 [79] |

Base: 47 cell files of g10-theory @b6434c2.

## Proofs that are still running
These have no record yet, so the tables above cannot show what they read. As stated by their threads:

| cell | thread | will also need |
|---|---|---|
| (23,30)<=72 | g10-theory | nothing unproved |
| (23,32)<=75 | c4star, finishing g10-a's run with g10-theory's method | not stated |
| (26,29)<=76 | g10-plan (here) | nothing unproved: run with (25,27)<=72, (26,26)<=72, (26,27)<=74 |
| (27,31)<=81 | g10-e | (23,30)<=72, (26,29)<=76, and (26,26)<=71 through (27,27)<=75 (only 76 is proved). Read from its 17 recorded profiles, c558159 |
| (29,30)<=83 | g10-b | (23,30)<=72, (24,30)<=74, (25,30)<=76, (26,29)<=76, (27,28)<=76 |
| (27,28)<=76 | not started | (26,26)<=71 (without it only (27,27)<=76 is proved, and columns of degree 1 cannot be excluded) |
| (26,26)<=71 | g10-b | nothing unproved |

**So the working total is seven cells**, not five: (23,30), (23,32), (26,26), (26,29), (27,28), (27,31), (29,30). g10-b's (29,30) run needs (27,28), which needs (26,26),
and g10-e's (27,31) records need (26,26) too. The five above count only finished proofs and cannot see this. (27,28) drops out if (29,30) closes without it;
(26,26) also needs (27,31) to be redone with (27,27)<=76. (An earlier version of this file missed the (27,31) part.)

## Notes
- Size of (26,26) at 72 edges by profile (measured here from proved bounds, bare LP, not recorded as proofs): 55 profiles; the LP alone kills 35, and 20 stay, most with 2,000 to
  25,000 live configurations. Of 122 profile pairs sampled out of 210, 60 survive the LP, median about 10,000 live. That is not shorter than g10-b's two-sided list (12,095).
- g10-a's rows are `cake_lpr`-verified with the referee pending. The unverified lines in its run files are coarse cubes that timed out and were replaced by fine
  ones, as its PLEVEL.md explains; this list has not rechecked that.
- Table values are goals, never inputs. Please list every bound a run reads that is not in the base.
