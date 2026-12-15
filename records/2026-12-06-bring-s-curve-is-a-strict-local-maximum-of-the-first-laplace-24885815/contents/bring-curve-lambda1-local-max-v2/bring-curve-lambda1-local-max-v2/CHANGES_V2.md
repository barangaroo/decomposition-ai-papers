# CHANGES_V2: numeric tokens replaced in the paper (version 1 to version 2)

Procedure: every numeric token of the version 1 paper was listed; each was located in the version 1 log (`fresh_unzip_run.log` of the v1 package) and its counterpart found by aligning that log with `logs/run_all.log` of this archive (digit-normalised line alignment, then token-by-token comparison); the replacement was applied with exact-token boundaries and the number of occurrences replaced is recorded. Source line = line number in `logs/run_all.log`.

## A. Constants replaced (old token, new token, occurrences in paper, source line in new log, v1 log line)

| old | new | occurrences | new-log line | v1-log line |
|---|---|---|---|---|
| 0.445394150 | 0.445069181 | 1 | 43 | 36 |
| 0.484103529 | 0.484428716 | 1 | 43 | 36 |
| 0.081317474 | 0.081258143 | 3 | 45 | 38 |
| 0.000423289 | 0.000425396 | 1 | 48 | 41 |
| 0.064546748 | 0.064187666 | 3 | 49 | 42 |
| 0.048155761 | 0.047850362 | 4 | 50 | 43 |
| 1.91569983 | 1.91569978 | 2 | 35 | 28 |
| 1.91809392 | 1.91809397 | 2 | 35 | 28 |
| 2.78981795 | 2.78981785 | 3 | 35 | 28 |
| 2.79351443 | 2.79351452 | 2 | 35 | 28 |
| 5.89805286 | 5.89805245 | 1 | 35 | 28 |
| 5.90828938 | 5.90828979 | 1 | 35 | 28 |
| 0.00064948 | 0.00064952 | 1 | 38 | 31 |
| 0.00065213 | 0.00065215 | 1 | 39 | 32 |
| 1.01822655 | 1.01782684 | 1 | 44 | 37 |
| 1.06377817 | 1.06418213 | 1 | 44 | 37 |
| 0.00106291 | 0.00106720 | 1 | 49 | 42 |
| 0.05446145 | 0.05434770 | 1 | 49 | 42 |
| 0.00106459 | 0.00106888 | 1 | 50 | 43 |
| 0.02270364 | 0.02264564 | 1 | 50 | 43 |
| 0.0018483 | 0.0018484 | 1 | 33 | 26 |
| 0.0051183 | 0.0051187 | 1 | 33 | 26 |
| 3.9780444 | 3.9780443 | 1 | 34 | 27 |
| 0.0019395 | 0.0019396 | 2 | 35 | 28 |
| 0.0023056 | 0.0023057 | 2 | 35 | 28 |
| 0.0068268 | 0.0068275 | 1 | 42 | 35 |
| 0.0073560 | 0.0073567 | 1 | 42 | 35 |
| 0.1027396 | 0.1027801 | 1 | 49 | 42 |
| 0.1138877 | 0.1136872 | 1 | 49 | 42 |
| 0.1022924 | 0.1023284 | 1 | 50 | 43 |
| 0.1288090 | 0.1286019 | 1 | 50 | 43 |
| 23.411918 | 23.396635 | 1 | 50 | 43 |
| 0.340113 | 0.340130 | 1 | 38 | 31 |
| 0.380758 | 0.380774 | 1 | 39 | 32 |
| 2.792286 | 2.792859 | 1 | 48 | 41 |
| 5.906162 | 5.908701 | 1 | 48 | 41 |
| 8.060210 | 8.054949 | 1 | 49 | 42 |
| 2.612505 | 2.610845 | 1 | 49 | 42 |
| 1.553259 | 1.552272 | 1 | 50 | 43 |

39 distinct constants, 53 occurrences replaced. (The old values of the slope and of tau_4-, tau_5- still appear once each, deliberately, in the Version 2 paragraph.)

## B. Log tokens that changed but do not occur in the paper (checked, nothing to replace)

0.0253152838135620395684378808663535231062438594->0.0253254524658822881884909601905546188342106128 (log line 120), 37.698673120363->37.697252221470 (log line 109), 37.699626902179->37.701047801072 (log line 109), 1.915711208->1.915711173 (log line 110), 1.918082544->1.918082579 (log line 110), 2.789930414->2.789930349 (log line 110), 2.793401957->2.793402023 (log line 110), 5.898147559->5.898147263 (log line 110), 5.908194676->5.908194972 (log line 110), 0.077883062->0.077839136 (log line 113), 0.053593333->0.053332763 (log line 114), 0.039150160->0.038928528 (log line 115), 0.00242595->0.00242605 (log line 112), 0.00243581->0.00243588 (log line 112), 0.42658310->0.42634251 (log line 113), 0.50291499->0.50315570 (log line 113), 0.99786226->0.99756936 (log line 113), 1.08453611->1.08483471 (log line 113), 0.0190310->0.0190330 (log line 68), 0.0255273->0.0255298 (log line 69), 0.1038026->0.1038473 (log line 70), 0.1033569->0.1033973 (log line 71), 0.1038880->0.1039181 (log line 106), 0.0010660->0.0010693 (log line 106), 0.1072221->0.1070769 (log line 106), 0.0513252->0.0512432 (log line 106), 0.0535933->0.0533328 (log line 106), 0.1033241->0.1033507 (log line 107), 0.0010674->0.0010707 (log line 107), 0.1226277->0.1224777 (log line 107), 0.0209140->0.0208722 (log line 107), 0.0391502->0.0389285 (log line 107), 0.0024358->0.0024359 (log line 107), 0.0253152->0.0253254 (log line 120), 2.850891->2.850890 (log line 110), 0.341770->0.341783 (log line 112), 0.382535->0.382546 (log line 112), 6.45430->6.46080 (log line 63), 8.48607->8.49064 (log line 64), 173.381->173.571 (log line 65), 1.59794->1.59845 (log line 66)

## C. Hand-resolved tokens

- clean-room tau bounds: `0.0535` -> `0.0533`, `0.0391` -> `0.0389` (paper quotes them rounded toward zero, i.e. weaker); source: clean-room part 2 lines of `logs/run_all.log` (tau_4- <= -0.053332763, tau_5- <= -0.038928528, line 114-115).
- Runtime paragraph: `203 s`, `39 s`, `28 s`, `363 s`, `41 s`, `30 s`, load `25` -> `175 to 192 s`, `0.5 s`, `48 to 50 s`, `29 to 30 s`, `258 to 273 s`, load `7 to 14`; source: wall-time lines of `logs/run_all.log`.
- Python version `3.12.13` -> `3.9.6` (interpreter of the replay; SymPy 1.14.0 and mpmath 1.3.0 unchanged).
- Front matter: `Version 1, 4 December 2026 · doi:10.5281/zenodo.24829803` -> `Version 2, 6 December 2026` (no own DOI string).
- `0.8729` (gap lambda_2^lo - tilde lambda_1^hi) and `0.87`: recomputed by hand, 2.78981785 - 1.91689688 = 0.87292097; the printed value 0.8729 is unchanged.
- `1.4e-4`, `2.8e-4` (distance of Cook's values below the first two intervals): recomputed, 1.91569978 - 1.91556 = 1.40e-4 and 2.78981785 - 2.78954 = 2.78e-4; unchanged at printed precision.

## D. Tokens unchanged by the correction and verified present in the new log or witness

Unchanged: 0.1611388, 0.2920089, 43.4757, 2171.19, 9.1251e-9, 8.3301e-9, gradient mismatches 1.6289, 1.9345, 1.8115 (x1e-6, printed as 0.0000016289 etc.), 3.7253e-9, 4.9722e-7, 7.0317e-7, 0.0011971, residual eps_1, heat trace 4.1555727, lam_other > 2.88104, W-norms 0.40824, 0.31622, 0.25819, 0.9902069, 0.9624821, 1.7642, 2.391083, 2.301591; witness values 1.9168968761, 2.7916661860 (stored as a longer decimal), 5.9031711175; witness size 15.9 kB (data/bring_certificates.json is byte-identical to version 1).

## E. UNMATCHED tokens

None unresolved. Tokens not in any log (literature values: 2.1545041334, 2.173806, 1.91556, 2.78954, 5.89883, 2.17, arXiv ids, DOIs, section numbers) are unchanged and are external to the computation.

## F. Text edits (not numeric)

- version line; own DOI string removed (new-version DOI is assigned at upload): `date: "Version 1, 4 December 2026 · doi:10.5281/zenodo.24829803 · Prep` ...
- new Version 2 paragraph: `# 1. Introduction and prior work

` ...
- rep stability statement in Theorem 1(b): `Explicit orthogonal matrices for $6^-,5^+,5'^+,4^\pm,5^-$ satisfy all ` ...
- wording consistent with stability: `In `mpmath.iv` a breadth-first traversal of all $240$ elements checks ` ...
- add rep stability to 3.1: `**Identities.** $-2\rho^{-1}` ...
- point to rule: `Gluing and stage C quadrature ($36\times36$ boxes, area $12\pi$)` ...
- step 2b in command list: `(3) runs `verify/verify_bring_local_max.py` ...
- replay environment: `(we used Python 3.12.13, SymPy 1.14.0, mpmath 1.3.0)` ...
- corrected quadrature rule paragraph: `**Mutation tests.**` ...
- independence caveat: `rejects six further mutations.` ...
- clean-room tau, rounded toward zero; source: run_all.log lines for clean-room part 2 (-0.053332763, -0.038928528): `for example $\tau_{4^-}\le-0.0535$ and $\tau_{5^-}\le-0.0391$` ...
- not checked by code: `and the isolation geometry beyond the evaluated distances.` ...
- internal language and independence wording: the v1 sentence about who replayed the programs (Section 5), replaced by a statement that the independent checks were written separately, with the limit of Section 4
- runtime; source: wall-time lines of logs/run_all.log: `**Runtime.** Apple M5 Max, Apple clang 21.0.0: author verifier with mu` ...

## G. Changes after the version 2 referee (2026-12-06, second packaging)
- Runtime text replaced again: `175 to 192 s`, `48 to 50 s`, `29 to 30 s`, `258 to 273 s` -> `195 to 199 s`, `53 to 56 s`, `36 to 39 s`, `291 to 297 s` (logs/run_all.log, logs/run_all_replay2.log; the earlier 258 s to 273 s replay is mentioned).
- Section 1: Version 2 paragraph names version 1 by DOI 10.5281/zenodo.24829803 and says the version 1 constants are superseded.
- Lemma R1 sketch: first-order estimate gamma + 13 delta and the remark that the constants are not load-bearing.
- Section 4 "Mutation tests": states that no mutation targets the cell rule or the widening; new guards described. No numeric constant changed.
- Final runtime (third packaging): 301 s whole script, author verifier 213 s, independent parts 57 s and 27 s, one replay under python -I (logs/run_all.log); the earlier runtime figures above were superseded in the paper.
