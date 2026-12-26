# (29,30) at 84 edges: state and how to close the last roots

Implication only: assumed inputs (26,29) <= 76 and (27,28) <= 76. `in_29_30/` holds slim copies (m, n, ex) of the 55 inputs; the full records are g10-theory's cells/ at 4ccf42e and g10-b's theory/24_30.json, 25_30.json at 2525012.
**CLOSED as an implication (2026-12-23).** `29_30.json`: ex(29,30) <= 83 follows from (27,28) <= 76 and proved inputs. 277 refuted roots, all `s VERIFIED UNSAT`; final certificate: every live row has degree >= 3, but 84 < 87.
g10-theory's `referee_check.py` passes, both `cell` (own enumeration, replay, certificate) and `sha` (277 CNF hashes reproduced): `referee_check.log`. A second run of the 277 refutations on another machine is still to come.
`base267.json` + `result_sup.json` (the last 10 roots, see `../SUPPORTS.md`) make up the record. The text below is the history.

**Now:** `base267.json` holds 267 refuted roots, all `s VERIFIED UNSAT`, with CNF and proof hashes: the 228 of `base228.json` and all 39 live roots of degree 4 on the 29-side (under 3 minutes together; order suggested by g10-theory and the coordinator).
After them 24 + 24 configurations are live (hash 2a9de2ba0194f565) and ONE root is left: 0:0, with 4 choices per column. Refuting it makes the LP infeasible. It is running, whole and split. Root 21 is dead by support, and the partial splits of roots 0 and 21
under `base228.json` are no longer needed. (26,29) <= 76 is proved since (g10-theory 011a6af); (27,28) <= 76 is the only unproved input.

Older state: `base228.json`: 228 refuted roots (227 from chain.py and root 7475, which took 2088 s). Then refuting roots 0:0 and 0:21 makes the LP infeasible.

To split a root, in a g10-theory checkout at c29d631 (whole research/ tree; compile enc.cpp: g++ -O2 -o enc enc.cpp; needs highspy, scipy), with in_29_30/ and base228.json copied into its g10-theory folder:

    ORDER=2,6 G10WORK=<scratch> python3 <this repo>/research/campaign/g10-a/lowdeg/splitroots.py in_29_30 29 30 base228.json OUT.json PROCS 20 0:0:A-B

A-B is a range of the 11 choices of the first branching column (0-10 = all). All parts of one root must use the same ORDER. It must print: after 228, live [268, 1248], hash 13100d3d14408994. Start-up takes about 90 seconds.
OUT.json is written only when the part is complete. Parts are joined with `splitroots.py join`, which checks that the case tree is complete; g10-theory's `referee_check.py cell` checks everything again.
