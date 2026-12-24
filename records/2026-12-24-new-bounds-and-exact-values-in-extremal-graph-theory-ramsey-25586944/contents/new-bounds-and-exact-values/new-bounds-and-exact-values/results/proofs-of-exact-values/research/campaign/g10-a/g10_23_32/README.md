# (23,32) <= 75: roots refuted with g10-theory's shard.py

`result_1.json`: roots of the 23-side at 76 edges, each `s VERIFIED UNSAT`, against the base live set (after=0, hash a7587f2a...). The first 372
used g10-theory commit ff793b9; the rest used `local.py` of 65deab0 (same CNFs). It is a partial file: merge it with c4star's result_0.json.
`target_100.json`: 100 roots which, together with c4star's first 305 and the first 372 here, make the LP infeasible (simulated with shard.py's live() and lp()).
Alone this proves nothing about (23,32).
