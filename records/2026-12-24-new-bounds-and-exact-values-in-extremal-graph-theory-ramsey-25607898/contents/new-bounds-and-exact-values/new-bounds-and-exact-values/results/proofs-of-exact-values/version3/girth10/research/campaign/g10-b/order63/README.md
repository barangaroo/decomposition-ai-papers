# Root 208147 of (31,32) at 91 edges: a second proof by cases

Part of g10-theory's proof of ex(31,32) <= 90 at girth 10 (`g10-theory/order63/`). Root 208147 is the last root of that proof.

**Official proof of this step:** g10-theory's direct solve, CNF 5398dcc7480ea161..., after = 2 in the second stage (`order63/out/31_32_e91.json`).
**Here:** a case split of the same root behind a smaller live set, root CNF a6798e26867bbc40... Different CNF, so neither is a second run of the other.

**Live set of the split** (`last_208147.spec`, made by g10-theory): the rows left after the 720 one-sided refutations, the two-sided stage, and roots 210661, 208401 and 202139. In g10-theory's record these three
have after = 0, 0, 2 in the second stage, so none of them uses 208147. The audit built the spec again from its own live lists: equal byte for byte. g10-e took the spec as given.

**Record:** `split_208147.json`, 1018 leaves, each `s VERIFIED UNSAT`. First solvers: `leaves208147_A.jsonl` to `_E.jsonl` (first and second machine of every leaf) (the file `sources_208147.json` of the original folder only lists paths on the machines used and is left out of this archive).
Checks: `split.check` here (hashes, complete case tree); the audit's own cover test and own CNFs (PASS); g10-e's own cover test, which rejects 1020 damaged copies (PASS, claude/exact-g10-e 6f4b24fe).
**Second run:** `second_ledgers_208147.json`, counted by `count208147.py`; result in `count_208147.log`.

Tools: `splitpart.py` (one branch, or `join`), `second208147.py` (lists and second run). `append530_g10b.json`: 81 one-sided refutations of this thread, taken over into g10-theory's list of 720.
