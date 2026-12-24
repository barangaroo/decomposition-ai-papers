# Proof data: bipartite graphs of girth at least 8 and 10 on 63 and 64 vertices

Each folder is an export (`git archive`) of one commit of the project repository, unchanged except for the folder names and the omission named below. Branch names are given without their common prefix. The records inside keep
their original wording, branch names and paths (`/home/user/...`, the generic home folder of the machines they were made on).

| folder | source folder | source branch | commit |
|---|---|---|---|
| work/g8-theory/order63 | g8-theory/order63 | exact-g8-theory | 3d773f6f |
| work/g10-theory (order63/ and the programs and cells it uses) | g10-theory | exact-g10-theory | b137297d |
| work/audit/g10-referee | audit/g10-referee | exact-audit | d4556671 |
| work/g8-d/g8-chain (logs of the two runs without cache: nocache_39e92db8.txt, nocache_b239a0a4.txt) | g8-chain | exact-g8-d | 66d8abd2 |
| work/g10-b/order63 | g10-b/order63 | exact-g10-b | 922a6f17 |
| work/coordinator-checks | coordinator-checks | stoic-pasteur-l7fg7w | d2b7747bc3 |
| results/bipartite-girth10-rect, results/elementary-bounds | the same | exact-g10-theory | b137297d |

Left out of work/coordinator-checks because they concern another topic: the folder pbd_referee, the files pbd22_33_own_encoding.py and .log, and the lines of its README.md about them.

The proofs, programs and checks were made by AI agents; no person outside the project has read the proofs. The extremal graphs (graph_31_32_112.txt, graph_32_32_115.txt, witness_63_90, witness_64_92)
are from the lists of N. Afzaly and B. D. McKay.

## Checks that run from this archive (Python 3 with python-sat, networkx; a GNU C++ compiler called g++)

- `cd work/g8-theory/order63 && python3 check_graphs.py`; `cd theorem && python3 check_chain.py` (last line CHAIN COMPLETE; checks the derivation, not the certificates)
- `cd work/g10-theory && python3 order63/check_witness.py` from inside order63/; `g++ -O2 -std=c++17 -o enc enc.cpp && PYTHONPATH=. python3 order63/check31.py order63/out/31_32_e91.json` (about 4 minutes; last line OK)

## What does not run from this archive

- The girth-8 master check (work/g8-d/g8-chain/chain.py) reads the ledgers of 12 branches (about 330 MB), which are not included; its two logs are.
- SAT refutations are recorded by the hash of formula and proof and by the verdict of cake_lpr; the proofs are not stored.
