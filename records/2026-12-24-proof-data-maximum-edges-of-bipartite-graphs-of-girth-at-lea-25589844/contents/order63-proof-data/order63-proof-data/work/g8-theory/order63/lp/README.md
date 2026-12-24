# Code and inputs for the 63-vertex cells
Copy of thread zar's LP code in the version of thread g10-c (claude/exact-g10-c f7012a5); only relative paths were changed. `shard.py` is new: it runs certify_pairs.go on every K-th pair.
`inputs.csv`: table values plus (22,26)<=78 and (23,25)<=78. Needs Python with numpy, scipy, ortools and the binaries in research/f42-work/bin.

    G8BOUNDS=$PWD/inputs.csv python3 shard.py 31 32 113 I K JOBS

About 1 minute to list the pairs, then roughly 90 pairs per second and core here; well under 1 GB per process. (30,33): 169425 pairs, (31,32): 186219 pairs.
