# Odd independence in leaper graphs and grid tori, and powers of rectangular bishop graphs

Aditya Reddy Pullagurla (independent researcher, Sydney; decomposition.ai), 5 December 2026.
Preprint, not peer reviewed.

## Contents

- `paper/odd-independence-leapers-bishop-powers.pdf` and `.tex`: the paper. All three results
  (Theorem 1 on leaper graphs, Proposition 2 on extremal sets of grid tori, Theorem 3 on powers of
  rectangular bishop graphs) are proved there on paper.
- `verify/`: Python 3 scripts, standard library only, exact integer arithmetic, no saved results.
  Every success line is printed only after `assert` statements that stop the script on failure.
  The scripts check finite ingredients of the proofs and finite instances; they do not check the proofs.
  - `leapers.py`: local facts of Lemmas 4-5 and the periodic witness of Theorem 1(iii) for all
    66 leapers with 1 <= a < b <= 12 (exhaustive periodicity check; neighbour counts taken in Z^2).
  - `torus_equality.py`: exhaustive enumeration of all unsaturated sets on six small 2D tori; checks the
    bound 16|S| <= 3N and that the equality sets are exactly the family U \ C of Proposition 2
    (enumerated separately by exact-cover search).
  - `bishop_powers.py`: BFS distances in B_{p,q} for 2 <= p <= 9, p <= q <= 25; checks the reach formula
    (Lemma 8) for every pair and power 2 <= t <= 8, the block cliques, the colouring and the independent set.
  - `bishop_bruteforce.py`: separately written; exact alpha(B^t) by branch and bound, a clique of the
    claimed chromatic number, and a proper colouring with that many colours by backtracking, for
    2 <= p <= 4, p <= q <= 10, 2 <= t <= 5.
  - `mutation_tests.py`: corrupts one input of each check and confirms the corrupted run fails.
  - `run_all.sh`: runs all five.
- `logs/`: output of `run_all.sh` from a fresh unzip of this archive.

## How to verify

    cd verify && sh run_all.sh

Expected output: one success line per script, ending with `all verifiers exited with status 0`
(see `logs/run_all.log`). Runtime about 10 s of user CPU time (17-22 s wall) on an Apple M5 Max, Python 3.9.6, single thread;
`torus_equality.py` takes most of it.

## Licence

See `LICENSE`: text CC BY 4.0, code MIT.
