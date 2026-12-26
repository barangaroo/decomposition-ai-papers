# Nonaveraging (3-AP-free) sets: Wroblewski's a(m) table and OEIS A304884

## The problem

A set of integers is *nonaveraging* (3-AP-free) if it contains no three terms x < y < z with x + z = 2y.
How large such a set inside {1..N} can be is Roth's theorem, an Erdős–Turán (1936) question. Behrend's
construction, Roth, Bourgain, Sanders, Bloom–Sisask and Kelley–Meka (2023) give the asymptotic bounds.
Exact and small values are tabulated in OEIS
[A003002](https://oeis.org/A003002) (r3(N), the largest 3-AP-free subset of {1..N}), and in its inverse
[A065825](https://oeis.org/A065825): a(m) = least N such that {1..N} contains an m-element 3-AP-free set.
Exact values are known only up to about N = 211 (m ≤ 43). Beyond that, the standard reference is Jarosław
Wróblewski's table [BEST.TXT](http://www.math.uni.wroc.pl/~jwr/non-ave/) of upper bounds on a(m) for
m ≤ 1024, built from searched sets (DATABASE.TXT) and composition theorems. The survey by Gasarch, Glenn and
Kruskal, *Finding large sets without arithmetic progressions of length three: an empirical view and survey
II* (arXiv:2501.01634), compares against this table. The cyclic version is OEIS
[A304884](https://oeis.org/A304884): the largest subset of Z_n with no nontrivial 3-term AP (Halbeisen &
Halbeisen 2005; terms n ≤ 79 by Scheinerman and Resta, 2018). Explicit large sets matter because they give
the empirical side of Roth/Behrend: the constants in r3(N) are known only from such tables. Modular sets
(Z_n) also feed the product and "Theorem N" constructions behind the integer table.

## Results

### (a) Wroblewski's a(m) table: new records (strictly better than BEST.TXT, and not reachable by composing published sets)

Previous best = `BEST.TXT`, fetched 2026-12-22 (HTTP Last-Modified 2023-08-31). A snapshot is in
`reference/BEST.TXT`.

| value | previous best | source of previous best | classification |
|---|---|---|---|
| a(97) ≤ 735 | 736 | Wróblewski BEST.TXT | NEW-STRONG |
| a(98) ≤ 741 | 742 | Wróblewski BEST.TXT | NEW-STRONG (the a(97) set plus the element 741) |
| a(99) ≤ 758 | 760 | Wróblewski BEST.TXT | NEW-STRONG |
| a(109) ≤ 830 | 833 | Wróblewski BEST.TXT | NEW-STRONG |
| a(110) ≤ 835 | 841 | Wróblewski BEST.TXT | NEW-STRONG |
| a(111) ≤ 841 | 853 | Wróblewski BEST.TXT | NEW-STRONG (a(110) set plus one element, "Split 110+1") |
| a(413) ≤ 6920 | 6923 | Wróblewski BEST.TXT | NEW-STRONG |
| a(414) ≤ 6926 | 6928 | Wróblewski BEST.TXT | NEW-STRONG |

The margins are small (1 to 12), and the eight values are not independent. They all come from a few new
sets found by local search (m = 97, 99, 109 and 110) and are then carried forward by composition.
Certificates: `certificates/a_m_new_records.txt`.

### (a') Composition and consistency corrections to BEST.TXT (labelled separately: these are not new mathematics)

Altogether 389 entries with 59 ≤ m ≤ 1021 strictly beat BEST.TXT. The total gain is 60516. All 389 are
certified by explicit sets in `certificates/a_m_improved_sets.txt`. Apart from the 8 records above:

| value | previous best | source of previous best | classification |
|---|---|---|---|
| 372 entries (m from 59 to 1021), e.g. a(59) ≤ 324 (was 331) | BEST.TXT value, listed per m in `certificates/a_m_table_1_1024.txt` | Wróblewski BEST.TXT | NEW-WEAK: composition/consistency correction |
| 9 entries: m = 195, 196, 217–222, 444, e.g. a(444) ≤ 7353 (was 7607) | BEST.TXT | Wróblewski BEST.TXT | NEW-WEAK: correction, plus a small extra gain from the new sets |

How the corrections arise: we ran the same composition engine with only published inputs, namely
Wróblewski's DATABASE.TXT and Cariboni's extremal A003002 sets. It already beats BEST.TXT at 381 values of
m. The constructions used were optimised Split x+y (best shift and reflections; 242 cases), Theorem N with
rotation- and multiplier-optimised modular sets (83), and windows (contiguous m-element blocks) of longer
sets (56). For example, a(59) ≤ 324 is simply a 59-element window of a published DATABASE.TXT set. So BEST.TXT
is not closed under its own composition rules. These entries correct the table. They are not discoveries.
At the 9 "CORRECTION+NEW" values, the closure of published sets already beats BEST.TXT, and the new searched
sets give a further 1–16. The closure-only values (column 4 of the table file) were produced by the authors'
engine and are not certified by `check.py`. The checker certifies only the improved sets themselves.

### (b) OEIS A304884, n = 80..102: computed, not yet certified

| n | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A304884(n) | 15 | 16 | 16 | 16 | 16 | 17 | 16 | 16 | 16 | 16 | 16 | 17 | 16 | 17 | 16 | 17 | 17 | 17 | 16 | 17 | 17 | 17 | 17 |

| value | previous best | source of previous best | classification |
|---|---|---|---|
| A304884(80..102), as above, with witnesses | no terms (OEIS data stops at n = 79, a(79) = 15) | OEIS A304884 (last edited 2018) | NEW, but **computed, not yet certified**: lower bounds certified by witnesses, upper bounds rest on one branch-and-bound method |

Witnesses are in `certificates/A304884_n80_102.txt`.

A side observation, also computed and not certified: these values agree with Wróblewski's BESTMOD.TXT
(least modulus carrying a k-element set: m(16) ≤ 81, m(17) ≤ 85, m(18) ≤ 103). If they are correct, they
show those three entries are optimal.

## Method

- (a) Search plus composition. New seed sets came from simulated annealing and iterated local search (the
  a(97) set from annealing; the a(99), a(109) and a(110) ≤ 836 sets from ILS). A closure engine then
  repeatedly applies windows, Split x+y with optimised shift and reflections, Theorem N with optimised
  modular sets, and Wrap. It starts from DATABASE.TXT, Cariboni's sets and the new seeds, and runs until
  no table entry improves.
- (b) For each n, increase k and decide whether Z_n has a k-element set with no nontrivial 3-AP (x + z ≡ 2y,
  x, y, z not all equal; for even n this forbids x and x + n/2 together). The search is a bitset
  branch-and-bound. It translates the set so that the largest cyclic gap ends at 0, and prunes with interval
  bounds r3(L) taken from the OEIS A003002 b-file.

## How to verify

```
python3 research/results/nonaveraging-3ap/check.py
```

The checker is stdlib only and takes about 1 minute. Its output is saved in `CHECK_OUTPUT.txt`. It checks
each integer set with two unrelated AP tests (pairwise, and a big-integer convolution count of x + z = 2y),
compares against the BEST.TXT snapshot, checks the table file for consistency, and checks every Z_n
witness two ways. It also recomputes A304884(n) for n ≤ 50 by exhaustive search, which confirms that the
Z_n convention matches OEIS. The only mismatch is n = 2: OEIS lists 2, but {0,1} contains 0,1,0, the same
kind of progression as the OEIS example's 4,9,4 in Z_10. The checker reports this edge case and does not
count it as a failure.

## Caveats

- (b) upper bounds are not certified. The primary solver and a second implementation use the same algorithm
  (identical node counts). Only n = 80 and 81 were confirmed by a differently pruned solver. Both solvers
  also rely on the A003002 values r3(L), L ≤ 102, from the OEIS b-file, for pruning. No DRAT/UNSAT proof
  certificate exists. Until one does, treat (b) as computed values, not established terms.
- (a) a(m) values are upper bounds only, except where they meet known exact values (they don't, for m ≥ 59).
- Our classification of (a') as "corrections" rests on the closure-only run, which `check.py` does not
  reproduce.
- BEST.TXT was last modified 2023-08-31. Improvements communicated privately to Wróblewski since then would
  not be visible to us.

## Credit and prior work

- J. Wróblewski: the nonaveraging-sets pages, BEST.TXT, BESTMOD.TXT, DATABASE.TXT and the composition methods
  (Split, Product, Wrap, Theorem N). The `reference/BEST.TXT` file is his table, unchanged, included only
  so that the comparison can be checked; see also Math. Comp. 43 (1984) 261–262.
- F. A. C. Cariboni: the A003002 b-file (n ≤ 211) and extremal sets, used as composition inputs and for
  pruning bounds.
- J. Dybizbański (Electron. J. Combin. 19(2) 2012, P15); Ahmed, Dybizbański and Snevily (EJC 20(4) 2013,
  P29); Gasarch, Glenn and Kruskal (arXiv:2501.01634).
- A304884: D. Scheinerman (2018), G. Resta (terms 51–79), L. and S. Halbeisen (2005).
- Competing claims: we found none. The sources checked were the OEIS entries and edit histories of
  A003002, A065825 and A304884, Wróblewski's pages and the GGK survey II. No GitHub repository with
  competing values for these tables turned up. This was not an exhaustive literature search.
