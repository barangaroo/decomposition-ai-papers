# New upper bounds for truncated polynomial multiplication over $\mathbb{F}_3$

Explicit bilinear algorithms over $\mathbb{F}_3$ for multiplication in $\mathbb{F}_3[x]/(x^n)$:

| $n$ | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|
| multiplications (this record) | 13 | 16 | 19 | 23 | 28 | 31 |
| best earlier bound we could derive | 14 | 17 | 21 | 25 | 29 | 33 |

Consequences: $R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^6))\in\{12,13\}$, and cyclic and negacyclic convolution of length 9 over $\mathbb{F}_3$ need at most 23 multiplications (because $x^9\mp1=(x\mp1)^9$).

The "earlier bound" is the smaller of the value listed in Wang, arXiv:2603.07280v11, Table 6, and a block-split corollary of published $\mathbb{F}_3$ values (see the paper, Section 2, and `verify/split_bounds.py`). No lower bounds are proved here.

## Contents

- `paper/`: the paper (LaTeX and PDF).
- `data/`: eight certificates in JSON. Each has `terms`, a list of `{a, b, c}` with entries in {0,1,2}: the product is $\sum_k \langle a_k,p\rangle\langle b_k,q\rangle\,c_k$.
- `verify/verify_a.py`: compares all tensor entries. `verify/verify_b.py`: runs each algorithm on monomial and random inputs. `verify/split_bounds.py`: reproduces the earlier bounds. All use only the Python 3 standard library.
- `logs/`: reference output.

## Reproduce

```sh
sh verify/run_all.sh
```

Runs in a few seconds.

## Notes

The algorithms were found by flip-graph search over $\mathbb{F}_3$. The code was written with substantial help from AI assistants; the author directed the work and checked the arguments. Paper, data and logs: CC BY 4.0. Code: MIT. See `LICENSE`.
