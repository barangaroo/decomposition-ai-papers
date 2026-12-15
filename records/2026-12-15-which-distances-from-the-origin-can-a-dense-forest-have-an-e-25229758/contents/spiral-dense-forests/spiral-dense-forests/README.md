# Which distances from the origin can a dense forest have? An exact criterion in all dimensions $d\ge2$

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-15. doi:10.5281/zenodo.25229758. Preprint, not peer reviewed.

## What this archive contains

The preprint proves two criteria. Its proofs are on paper and are not computer-assisted.

- **Theorem 1.** For $d\ge2$, a multiset $A$ of positive reals is the multiset of distances $\{|y|\}$ of a dense forest in $\mathbb{R}^d$ if and only if (R1) $A((0,R])=O(R^d)$ and (R2) for each $h>0$, $A([r,r+h))\ge c(h)r^{d-1}$ for all large $r$.
- **Theorem 2.** The same holds for uniformly discrete dense forests if and only if (U1) $A$ is finite on bounded intervals, (U2) $A([r,r+1])=O(r^{d-1})$, and (U3) condition (R2) holds.
- **Corollary 3** is the special case of radii $n^{1/d}$ (spiral sets). It is not new. It was stated publicly, with a logarithmic visibility bound, in the repository https://github.com/CoolRmal/dense-forests (2026-12-07). The paper credits that repository.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` draws Figure 1 as TikZ coordinates (`fig1_points.tex`, `fig1_values.txt`). |
| `verify/verify.py` | Exact integer and rational checks of the elementary lemmas, plus floating-point sanity checks. The list is under "What the scripts check". |
| `verify/stress.py` | Independent recount, boundary cases, 7 mutation tests, and the `python3 -O` refusal. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SWEEP_2026-12-15.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT licence for code, CC BY 4.0 for text. |

## How to verify

Requirements: Python 3.9 or later, standard library only, with assertions enabled (do not pass `-O`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected output of `verify.py`:

```text
[1] spiral radii: counts floor(R^d) and shell bounds hold, d=2..6, r<=60 (5040 exact checks)
[2] index-class lemma: classes disjoint, window bound holds for k<=8 (699040 exact checks)
[3] grid lemma: 3000 random rational segments, d=2..4, each within sqrt(d-1)a/2 of the grids (exact)
[4] thin-shell lemma, sanity check (floating point, not a proof): count/prediction d=2 r=1000: 1.0027; d=2 r=4000: 1.0027; d=2 r=16000: 0.9994; d=3 r=100: 1.0063; d=3 r=200: 1.0042; d=3 r=400: 1.0017
[5] Figure 1(b): 2148 grid points and 1452 filled points, all on their circles, each n used once
ALL CHECKS SUCCEEDED
```

Expected output of `stress.py`:

```text
[1] independent recount: 612 spiral shell counts agree with verify.shell (exact)
[2] boundary cases: d=1 counts oscillate; radii 1/n break (U1); n^(1/(d-1)) and floor(n^(1/d)) break (R2); floor(n^(1/d)) ball counts differ from floor(R^d)
[3] mutations: 7/7 corruptions rejected: M1 sparser index class (verify.check_reserve); M2 grid spacing doubled (verify.check_grid); M3 grids dropped (verify.check_grid); M4 weakened (U2) constant; M5 strengthened (U3) constant; M6 figure point off its circle; M7 figure index reused
[4] python -O refused by verify.py and stress.py
ALL STRESS CHECKS SUCCEEDED
```

Runtimes on Apple M5 Max (18 CPU cores, arm64), Python 3.9.6: `verify.py` 1.33 s, `stress.py` 0.97 s.

To regenerate Figure 1, run `python3 paper/figures/make_figs.py`. It rewrites `paper/figures/fig1_points.tex`.

## What the scripts check and what they do not

`verify.py` checks the following, in exact integer and rational arithmetic and for the stated finite ranges:
- the counts and shell bounds of the spiral radii, for $d\le 6$ and $r\le 60$;
- the index-class lemma, by exhaustion for $k\le 8$;
- the grid lemma, on 3000 random segments with rational endpoints.

It also runs floating-point sanity checks:
- the thin-shell lemma for $\mathbb{Z}^2$ and $\mathbb{Z}^3$;
- that every point of Figure 1(b) lies on its circle and that each index is used once.

`stress.py` does the following:
- recomputes the shell counts by enumeration;
- checks the boundary cases: dimension one, the radii $1/n$, $n^{1/(d-1)}$ and $\lfloor n^{1/d}\rfloor$;
- confirms that 7 corrupted inputs are rejected.

A summary line is printed only after its assertions pass. The scripts do not check the proofs. The proofs were read by AI referees and have not been peer reviewed.
