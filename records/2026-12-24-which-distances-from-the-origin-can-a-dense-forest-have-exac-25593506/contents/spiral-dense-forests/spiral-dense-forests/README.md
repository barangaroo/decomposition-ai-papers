# Which distances from the origin can a dense forest have? Exact criteria, and the shell resolution each visibility rate needs

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-24. Version 2. doi:10.5281/zenodo.25593506 (Version 1: doi:10.5281/zenodo.25229758). Preprint, not peer reviewed.

## What this archive contains

The preprint proves two criteria (Version 1) and a rate criterion (added in Version 2). Its proofs are on paper and are not computer-assisted.

- **Theorem 1.** For $d\ge2$, a multiset $A$ of positive reals is the multiset of distances $\{|y|\}$ of a dense forest in $\mathbb{R}^d$ if and only if (R1) $A((0,R])=O(R^d)$ and (R2) for each $h>0$, $A([r,r+h))\ge c(h)r^{d-1}$ for all large $r$.
- **Theorem 2.** The same holds for uniformly discrete dense forests if and only if (U1) $A$ is finite on bounded intervals, (U2) $A([r,r+1])=O(r^{d-1})$, and (U3) condition (R2) holds.
- **Corollary 3** is the special case of radii $n^{1/d}$ (spiral sets). It is not new. It was stated publicly, with a logarithmic visibility bound, in the repository https://github.com/CoolRmal/dense-forests (2026-12-07). The paper credits that repository.
- **Theorem 11 (Version 2).** Let $g\le1$ be a resolution ($g(r)\ge c\,r^{1-d}$, and $g(s)/g(r)$ bounded above and below for $r\le s\le2r$) and call a multiset admissible at $g$ if $A$ is finite on bounded intervals, $A([r,r+1])=O(r^{d-1})$ and $A([r,r+h))\ge c\,h\,r^{d-1}$ for $g(r)\le h\le1$. For boxes at least $d-k$ of whose sides are at most $\Lambda$ times the shortest side $w$, and a nonincreasing cost $W$ with $W(w)\ge c_W(1+\log^+(1/w))$ and $W(w/2)\le C_WW(w)$ for $w\le1$, every admissible multiset is the radial multiset of a uniformly discrete set meeting every such box of volume at least $D\,W(w)$ if and only if $r^{k/2}g(r)^{d-k/2}=O(W(g(r)))$. Otherwise one admissible multiset defeats every set.
- **Corollaries 12–13 (Version 2).** For logarithmic cost the critical resolution is $((\log r)^2/r^k)^{1/(2d-k)}$; for rods this is the exact resolution that guarantees visibility $O(\epsilon^{1-d}\log(2/\epsilon))$. For power resolutions and power costs the threshold is explicit.
- **Theorem 14 (Version 2).** If $g=O(r^{-\eta})$, one uniformly discrete realization of each admissible multiset meets every box of volume at least $D_1(1+\log^+(1/w))$ whose range of radii is at least $D_2g$.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` draws Figure 1 as TikZ coordinates (`fig1_points.tex`, `fig1_values.txt`). |
| `verify/verify.py` | Exact integer and rational checks of the elementary lemmas, plus floating-point sanity checks. The list is under "What the scripts check". |
| `verify/stress.py` | Independent recount, boundary cases, 7 mutation tests, and the `python3 -O` refusal. |
| `verify/rates.py` | Version 2: exact checks of the exponent identities, the empty-shell box, the box-geometry lemma and elementary constants of Section 4. |
| `verify/rates_stress.py` | Version 2: independent recomputation of box radius extremes, boundary cases, 7 mutation tests, and the `python3 -O` refusal. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SWEEP_2026-12-15.md` | Dated prior-work search log for Version 1. |
| `SEARCH_LOG_2026-12-24.md` | Dated prior-work search log for the statements added in Version 2. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT licence for code, CC BY 4.0 for text. |

## How to verify

Requirements: Python 3.9 or later, standard library only, with assertions enabled (do not pass `-O`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
python3 -B -I rates.py
python3 -B -I rates_stress.py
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

Expected output of `rates.py`:

```text
[1] exponent identities hold for d=2..12 (154 exact checks); Table 2 rows:
    d=2: rods r^-1/3 (log r)^2/3; all boxes r^-1/3 (log r)^2/3
    d=3: rods r^-1/5 (log r)^2/5; all boxes r^-1/2 (log r)^1/2
    d=4: rods r^-1/7 (log r)^2/7; all boxes r^-3/5 (log r)^2/5
    d=5: rods r^-1/9 (log r)^2/9; all boxes r^-2/3 (log r)^1/3
    d=6: rods r^-1/11 (log r)^2/11; all boxes r^-5/7 (log r)^2/7
[2] power-cost criterion: exponent sign agrees with the threshold at 9020 rational points
[3] empty-shell box lies in the vacant shell: 1974 random rational parameter sets (exact)
[4] box geometry lemma (a)-(c) and derivative bounds: 1466 random rational boxes, d=2..4 (exact)
[5] elementary constants: 1728 exact checks
ALL RATE CHECKS SUCCEEDED
```

Expected output of `rates_stress.py`:

```text
[1] independent recomputation: box radius extremes agree with world-coordinate enumeration on 600 random boxes (exact)
[2] boundary cases: empty-shell multiset (d=2, g(r)=r^(-1/2)) meets both class inequalities at 400 random shells incl. dyadic seams; box inside the vacant shell at 56 extreme parameter sets
[3] mutations: 7/7 corruptions rejected: R1 box radial side 4t; R2 Delta<=U/2; R3 w<=Delta/2; R4 b_k exponent 1/(2d-k+1); R5 power-cost threshold k/(2g)-d-k/2; R6 upper-tail constant 1/2; R7 lower-tail constant 2/3
[4] python -O refused by rates.py and rates_stress.py
ALL RATE STRESS CHECKS SUCCEEDED
```

Runtimes on Apple M5 Max (18 CPU cores, arm64), Python 3.9.6: `verify.py` 2.4 s, `stress.py` 2.0 s, `rates.py` 3.2 s, `rates_stress.py` 2.7 s.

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

`rates.py` checks, in exact rational arithmetic, the exponent identities behind Corollaries 12–13 and Table 2, that the empty-shell box of Section 4.2 lies in its vacant shell, the inequalities of the box-geometry lemma on random rational boxes, and elementary constants. `rates_stress.py` recomputes the box radius extremes by a second method, checks the class inequalities for the empty-shell multiset, and rejects 7 corruptions.

A summary line is printed only after its assertions pass. The scripts do not check the proofs. The proofs were read by AI referees and have not been peer reviewed.
