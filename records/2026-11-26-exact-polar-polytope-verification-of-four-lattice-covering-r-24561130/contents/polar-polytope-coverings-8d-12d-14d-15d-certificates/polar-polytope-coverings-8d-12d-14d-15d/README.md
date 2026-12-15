# Exact Polar-Polytope Verification of Four High-Symmetry Lattice Coverings (8D $k=3$, 12D $\gamma_{12}$, 14D $\Theta_{14}$, 15D $\gamma_{15}$)

Self-contained dual-verified proof artifact introducing an exact-$\mathbb{Q}$ polar-polytope facet-orbit verifier (avoiding primal Voronoi/Delaunay simplex explosion) and certifying four previously blocked high-symmetry lattice covering records:

| Dimension & Problem | Lattice | Exact $\det G$ | Exact $R^2$ | Exact $\lambda_1^2$ | Certified Metric | Orbits / Facet Reps / Proof Nodes |
|---|---|---:|---:|---:|---|---:|
| **8D $k=3$ covering** | Compressed $E_8(1/7)$ | $1/7$ | $13/14$ | $2/7$ | **$\Theta_8^{(3)} = 7.983595700103808$** | `12` / `75` / `2,826` |
| **12D $\gamma_{12}$** | Deformed $K_{12}(-1/2, 5/6)$ | $117649/729$ | $53/24$ | $10/3$ | **$\gamma_{12} = \sqrt{53/20} = 1.627882059609971$** *(beats $K_{12}$'s $\sqrt{8/3}=1.632993$)* | `2,140` / `53,208` / `2,140` |
| **14D $\Theta_{14}$** | $A_{14}^5$ ($S_{11}\times S_4$, $b=8/7$) | $59392/60025$ | $44902/30625$ | $2$ | **$\Theta_{14} = 8.775013612213302$** *(beats DSV $L_{14}^c$ $8.825210$, Anzin $A_{14}^5$ $9.006610$ & $A_{14}^*$ $10.727358$)* | `1,096` / `19,669` / `1,096` |
| **15D $\gamma_{15}$** | $\operatorname{proj}_1(BW_{16}, v_{\min})$ | $64$ | $37/16$ | $3$ | **$\gamma_{15} = \sqrt{37/12} = 1.755942292142123$** *(beats Anzin $A_{15}^8$ $\sqrt{23/7}=1.812654$, $A_{15}^4$ $\sqrt{7/2}=1.870829$ & ABPR $\Lambda_{15}\le\sqrt{173/48}=1.898464$)* | `116` / `3,136` / `492` |


**Notation.** $A_n^r$ follows Conway–Sloane: $r$ cosets of $A_n$, so $[A_n^r:A_n]=r$ and $\det = (n+1)/r^2$. Internal file and code names (`A14r3`, `A15_r2`) use the inverse index $(n+1)/r$: `A14r3` $=A_{14}^5$ and `A15_r2` $=A_{15}^8$.

## Dual Zero-Shared-Code Verification
Both verifiers operate purely in exact rational/integer arithmetic (zero floats):
1. **`verify/verify_polar_py.py`** — pure Python 3 standard library (`fractions.Fraction`, `int`, `json`).
2. **`verify/verify_polar_cpp.cpp`** — independent C++20 exact arbitrary-precision / rational verifier.

Every certificate is verified digit-for-digit by both verifiers (exact empty-circumsphere / $k$-fold inclusion, exact polar facet completeness via recursive polar ridge/vertex closure, exact orbit adjacency, exact $\det G$, exact $R_{\text{cov}}^2$ and $\lambda_1^2$).

## Reproducing Verification
```sh
sh verify/run_all.sh
```
Requires only Python 3 (standard library) and a C++20 compiler (~3 min total across all 4 certificates on both verifiers).
