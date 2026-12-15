# Exact Bilinear Ranks of $\mathbb{Z}[\zeta_{12}]$, $C_6/\mathbb{F}_2$, $(\mathbb{Z}/4\mathbb{Z})[x]/(x^6 \pm 1)$, and $\mathbb{Z}[y]/(y^3+1)$, Plus Mod-4 Obstructions for $(\mathbb{Z}/4\mathbb{Z})[x]/(x^8+1)$

Self-contained dual-verified proof artifact establishing:
- **$R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4+x^2+1)) = R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^4-x^2+1)) = R_{\mathbb{Z}}(\mathbb{Z}[\zeta_{12}]) = 9$ exact** (and $R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^4-x^2+1)) = 8$ exact; $R_{\mathbb{Z}}(\mathbb{Z}[x]/(x^4+x^2+1)) = 9$ exact vs $R_{\mathbb{Q}} = 6$).
- **$R_{\mathbb{F}_2}(C_6) = R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^6 \pm 1)) = R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^6 \pm 1)) = 12$ exact** — **closes the open entry $C_6/\mathbb{F}_2 \in [11, 12]$ of Wang `arXiv:2603.07280v11` Table 5** and establishes **zero mod-4 jump** via exact mod-4 Bézout CRT idempotents.
- **$R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^3 + 1)) = 5$ exact** (explicit centered lift in $z = y + 1$, `27/27` over $\mathbb{Z}$), yielding explicit exact rank-15 $\mathbb{Z}$-scheme for $\mathbb{Z}[x]/(x^6 + 1)$ (`data/cert_x6p1_rank15_Z.txt`) and explicit dual-verified rank-14 $\mathbb{F}_3$-scheme (`data/best_x6p1_f3.txt`, improving Wang Table 7 prev UB `15`).
- **PQC $(\mathbb{Z}/4\mathbb{Z})[x]/(x^8 + 1)$ empirical mod-4 Farkas obstruction:** exact unitriangular isomorphism to $(\mathbb{Z}/4\mathbb{Z})[y]/(y^8 - 2y^4 - 2)$ and `0/400` rank-22 $T_8/\mathbb{F}_2$ schemes lifting (vs `400/400` on control $y^8$), explained structurally by a weight-1 Farkas dual on any isolated-$c_0$ scheme.

## Reproducing Verification
```sh
sh verify/run_all.sh
```
Requires only Python 3 (standard library) and a C++20 compiler.
