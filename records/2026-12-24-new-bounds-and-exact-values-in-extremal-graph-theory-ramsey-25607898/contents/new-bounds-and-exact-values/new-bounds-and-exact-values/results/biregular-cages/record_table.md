# Record table: bi-regular cages n({r,m};g)

Compiled 2026-12-22 (UTC). An ({r,m};g)-graph is a simple graph of girth exactly g whose degree set is **exactly** {r,m}, with r<m and both degrees present. n({r,m};g) is the minimum order of such a graph.

**Baseline.** J. Goedgebeur, J. Jooken, T. Van den Eede (GJV), *Computational methods for finding bi-regular cages*, arXiv:2411.17351 (v2, 29 Nov 2026), published in Ars Math. Contemp. (2026), doi:10.26493/1855-3974.3497.56c. The bounds come from the appendix tables of the arXiv LaTeX source (`tables.tex`). The tables are captioned "Lower and upper bound for n({r,m};g) with r=… and m from … till …", and are Tables 5–14 in the paper's numbering:
- r=3: Tables 5–10
- r=4, m=5..10: Table 11
- r=4, m=10..13: Table 12
- r=5, m=6..11: Table 13
- r=5, m=11..13: Table 14

GJV's tables cover r=3 (m≤18, g≤20) and r=4,5 (m≤13, g≤12).

**Newer improvements.** Jack Linge (JL26), GitHub `Jacklinge12/bireg-cages-records`, single commit 8b4bf14 dated 2026-12-01. It gives explicit graph6 graphs for 7 girth-7 triples. Each one was **re-verified independently here** for order, exact degree set, girth exactly 7 and connectivity. I used my own decoder and did not run their `verify.py`.

The JL26 rows are shown in bold. "prev." gives the earlier bound and its source.

## Table

| r | m | g | lower | upper | status | lower source | upper source |
|---|---|---|---|---|---|---|---|
| 3 | 4 | 7 | 29 | 29 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 3 | 5 | 7 | 36 | 36 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 6 | 7 | 43 | 43 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 7 | 7 | 50 | 50 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 8 | 7 | 57 | 57 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 3 | 9 | 7 | 64 | 64 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 10 | 7 | 71 | 71 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 11 | 7 | 78 | 78 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 12 | 7 | 85 | 85 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 3 | 13 | 7 | 92 | 92 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 14 | 7 | 99 | 99 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 15 | 7 | 106 | 106 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 16 | 7 | 113 | 113 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 3 | 17 | 7 | 120 | 120 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 18 | 7 | 127 | 127 | exact | [DGMS81] Th. 7 | [DGMS81] Th. 7 |
| 3 | 4 | 9 | 61 | 61 | exact | [EJ16] Th. 1.2 | [EJ16] Th. 1.2 |
| 3 | 5 | 9 | 76 | 76 | exact | [EJ16] Th. 1.2 | [EJ16] Th. 1.2 |
| 3 | 6 | 9 | 91 | 91 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 7 | 9 | 106 | 106 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 8 | 9 | 121 | 121 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 9 | 9 | 136 | 136 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 10 | 9 | 151 | 151 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 11 | 9 | 166 | 166 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 12 | 9 | 181 | 181 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 13 | 9 | 196 | 196 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 14 | 9 | 211 | 211 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 15 | 9 | 226 | 226 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 16 | 9 | 241 | 241 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 17 | 9 | 256 | 256 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 18 | 9 | 271 | 271 | exact | [DGMS81] Th. 9 | [DGMS81] Th. 9 |
| 3 | 4 | 10 | 82 | 82 | exact | [AEJ16] Th. 4.1 | [AEJ16] Th. 4.1 |
| 3 | 5 | 10 | 98 | 126 |  | [ABGMV07] Th. 2.3 | [ABGMV07] Th. 2.2 (i) |
| 3 | 6 | 10 | 115 | 135 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 138 [ABV09] Th. 3 (i)) |
| 3 | 7 | 10 | 134 | 182 |  | [ABGMV07] Th. 2.3 | [ABGMV07] Th. 2.2 (i) |
| 3 | 8 | 10 | 151 | 206 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 2 |
| 3 | 9 | 10 | 168 | 200 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 206 [ABV09] Th. 3 (i)) |
| 3 | 10 | 10 | 186 | 272 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 276 [AAB23] Cor. 2) |
| 3 | 11 | 10 | 204 | 274 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 2 |
| 3 | 12 | 10 | 221 | 265 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 274 [ABV09] Th. 3 (i)) |
| 3 | 13 | 10 | 240 | 338 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 344 [AAB23] Cor. 2) |
| 3 | 14 | 10 | 257 | 342 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 2 |
| 3 | 15 | 10 | 274 | 330 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 342 [ABV09] Th. 3 (i)) |
| 3 | 16 | 10 | 292 | 404 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 412 [AAB23] Cor. 2) |
| 3 | 17 | 10 | 310 | 410 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 2 |
| 3 | 18 | 10 | 327 | 395 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 410 [ABV09] Th. 3 (i)) |
| 3 | 4 | 12 | 163 | 220 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 3 | 5 | 12 | 200 | 230 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 3 | 6 | 12 | 235 | 243 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 250 [ABV09] Th. 3 (i)) |
| 3 | 7 | 12 | 272 | 334 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 3 | 8 | 12 | 308 | 374 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 3 |
| 3 | 9 | 12 | 344 | 360 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 374 [ABV09] Th. 3 (i)) |
| 3 | 10 | 12 | 381 | 488 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 500 [AAB23] Cor. 3) |
| 3 | 11 | 12 | 418 | 498 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 3 |
| 3 | 12 | 12 | 453 | 477 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 498 [ABV09] Th. 3 (i)) |
| 3 | 13 | 12 | 490 | 606 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 624 [AAB23] Cor. 3) |
| 3 | 14 | 12 | 526 | 622 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 3 |
| 3 | 15 | 12 | 562 | 594 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 622 [ABV09] Th. 3 (i)) |
| 3 | 16 | 12 | 599 | 724 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 748 [AAB23] Cor. 3) |
| 3 | 17 | 12 | 636 | 746 |  | [ABGMV07] Th. 2.3 | [AAB23] Cor. 3 |
| 3 | 18 | 12 | 671 | 711 |  | [ABGMV07] Th. 2.3 | [GJV] Thm. (gen. upper bound) (prev. 746 [ABV09] Th. 3 (i)) |
| 4 | 5 | 7 | 69 | 89 |  | [GJV] exhaustive generation (prev. 66, Moore-type) | **[JL26] explicit graph (re-verified here)** (prev. 96: [GJV] Constr. (add-edge) (prev. 120 from [BM11] monotonicity)) |
| 4 | 6 | 7 | 79 | 79 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 4 | 7 | 7 | 92 | 115 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 142: [BM11] monotonicity (n(g) < n(g+1)) applied to the g+1 bound, as tabulated by GJV) |
| 4 | 8 | 7 | 105 | 105 | exact | [EJ16] Th. 1.2 | [EJ16] Th. 1.2 |
| 4 | 9 | 7 | 118 | 153 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 191: [GJV] Thm. (gen. upper bound) (prev. 200 from [BM11] monotonicity)) |
| 4 | 10 | 7 | 131 | 131 | exact | [EJ16] Th. 1.2 | [EJ16] Th. 1.2 |
| 4 | 11 | 7 | 144 | 193 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 242: [GJV] Constr. (odd) (prev. 118162 [CGK81])) |
| 4 | 12 | 7 | 157 | 157 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 4 | 13 | 7 | 170 | 235 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 268: [BM11] monotonicity (n(g) < n(g+1)) applied to the g+1 bound, as tabulated by GJV) |
| 4 | 14 | 7 | 183 | 256 |  | Moore-type bound 1+13m [DGMS81] (computed here; m=14 not in GJV tables) | *derived here, unpublished*: GJV Thm. (gen. upper bound) case m=rk+l(r-1), k=l=2, s=4, applied to the (4,7)-cage (n=67, 5 vertices / 3 edges pairwise ≥4 apart per GJV repo data); explicit graph built and verified (`derived_r4_m14_g7_n256.txt`) |
| 4 | 5 | 8 | 97 | 121 |  | [ABGMV07] Th. 2.3 | [BMG10] Th. 3.1 |
| 4 | 6 | 8 | 114 | 138 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 4 | 7 | 8 | 131 | 143 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 4 | 8 | 8 | 148 | 151 |  | [ABGMV07] Th. 2.3 | [ABV09] Cor. 6 (ii) |
| 4 | 9 | 8 | 165 | 201 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 4 | 10 | 8 | 182 | 206 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 4 | 11 | 8 | 199 | 302 |  | [ABGMV07] Th. 2.3 | [GJV] Constr. (odd) (prev. 236252 [CGK81]) |
| 4 | 12 | 8 | 216 | 222 |  | [ABGMV07] Th. 2.3 | [ABV09] Cor. 6 (ii) |
| 4 | 13 | 8 | 233 | 269 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 4 | 5 | 9 | 201 | 360 |  | Moore-type bound [DGMS81] | [GJV] Constr. (add-edge) (prev. 1125 from [BM11] monotonicity) |
| 4 | 6 | 9 | 241 | 383 |  | Moore-type bound [DGMS81] | [ABV09] Th. 1 |
| 4 | 7 | 9 | 281 | 422 |  | Moore-type bound [DGMS81] | [GJV] Constr. (odd) (prev. 741 from [BM11] monotonicity) |
| 4 | 8 | 9 | 321 | 505 |  | Moore-type bound [DGMS81] | [GJV] Constr. (even) (prev. 510 [ABV09] Th. 3 (iii)) |
| 4 | 9 | 9 | 361 | 809 |  | Moore-type bound [DGMS81] | [GJV] Thm. (gen. upper bound) (prev. 1091 from [BM11] monotonicity) |
| 4 | 10 | 9 | 401 | 961 |  | Moore-type bound [DGMS81] | [GJV] Constr. (even) (prev. 1099 from [BM11] monotonicity) |
| 4 | 11 | 9 | 441 | 1094 |  | Moore-type bound [DGMS81] | [GJV] Constr. (odd) (prev. 9566194 [CGK81]) |
| 4 | 12 | 9 | 481 | 764 |  | Moore-type bound [DGMS81] | [ABV09] Th. 3 (iii) |
| 4 | 13 | 9 | 521 | 1351 |  | Moore-type bound [DGMS81] | [GJV] Thm. (gen. upper bound) (prev. 1457 from [BM11] monotonicity) |
| 5 | 6 | 7 | 127 | 159 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 240: [BM11] monotonicity (n(g) < n(g+1)) applied to the g+1 bound, as tabulated by GJV) |
| 5 | 7 | 7 | 148 | 266 |  | Moore-type bound [DGMS81] | **[JL26] explicit graph (re-verified here)** (prev. 290: [GJV] Constr. (odd) (prev. 822 [CGK81])) |
| 5 | 8 | 7 | 169 | 169 | exact | [ABV09] Cor. 2 | [ABV09] Cor. 2 |
| 5 | 9 | 7 | 190 | 290 |  | Moore-type bound [DGMS81] | [GJV] Constr. (odd) (prev. 312 from [BM11] monotonicity) |
| 5 | 10 | 7 | 211 | 302 |  | Moore-type bound [DGMS81] | [ABV09] Th. 3 (iii) |
| 5 | 11 | 7 | 232 | 322 |  | Moore-type bound [DGMS81] | [GJV] Constr. (odd) (prev. 118250 [CGK81]) |
| 5 | 12 | 7 | 253 | 385 |  | Moore-type bound [DGMS81] | [GJV] Constr. (even) (prev. 451 from [BM11] monotonicity) |
| 5 | 13 | 7 | 274 | 386 |  | Moore-type bound [DGMS81] | [GJV] Constr. (odd) (prev. 456 from [BM11] monotonicity) |
| 5 | 6 | 8 | 196 | 241 |  | [ABGMV07] Th. 2.3 | [BMG10] Th. 3.1 |
| 5 | 7 | 8 | 222 | 386 |  | [ABGMV07] Th. 2.3 | [GJV] Constr. (odd) (prev. 842 [CGK81]) |
| 5 | 8 | 8 | 248 | 308 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 5 | 9 | 8 | 274 | 314 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 5 | 10 | 8 | 300 | 324 |  | [ABGMV07] Th. 2.3 | [ABV09] Cor. 6 (ii) |
| 5 | 11 | 8 | 326 | 236342 |  | [ABGMV07] Th. 2.3 | [CGK81] |
| 5 | 12 | 8 | 352 | 452 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |
| 5 | 13 | 8 | 378 | 458 |  | [ABGMV07] Th. 2.3 | [ABLM13] Th. 2.2 |

### Answer to the scout's claims (r=4, g=7)
| triple | scout claim | status |
|---|---|---|
| ({4,7};7) ≤ 142 | correct for GJV 2024/2026 (underlined, i.e. from monotonicity using ({4,7};8) ≤ 143 [ABLM13 Th. 2.2]) | **superseded: ≤ 115** (JL26, verified) |
| ({4,9};7) ≤ 191 | correct for GJV (their Thm. "gen. upper bound"; prev. 200) | **superseded: ≤ 153** (JL26, verified) |
| ({4,11};7) ≤ 242 | correct for GJV (their construction from 4-regular arc-transitive seeds; prev. 118162 [CGK81]) | **superseded: ≤ 193** (JL26, verified) |
| ({4,13};7) ≤ 268 | correct for GJV (monotonicity from ({4,13};8) ≤ 269) | **superseded: ≤ 235** (JL26, verified) |

Also for g=7: ({4,5};7) ≤ 89 (was 96), ({5,6};7) ≤ 159 (was 240) and ({5,7};7) ≤ 266 (was 290), all from JL26 and all verified. The lower bounds are unchanged. For r=4, g=7 and even m in {6,8,10,12}, the value is exact and equals the Moore-type bound 1+13m.

## Citation keys
- **GJV**: Goedgebeur, Jooken, Van den Eede, "Computational methods for finding bi-regular cages", arXiv:2411.17351v2 (2026); Ars Math. Contemp. 2026, doi:10.26493/1855-3974.3497.56c. Code and graphs: https://github.com/tiboat/biregGirthGraphs (last commit 2024-11-14).
- **JL26**: https://github.com/Jacklinge12/bireg-cages-records, commit 8b4bf14c1d1c19ca0d82ab24e2d145758f16390a (2026-12-01). The README says the graphs were found by simulated annealing run by an AI coding agent (Claude), using hub vertices and girth-preserving moves. The work is not peer-reviewed.
- **ABV09**: Araujo-Pardo, Balbuena, Valenzuela, "Constructions of bi-regular cages", Discrete Math. 309 (2009) 1409–1416, doi:10.1016/j.disc.2008.02.012.
- **ABGMV07**: Araujo-Pardo, Balbuena, García-Vázquez, Marcote, Valenzuela, "On the order of ({r,m};g)-cages of even girth", Discrete Math. 308 (2008) 2484–2491, doi:10.1016/j.disc.2007.05.019. Th. 2.3 is the lower bound for even g.
- **ABLM13**: Araujo-Pardo, Balbuena, López-Chávez, Montejano, "On bi-regular cages of even girth at least 8", Aequationes Math. 86 (2013) 201–216, doi:10.1007/s00010-013-0227-5.
- **AEJ16**: Araujo-Pardo, Exoo, Jajcay, "Small bi-regular graphs of even girth", Discrete Math. 339 (2016) 658–667, doi:10.1016/j.disc.2015.10.009.
- **EJ16**: Exoo, Jajcay, "Biregular cages of odd girth", J. Graph Theory 81 (2016) 50–56, doi:10.1002/jgt.21860.
- **BM11**: Balbuena, Marcote, "Monotonicity of the order of (D;g)-cages", Appl. Math. Lett. 24 (2011) 1933–1937, doi:10.1016/j.aml.2011.05.024. This gives n(g) < n(g+1), so an upper bound at girth g+1 minus 1 is an upper bound at girth g; when r and m are both odd, the handshake lemma is applied as well.
- **BMG10**: Balbuena, Marcote, González-Moreno, "Some properties of semiregular cages", DMTCS 12 (2010) 125–138.
- **AAB23**: Aguilar, Araujo-Pardo, Berman, "Semicubic cages and small graphs of even girth from voltage graphs", arXiv:2305.03290; Ars Math. Contemp. 2026, doi:10.26493/1855-3974.3116.35e.
- **DGMS81**: Downs, Gould, Mitchem, Saba, "(D;n)-cages", Congr. Numer. 32 (1981) 179–183. GJV's bib gives the volume as 308, which is likely wrong. This paper gives the Moore-type lower bound for odd g=2t+1: n ≥ 1 + m·Σ_{i=0}^{t-1}(r−1)^i. Its Th. 7 settles r=3, g=7 and its Th. 9 settles r=3, g=9.
- **CGK81**: Chartrand, Gould, Kapoor, "Graphs with prescribed degree sets and girth", Period. Math. Hungar. 12 (1981) 261–266. This gives the trivial union bound n(r,g)+n(m,g).
- **YL03** (Yang Yuansheng, Liang Weifa, Discrete Math. 269 (2003) 249–258) and **HWJ92** (Hanson, Wang, Jørgensen, Discrete Math. 101 (1992) 109–114) cover girth 6 and girth 5. They are not used in the rows above.

## Notes

### Conventions
- In GJV, JL26, ABV09 and the Abreu et al. girth-5 papers, an ({r,m};g)-graph has degree set exactly {r,m} with both degrees present, and girth exactly g. Some older papers (Chartrand–Gould–Kapoor; Downs et al.) use "(D;g)-cages" with D = {r,m}, which also means the degree set equals D. None of these sources allows a graph with only one of the two degrees.
- Connectivity is not part of the definition. All the JL26 graphs and my derived graph are connected anyway.
- "Lower" is the best proven lower bound. For odd g it is usually the Moore-type bound; for ({4,5};7) it is 69, from GJV's exhaustive search (the Moore-type bound is 66). For even g it is ABGMV07 Th. 2.3. **No 2025–2026 source improves any lower bound in this table.**
- The monotonicity of n in g ([BM11]) also moves bounds between girths: an upper bound at girth g+1 gives an upper bound at girth g (minus 1). The new g=7 records do not change any of the g=8 bounds listed.

### Gaps
- **({4,14};7)**: GJV's tables stop at m=13, and no published value exists. The Moore-type lower bound is 183. EJ16 proves n = Moore bound for all even m ≥ m0(r,g), but m0 is not explicit in the abstract. If EJ16 Th. 1.2 covers (r,g)=(4,7) with m0 ≤ 14, then n({4,14};7) = 183. EJ16 gives the exact values for m=8 and m=10, which suggests this, but I could not get the full text to check. The 256 upper bound in the table comes from GJV's theorem, which I applied myself; I built and verified the graph.
- r=4, g=8 and g=9 with m=14 are not tabulated anywhere I found.
- I found no source tabulating r=3, g=7 and g=9 beyond m=18. All entries for m ≤ 18 are exact.

### 2025–2026 activity
1. GJV was revised as arXiv v2 on 2026-11-29 and published in Ars Math. Contemp. 2026. The appendix table file in the v2 source is unchanged since Nov 2024. The paper improved 49 + 73 upper bounds and raised the ({4,5};7) lower bound to 69.
2. JL26 (GitHub, 2026-12-01/02) gives seven new girth-7 upper bounds from AI-agent-run simulated annealing (table above). It is not peer-reviewed. I re-verified all seven graphs. GitHub repository search for "bi-regular cage", "bireg cages", "biregular cage(s)" and "semiregular cage" found only this repo and `tiboat/biregGirthGraphs`. GitHub code search was not usable.
3. Araujo-Pardo & Kiss, "On balanced biregular cages", arXiv:2604.22395 (v2, May 2026). This is a **different problem**: the graphs must have equally many vertices of each degree. Its bounds are not comparable to this table.
4. **Bipartite biregular cages** are also a different problem, because there the degree depends on the side of the bipartition. Papers on it: Araujo-Pardo, Jajcay, Ramos-Rivera, Szőnyi, J. Combin. Des. 2022; arXiv:1907.11568, arXiv:2310.12137; Araujo-Pardo, Kiss, Szőnyi, Bol. Soc. Mat. Mex. 2024. Gyürki–Jajcay–Jánoš–Širáň–Wang, "Using bi-coset graphs to construct small regular and biregular graphs" (Discrete Math. 2024) also builds biregular graphs; bi-coset graphs are naturally bipartite, so this is probably the bipartite version. I did not read its full text. Biregular planar cages are a separate problem as well (Araujo-Pardo, Barrera-Cruz, García-Colín, DMGT 2023).
5. The Exoo–Jajcay Dynamic Cage Survey (EJC DS16) is still at Version 3 (26 July 2013) and has **no bi-regular section or tables**. Exoo's ginger.indstate.edu pages returned HTTP 503. The House of Graphs keyword "bi-regular cage" holds only a selection of the small exact cages from GJV's exhaustive lists (per GJV §3); its API needs authentication and was not queried.

## Downloaded / derived graph files (raw data, nothing executed)
`seeds_downloaded/`:
- `Jacklinge12_bireg-cages-records_graphs.txt`: the 7 JL26 graphs. Format: `g r m n graph6`.
- `Jacklinge12_bireg-cages-records_README.md`
- `tiboat_biregGirthGraphs/found_graphs/*.s6`: GJV construction outputs in sparse6, named `r{r}_m{m}_g{g}_n{n}`. Relevant files: r4: m5 g7 n96, m9 g7 n194 (the table's 191 comes from a theorem, not this file), m11 g7 n242, m11 g8 n302, m5 g9 n360, m7 g9 n422, m8 g9 n505, m9 g9 n962, m10 g9 n961, m11 g9 n1094; r5: m7 g7 n290, m9 g7 n290, m11 g7 n322, m12 g7 n385, m13 g7 n386, m7 g8 n386.
- `tiboat_biregGirthGraphs/exh_lists/*.g6`: GJV's exhaustive cage lists for r=3: ({3,4};7) n=29, ({3,5};7) n=36 (3.5 MB), ({3,4};9) n=61, ({3,4};10) n=82.

`derived_r4_m14_g7_n256.txt`: a ({4,14};7)-graph on 256 vertices (graph6). I built it with GJV's theorem from the (4,7)-cage in GJV's `regularGraphs.s6` and verified it: degrees {4:252, 14:4}, girth 7, connected.
