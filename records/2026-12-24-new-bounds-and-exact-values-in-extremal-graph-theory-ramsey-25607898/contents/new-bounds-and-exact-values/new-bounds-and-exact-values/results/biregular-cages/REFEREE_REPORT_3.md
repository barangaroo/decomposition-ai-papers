# Referee report 3: bi-regular cage certificates, round 3

Referee 3 (independent), 2026-12-22 UTC. Scope: every `*.g6` in `certs/round3/`. There were 23 files, and no new ones appeared while I worked.
Convention: n({r,m};g) is the minimum order of a graph of girth exactly g whose degree set is exactly {r,m} (GJV, arXiv:2411.17351).

## Verdict in one paragraph

All 23 certificates are valid. Each one is a simple connected graph of the stated order, with degree set exactly {r,m} and girth exactly g; two independent girth computations agree. **21 cells are new upper bounds**: 19 are NEW-STRONG and 2 are NEW-WEAK. **r4_m14_g7_n183 is valid, and it attains the Moore lower bound 183, so it proves n({4,14};7)=183. I classify it NOT-NEW**, because Exoo–Jajcay (JGT 81, 2016) already prove that Moore-bound ({4,m};7)-cages exist for even m from a threshold onward. The reasons, and one caveat, are in the "({4,14};7)" section below.
The scratchpad `cells.txt` mis-attributes the 256 bound for (4,14,7) to "GJV/table". The GJV tables stop at m=13 for r=4. The 256 comes only from applying GJV's general theorem by hand. Every other "previous" value in `cells.txt` for these 22 cells matches what I re-derived.

## Method

* `referee3_checker.py` (this directory, SHA-256 `0273afd6f596677eb9b407158332a07f480184c8bcc8861c2e417cb2593576ab`) was written from scratch. I did not read or run `code/`, `referee_checker.py` or `referee2_checker.py`.
  * Strict graph6 decoder. It rejects characters outside 63..126, non-minimal size headers, the wrong byte length and nonzero padding bits, and requires exactly one graph per file. It sets only the upper triangle, so loops and multi-edges are impossible; it also checks explicitly for loops.
  * The decoded edge set equals `networkx.from_graph6_bytes` on all 23 files. Self-test on Petersen, Heawood, Tutte, a 30-vertex LCF graph, C11 and K5: girth and round-trip are correct, and malformed strings are rejected.
  * Exact girth: BFS from every vertex, taking the minimum of d(u)+d(w)+1 over non-tree edges, with early cut-off. Cross-checked with `networkx.girth` (networkx 3.7, Python 3.13).
  * Connectivity: my own DFS, plus `networkx.is_connected`.
* Prior art (PLAYBOOK §4), searched 2026-12-22:
  * **Zenodo 24641243 (Loop)**: the latest version is 1.2.0 (2026-11-29). `versions/latest` resolves to the same record, and the md5 of `science-v1.2.zip` (59d9fa852b855c840226185bedb2558b) matches the local copy. `claims.tsv` and `bireg_results2.txt` have 130 rows each and contain no graph for any of our cells beyond the claims used below.
  * **Zenodo search**, newest first: "bi-regular cages", "biregular cages", "biregular cage girth", "bi-regular girth graph6", "semiregular cage", "cages girth upper bounds graph". The only bi-regular deposit is 24641243. Record 25541246 (2026-12-22, R(C4,K_{1,52})) matched on the keyword but contains no bi-regular-cage bounds.
  * **GJV arXiv:2411.17351**: I downloaded the source of v2 (revised 2026-11-29) and of v1 afresh. `tables.tex` is identical in both after normalising whitespace, and the `main.tex` diff is editorial only. I parsed all 376 table rows, and the lower and upper bounds below are taken from that parse.
  * **tiboat/biregGirthGraphs** (GJV code): HEAD b371eba. `found_graphs/` holds none of our cells except (4,11;8) n=302, which equals the GJV table value.
  * **Jacklinge12/bireg-cages-records**: HEAD 8b4bf14 (2026-12-01), unchanged. It covers only g=7 cells for r=4 with m odd and for r=5 with m=6,7, so none of ours.
  * **GitHub repo search** for "biregular cage", "bi-regular cages", "bireg" and others: nothing else relevant.
  * **arXiv API**, titles and abstracts containing biregular/bi-regular/semiregular cage(s), plus cage+girth+degree in math.CO, sorted by date. In the last 60 days there are only GJV v2 (editorial), 2612.29653 (girth-6 cages are bipartite, regular case), 2611.09513 (mutual visibility) and 2611.26037/2612.09916 (regular girth 7). None has bi-regular bounds. 2604.22395 (balanced biregular cages) is a different problem.
* Lower bounds:
  * Even g: the GJV-table lower bound (Araujo-Pardo et al. 2007, Th. 2.3). I also recomputed the plain edge-rooted bi-regular Moore bound, and the GJV value is always at least as large.
  * Odd g: the bi-regular Moore bound 1+m·Σ_{i<t}(r−1)^i, recomputed: (4,14;7)=183 and (5,10;7)=211.
* Classification:
  * INVALID if any check fails.
  * NOT-NEW if ours ≥ the previous best, or if the value is implied by a published result.
  * Otherwise NEW-STRONG if the improvement closes ≥25% of the previous gap (previous best − lower bound), else NEW-WEAK.
  * EXACT if ours equals the proven lower bound.

## Results table

| r | m | g | ours | previous best | source of previous best | GJV-table upper | proven lower bound | class |
|---|---|---|---|---|---|---|---|---|
| 3 | 5 | 10 | 104 | 126 | GJV table | 126 | 98 | NEW-STRONG |
| 3 | 6 | 10 | 123 | 135 | GJV table | 135 | 115 | NEW-STRONG |
| 3 | 7 | 10 | 144 | 178 | Loop Zenodo 24641243 | 182 | 134 | NEW-STRONG |
| 3 | 8 | 10 | 165 | 202 | Loop Zenodo 24641243 | 206 | 151 | NEW-STRONG |
| 3 | 9 | 10 | 184 | 200 | GJV table | 200 | 168 | NEW-STRONG |
| 3 | 10 | 10 | 205 | 246 | Loop Zenodo 24641243 | 272 | 186 | NEW-STRONG |
| 3 | 11 | 10 | 226 | 268 | Loop Zenodo 24641243 | 274 | 204 | NEW-STRONG |
| 3 | 12 | 10 | 245 | 265 | GJV table | 265 | 221 | NEW-STRONG |
| 3 | 13 | 10 | 266 | 314 | Loop Zenodo 24641243 | 338 | 240 | NEW-STRONG |
| 3 | 14 | 10 | 287 | 334 | Loop Zenodo 24641243 | 342 | 257 | NEW-STRONG |
| 3 | 15 | 10 | 306 | 330 | GJV table | 330 | 274 | NEW-STRONG |
| 3 | 16 | 10 | 327 | 382 | Loop Zenodo 24641243 | 404 | 292 | NEW-STRONG |
| 3 | 17 | 10 | 348 | 400 | Loop Zenodo 24641243 | 410 | 310 | NEW-STRONG |
| 3 | 18 | 10 | 367 | 395 | GJV table | 395 | 327 | NEW-STRONG |
| 3 | 7 | 12 | 304 | 334 | GJV table | 334 | 272 | NEW-STRONG |
| 3 | 8 | 12 | 335 | 374 | GJV table | 374 | 308 | NEW-STRONG |
| 3 | 10 | 12 | 419 | 488 | GJV table | 488 | 381 | NEW-STRONG |
| 3 | 11 | 12 | 460 | 498 | GJV table | 498 | 418 | NEW-STRONG |
| 4 | 9 | 8 | 192 | 201 | GJV table | 201 | 165 | NEW-STRONG (borderline: closes exactly 25%) |
| 4 | 10 | 8 | 199 | 206 | GJV table | 206 | 182 | NEW-STRONG (29%) |
| 4 | 11 | 8 | 233 | 236 | Loop Zenodo 24641243 | 302 | 199 | NEW-WEAK (−3, closes 8%) |
| 4 | 14 | 7 | 183 | 183 (Moore cage, Exoo–Jajcay 2016) | EJ JGT 81 Th. 1.2 / main theorem | not tabulated | 183 (Moore) | NOT-NEW, EXACT (value already known) |
| 5 | 10 | 7 | 275 | 296 | Loop Zenodo 24641243 | 302 | 211 (Moore) | NEW-WEAK (−21, closes 24.7%) |

Notes:
* For r=3 at g=10 and 12, and for (4,10;8), (4,14;7) and (5,10;7), every certificate has exactly one vertex of degree m. (4,9;8) and (4,11;8) have two.
* None of the 22 new cells is EXACT.

## ({4,14};7) = 183: exact, but not new

* The certificate is valid: 183 vertices, degrees {4:182, 14:1}, girth 7, connected. 183 = 1 + 14·(1+3+9), the bi-regular Moore bound, so the certificate proves n({4,14};7)=183.
* **It is not covered by APBV 2009**, Araujo-Pardo–Balbuena–Valenzuela, "Constructions of bi-regular cages" (Cor. 2). In the GJV tables, Cor. 2 is cited for r=4 only at m=6 and m=12, the multiples of 2(r−1)=6, and 14 is not one.
* **It is covered by Exoo–Jajcay, JGT 81 (2016) 50–56** (doi 10.1002/jgt.21860). The abstract (OpenAlex) states that for every r≥3 and odd g there is m0 such that n({r,m};g) equals the Moore bound for every even m≥m0. GJV cite "Th. 1.2 [biregOdd]" as the source of the Moore-bound cages ({4,8};7)=105 and ({4,10};7)=131.
* GJV's citation pattern shows that Th. 1.2 gives explicit thresholds, not isolated examples. EJ Th. 1.2 is cited for:
  * every m from 9 to 18 for (3,m;13) (orders up to 1135), with Moore-bound gaps below m=9;
  * every m from 6 to 18 for (3,m;11), except where an earlier source exists;
  * every m from 6 to 13 for (5,m;5).
  Each run is contiguous up to the edge of GJV's table, and the odd/even pattern for r=4 at g=7 (all even m from 6 to 12 exact, all odd m open) is exactly what "even m ≥ m0 = 8" predicts.
* **Conclusion: NOT-NEW (already known exact value).**
* **Caveat:** I could not read the text of Th. 1.2 itself. The paper is behind Wiley's paywall, and fetching the full text was blocked in this session. If someone with access confirms that Th. 1.2 gives m0(4,7) ≤ 14 for even m (or an explicit list that includes 14), the classification stands as it is. Only if Th. 1.2 turned out to be a finite list stopping below 14 would this become "NEW, EXACT". I consider that unlikely, for the reasons above. In either case, the certificate is at least an explicit, independently verified witness.

## Residual risks

* "Implicitly known" constructions: I did not find any published object that yields these orders by deletion or simple modification. However, the search was limited to the sources listed in Method; no general literature crawl was done.
* (4,9;8) sits exactly at the 25% STRONG/WEAK boundary, and (5,10;7) just below it at 24.7%.

## SHA-256 of the certificates

```
e20b8ccddf8300259dc96ab0670b038239175d40fc19b308066e8994ab3fcb2f  r3_m10_g10_n205.g6
452610da680c7a5c44e97e76bd34fe93bfcb5bb28cf34862010b3df5ed6ce83a  r3_m10_g12_n419.g6
18271a277c733a68be537b8658e1b60e04126b5a3107888aaadf2f8afd8424b2  r3_m11_g10_n226.g6
96f67a8cb24f8d4a93ff4a0d4c0465bdaedcf6098ad71e83a8a018d0adefc90c  r3_m11_g12_n460.g6
68f0b73988b07285d014aca9e7ca547ae75159359405832bf71a0b0a348ba73d  r3_m12_g10_n245.g6
def1c15643ebebfb0d25940fdf8bb825cf6356c3c40fc03961dc72b965de348f  r3_m13_g10_n266.g6
2c311706c5d9d9c48b4c3d1542ccf0bf9e3d729a07a28949c476f1352b16cec2  r3_m14_g10_n287.g6
475f6f6da294039fe66330ace0cc6aefbc955b346b271546646fe594c2d4781d  r3_m15_g10_n306.g6
c066365e6650262bf11b9058c7db86a3753f538185c97eb6d88266d71d8941d5  r3_m16_g10_n327.g6
f0c0394d758e8fc969849e713f968942770235798687db67ab54f92f18c0e450  r3_m17_g10_n348.g6
19ce8bc125046d7ef555ace1cfa995cabb86d7f9152d54e267ce0ed9ad407ca7  r3_m18_g10_n367.g6
e2d008392a2de718ad60f0bfc1ac65c52c412e13fdccd0956fb3fc0443845396  r3_m5_g10_n104.g6
9914c76871696fb6379dc257b11fe61c609680e24d13b12053e804e1a795e4f7  r3_m6_g10_n123.g6
4b68c5d39ba43c3b06a6545819e6bd3646594cfeda37078c6c8fb587bd28e468  r3_m7_g10_n144.g6
3d9976005a9ac43b6d59282643c35e08a4bab042dde3989dab943455dfb71cc3  r3_m7_g12_n304.g6
1f395503bd3ca634b8cbb9f326f3ea2876697343a1a8e5a30304e48607688d19  r3_m8_g10_n165.g6
1aa03a01d3483f46626c03f8d3d73e2f730f039f0a338984d5e5f4db8619b29c  r3_m8_g12_n335.g6
54f7d5f5fe28cb1c041f59b4534e249f233f338e4f45005c08c6e4968aa7f41e  r3_m9_g10_n184.g6
e30a765d8f18890b5d733a5bbef670b9886658db03603898d6067a4136900bc6  r4_m10_g8_n199.g6
09ab648b706299d6134d621d98f48f30a4d31e8e8baec5d6cbcab3153d555023  r4_m11_g8_n233.g6
37fd613081a7bf607d123e964d931d9451f6dc7ac21d4e1811618c500d82d7b5  r4_m14_g7_n183.g6
d3584707c179936dbcaad81e5bc2ef6dbc88541ccc142d13bb6b7d2476df2bf7  r4_m9_g8_n192.g6
37df14b3d6cfe3c4cd994122cfab632082c605f9bea3af7fdf786197aef097bb  r5_m10_g7_n275.g6
```

## Full checker output (`python3 -I referee3_checker.py certs/round3`)

```
r3_m5_g10_n104.g6        PASS n=104 E=157 deg={3: 103, 5: 1} girthBFS=10 girthNX=10 conn=True sha256=e2d008392a2de718ad60f0bfc1ac65c52c412e13fdccd0956fb3fc0443845396 
r3_m6_g10_n123.g6        PASS n=123 E=186 deg={3: 122, 6: 1} girthBFS=10 girthNX=10 conn=True sha256=9914c76871696fb6379dc257b11fe61c609680e24d13b12053e804e1a795e4f7 
r3_m7_g10_n144.g6        PASS n=144 E=218 deg={3: 143, 7: 1} girthBFS=10 girthNX=10 conn=True sha256=4b68c5d39ba43c3b06a6545819e6bd3646594cfeda37078c6c8fb587bd28e468 
r3_m7_g12_n304.g6        PASS n=304 E=458 deg={3: 303, 7: 1} girthBFS=12 girthNX=12 conn=True sha256=3d9976005a9ac43b6d59282643c35e08a4bab042dde3989dab943455dfb71cc3 
r3_m8_g10_n165.g6        PASS n=165 E=250 deg={3: 164, 8: 1} girthBFS=10 girthNX=10 conn=True sha256=1f395503bd3ca634b8cbb9f326f3ea2876697343a1a8e5a30304e48607688d19 
r3_m8_g12_n335.g6        PASS n=335 E=505 deg={3: 334, 8: 1} girthBFS=12 girthNX=12 conn=True sha256=1aa03a01d3483f46626c03f8d3d73e2f730f039f0a338984d5e5f4db8619b29c 
r3_m9_g10_n184.g6        PASS n=184 E=279 deg={3: 183, 9: 1} girthBFS=10 girthNX=10 conn=True sha256=54f7d5f5fe28cb1c041f59b4534e249f233f338e4f45005c08c6e4968aa7f41e 
r3_m10_g10_n205.g6       PASS n=205 E=311 deg={3: 204, 10: 1} girthBFS=10 girthNX=10 conn=True sha256=e20b8ccddf8300259dc96ab0670b038239175d40fc19b308066e8994ab3fcb2f 
r3_m10_g12_n419.g6       PASS n=419 E=632 deg={3: 418, 10: 1} girthBFS=12 girthNX=12 conn=True sha256=452610da680c7a5c44e97e76bd34fe93bfcb5bb28cf34862010b3df5ed6ce83a 
r3_m11_g10_n226.g6       PASS n=226 E=343 deg={3: 225, 11: 1} girthBFS=10 girthNX=10 conn=True sha256=18271a277c733a68be537b8658e1b60e04126b5a3107888aaadf2f8afd8424b2 
r3_m11_g12_n460.g6       PASS n=460 E=694 deg={3: 459, 11: 1} girthBFS=12 girthNX=12 conn=True sha256=96f67a8cb24f8d4a93ff4a0d4c0465bdaedcf6098ad71e83a8a018d0adefc90c 
r3_m12_g10_n245.g6       PASS n=245 E=372 deg={3: 244, 12: 1} girthBFS=10 girthNX=10 conn=True sha256=68f0b73988b07285d014aca9e7ca547ae75159359405832bf71a0b0a348ba73d 
r3_m13_g10_n266.g6       PASS n=266 E=404 deg={3: 265, 13: 1} girthBFS=10 girthNX=10 conn=True sha256=def1c15643ebebfb0d25940fdf8bb825cf6356c3c40fc03961dc72b965de348f 
r3_m14_g10_n287.g6       PASS n=287 E=436 deg={3: 286, 14: 1} girthBFS=10 girthNX=10 conn=True sha256=2c311706c5d9d9c48b4c3d1542ccf0bf9e3d729a07a28949c476f1352b16cec2 
r3_m15_g10_n306.g6       PASS n=306 E=465 deg={3: 305, 15: 1} girthBFS=10 girthNX=10 conn=True sha256=475f6f6da294039fe66330ace0cc6aefbc955b346b271546646fe594c2d4781d 
r3_m16_g10_n327.g6       PASS n=327 E=497 deg={3: 326, 16: 1} girthBFS=10 girthNX=10 conn=True sha256=c066365e6650262bf11b9058c7db86a3753f538185c97eb6d88266d71d8941d5 
r3_m17_g10_n348.g6       PASS n=348 E=529 deg={3: 347, 17: 1} girthBFS=10 girthNX=10 conn=True sha256=f0c0394d758e8fc969849e713f968942770235798687db67ab54f92f18c0e450 
r3_m18_g10_n367.g6       PASS n=367 E=558 deg={3: 366, 18: 1} girthBFS=10 girthNX=10 conn=True sha256=19ce8bc125046d7ef555ace1cfa995cabb86d7f9152d54e267ce0ed9ad407ca7 
r4_m9_g8_n192.g6         PASS n=192 E=389 deg={4: 190, 9: 2} girthBFS=8 girthNX=8 conn=True sha256=d3584707c179936dbcaad81e5bc2ef6dbc88541ccc142d13bb6b7d2476df2bf7 
r4_m10_g8_n199.g6        PASS n=199 E=401 deg={4: 198, 10: 1} girthBFS=8 girthNX=8 conn=True sha256=e30a765d8f18890b5d733a5bbef670b9886658db03603898d6067a4136900bc6 
r4_m11_g8_n233.g6        PASS n=233 E=473 deg={4: 231, 11: 2} girthBFS=8 girthNX=8 conn=True sha256=09ab648b706299d6134d621d98f48f30a4d31e8e8baec5d6cbcab3153d555023 
r4_m14_g7_n183.g6        PASS n=183 E=371 deg={4: 182, 14: 1} girthBFS=7 girthNX=7 conn=True sha256=37fd613081a7bf607d123e964d931d9451f6dc7ac21d4e1811618c500d82d7b5 
r5_m10_g7_n275.g6        PASS n=275 E=690 deg={5: 274, 10: 1} girthBFS=7 girthNX=7 conn=True sha256=37df14b3d6cfe3c4cd994122cfab632082c605f9bea3af7fdf786197aef097bb 
TOTAL 23 files, ALL PASS

| r | m | g | ours | Moore-type LB (own calc) | proven LB | previous best | source | class |
|---|---|---|---|---|---|---|---|---|
| 3 | 5 | 10 | 104 | 92 | 98 | 126 | GJV table | NEW-STRONG (closes 79% of gap) |
| 3 | 6 | 10 | 123 | 107 | 115 | 135 | GJV table | NEW-STRONG (closes 60% of gap) |
| 3 | 7 | 10 | 144 | 122 | 134 | 178 | Loop Zenodo 24641243 | NEW-STRONG (closes 77% of gap) |
| 3 | 7 | 12 | 304 | 250 | 272 | 334 | GJV table | NEW-STRONG (closes 48% of gap) |
| 3 | 8 | 10 | 165 | 137 | 151 | 202 | Loop Zenodo 24641243 | NEW-STRONG (closes 73% of gap) |
| 3 | 8 | 12 | 335 | 281 | 308 | 374 | GJV table | NEW-STRONG (closes 59% of gap) |
| 3 | 9 | 10 | 184 | 152 | 168 | 200 | GJV table | NEW-STRONG (closes 50% of gap) |
| 3 | 10 | 10 | 205 | 167 | 186 | 246 | Loop Zenodo 24641243 | NEW-STRONG (closes 68% of gap) |
| 3 | 10 | 12 | 419 | 343 | 381 | 488 | GJV table | NEW-STRONG (closes 64% of gap) |
| 3 | 11 | 10 | 226 | 182 | 204 | 268 | Loop Zenodo 24641243 | NEW-STRONG (closes 66% of gap) |
| 3 | 11 | 12 | 460 | 374 | 418 | 498 | GJV table | NEW-STRONG (closes 48% of gap) |
| 3 | 12 | 10 | 245 | 197 | 221 | 265 | GJV table | NEW-STRONG (closes 45% of gap) |
| 3 | 13 | 10 | 266 | 212 | 240 | 314 | Loop Zenodo 24641243 | NEW-STRONG (closes 65% of gap) |
| 3 | 14 | 10 | 287 | 227 | 257 | 334 | Loop Zenodo 24641243 | NEW-STRONG (closes 61% of gap) |
| 3 | 15 | 10 | 306 | 242 | 274 | 330 | GJV table | NEW-STRONG (closes 43% of gap) |
| 3 | 16 | 10 | 327 | 257 | 292 | 382 | Loop Zenodo 24641243 | NEW-STRONG (closes 61% of gap) |
| 3 | 17 | 10 | 348 | 272 | 310 | 400 | Loop Zenodo 24641243 | NEW-STRONG (closes 58% of gap) |
| 3 | 18 | 10 | 367 | 287 | 327 | 395 | GJV table | NEW-STRONG (closes 41% of gap) |
| 4 | 9 | 8 | 192 | 145 | 165 | 201 | GJV table | NEW-STRONG (closes 25% of gap) |
| 4 | 10 | 8 | 199 | 158 | 182 | 206 | GJV table | NEW-STRONG (closes 29% of gap) |
| 4 | 11 | 8 | 233 | 171 | 199 | 236 | Loop Zenodo 24641243 | NEW-WEAK (closes 8% of gap) |
| 4 | 14 | 7 | 183 | 183 | 183 | 183 (=LB) | EJ2016 Th1.2 (Moore cage, even m) | NOT-NEW (EXACT, already known) |
| 5 | 10 | 7 | 275 | 211 | 211 | 296 | Loop Zenodo 24641243 | NEW-WEAK (closes 25% of gap) |
```
