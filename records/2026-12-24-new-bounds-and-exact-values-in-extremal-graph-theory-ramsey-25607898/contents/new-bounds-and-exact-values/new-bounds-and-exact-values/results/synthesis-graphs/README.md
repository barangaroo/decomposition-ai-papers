# Pooled-thread graphs: girth 6, 7, 8, z(n;2) and balanced girth 8 (synthesis, refereed 2026-12-22)

## Origin and credit

These 62 graphs come from the **synthesis session on branch `claude/wonderful-mayer-hfb7ft`** (commit `5a99480`,
`research/synthesis/certs/`). That session pooled 1208 graph files from the parallel research threads, read each graph
in every table it is valid for, grew and trimmed the graphs across sizes, and then ran a short anneal at girth 7
and 8. Its write-up (`research/synthesis/README.md` on that branch) also states the vertex-split lemma M1 and the
point-and-line split M1b. Section 9 of [`../../RESULTS.md`](../../RESULTS.md) covers M1b.

The certificates are copied here unchanged (`SHA256SUMS`). The synthesis branch's search code (`closure.cpp`), its own
verifier and its five extra q = 11 lemma graphs (`certs_lemma/`) are **not** copied. The q = 11 graphs were not part
of the row-by-row referee pass.

## Problems

| file prefix | problem | n means |
|---|---|---|
| `6_`, `7_`, `8_` | ex(n; {C3,…,C_{g−1}}): the most edges in an n-vertex graph of girth ≥ g | number of vertices |
| `b6_` | Zarankiewicz z(n;2): the most edges in a C4-free bipartite graph with n+n vertices | vertices per side |
| `b8_` | ex(n,n; {C4,C6}): the most edges in a bipartite girth-≥8 graph with n+n vertices | vertices per side |

Every row is a **lower bound** given by an explicit graph. No optimality is claimed.

## Referee verdict (2026-12-22)

**All 62 certificates are valid. 31 are NEW-STRONG, 24 NEW-WEAK and 7 NOT-NEW.** 17 of the 31 NEW-STRONG rows beat
everything else by only +1.

The referee's labels are measured against three things at once: published values; simple derivations from published
graphs; and **every certificate already in our own ledger**. The published values are Marshall 2011 Tables
B.2–B.4, read from the thesis itself, which match Abajo–Balbuena–Diánez 2010 Table 3 at girth 7, and both
Jacklinge12 GitHub repositories, fetched again. The simple derivations are vertex deletions and greedy vertex
additions plus an edge fill. The referee's `derive.c` tried them from about 2,600 start graphs: Jacklinge12, House of
Graphs, the arXiv:2511.07247 spectra graphs, ours, PG(2,7/8/9), W(3/4/5) and 98₁₀.

- **NEW-STRONG** beats all three.
- **NEW-WEAK** beats every published value, but is one or two simple steps from one of our own certificates (a ledger
  fill-in), or equals a greedy addition chain from a published graph.
- **NOT-NEW** equals a value we had already packaged, or a one-vertex step from a published Jacklinge12 graph.

**Read the NEW-WEAK label carefully.** Girth 7, n = 80–89, equal a greedy addition chain on House of Graphs 57798, a
published 4-regular girth-7 graph on 72 vertices (Eze, Jajcay, Jajcayová and Závacká). The `higher-girth` package
would call a tie with a simple derivation of a published non-cage graph NOT-NEW. The referee kept them NEW-WEAK
because they still beat Marshall/ABD by +3 to +6 and Jacklinge12 by +3 to +4. Do not present them as discoveries.

### Rows that improve or correct our other packages

The certificates are kept here. The other packages' READMEs point to them.

- **`higher-girth`**:
  - **Girth 6:** n = 190 (933 → 935) and n = 191 (937 → 938). The n = 120 row was raised from 471 to 472 using
    that package's own z(60;2) certificate. The referee found this; the synthesis graph is the same value.
  - **Girth 7:** n = 76–81 (155, 157, 159, 161, 163, 165 → 156, 158, 160, 163, 165, 168). The referee also found
    that the old values are tied (76–78) or beaten (79–81) by greedy additions to House of Graphs 57798, so the
    `higher-girth` rows are now NOT-NEW.
  - **Girth 8:** n = 104 (211 → 213), 105 (213 → 215), 106 (216 → 217) and 114 (238 → 239).
  - **z(n;2):** z(95;2) goes from 933 to 935.
- **`bipartite-girth8`:** n = 91 (446 → 447), 92 (450 → 451), 96 (468 → 469) and 105 (526 → 527).
- **New sizes not in any of our packages:** girth 6 at n = 189; girth 7 at n = 82–115, 117 and 122; girth 8 at
  n = 183, 184 and 199; z(n;2) at n = 94 and 97.

## How to verify

```
cd research/results/synthesis-graphs && python3 -I check_synthesis.py      # about 1 s
```

`check_synthesis.py` uses only the Python 3 standard library. It was written fresh for this package and does not
import or copy the synthesis branch's `verify.py` or `closure.cpp`, or the referee's `chk.py`. It does five things:

- **A. Self-tests.** Heawood, Petersen, C8, K_{2,3} and K_{1,3}. Rejection of graph6 strings with bad padding,
  length or characters. PG(2,q) for q = 5, 7, 8, 9 built from its own GF(q) tables.
- **B. Certificates.** Each graph6 file is decoded strictly. The checker confirms the order and edge count, and
  computes the exact girth by BFS from every vertex. General rows must have girth exactly g. `b6_` rows need a
  balanced n+n bipartition and no 4-cycle. `b8_` rows need a balanced n+n bipartition and girth exactly 8. Balance
  is decided by a subset sum over components.
- **C. `records.csv`.** Every row names its certificate, and its order and edge count match the checked graph.
- **D. M1, no search.** The checker splits one point of PG(2,q) into k+1 points, joined to the point's q+1 lines by
  an explicit pair-disjoint block system. It rebuilds the nine `higher-girth` girth-6 rows that the referee found
  follow from M1: 192, 462, 465, 663, 666, 669, 916, 920 and 922. It then compares them with `../higher-girth/results.csv`.
- **E. M1b, no search.** The checker builds the corollary graph for (q,k) = (5,2), (5,3), (7,2), (7,3), (8,2),
  (8,3), (9,2), (9,3) and (9,4). It checks that each is C4-free and balanced, with (q+1)(q²+q+1) + (k+1)² edges. The
  last case is **z(95;2) ≥ 935**, rebuilt from scratch.

`CHECK_OUTPUT.txt` is the output: **ALL PASS**, 62/62 certificates, 0 inconsistencies in the 62 rows.

## Files

- `certs/*.g6`: one graph6 line each. The names are `<table>_n<n>_e<edges>.g6`.
- `records.csv`: one row per graph. It has the table and n; the vertices and edges; the best published value and
  its source; our ledger value before this package; the referee's classification; the referee's full previous-best
  text and reason; and the certificate path.
- `check_synthesis.py`, `CHECK_OUTPUT.txt`, `SHA256SUMS`.

## Results

"JL" is Jacklinge12, which is self-published on GitHub and says an AI agent produced it. "ABD" is Abajo, Balbuena
and Diánez 2010. "Ledger" is our value before this package. For `b6` and `b8`, n is per side.

### NEW-STRONG (31 rows)

| table | n | edges | previous best and its source (referee, 2026-12-22) | classification |
|---|---|---|---|---|
| girth ≥6 | 190 | 935 | Ledger: 933. Jacklinge12: 932. Marshall B.2: 925. Best simple derivation found: 934 (ledger 188/926 + 2 vertices), 933 (JL n=192 - 2), 931 (one-vertex split of PG(2,9)). | **NEW-STRONG**: +2 over ledger and +1 over the best derivation; the algebraic point+line double split (M1b) of PG(2,9); not in Damasdi-Heger-Szonyi 2013; other prior art unverified |
| girth ≥7 | 90 | 191 | Jacklinge12: 187. Marshall/ABD: 184. Best derivation found: 190 (HoG 57798 + 18 vertices). | **NEW-STRONG**: thin: +1 over a heuristic addition chain, +4 over JL |
| girth ≥7 | 91 | 194 | Jacklinge12: 189. Marshall/ABD: 186. Best derivation found: 192. | **NEW-STRONG**: +2 over derivations, +5 over JL |
| girth ≥7 | 92 | 196 | Jacklinge12: 191. Marshall/ABD: 188. Best derivation found: 195 (HoG 57798 + 20 vertices, or our n=73 certificate + 19). | **NEW-STRONG**: thin: +1 over derivations, +5 over JL |
| girth ≥7 | 93 | 199 | Jacklinge12: 194. Marshall/ABD: 190. Best derivation found: 197. | **NEW-STRONG**: +2 over derivations, +5 over JL |
| girth ≥7 | 94 | 202 | Jacklinge12: 196. Marshall/ABD: 193. Best derivation found: 199. | **NEW-STRONG**: +3 over derivations, +6 over JL |
| girth ≥7 | 95 | 204 | Jacklinge12: 199. Marshall/ABD: 196. Best derivation found: 201. | **NEW-STRONG**: +3, +5 over JL |
| girth ≥7 | 96 | 207 | Jacklinge12: 202. Marshall/ABD: 198. Best derivation found: 202. | **NEW-STRONG**: +5 |
| girth ≥7 | 97 | 209 | Jacklinge12: 205. Marshall/ABD: 201. Best derivation found: 205. | **NEW-STRONG**: +4 |
| girth ≥7 | 98 | 212 | Jacklinge12: 208. Marshall/ABD: 204. Best derivation found: 208. | **NEW-STRONG**: +4 |
| girth ≥7 | 99 | 215 | Jacklinge12: 211. Marshall/ABD: 206. Best derivation found: 211. | **NEW-STRONG**: +4 |
| girth ≥7 | 100 | 217 | Jacklinge12: 214. Marshall/ABD: 209. Best derivation found: 214. | **NEW-STRONG**: +3 |
| girth ≥7 | 101 | 220 | Jacklinge12: 217. Marshall/ABD: 212. Best derivation found: 217. | **NEW-STRONG**: +3 |
| girth ≥7 | 102 | 222 | Jacklinge12: 220. Marshall/ABD: 214. Best derivation found: 220. | **NEW-STRONG**: +2 |
| girth ≥7 | 103 | 225 | Jacklinge12: 223. Marshall/ABD: 217. Best derivation found: 223. | **NEW-STRONG**: +2 |
| girth ≥7 | 104 | 228 | Jacklinge12: 226. Marshall/ABD: 220. Best derivation found: 226. | **NEW-STRONG**: +2 |
| girth ≥7 | 105 | 230 | Jacklinge12: 229. Marshall/ABD: 223. Best derivation found: 229. | **NEW-STRONG**: thin: +1 over a self-published GitHub value and its closure |
| girth ≥7 | 106 | 233 | Jacklinge12: 232. Marshall/ABD: 225. Best derivation found: 232. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 107 | 236 | Jacklinge12: 235. Marshall/ABD: 228. Best derivation found: 235. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 108 | 239 | Jacklinge12: 237. Marshall/ABD: 231. Best derivation found: 238 (JL n=103 + 5 vertices, or HoG 53174 deletion). | **NEW-STRONG**: thin: +1 over derivations, +2 over JL |
| girth ≥7 | 109 | 241 | Jacklinge12: 240. Marshall/ABD: 234. Best derivation found: 240. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 110 | 244 | Jacklinge12: 243. Marshall/ABD: 237. Best derivation found: 243. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 111 | 247 | Jacklinge12: 246. Marshall/ABD: 240. Best derivation found: 246. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 112 | 250 | Jacklinge12: 248. Marshall/ABD: 243. Best derivation found: 249 (JL n=106/107 + additions). | **NEW-STRONG**: thin: +1 over derivations, +2 over JL |
| girth ≥7 | 113 | 253 | Jacklinge12: 252. Marshall/ABD: 246. Best derivation found: 252. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 114 | 256 | Jacklinge12: 255. Marshall/ABD: 249. Best derivation found: 255. | **NEW-STRONG**: thin, +1 |
| girth ≥7 | 115 | 259 | Jacklinge12: 258. Marshall/ABD: 252. Best derivation found: 258. | **NEW-STRONG**: thin, +1 |
| girth ≥8 | 183 | 450 | Marshall B.4: 448. Jacklinge12 only matched 448. Best derivation found: 449 (JL n=184 minus 2 vertices, JL n=177 + 6, W(4) + 13, our bip8 n=90 + 3). | **NEW-STRONG**: thin: +1 over derivations, +2 over Marshall |
| z(n;2) | 95 | 935 | Ledger: 933. Best derivation found: 934 (ledger 188/926 + 2 vertices). JL closure: 933. PG(2,9) + 4 pairs: 927. | **NEW-STRONG**: +2 over ledger, +1 over derivations; algebraic M1b construction; prior art unsettled, DHS 2013 does not contain it |
| bal. bip. girth 8 | 91 | 447 | Ledger: 446. Nothing published. Best derivation found: 446 (W(4) + pairs, JL n=184 minus 2, our neighbours). | **NEW-STRONG**: thin, +1 |
| bal. bip. girth 8 | 92 | 451 | Ledger: 450. Nothing published. Best derivation found: 450 (W(4) + 7 pairs, our n=93 minus a pair). | **NEW-STRONG**: thin, +1 |

### NEW-WEAK (24 rows)

| table | n | edges | previous best and its source (referee, 2026-12-22) | classification |
|---|---|---|---|---|
| girth ≥6 | 189 | 930 | Jacklinge12: 929. Marshall B.2: 923. Nothing in the ledger. Our ledger graph 188/926 plus one degree-4 vertex gives 930. Best from JL graphs: 929. | **NEW-WEAK**: +1 over JL, but a one-vertex addition to our own ledger graph |
| girth ≥6 | 191 | 938 | Ledger: 937. Jacklinge12: 936. Marshall B.2: 927. Our ledger graph 188/926 plus 3 added vertices gives 938. | **NEW-WEAK**: +1 over listed ledger, but a simple addition chain from our own ledger graph |
| girth ≥7 | 76 | 156 | Marshall B.3 = ABD Table 3: 154. Ledger: 155. Our n=73 certificate + 3 vertices gives 156. HoG 51036/57798 + additions gives 155. | **NEW-WEAK**: ledger fill-in by additions to our own n=73 certificate |
| girth ≥7 | 77 | 158 | Marshall/ABD: 156. Ledger: 157. Our n=71 or n=73 certificate + additions gives 158. Best from published graphs: 157. | **NEW-WEAK**: ledger fill-in by additions |
| girth ≥7 | 78 | 160 | Marshall/ABD: 158. Ledger: 159. Our n=73 certificate + 5 vertices gives 160. Best from published graphs: 159. | **NEW-WEAK**: ledger fill-in by additions |
| girth ≥7 | 79 | 163 | Marshall/ABD: 160. Ledger: 161. Our n=73 certificate + 6 vertices gives 163. HoG 57798 + 7 vertices gives 162. | **NEW-WEAK**: ledger fill-in; the ledger's own 161 is below the HoG 57798 addition chain |
| girth ≥7 | 80 | 165 | Marshall/ABD: 162. Ledger: 163. HoG 57798 (a published (4,7)-graph on 72 vertices, Eze-Jajcay-Jajcayova-Zavacka 2025) + 8 greedily added vertices gives exactly 165. | **NEW-WEAK**: equals a greedy ABD-style addition chain from a published (4,7)-graph |
| girth ≥7 | 81 | 168 | Marshall/ABD: 164. Ledger: 165. HoG 57798 + 9 vertices gives 168. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 82 | 170 | Marshall/ABD: 166. Nothing in ledger or JL. HoG 57798 + 10 vertices gives 170. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 83 | 173 | Marshall/ABD: 168. HoG 57798 + 11 vertices gives 173. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 84 | 175 | Marshall/ABD: 171. HoG 57798 + 12 vertices gives 175. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 85 | 178 | Marshall/ABD: 174. HoG 57798 + 13 vertices gives 178. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 86 | 181 | Jacklinge12: 177. Marshall/ABD: 176. HoG 57798 + 14 vertices gives 181. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 87 | 183 | Jacklinge12: 179. Marshall/ABD: 178. HoG 57798 + 15 vertices gives 183. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 88 | 186 | Jacklinge12: 182. Marshall/ABD: 180. HoG 57798 + 16 vertices gives 186. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥7 | 89 | 188 | Jacklinge12: 185. Marshall/ABD: 182. HoG 57798 + 17 vertices gives 188. | **NEW-WEAK**: equals an addition chain from HoG 57798 |
| girth ≥8 | 104 | 213 | Marshall B.4: 206. Ledger: 212 (bip8 n=52 as a general graph). Our bip8 n=53 certificate (106/217) minus its two degree-2 vertices gives 213. Best from published graphs: 212 (HoG 50946 + 8 vertices). W(4) deletion: 210-211. | **NEW-WEAK**: +1 over listed ledger, but a two-vertex deletion from our own certificate |
| girth ≥8 | 105 | 215 | Marshall B.4: 209. Ledger: 213. Our bip8 n=53 certificate minus a degree-2 vertex gives 215. W(4) deletion: 213. | **NEW-WEAK**: a one-vertex deletion from our own certificate |
| girth ≥8 | 114 | 239 | Marshall B.4: 236. Ledger: 238. W(4) deletion: 238. Our girth-8 n=113 certificate (236) plus one vertex of degree 3 gives 239. | **NEW-WEAK**: a one-vertex addition to our own certificate; ledger fill-in |
| girth ≥8 | 199 | 492 | Jacklinge12: 488. Marshall B.4: 479. Nothing listed in the ledger. Our bip8 n=100 certificate (496, with 8 degree-4 vertices) minus a degree-4 vertex gives 492. | **NEW-WEAK**: +4 over JL, but a one-vertex deletion from our own certificate |
| z(n;2) | 94 | 926 | Jacklinge12 n=188 graph: 925. Nothing listed in the ledger. Our z(93;2) certificate (919) plus one point-line pair (+7) gives 926. | **NEW-WEAK**: +1 over JL, but a pair addition to our own certificate |
| z(n;2) | 97 | 961 | Jacklinge12: 950. The 98_10 configuration minus an incident point-line pair gives 961. The same balanced graph is already in our ledger as girth6_n194_e961, labelled NOT-NEW there. | **NEW-WEAK**: a table correction by deletion from a known configuration; the synthesis says the same |
| bal. bip. girth 8 | 96 | 469 | Ledger: 468. W(5) deletion: 464. Our bip8 n=94 certificate (460) plus 2 added pairs gives 469. | **NEW-WEAK**: ledger fill-in by pair additions |
| bal. bip. girth 8 | 105 | 527 | Ledger: 526. W(5) deletion: 524. Our bip8 n=103 certificate (514) plus 2 added pairs gives 527. | **NEW-WEAK**: ledger fill-in by pair additions |

### NOT-NEW (7 rows)

| table | n | edges | previous best and its source (referee, 2026-12-22) | classification |
|---|---|---|---|---|
| girth ≥6 | 120 | 472 | Marshall B.2: 467. Ledger lists 471, but our own z(60;2) certificate (higher-girth/certs/zarankiewicz-z2/z2_n60_e472.g6) is a 120-vertex girth-6 graph with 472 edges. Best derivation from published graphs: 470 (PG(2,8) deletion). | **NOT-NEW**: the same value is already in our ledger as the z2 n=60 graph; ledger girth-6 row 120 raised from 471 to 472 |
| girth ≥7 | 117 | 264 | Jacklinge12 table: 263. But JL's n=116 graph (261 edges) plus one vertex of degree 3 gives 264, verified. JL n=121 minus 4 vertices also gives 264. Marshall/ABD: 258. | **NOT-NEW**: a one-vertex addition to a published Jacklinge12 graph |
| girth ≥7 | 122 | 280 | Jacklinge12 table: 279. But JL's n=121 graph (277 edges) plus one vertex of degree 3 gives 280, verified. JL n=126 minus 4 vertices also gives 280. Marshall/ABD: 274. | **NOT-NEW**: a one-vertex addition to a published Jacklinge12 graph |
| girth ≥8 | 106 | 217 | Ledger: 217. This is exactly our bip8 n=53 certificate, already noted in RESULTS.md section 7. Marshall B.4: 212. W(4) deletion: 216. | **NOT-NEW**: equals our packaged value |
| girth ≥8 | 184 | 452 | Jacklinge12 table: 451. But JL's n=185 graph (455 edges, with degree-3 vertices) minus one degree-3 vertex gives 452, verified. Marshall B.4: 450. | **NOT-NEW**: a one-vertex deletion from a published Jacklinge12 graph |
| girth ≥8 | 198 | 488 | Ledger: 488 (bip8 n=99 certificate, already in RESULTS.md). Jacklinge12: 486. Marshall B.4: 477. | **NOT-NEW**: equals our packaged value |
| girth ≥8 | 200 | 496 | Ledger: 496 (bip8 n=100 certificate, already in RESULTS.md). Jacklinge12: 491. W(5) deletion: 491. Marshall B.4: 481. | **NOT-NEW**: equals our packaged value |

## Caveats

- **Thin margins.** 17 of the NEW-STRONG rows are +1 over the best derivation, or over Jacklinge12's
  self-published value. These are girth 7 n = 90, 92 and 105–115, girth 8 n = 183, balanced girth 8 n = 91 and 92,
  and girth 6 n = 190. z(95;2) = 935 is also only +1 over the best derivation (934), although it is +2 over our
  ledger; the referee did not count it among the 17. The derivations are heuristic, so a better addition or deletion
  chain could close any of these. The robust rows are girth 7 n = 91 and 93–104, at +2 to +5 over the best derivation.
- **Self-published baselines.** From n = 86 up, the girth-7 baseline is Jacklinge12's GitHub table. The referee
  re-fetched its graphs and closed them under one-vertex moves. That closure is what makes n = 117 and 122 NOT-NEW.
- **Jacklinge12's graphs can be fetched.** The synthesis README says it could not fetch them, but the referee did.
- **Our older girth-7 rows.** The referee found greedy additions to House of Graphs 57798 that tie or beat our
  `higher-girth` girth-7 rows n = 76–81. The rest of that package's girth-7 rows (n = 69–75) should be rechecked
  against the Eze et al. (4,7)-graphs before anyone quotes them.
- **The bookkeeping column was incomplete.** The synthesis column `our_threads_listed` missed values that our
  balanced girth-8 graphs already give as general girth-8 graphs: n = 104, 106, 198 and 200. `records.csv` here
  lists them in `our_ledger_before`.
- **M1b prior art is unsettled.** z(95;2) ≥ 935 and girth-6 n = 190 come from M1b. The referee read
  Damásdi–Héger–Szőnyi 2013 in full and did not find it there. The construction is elementary, so the novelty
  verdict is "unclear" (RESULTS.md section 9).

## Credit

- The synthesis session, branch `claude/wonderful-mayer-hfb7ft`. It pooled the threads' graphs and ran the closure
  and anneal that produced these certificates.
- The threads whose graphs it pooled: `higher-girth`, `bipartite-girth8`, the second girth-6 search and the z(n;2)
  run.
- Prior work and baselines:
  - K. Marshall, PhD thesis, Newcastle 2011, Tables B.2–B.4;
  - E. Abajo, C. Balbuena and A. Diánez, DAM 158 (2010);
  - the Jacklinge12/high-girth-records and Jacklinge12/girth7-records GitHub repositories;
  - House of Graphs, in particular graph 57798 (Eze, Jajcay, Jajcayová and Závacká);
  - Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede, arXiv:2511.07247;
  - Funk, Labbate and Napolitano 2009, the 98₁₀ configuration;
  - Damásdi, Héger and Szőnyi 2013.
