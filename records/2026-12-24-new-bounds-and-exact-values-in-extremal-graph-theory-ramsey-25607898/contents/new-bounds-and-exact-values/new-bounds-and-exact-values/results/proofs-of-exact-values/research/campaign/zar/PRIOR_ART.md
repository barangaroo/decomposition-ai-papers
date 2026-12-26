# Prior art for z(23,25)=121 and z(24,26)=129 (searched 23 Dec 2026)

**Neither value was found published.** Lower bounds: Borsik 2025 (BSc thesis). Upper bounds in print: Tan 2022 gives 125 and 133.

| Source | Finding |
|---|---|
| Zenodo: Zarankiewicz (title and full), "Zarankiewicz number(s)", rectangle-free, C4-free, "K_{2,2}", Afzaly | About 60 Zarankiewicz titles. Most concern K_{3,3}, K_{3,4}, K_{4,4} or second-order numbers |
| Zenodo 25493110 (A006620) | n x (n+1), n <= 32. Archive downloaded and grepped: nothing on (23,25) or (24,26). Up to n=31 it relies on Afzaly-McKay maxima |
| Zenodo 24645933, 24512605 (Shmalo) | 50 x n, and square order q^2+q-3. Neither covers our cells |
| Zenodo 23292104, 23334626, 23489149, 23292090, 23394322 | Squares of order 32, 33, 44 and q^2+q+2 (titles and abstracts read, not the archives) |
| Zenodo 23633619 (House of Graphs ledger) | Its Zarankiewicz file names (10,10), (9,10), (9,11) |
| Davies-Gill-Horsley (arXiv:2411.18842), extending Chen-Horsley-Mammoliti | Their linear program, in an optimistic form (`lp_bound_priorart.py`), gives 124 and 132. It reproduces the published 402 at (50,57) |
| arXiv listing for "Zarankiewicz", 40 newest; web search | No s=t=2 table that covers our cells |
| Min-degree deletion from smaller cells | Gives 122 and 130 at best (`../../results/elementary-bounds/`) |

**Repositories read by the coordinator (23 Dec 2026, full-file grep plus the papers' theorems).** None contains either value.

| Repository (commit) | Covers | Reaches our cells? |
|---|---|---|
| jasondavies/zarankiewicz-ramsey (1b333ef) | squares of side q^2+q+1-r, r = 4..7 | no, squares only |
| jasondavies/projective-plane-completion (80f5875) | z(m,N) with all N = q^2+q+1 columns; z(N-b,N-c) for b,c <= sqrt(q)/3 | no: with q = 5, (24,26) has b = 7, c = 5 |
| jasondavies/zarankiewicz-numbers (7c38abb) | K_{3,3}, up to 24 x 24 | no |
| pinetail-a/zarankiewicz (8653c4c) | K_{3,3} and K_{4,4} | no |

**Still not read:** Guy 1969 and Knuth TAOCP 4B Table 5.

**Method.** Counting over classes of rows and columns by degree is not new: Shmalo (2026) uses similar enumerations at 50 rows. What is
new here is the two values and their certificates. The values also agree with the conditional ones from the Afzaly-McKay lists.
