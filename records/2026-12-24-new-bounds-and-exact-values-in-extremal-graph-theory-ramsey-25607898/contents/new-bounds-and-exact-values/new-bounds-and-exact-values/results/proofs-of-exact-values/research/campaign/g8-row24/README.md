# g8-row24: girth >= 8 cells with m = 24, by exact certificates only (no SAT)

ex(m,n) = largest number of edges of a bipartite graph with sides m, n and no C4 and no C6. **Not refereed yet.** Every result is an implication: it holds once the inputs in
`minimal_24_n.csv` are proved. Method and code are thread zar's (`claude/exact-zar` 88d2be5, `research/campaign/g8-hard/`), with the patch described in `../g8-m26-29-lp/README.md`.

To refute e edges: list all pairs (row degrees, column degrees) with sum e that pass the deletion test against the inputs; refute each pair by an integer Farkas certificate
of the star or neighbourhood LP. `G8BOUNDS=minimal_24_n.csv python3 audit.py 24 n e` repeats this in exact integers with those inputs alone. Where the number of pairs is 0, the inputs already give the
bound by deleting vertices.

| cell | refuted | degree pairs | inputs that suffice |
|---|---|---|---|
| (24,28) <= 87 | 88 | 0 | (24,27)<=84 |
| (24,29) <= 89 | 90 | 1155 | (23,28)<=84 |
| (24,30) <= 91 | 92 | 2838 | (21,26)<=76, (23,28)<=84, (24,29)<=89 |
| (24,31) <= 94 | 95 | 0 | (24,30)<=91, (8,9)<=20 |
| (24,32) <= 96 | 97 | 1 | (23,28)<=84, (23,32)<=93, (24,30)<=91 |
| (24,33) <= 98 | 99 | 3 | (23,32)<=93, (24,32)<=96 |
| (24,34) <= 100 | 101 | 0 | (24,33)<=98, (6,11)<=20 |
| (24,36) <= 104 | 105 | 0 | (24,33)<=98, (6,11)<=20 |

Chained together, the whole row follows from three bounds not yet on the proved list, **(23,28)<=84, (23,32)<=93 and (24,27)<=84**, plus the proved (6,11)<=20, (8,9)<=20 and (21,26)<=76.
(24,27) is used only for (24,28); (23,32) only from (24,32) on.

- `certified.csv`: one row per cell. `certificates_sha` is the sha256 of the uncompressed certificate file.
- `pairfar_24_n_e.jsonl.gz`: the certificates. `pairs_24_n_e.txt` are empty: no pair is left over.
- `assumes_24_n.csv`: the full default input list the pairs were first computed with. `minimal_24_n.csv`: the reduced list. "Proved" in this README means listed in
  `research/campaign/g8-theory/certified.csv` on `claude/exact-g8-theory` at b2d7508.
- `minimize.py`: greedy reduction. Each accepted step is a full audit. A list it returns is valid but need not be the smallest.
- `adaptive.py`, `run_rooted.py`: unused here, kept because the other scripts share the code.

**Negative tests of `audit.py`** (run by hand on a copy): it fails when one certificate is removed, when the certificate file is missing, when one multiplier is changed, when an input
is weakened by 1 ((24,32)<=97 instead of 96, for (24,33)), and when the input file has another header than `m,n,ex_at_most`; and it fails on (27,27) at 92, where 5 pairs are still open.
