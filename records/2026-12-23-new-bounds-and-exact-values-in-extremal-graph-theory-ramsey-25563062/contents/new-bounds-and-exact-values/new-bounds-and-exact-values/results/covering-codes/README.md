# Binary covering codes: K(30,10) <= 112

## The problem

K(n,R) is the smallest number of words in a binary code of length n with covering radius R, so that every one of the 2^n binary words lies within Hamming distance R of a codeword. It is the binary covering-code problem of Cohen, Honkala, Litsyn and Lobstein, *Covering Codes* (North-Holland, 1997). The standard record tables are Gerzson Kéri's "Bounds on K(n,R)" (n <= 33, R <= 10, https://old.sztaki.hu/~keri/codes/2_tables.pdf). For n <= 33 the exact value is known only in a few cases, and many upper bounds in the table still come from trivial constructions or general inequalities. The R = 1 column is OEIS A000983. Covering codes are used in data compression with a fidelity criterion, write-once memories, football-pool systems and the analysis of local search. There is no Erdős problem for this question.

## Results

All values are upper bounds K(n,R) <= M, each certified by an explicit code. The "previous best" column gives the entry in Kéri's table as fetched on 2026-12-22. That PDF has creation date 2009-10-15.

### New

| value | previous best | source of previous best | classification |
|---|---|---|---|
| **K(30,10) <= 112** | 128 (table entry 27–128) | Kéri's table. The upper bound 128 has no construction letter, which the table's key calls "trivial". It comes from a general inequality, not from a dedicated code. | NEW-WEAK, see below |

The classification is NEW-WEAK rather than NEW-STRONG because the improved entry was a trivial bound in a wide gap (lower bound 27), and no one appears to have targeted it. The gain is 16 codewords (12.5%), from an explicit and fully verified code.

### NOT NEW: independent certificates for results already claimed elsewhere

| value | Kéri's table | previous best | source of previous best | classification |
|---|---|---|---|---|
| K(20,6) <= 48 (seed, not ours) | 24–64 | 48 | dkrotov, GitHub repo `leapsinbounds` | NOT-NEW. Input code, re-verified here. |
| K(22,7) <= 48 | 20–64 | 48 | Quantavane (quantavane.com), claim dated 12 Dec 2026 | NOT-NEW, independent certificate |
| K(24,8) <= 48 | 18–64 | 48 | Quantavane, 12 Dec 2026 | NOT-NEW, independent certificate |
| K(26,9) <= 48 | 16–56 | 48 | Quantavane, 12 Dec 2026 | NOT-NEW, independent certificate |
| K(28,10) <= 48 | 15–56 | 48 | Quantavane, 12 Dec 2026 | NOT-NEW, independent certificate |

These four codes come from dkrotov's K(20,6) <= 48 code by the standard extension K(n+2,R+1) <= K(n,R). Each codeword c is extended by 2k equal bits, either all 0 or all 1. The four certificate files have exactly this form: their first 20 columns are the seed code, and the tail is 0^(2k) or 1^(2k). So they are a routine consequence of the seed, and we claim no priority for them.

## Method for K(30,10) <= 112

The file `certs/K30_R10_M112.txt` holds 112 codewords.

* **Words 1–64: a linear [30,6] code A.** It is the first-order Reed–Muller code RM(1,5), the length-32 Sylvester–Hadamard code together with its complements, punctured at two coordinates. Its minimum nonzero weight is 14 and its covering radius is 11. Exactly 430080 words lie at distance 11 from A.
* **Words 65–112: 48 words of one coset A + v,** with v = 010101011010001010101001101001 (decimal 359180905). We covered the 430080 distance-11 words with radius-10 balls centred on coset words. A greedy set cover over the 64 coset words gave the first cover, and pruning brought it down to 48.

We checked that the first 64 words are closed under XOR and that the last 48 all lie in A + v. Earlier rounds of the same search gave codes of size 128, 120 and 116. Only the 112-word code is included here.

## How to verify

```
cd research/results/covering-codes && sh verify.sh
```

This needs only `gcc`. OpenMP is optional: set `OMP_NUM_THREADS` to use more cores. The script compiles `covcheck.c` and checks every certificate. On one core it takes about 18 s and uses 256 MB of RAM for n = 30. The output of our run is in `CHECK_OUTPUT.txt`.

`covcheck.c` (about 150 lines, standalone, written fresh for this package) checks:

1. The file holds exactly M distinct words of length n.
2. The covering radius is exactly R. The program stores the ball B_r = {x : d(x,C) <= r} as a bitset over all 2^n words and grows it one step at a time, B_{r+1} = B_r ∪ ⋃_i (B_r + e_i). The radius is the first r at which all 2^n words are covered. This is a different algorithm from the search code's own checkers (a min-distance loop and a Gray-code correlation scan), so it is an independent check.

The program also prints how many words lie at each exact distance. For K(30,10) the counts sum to 2^30 = 1073741824. There are 27246144 words at distance exactly 10, so radius 9 fails and the radius is exactly 10. The `.yml` file is the same certificate in decomposition.ai record format. `verify.sh` checks it separately, and it gives the same result.

We first tested the checker on small cases. The [7,4] Hamming code has radius 1, and a code with one word removed has radius 3. For a random 9-word code of length 12, the full distance distribution matched a Python brute-force computation.

SHA-256 of the certificates:

```
e7878ebe5b186c38badb1dc2979c936f6143d96ff88007c999a0004c9a4c9b21  certs/K30_R10_M112.txt
4809fdb5e40b538e80bbaf084e97ecd7ec5150ad72f8fed18de4aca34ce231cf  certs/covering-code-2-30-10-upper-112.yml
b469980e538cd88299bf4c134176a043ed170c38e7cad1931b58adb532df9fd9  certs/K20_R6_M48_seed_dkrotov.txt
8a46171a8f417779c717d823b122ab203601023b9a6d168b2dc48a63e94aa104  certs/K22_R7_M48.txt
84eca10d20d90c3eef13ce67e0f5e6f841e7814df087e1b8c715bfe2a51731c6  certs/K24_R8_M48.txt
9773f105c76754dd19ccfa8ebb84c00f976994594f0ef84315e47644acf58173  certs/K26_R9_M48.txt
8e51a23804bb59bb3e49bb754aecacd736e03d04bb8cdcee54581454f1e62736  certs/K28_R10_M48.txt
```

## Caveats

* **The table may be out of date.** The table PDF we compared against has creation date 2009-10-15. Kéri's site or later literature may have better bounds for K(30,10). We found none, but our literature search was not exhaustive.
* **Not checked: whether recent claims plus standard inequalities already give a better K(30,10).** We did not check all combinations of recent claims (dkrotov's `leapsinbounds`, Quantavane's covering-code claims) with the standard inequalities. These include K(n+1,R) <= 2K(n,R), K(n+2,R+1) <= K(n,R) for normal codes, direct sums and amalgamated direct sums. The direct sums and amalgamated direct sums we did check give at best 168 from the 48-word codes, for example ADS of K(22,7) <= 48 with K(9,3) = 7. That is worse than 112. However, an improved K(28,9) <= 111 anywhere would imply something at least as good through K(n+2,R+1) <= K(n,R), and we did not search for such a claim. A referee should check this.
* **Only an upper bound.** The gap to the table's lower bound of 27 remains large, and we claim nothing about optimality. The search tool reports that no codeword of the 112-word code is redundant, but `covcheck.c` does not check this, and it does not affect the bound.
* **Quantavane's claims are as reported to us.** The four K(n,R) <= 48 claims are attributed to Quantavane as reported by the coordinator. A fetch of the Quantavane home page on 2026-12-22 did not show the K(n,R) table itself.

## Credit and competing claims

* G. Kéri, tables of bounds on K(n,R), and the many authors credited in the key to those tables.
* G. Cohen, I. Honkala, S. Litsyn, A. Lobstein, *Covering Codes*, 1997. Source of the standard constructions, including the extension K(n+2,R+1) <= K(n,R) for normal codes and the amalgamated direct sum.
* **dkrotov, GitHub repository `leapsinbounds`:** K(20,6) <= 48. This code is the seed for our K(22,7), K(24,8), K(26,9) and K(28,10) codes. `certs/K20_R6_M48_seed_dkrotov.txt` is that code, included unchanged to record where the extensions come from.
* **Quantavane (quantavane.com), 12 Dec 2026:** claims K(22,7), K(24,8), K(26,9) and K(28,10) <= 48 before us. Our codes for these four are an independent reproduction only.
* The K(30,10) <= 112 construction (Reed–Muller code plus a pruned coset cover) is ours. We know of no earlier claim for this entry.
