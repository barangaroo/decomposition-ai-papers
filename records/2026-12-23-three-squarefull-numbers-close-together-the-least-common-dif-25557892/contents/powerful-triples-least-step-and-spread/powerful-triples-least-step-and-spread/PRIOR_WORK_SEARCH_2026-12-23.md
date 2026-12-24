# Search for earlier work, 23 December 2026

This is the public log of the search for earlier work behind *Three squarefull numbers close together: the least common difference is 24 and the least spread is 5*. It was run on 23 December 2026 with a script that queries each channel below for each search phrase, followed by the hand searches listed after the table. The raw machine log is kept outside this archive.

## Search phrases

1. powerful numbers arithmetic progression minimum common difference
2. three powerful numbers in arithmetic progression 1, 25, 49
3. three consecutive powerful numbers
4. powerful numbers short interval at most two in five consecutive integers
5. squarefull numbers 4, 8, 9 diameter
6. Erdos Mollin Walsh conjecture

Lean names searched in google-deepmind/formal-conjectures pull requests and issues, and in code elsewhere on GitHub: `Erdos364`, `erdos_364`, `erdos_364.variants.strong`, `Erdos938`, and the file `FormalConjectures/ErdosProblems/364.lean`.

One source identifier given to the script (doi:10.2307/2323638) turned out to be an unrelated 1988 American Mathematical Monthly problem; its citation query failed (HTTP 429) and the author query returned no relevant work. It is not used.

## Channels

| Channel and query | Result |
|---|---|
| arXiv: powerful numbers arithmetic progression minimum common difference | 0 hits |
| OpenAlex: powerful numbers arithmetic progression minimum common difference | 15 hits |
| TheoremSearch (theorem statements): powerful numbers arithmetic progression minimum common difference | 10 hits |
| zbMATH Open: powerful numbers arithmetic progression minimum common difference | failed (TimeoutError) |
| Zenodo: powerful numbers arithmetic progression minimum common difference | 20 hits |
| Public GitHub repositories and forks for powerful numbers arithmetic progression minimum common difference | 0 hits |
| Lean repositories including README files for powerful numbers arithmetic progression minimum common difference | 4 hits |
| arXiv: three powerful numbers in arithmetic progression 1, 25, 49 | 0 hits |
| OpenAlex: three powerful numbers in arithmetic progression 1, 25, 49 | failed (RuntimeError) |
| TheoremSearch (theorem statements): three powerful numbers in arithmetic progression 1, 25, 49 | 10 hits |
| zbMATH Open: three powerful numbers in arithmetic progression 1, 25, 49 | failed (TimeoutError) |
| Zenodo: three powerful numbers in arithmetic progression 1, 25, 49 | 20 hits |
| Public GitHub repositories and forks for three powerful numbers in arithmetic progression 1, 25, 49 | 0 hits |
| Lean repositories including README files for three powerful numbers in arithmetic progression 1, 25, 49 | 20 hits |
| arXiv: three consecutive powerful numbers | 3 hits |
| OpenAlex: three consecutive powerful numbers | 15 hits |
| TheoremSearch (theorem statements): three consecutive powerful numbers | 10 hits |
| zbMATH Open: three consecutive powerful numbers | failed (TimeoutError) |
| Zenodo: three consecutive powerful numbers | 20 hits |
| Public GitHub repositories and forks for three consecutive powerful numbers | 20 hits |
| Lean repositories including README files for three consecutive powerful numbers | 20 hits |
| arXiv: powerful numbers short interval at most two in five consecutive integers | 0 hits |
| OpenAlex: powerful numbers short interval at most two in five consecutive integers | 15 hits |
| TheoremSearch (theorem statements): powerful numbers short interval at most two in five consecutive integers | 10 hits |
| zbMATH Open: powerful numbers short interval at most two in five consecutive integers | failed (TimeoutError) |
| Zenodo: powerful numbers short interval at most two in five consecutive integers | 20 hits |
| Public GitHub repositories and forks for powerful numbers short interval at most two in five consecutive integers | 0 hits |
| Lean repositories including README files for powerful numbers short interval at most two in five consecutive integers | 10 hits |
| arXiv: squarefull numbers 4, 8, 9 diameter | 0 hits |
| OpenAlex: squarefull numbers 4, 8, 9 diameter | 15 hits |
| TheoremSearch (theorem statements): squarefull numbers 4, 8, 9 diameter | 10 hits |
| zbMATH Open: squarefull numbers 4, 8, 9 diameter | failed (TimeoutError) |
| Zenodo: squarefull numbers 4, 8, 9 diameter | 20 hits |
| Public GitHub repositories and forks for squarefull numbers 4, 8, 9 diameter | 0 hits |
| Lean repositories including README files for squarefull numbers 4, 8, 9 diameter | 0 hits |
| arXiv: Erdos Mollin Walsh conjecture | 0 hits |
| OpenAlex: Erdos Mollin Walsh conjecture | 15 hits |
| TheoremSearch (theorem statements): Erdos Mollin Walsh conjecture | 10 hits |
| zbMATH Open: Erdos Mollin Walsh conjecture | failed (TimeoutError) |
| Zenodo: Erdos Mollin Walsh conjecture | 20 hits |
| Public GitHub repositories and forks for Erdos Mollin Walsh conjecture | 4 hits |
| Lean repositories including README files for Erdos Mollin Walsh conjecture | 13 hits |
| GitHub formal-conjectures pull requests and issues for file FormalConjectures/ErdosProblems/364.lean | 74 hits |
| GitHub formal-conjectures pull requests and issues for Erdos364 | 74 hits |
| GitHub code elsewhere for Erdos364 | 40 hits |
| GitHub formal-conjectures pull requests and issues for Erdos938 | 8 hits |
| GitHub code elsewhere for Erdos938 | 39 hits |
| GitHub formal-conjectures pull requests and issues for erdos_364 | 24 hits |
| GitHub code elsewhere for erdos_364 | 39 hits |
| GitHub formal-conjectures pull requests and issues for erdos_364.variants.strong | 35 hits |
| GitHub code elsewhere for erdos_364.variants.strong | 36 hits |

Failed channels: zbMATH Open timed out on all six phrases; OpenAlex returned HTTP 429 on phrase 2. These were supplemented by the hand searches below and by the OpenAlex results of the other five phrases.

## Hand searches and the relevant hits

Read on 23 December 2026:

- OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (openai/math, 14 December 2026): Theorem 1.1 ($d\ge3$), Theorem 1.2(i) ($d>n^{1-3/\sqrt{10}}/52$), Theorem 15.4 ($ns^3<2^{112.15}$, $2^{127.35}$ for $d=1,2$). No least common difference beyond 3, no least spread.
- T. H. Chan, J. Integer Seq. 26 (2023), Article 23.1.1: three-term progressions with $d\le5N^{1/2}$ infinitely often; exponent $1/2$ optimal under abc (Theorem 7). No least common difference.
- P. Bajpai, M. A. Bennett, T. H. Chan, arXiv:2302.03113 (Int. J. Number Theory 2024): abc-conditional bounds for progressions in $k$-full numbers (Theorem 1.1). No least common difference.
- erdosproblems.com/364 (last edited 20 December 2026) and /938: Problem 364 lists a claimed proof of no three consecutive powerful numbers; the page records the strong form $n_{k+2}-n_k>n_k^c$ as Erdős's belief and lists no proof of it. Problem 938 asks about consecutive-term progressions. Neither states a least value of $n_{k+2}-n_k$.
- google-deepmind/formal-conjectures, issues and pull requests for Erdős 364: issue #10538 and pull request #10799 (Lean proofs of the strong form), pull request #10608 (finiteness of consecutive triples assuming abc), pull request #10590 (reference to the OpenAI claim), issue #11183 and pull request #11188 (Lean proof of the consecutive case), issue #10847, issue #4600 (search to $10^{14}$). None concerns the least common difference or least spread.
- GitHub repositories: xingmengqaq/erdos-powerful-numbers (12 December 2026), evnsnclr/erdos-364-strong-palomar and hieu-lee/erdos-364: Lean proofs of the strong form of Erdős 364 with no numerical exponent. dawncx0825/JSP-000300-Lean (commit d1344db): Lean proof of the consecutive case. lefttosolve2/open-math-agents: Lean proofs of auxiliary steps in reductions of Erdős 364 and 938. hhaa0716/powerful-progressions: asymptotic spacing exponents for four or more terms. IulianRobert94/erdos938-consecutive-powerful-ap: consecutive-term progressions below $10^{23}$. None states the least common difference 24 or the least spread 5.
- Zenodo: no record among the hits of the six phrases concerns progressions or short intervals of powerful numbers.

## Verdict

We found no earlier statement, conditional or not, that 24 is the least common difference of three powerful numbers in arithmetic progression or that 5 is the least spread of three powerful numbers. This is not a claim of priority.

## Correction, 23 December 2026 (after a second referee reading)

Two lines above are wrong and are kept as written so that the log shows what the search first concluded:

- The entry for Bajpai, Bennett and Chan says "No least common difference." In fact §7 of arXiv:2302.03113v1 ("Concluding remarks: small values of d", p. 25) defines $d_3$, the least common difference of three powerful numbers in arithmetic progression, and states that the authors suspect, after computation, that $d_3=24$ (from $1, 25, 49$). The value 24 was therefore conjectured before this work; the paper proves it under its stated hypothesis.
- The verdict should read: we found no earlier proof, conditional or not, that 24 is the least common difference (it was conjectured in the paper above), and no earlier statement or proof that 5 is the least spread of three powerful numbers. This is not a claim of priority.
