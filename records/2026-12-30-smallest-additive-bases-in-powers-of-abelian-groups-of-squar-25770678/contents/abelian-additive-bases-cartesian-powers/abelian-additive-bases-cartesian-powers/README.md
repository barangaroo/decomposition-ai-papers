# Smallest additive bases in powers of abelian groups of squarefree exponent attain the counting bound asymptotically, under a size condition

Aditya Reddy Pullagurla (decomposition.ai), 30 December 2026. Preprint, not peer reviewed.

## What this archive contains

An additive basis of order h of a finite abelian group H is a set A ⊆ H such that every element of H is a sum of h elements of A. Let G ≅ 𝔽_{p_1}^{r_1} × ⋯ × 𝔽_{p_s}^{r_s} be a finite abelian group of squarefree exponent (distinct primes p_j), with q_j = p_j^{r_j} ordered so that q_1 < ⋯ < q_s, and assume q_k > q_1 ⋯ q_{k−1} for every k ≥ 2.

**Theorem 1.** For every fixed h ≥ 2, the least size of an additive basis of order h of G^n is (1 + o(1)) (h! |G|^n)^{1/h} as n → ∞. The same holds for restricted bases (sums of h distinct elements) unless G is an elementary abelian 2-group and h = 2, where no restricted basis exists.

**Theorem 2.** For these groups ν_1(G^n)/|G|^{n/2} → √2 and ν_{2^t}(G^n)/(2^{t/2} |G|^{n/2}) → 1 for every t ≥ 1, where ν_g is the least size of a set whose ordered pair sums represent every element at least g times. **Corollary 3:** on 𝔽_2^r also ν_{2^t−1}(G^n)/(√(2^t−1) |G|^{n/2}) → √(2^t/(2^t−1)).

This answers, for these g and these groups, Open Question (2) in Section 5 of S. Li and C. H. Yip, arXiv:2509.24034v2. For elementary abelian 2-groups 𝔽_2^r, Theorem 1(a) and Theorem 2 already follow from Jian's result below; there the new statements are the restricted bases for h ≥ 3 and the identity ν_{2^t−1} = ν_{2^t}. The construction adapts the method of Z. Jian (GitHub Jz-zzz123/Green-open-problem-40) and of the GitHub user Norm90732 (GitHub lefttosolve2/open-math-agents) for binary linear covering codes, whose Vandermonde step is the basic Construction QM (Davydov, Marcugini, Pambianco and Wu, arXiv:2609.16078v1, Section 3). The theorems are proved in the paper; the programs check four finite instances of the construction (Computational result 5) and small cases, not the asymptotic theorems.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper; Figure 1 and its TikZ source. |
| `constructions/construct_abelian_bases.py` | Builds the four finite sets and checks small cases; writes `abelian_basis_witnesses.json`. |
| `constructions/abelian_basis_witnesses.json` | The four sets (group moduli, elements, expected counts and normalised sizes). |
| `verify/verify_abelian_bases.py` | Recomputes all representation counts of the stored sets by a number-theoretic transform and by direct enumeration. |
| `verify/stress_abelian_bases.py` | Random comparisons of the two methods, boundary cases, 23 corrupted inputs that must be rejected, refusal of `python3 -O`. |
| `logs/` | Output of a run from a fresh unzip. |
| `SEARCH_LOG_2026-12-30.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text and data, MIT for code). |

## How to verify

Needs Python 3.10 or later, standard library only. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify_abelian_bases.py --json ../constructions/abelian_basis_witnesses.json
python3 stress_abelian_bases.py
cd ../constructions
python3 construct_abelian_bases.py --out-json rebuilt.json
cmp rebuilt.json abelian_basis_witnesses.json
```

On an Apple M5 Max, single-threaded, these took about 3.3 s, 4.6 s and 0.9 s; each runs in under 60 s. The last lines of the first two, printed only after all assertions hold, are

```
BASE_OK: Z_3^2 (nu_1=4, nu_2=5), F_2^3 (h=2 restricted zero-obstruction r_{2^A}(0)=0, r_{2A}=8), and Z_6 ({0,1,2,4} exact restricted 2-basis, density=4/3) verified.
STRESS_OK: independent NTT+Newton-Girard & direct enumeration engines passed; 23 mutations rejected; -O refused.
```

and `cmp` prints nothing (the rebuilt file is byte-identical).

## What is not checked by code

Theorems 1 and 2, Corollary 3 and Proposition 4 concern all large n and rest on the written proofs in Section 3 of the paper. They are not formalised in a proof assistant and have not been peer reviewed.
