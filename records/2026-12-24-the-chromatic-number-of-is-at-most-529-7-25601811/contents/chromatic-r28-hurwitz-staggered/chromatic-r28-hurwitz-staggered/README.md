# The chromatic number of ℝ²⁸ is at most 529·7¹²

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25601811. Preprint, not peer reviewed.

## What this archive contains

The paper proves χ(ℝ²⁸) ≤ 529·7¹² = 7,322,040,929,329: ℝ²⁸ can be coloured with that many colours so that no two points at distance 1 have the same colour. It does so for every forbidden interval [1, ℓ] with ℓ² < 15008/14997. The strongest earlier bounds we found are 560·7¹² (Cibanal, Zenodo preprint doi:10.5281/zenodo.24661958, 29 November 2026, not peer reviewed) and 3²⁸ (Arman, Bondarenko, Prymak and Radchenko, doi:10.37236/11794).

The colouring is Cibanal's staggered product of the Leech lattice, taken modulo a norm-7 similarity and shifted by deep holes, with a four-dimensional base. The base here is the Hurwitz quaternion order L modulo qL, where q = 1 + 2i + 3j + 3k has norm 23 and qL has index 529. The paper proves Cibanal's criterion (Lemma 2), the Leech facts it uses (Lemma 3) and the Hurwitz gaps (Lemma 4). Computational result 5 shows that no sublattice q′L of smaller index satisfies the criterion with the same Leech data.

| Path | Content |
|---|---|
| `paper/` | Markdown source and PDF of the paper; `paper/figures/` holds the script that draws Figure 1 and its TikZ output. |
| `verify/check.py` | Exact check of every finite fact used: hexacode, Golay code, Leech generators and the similarity M = 3I + W, the 15 deep-hole coset weights, the Hurwitz index, the 24-cell and the gaps, the four inequalities and the colour count. |
| `verify/stress.py` | Separately written second check (null-space Golay code, syndromes, another generating family, exact distances to the 24-cell), 12 mutations that must be rejected, and the refusal of `python -O`. |
| `verify/screen_norms.py` | Computational result 5: exact distances to the 24-cell for every Hurwitz integer of norm at most 23. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (MIT for code, CC BY 4.0 for text). |

## How to verify

Needs Python 3 (standard library only). Do not pass `-O`.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
python3 screen_norms.py
```

On the development machine these take about 1, 175 and 100 seconds on one core. Their last lines, printed only after all assertions hold, are

```
chi(R^28) <= 529 * 7^12 = 7322040929329 (all finite checks passed)
stress: independent recomputation agrees and all false inputs rejected
smallest index of a Hurwitz similarity sublattice satisfying the criterion: 529 (|q|^2 = 23, dist^2 = 13); |q|^2 <= 22 gives dist^2 <= 37/3 (maximum at |q|^2 = 21)
```

The programs check the finite inputs only. The written proofs in the paper cover the rest, together with two classical facts: the construction of the Leech lattice from the Golay code (Conway and Sloane, doi:10.1007/978-1-4757-6568-7) and its covering radius √2 (Conway, Parker and Sloane, doi:10.1098/rspa.1982.0042).

## Credit

The construction and the criterion are due to J. E. Cibanal (doi:10.5281/zenodo.24661958). The product rule and the exact width of the Leech colouring are due to Ivanov and Glushkova (arXiv:2609.20436). The new ingredient here is the Hurwitz base and its gap estimate. This is not a claim of priority.
