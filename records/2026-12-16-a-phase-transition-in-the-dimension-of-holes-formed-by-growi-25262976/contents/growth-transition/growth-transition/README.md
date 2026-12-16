# A phase transition in the dimension of holes formed by growing Poisson balls

Aditya Reddy Pullagurla, decomposition.ai. 16 December 2026. Preprint, not peer reviewed.

The [paper](paper/growth-transition.pdf) gives an analytic calculation of the dimension of a persistence interval sampled by count in a growing Poisson union. It also gives an identity for continuously and strictly expanding, strictly convex grains under the hypotheses of Theorem 2. All seeds grow, including those born under earlier balls. The spatial limit precedes the limit of increasing dimension. The results do not establish a law for a particular material.

## Reproduce

From the extracted directory, check the SHA-256 manifest with `shasum -a 256 -c SHA256SUMS`, then use standard Python 3.9 or later with assertions enabled.

```sh
cd verify
python3 geometry.py
python3 check.py
python3 independent.py
python3 low.py
python3 finite.py
python3 powers.py
python3 stress.py
```

* The geometry calculation compares (5) and (27) in 702 positive-index cases in dimensions one through twelve, keeping the formal factors of pi and two.
* The root and normal-integral calculations bound the saddle and its transforms separately. The two lower-law calculations use a direct positive series and a normal integral. Their truncations agree to 100 decimal places.
* The common-speed means for the seven dimensions of Table 3, with parameter 8, are computed twice using integer enclosures. The stress tests compare intervals, reconstruct speed moments, enumerate cuts, change inputs and test refusal of disabled assertions.
* The commands run serially. The stress program launches separate optimization checks. Timings and replay output are in `logs/`. The checksum replay log covers the build used for that replay, before the logs are replaced. The final manifest covers every supplied file except itself.

The programs test numerical and algebraic consequences. They do not verify the general proofs. The source in `paper/` builds with Pandoc and Tectonic from that directory. The vector figure is included. To regenerate it optionally install Matplotlib and run `python3 paper/figures/phase.py` from the extracted root. Its numerical inputs are in `values.json`.

See the dated prior-work note for search scope and limitations and `LICENSE` for terms. Text and code were produced with substantial help from AI systems. The author directed the work.
