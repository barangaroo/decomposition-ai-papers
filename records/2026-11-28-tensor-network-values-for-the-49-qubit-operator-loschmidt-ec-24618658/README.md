# Tensor-network values for the 49-qubit operator Loschmidt echo at L = 3 and L = 4

**DOI:** [10.5281/zenodo.24618658](https://doi.org/10.5281/zenodo.24618658)  
**Zenodo record:** https://zenodo.org/records/24618658  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-28  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [f1-ole-49q-l3-l4-v1.zip](f1-ole-49q-l3-l4-v1.zip) (420,056 bytes, md5 `ad0d364d29286cc96b7336824b352055`)
- [f1-ole-49q-l3-l4.pdf](f1-ole-49q-l3-l4.pdf) (63,912 bytes, md5 `3535ea1da154e7f996e4ff95e0761dac`)

## Description

For the 49-qubit heavy-hex operator Loschmidt echo of Barron et al. (arXiv:2607.25998), with $O = Z_{52} Z_{59} Z_{72}$, $\delta = 0.15$, $b = 0.25$, we contract $f_\delta(O) = 2^{-49}\,\mathrm{Tr}(W^\dagger O W O)$ as a tensor network without truncation.
$L=3$ (quantum advantage tracker instance operator_loschmidt_echo_49x648): $0.8224883181962013$ in complex128, which agrees with the 12 digits $0.822488318196$ posted in tracker issue #256.
$L=4$ (no circuit file in the tracker; we found no posted value in the tracker issues on 28 November 2026): two different contraction trees give $0.7312233080$ (2048 slices, $0.85$ h) and $0.7312231416$ (16384 slices, $2.72$ h) in complex64 on one 40 GB A100 GPU. We report $f_\delta(O) = 0.731223$ to 6 digits. The $L=4$ circuit is rebuilt from the published $L=3$ and $L=6$ files; a text-level script confirms the rule on both files.
What this does not show. No value at $L=5$ or $L=6$ ($L=6$ is the other 49-qubit instance the tracker lists; the best trees found in a short search cost $2^{79.97}$ and $2^{107.56}$ operations). The $L=4$ value is single precision only. Both $L=4$ trees share one circuit simplifier and executor. The $L=3$ reference is another classical submission, not a value the tracker has marked verified. The $L=4$ circuit assumes the family is periodic in $L$ between the two published depths.
How to verify (no GPU, Python standard library, seconds): python3 -I verify/check_l4_circuit.py data/tracker and python3 -I verify/check_sums.py data; both end in RESULT: ALL PASS. These check the circuit rule and re-add the stored per-slice sums; recomputing the contraction needs a 40 GB GPU (README).
