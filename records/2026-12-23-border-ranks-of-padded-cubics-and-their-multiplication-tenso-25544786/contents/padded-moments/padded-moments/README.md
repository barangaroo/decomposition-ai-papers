# Border ranks of padded cubics and their multiplication tensors (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 13 December 2026. DOI 10.5281/zenodo.25544786. Preprint, not peer reviewed.

Read the paper in paper/. Theorem 1 gives the symmetric border rank of a general cubic multiplied by a power of an additional variable, over the complex numbers. Theorem 2 shows that from degree six the answer for any concise cubic equals the minimum length of a smoothable scheme containing its apolar scheme. It also identifies that length with the symmetric border ranks of two associated cubics. Theorem 3 gives a range of equality with ordinary border rank.

## Reproduction

Run from this directory using Python 3.9 or later. No additional libraries are needed.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

The programs use the construction in Section 8. They check 9 ordinary cubic interpolation matrices, 3 residual matrices and two apolar product ranks over the primes 1009 and 1013. The companion program rejects 8 corruptions and checks the refusal of optimized Python. The output logs are in logs/. The checks concern the finite parts of the argument. The paper gives the proofs for general cubics, for all dimensions and for the pointwise statements. The search log records limitations on the comparison with earlier work.

Each program took under 5 seconds on an Apple M5 Max with a single verification process. The logs give individual timings.

## Expected output

    Prime 1009. Full cubic ranks 4, 10, 20, 35, 56, 84, 120, 165, 220.
    Residual ranks 166, 199, 235. Apolar product ranks 120, 252.
    Prime 1013. Nine full cubic systems, three residual systems and both product ranks confirmed.
    Eight corruptions rejected by stress.py. Seven for check.py modulo 1009 and one for distinct modulo 1013.
    Modulo 1009 the gradient matrix of the rotated frame has rank 48 instead of 56.
    Both optimized executions refused.

SHA256SUMS covers every other file in this archive, including the replay logs. Use it for the integrity check. The transcript in logs/checksums.log comes from the extraction used to produce the logs. The text is licensed CC BY 4.0 and the original code is MIT licensed. Text and code were produced with substantial help from AI systems. The author directed the work.
