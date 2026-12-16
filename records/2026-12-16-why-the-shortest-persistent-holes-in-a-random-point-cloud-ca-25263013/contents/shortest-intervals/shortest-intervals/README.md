# Why the shortest persistent holes in a random point cloud can come in groups

Aditya Reddy Pullagurla, decomposition.ai. 16 December 2026. Preprint, not peer reviewed.

The same edge can start several holes, and a second edge can close them all at once. This can occur with all pair distances different. For independent samples with continuous positive density on a compact convex body, the joint law of the shortest positive intervals counts distinct endpoint pairs as Poisson events. Rips events carry a multiplicity in every degree. An entry can be arbitrarily large in any degree from three on, even in a plane. Theorem 4 treats the stationary component restriction in the published paper of Chenavier and Hirsch, including the distinction between counting intervals and counting events.

## Read and replay

See `paper/shortest-intervals.pdf` and the corresponding Markdown file. From the extracted folder run

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 fields.py
python3 rates.py
python3 stress.py
```

Use Python 3.9 or later with assertions enabled. Only the standard library is required. The optional figure script uses Matplotlib. Timings for an Apple M5 Max are in `logs/`. The binary filtration check, independent ternary relative ranks and direct chain computations check finite configurations. The field example deliberately gives different answers in two characteristics. The rate check uses two rational enclosures. The stress program checks additional configurations, damaged inputs and refusal of optimized execution.

The general theorems use mathematical arguments in the paper. The programs do not simulate a limiting distribution or give finite-sample error estimates. See the dated search note for earlier results and search limitations.

Text and code were produced with substantial help from AI systems. The author directed the work.
