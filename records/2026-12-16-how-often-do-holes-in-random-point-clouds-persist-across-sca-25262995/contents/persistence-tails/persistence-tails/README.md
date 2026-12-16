# How often do holes in random point clouds persist across scales?

Aditya Reddy Pullagurla, decomposition.ai. 16 December 2026. Preprint, not peer reviewed.

For independent points sampled with a continuous positive density on a compact convex body, the limiting probability of a death-to-birth ratio above $t$ has negative logarithm of order $t^j\log t$ in degree $1\le j<d$. Near one the two filtrations have different lower-tail powers. Theorem 1 and Corollary 2 describe the implications for empirical distributions and the proposed Gumbel law. The general arguments are on paper.

## Read and replay

See `paper/persistence-tails.pdf` or its Markdown source. To check the extracted files and examples, run

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

Use Python 3.9 or later with assertions enabled. The standard-library programs compare exact birth and death diameters after squaring, using boundary reduction over the binary field and reverse coboundary reduction over the ternary field. Both are finite checks. Section 7 gives the tested configurations. On an Apple M5 Max each program took under two seconds in a timed run. See the logs for timings. The optional vector illustration uses Matplotlib.

The search note describes earlier results and limits on coverage. The sampling hypothesis need not apply to measured patterns. The orders of the tails do not give finite-sample significance thresholds.

Text and code were produced with substantial help from AI systems. The author directed the work.
