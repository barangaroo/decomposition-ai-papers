# How large can persistent holes be when correlations match a Poisson process through fixed order?

Aditya Reddy Pullagurla, decomposition.ai. 16 December 2026. Preprint, not peer reviewed.

In a volume $n$ the scale $n^{1/(d(k-1)+j)}$ is sharp for the largest persistent holes in degree $j$ under finite range of dependence and Poisson correlations through fixed order $k$. Theorem 1 characterizes the possible joint asymptotic laws at these scales. The proof is on paper.

## Read and replay

See `paper/poisson-correlations.pdf` or its Markdown source. To check the archived files and run the finite illustrations, start in the extracted directory and run

```
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

Use Python 3.9 or later with assertions enabled. The programs use rational arithmetic for three discrete count laws and six finite plane configurations. The second uses generating polynomials and coboundary reduction independently. They check finite cases only. On an Apple M5 Max the two runs together took about three seconds. See Section 9 and `logs/`. The figure can be regenerated from its script with Matplotlib.

The search note records related work and limitations. The examples give no claim that a particular material follows one of these laws.

Text and code were produced with substantial help from AI systems. The author directed the work.
