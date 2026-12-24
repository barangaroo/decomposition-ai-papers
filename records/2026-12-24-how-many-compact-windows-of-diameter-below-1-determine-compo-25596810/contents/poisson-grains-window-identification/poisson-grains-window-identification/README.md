# How many compact windows of diameter below 1 determine component density for Poisson convex grains of diameter ≤ 1? The Borsuk number

Aditya Reddy Pullagurla, decomposition.ai. 24 December 2026. Preprint, not peer reviewed. DOI: 10.5281/zenodo.25596810.

The [paper](paper/poisson-grains-window-identification.pdf) considers stationary Poisson unions of convex grains in dimensions at least two. It uses the exact joint laws of occupied sets in k small windows, with no bound on the separation between windows.

* With grain diameters at most one, the least k allowing a common diameter below one for arbitrary compact windows is the Borsuk number. Both component density and the model parameters have this criterion. The result gives no new numerical value for a Borsuk number.
* Without a common grain size bound, every positive Betti density vector occurs. Over the full class of smooth positively curved grains, exactly the functions of Euler density are identifiable among functions of those vectors.
* The paper distinguishes real analytic and more generally quasianalytic boundaries from boundary classes allowing compact bumps. Identification uses exact laws. It carries no uniform guarantee on the number of pixels or images needed.

## Replay

Run `shasum -a 256 -c SHA256SUMS` in the extracted directory. Use Python 3.9 or later with assertions enabled. The checks need only the standard library.

```sh
cd verify
python3 check.py
python3 independent.py
python3 stress.py
```

The two calculations cover 32 finite rectangular unions, with and without one through 4 parallel sheets, and parity projections through 10 bits. The conditional gap averaged over probe configurations is 1/16 in both degrees in Section 8. The first calculation builds cubical chains and the other constructs nerves. The stress program compares every result, changes the geometry, tests wider observations and checks refusal with assertions disabled. These are finite examples. The general arguments are analytic.

The source in `paper/` builds from that directory with Pandoc and Tectonic. To regenerate the supplied vector figure optionally install Matplotlib and run `python3 paper/figures/windows.py` from the extracted root. Figure values use `values.json` and the exact input `verify/boxes.json`. The replay logs cover the build used before adding the logs. The final manifest covers all files except the manifest itself.

The dated search log `SEARCH_LOG_2026-12-24.md` lists the queries, the relevant sources found and the channels that failed. See `LICENSE` for terms. Text and code were produced with substantial help from AI systems. The author directed the work.
