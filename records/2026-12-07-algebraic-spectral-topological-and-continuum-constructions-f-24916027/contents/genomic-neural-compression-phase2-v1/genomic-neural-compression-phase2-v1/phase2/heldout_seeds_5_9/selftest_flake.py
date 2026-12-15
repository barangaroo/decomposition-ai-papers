"""Count how often the unseeded random-weight rANS self-test in run_r2_hybrid_c.py exceeds its 1e-4 tolerance.

Original (unpatched) runner, kind=1 configuration, 20 torch seeds. Run from the archive root:
python phase2/heldout_seeds_5_9/selftest_flake.py
"""
import runpy
import sys

import numpy as np
import torch

sys.argv = ["x"]
g = runpy.run_path("phase2/stream3_morpho_plasticity/round2_cross_pollination/run_r2_hybrid_c.py", run_name="not_main")
T, d = g["TrainableSCMIO_R2"], g["d_r2"]
errs = []
for s in range(20):
    torch.manual_seed(s)
    tm = T(din=1, dout=4, H_train=32, B=4, n_hid=2, aid=2, kind=1, Bi=3, Bq=0, bw=4)
    gb, _ = tm.pack_genome_rans()
    rec = d.reconstruct(gb, device="cpu", override_width=32)
    x = torch.randn(4, 1, 28, 28)
    with torch.no_grad():
        errs.append(float((tm(x, use_ste=True) - rec(x)).abs().max()))
e = np.array(errs)
print(f"exceed 1e-4: {(e > 1e-4).sum()}/20  max {e.max():.3g}  median {np.median(e):.3g}")
