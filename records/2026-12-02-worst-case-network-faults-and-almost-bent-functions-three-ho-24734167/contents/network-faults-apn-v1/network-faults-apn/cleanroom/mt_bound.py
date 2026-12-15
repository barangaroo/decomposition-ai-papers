"""Evaluate Mihaila-Thornburgh Thm 6.3 lower bound ceil((q-5-max_{v!=0}|K(v)-1|)/6) with referee's own Kloosterman table."""
import json, numpy as np
from gf2n import Field, wht
from inverse_table import phi
for n in (3,5,7,9,11,13,15,17,19,21):
    F = Field(n); q = F.q; x = np.arange(q)
    K = wht(1 - 2*F.tr(F.inv(x)))[phi(F)]     # K(c)=sum_x (-1)^{Tr(x + c/x)} ; equals K_n(c) of the paper
    M = int(np.abs(K[1:] - 1).max())
    print(json.dumps(dict(n=n, max_abs_K_minus_1=M, MT_bound=-(-(q-5-M)//6))), flush=True)
