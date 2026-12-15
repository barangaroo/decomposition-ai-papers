"""(c) Evaluate Psi_T for the v2 density rho(r)=(140/1989)(1-r)^(1/3)(24-34r+37r^2).
Moments (closed form from the author's certify_quadratic.py docstring, re-derived in
EXPLAIN.md):  m_h = (1)_h/(13/3)_h * (81h^2+299h+442)/442.
NON-RIGOROUS (Decimal, no directed rounding).  usage: v2eval.py alpha T
Writes partial site sums S_t every 32 steps, the correction (H=40000 + tail est.)."""
import sys, json, time
sys.path.insert(0, '.')
from decimal import Decimal as D, localcontext
from fractions import Fraction as Fr
from psi_lib import site_terms_from_moments

alpha = Fr(sys.argv[1]); T = int(sys.argv[2])
prec = int(T * 0.61) + 60
t0 = time.time()
with localcontext() as ctx:
    ctx.prec = prec
    m = [D(1)]; raw = D(1)
    for h in range(1, T + 1):
        raw = raw * (3 * h) / (3 * h + 10)
        m.append(raw * (81 * h * h + 299 * h + 442) / 442)
S, mu, nu = site_terms_from_moments(alpha, m, T, prec)
with localcontext() as ctx:
    ctx.prec = 50
    a = D(alpha.numerator) / D(alpha.denominator)
    raw = D(1); c = D(0); H = 40000
    for h in range(1, H + 1):
        raw = raw * (3 * h) / (3 * h + 10)
        mh = raw * (81 * h * h + 299 * h + 442) / 442
        c += mh ** 3 / h
    # m_h ~ C h^{-4/3}; tail sum_{h>H} m_h^3/h ~ m_H^3 * H/4 (estimate)
    tail = mh ** 3 * H / 4
    corr = 2 * a * (c + tail)
out = dict(alpha=sys.argv[1], T=T, prec=prec, corr=str(corr), corr_tail_est=str(2 * a * tail),
           S={t: str(S[t]) for t in range(32, T + 1, 32)},
           psi={t: str(S[t] + corr) for t in range(32, T + 1, 32)},
           mu_last=[str(mu[k]) for k in range(T - 4, T + 1)], seconds=time.time() - t0)
json.dump(out, open('v2eval_%s_%d.json' % (sys.argv[1], T), 'w'), indent=1)
for t in (128, 256, 512, 768, 1024, 1536, 2048):
    if t <= T:
        print(t, '%.6e' % float(S[t] + corr), flush=True)
