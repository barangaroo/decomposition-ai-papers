"""(b) Variational evaluation of the SP complexity: take an SP population (empirical
law of R = P^u), coarse-grain it into G quantile atoms (atom 0 kept exactly), and
evaluate the paper's functional Psi_T(alpha; that finite law) deterministically.
Because Psi_inf(law) is the SP complexity functional, stationary at the SP fixed point,
the coarse-graining / finite-N errors enter at second order.
Also reports tail statistics of 1-R near r=1 (for the (1-r)^(1/3) question).
NON-RIGOROUS ESTIMATES.  usage: popeval.py popfile G T alpha1 [alpha2 ...]
"""
import sys, json, math, time
sys.path.insert(0, '.')
from decimal import Decimal as D, localcontext
from psi_lib import moments_atoms, site_terms_from_moments, corr_atoms_float

popfile = sys.argv[1]; G = int(sys.argv[2]); T = int(sys.argv[3]); alphas = sys.argv[4:]
pop = sorted(float(x) for x in open(popfile).read().split())
N = len(pop)
zeros = [x for x in pop if x == 0.0]; rest = [x for x in pop if x > 0.0]
atoms = []
if zeros:
    atoms.append((0.0, len(zeros) / N))
n = len(rest)
for g in range(G):
    chunk = rest[g * n // G:(g + 1) * n // G]
    if chunk:
        atoms.append((math.fsum(chunk) / len(chunk), len(chunk) / N))
# exact-normalise weights
tot = math.fsum(p for r, p in atoms); atoms = [(r, p / tot) for r, p in atoms]
tail = {e: sum(1 for x in pop if 1 - x < e) / N for e in (0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 1e-4)}
t0 = time.time()
m = moments_atoms(atoms, T)
res = dict(popfile=popfile, N=N, G=len(atoms), T=T, frac_zero=len(zeros) / N, max_r=pop[-1],
           mean=math.fsum(pop) / N, cdf_1_minus_r=tail, psi={})
for a in alphas:
    S, mu, nu = site_terms_from_moments(a, m, T)
    c = corr_atoms_float(a, atoms)
    res['psi'][a] = {t: float(S[t]) + c for t in (64, 128, 256, 384, 512, 768, 1024, 1536, 2048) if t <= T}
    res['psi'][a]['corr'] = c
    res['psi'][a]['mu2k_last'] = [float(mu[k] * mu[k] / k) for k in (T // 2, 3 * T // 4, T)]
    print(a, json.dumps(res['psi'][a]), round(time.time() - t0), flush=True)
json.dump(res, open(popfile + '.eval_G%d_T%d.json' % (G, T), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != 'psi'}))
