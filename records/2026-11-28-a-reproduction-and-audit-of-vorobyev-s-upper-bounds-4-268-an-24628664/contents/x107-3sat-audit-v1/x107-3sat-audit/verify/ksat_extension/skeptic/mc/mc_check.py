"""ESTIMATE: Monte Carlo check of mu_t = E(1-A_v)^t (A_v = prod over Pois(k alpha/2) sites of (1-R_2..R_k))
against the binomial-moment formula used in psi_est.py.  k=4, 5-atom law, alpha=9.94."""
import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from psi_est import nu_list, site_sum_from_nu
random.seed(1)
k=4; alpha=9.94; law=[0.152,0.322,0.47,0.622,0.809]
lam=k*alpha/2
def pois(l):
    L=math.exp(-l); n=0; p=random.random()
    while p>L: n+=1; p*=random.random()
    return n
N=200000; ts=[1,2,5,10,20,50]; acc={t:0.0 for t in ts}
for _ in range(N):
    A=1.0
    for _ in range(pois(lam)):
        A*=1-random.choice(law)*random.choice(law)*random.choice(law)
    for t in ts: acc[t]+=(1-A)**t
nu=nu_list([(r,0.2) for r in law],k,50,80)
S,mus=site_sum_from_nu(nu,lam,50,80)
for t in ts: print(t, acc[t]/N, float(mus[t-1]))
