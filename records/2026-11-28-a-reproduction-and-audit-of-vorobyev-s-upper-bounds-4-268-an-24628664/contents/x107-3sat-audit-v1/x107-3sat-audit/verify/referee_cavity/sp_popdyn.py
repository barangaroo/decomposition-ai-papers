"""Zero-temperature (y = infinity) survey-propagation population dynamics for random
3-SAT (Mertens-Mezard-Zecchina 2006, eqs. (1)-(2), (3)-(5)), written in the
'u-message' parametrisation:  R = P^u_{j->a} = probability that variable j is forced
(by its other clauses) to the value violating clause a.

  eta = R R'  (warning clause -> variable, k-1 = 2 other variables)
  A_s = prod_{Pois(3a/2)} (1-eta),  A_o = prod_{Pois(3a/2)} (1-eta)
  R_new = A_s (1-A_o) / (A_s + A_o - A_s A_o)

Complexity estimate (Monte Carlo, NON-RIGOROUS):
  Sigma = E log(A+B-AB) - 2 alpha E log(1 - R1 R2 R3)
which is exactly Psi_infinity of the paper with law(R) = population.

usage: python3 -I sp_popdyn.py alpha N sweeps seed outprefix
"""
import sys, math, random, json, time

alpha = float(sys.argv[1]); N = int(sys.argv[2]); sweeps = int(sys.argv[3])
seed = int(sys.argv[4]); out = sys.argv[5]
rng = random.Random(seed)
lam = 1.5 * alpha
elam = math.exp(-lam)
rnd = rng.random


def pois():
    k = 0; p = rnd()
    while p > elam:
        p *= rnd(); k += 1
    return k

pop = [rnd() for _ in range(N)]
t0 = time.time()
log = []
meas_every = max(1, sweeps // 40)
for sw in range(sweeps):
    for _ in range(N):
        As = 1.0
        for _ in range(pois()):
            As *= 1.0 - pop[int(rnd() * N)] * pop[int(rnd() * N)]
        Ao = 1.0
        for _ in range(pois()):
            Ao *= 1.0 - pop[int(rnd() * N)] * pop[int(rnd() * N)]
        den = As + Ao - As * Ao
        pop[int(rnd() * N)] = As * (1.0 - Ao) / den
    if (sw + 1) % meas_every == 0 or sw == sweeps - 1:
        # MC complexity with 2N samples of each term
        sv = 0.0; sc = 0.0; sv2 = 0.0; sc2 = 0.0; S = N // 5
        for _ in range(S):
            A = 1.0
            for _ in range(pois()):
                A *= 1.0 - pop[int(rnd() * N)] * pop[int(rnd() * N)]
            B = 1.0
            for _ in range(pois()):
                B *= 1.0 - pop[int(rnd() * N)] * pop[int(rnd() * N)]
            v = math.log(A + B - A * B); sv += v; sv2 += v * v
            c = math.log1p(-pop[int(rnd() * N)] * pop[int(rnd() * N)] * pop[int(rnd() * N)])
            sc += c; sc2 += c * c
        mv = sv / S; mc = sc / S
        var = (sv2 / S - mv * mv) / S + 4 * alpha * alpha * (sc2 / S - mc * mc) / S
        sig = mv - 2 * alpha * mc
        p0 = sum(1 for x in pop if x == 0.0) / N
        log.append(dict(sweep=sw + 1, sigma=sig, se=math.sqrt(var), var_term=mv, clause_term=-2 * alpha * mc,
                        mean=sum(pop) / N, frac_zero=p0, t=time.time() - t0))
        print(json.dumps(log[-1]), flush=True)
with open(out + '.json', 'w') as f:
    json.dump(dict(alpha=alpha, N=N, sweeps=sweeps, seed=seed, log=log), f)
with open(out + '.pop', 'w') as f:
    f.write('\n'.join(repr(x) for x in pop))
