"""Run check_certs.py (the author's exact checker, sympy + Bernstein bisection) on every N from 279 to 788.

For every N it checks that certs/N{N}.json holds exactly the pairs (N, m) with 19 m < 2 N and m^10 > N^6, and that
each certificate passes check_certs.check_pair. It also asserts:
  - no pair with N <= 278 needs a certificate (there the star bound of the paper applies);
  - every pair with N <= 779 has mode 'gen' (so Theorem 2, for regular bipartite hosts, is covered);
  - the pairs with mode 'int' are exactly (780..788, 82).
Usage: python3 author_check.py [JOBS]      (runs the values of N in parallel; output does not depend on JOBS)
"""
import os, sys, json
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_certs as cc

CERTS = os.path.join(HERE, '..', 'certs')
LO, HI, GEN_MAX = 279, 788, 779


def required(N):
    return [m for m in range(1, N + 1) if 19 * m < 2 * N and m ** 10 > N ** 6]


def one(N):
    data = json.load(open(os.path.join(CERTS, f'N{N}.json')))
    need = required(N)
    assert sorted(int(k) for k in data) == need, f'pair list mismatch at N={N}'
    pieces, modes = 0, {}
    for m in need:
        pieces += cc.check_pair(N, m, data[str(m)])
        modes[m] = data[str(m)]['mode']
    return N, len(need), pieces, modes


if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else max(1, (os.cpu_count() or 2) - 2)
    assert all(not required(N) for N in range(1, LO)), 'a pair with N < 279 needs a certificate'
    order = sorted(range(LO, HI + 1), reverse=True)          # large N first: better load balance
    with ProcessPoolExecutor(jobs) as ex:
        res = sorted(ex.map(one, order, chunksize=1))
    assert [r[0] for r in res] == list(range(LO, HI + 1))
    pairs = sum(r[1] for r in res)
    pieces = sum(r[2] for r in res)
    ints = sorted((N, m) for N, _, _, md in res for m, x in md.items() if x == 'int')
    gens = sum(1 for _, _, _, md in res for x in md.values() if x == 'gen')
    assert gens + len(ints) == pairs
    assert all(N > GEN_MAX for N, _ in ints), 'a pair with N <= 779 uses the Cayley-only mode'
    assert ints == [(N, 82) for N in range(780, 789)], ints
    first = [N for N, k, _, _ in res if k][0]
    print(f'values of N checked: {HI - LO + 1} ({LO}..{HI}); first N with a sparse pair above the star range: {first}')
    print(f'modes: {gens} gen, {len(ints)} int; int pairs: (780..788, 82); every pair with N <= {GEN_MAX} has mode gen')
    print(f'author check: all {pairs} pairs certified, {pieces} polynomial pieces checked')
