"""Generate exact certificates for all sparse pairs (N, m): N in [lo, hi], N^6 < m^10, 19 m < 2 N.
(19 m >= 2 N is the dense range, covered by the cited density-2/19 theorem; m^10 <= N^6 by the star bound.)
ymin: general regular-host bound; if that fails, the Cayley integer additive-energy bound ('int')."""
import sys, json, os
from fractions import Fraction as Fr
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify

def ymin_gen(N, m):
    C = Fr(N, m); return C*C/N + (1 - C/N)**2/(1 - Fr(1, N))
def ymin_int(N, m):
    s, k = m*m - m, N - 1
    Q, R = divmod(s, k)
    return Fr(N*(m*m + (k - R)*Q*Q + R*(Q+1)**2), m**4)

def job(N):
    out = {}
    for m in range(1, N + 1):
        if 19*m >= 2*N: break
        if m**10 <= N**6: continue
        certs, err = certify.certify(N, m, ymin_gen(N, m))
        mode = 'gen'
        if certs is None:
            certs, err = certify.certify(N, m, ymin_int(N, m)); mode = 'int'
        out[m] = {'mode': mode, 'certs': certs, 'err': None if certs else str(err)}
    return N, out

if __name__ == '__main__':
    lo, hi, workers, outdir = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    os.makedirs(outdir, exist_ok=True)
    todo = [N for N in range(lo, hi + 1) if not os.path.exists(f'{outdir}/N{N}.json')]
    with Pool(workers) as P:
        for N, out in P.imap_unordered(job, todo):
            json.dump(out, open(f'{outdir}/N{N}.json', 'w'))
            fails = [m for m, v in out.items() if v['certs'] is None]
            ints = [m for m, v in out.items() if v['mode'] == 'int' and v['certs']]
            print(N, 'pairs', len(out), 'fail', fails, 'int', ints, flush=True)
