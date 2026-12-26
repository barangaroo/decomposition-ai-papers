"""The pair 4^13 3^11, y=4 re-refuted with the line-variable model lv.py (own ball numbering use, own counters, own weaker symmetry breaking)."""
import sys, os, subprocess, time, lv
W = os.environ['WORK']; CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'
def model(R, y, ty):
    M = len(R); m = lv.Model(M, ty, max(R), sb=True); c = m.C.c
    for k in m.cnt: c += [[x] for x in m.exact(m.cnt[k], sum(d >= k for d in R) - sum(d >= k for d, f in ty))]
    c += [[x] for x in m.exact(m.nl, y - 1 - sum(f for d, f in ty))]
    return m, c
def solve(R, y, ty, to):
    m, c = model(R, y, ty); f = W + '/ind_%d.cnf' % os.getpid(); open(f, 'w').write('p cnf %d %d\n' % (m.C.n, len(c)) + ''.join(' '.join(map(str, x)) + ' 0\n' for x in c)); t = time.time()
    r = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True, text=True); os.remove(f); v = {10: 'SAT', 20: 'UNSAT'}.get(r.returncode, 'TO')
    if v == 'SAT': val = [int(x) for l in r.stdout.splitlines() if l[0] == 'v' for x in l[1:].split()]; assert lv.girth8(len(R), m.lines(val))
    return v, round(time.time() - t, 1)
if __name__ == '__main__':
    print('control: 4^10 3^12 y=1', solve([4]*10 + [3]*12, 1, ((4,0),(3,0),(3,0),(3,0)), 100), 'control 4^5 3^16 y=2', solve([4]*5 + [3]*16, 2, ((3,1),(3,0),(3,0),(3,0)), 100), flush=True)
    R = [4]*13 + [3]*11
    for ty in [((4,2),(3,0),(3,0),(3,0)), ((3,2),(3,1),(3,0),(3,0)), ((3,1),(3,1),(3,1),(3,0)), ((4,0),(3,2),(3,0),(3,0)), ((4,1),(3,1),(3,0),(3,0)), ((4,0),(3,1),(3,1),(3,0)), ((4,1),(3,0),(3,0),(3,0)), ((4,0),(3,1),(3,0),(3,0)), ((4,0),(4,0),(3,0),(3,0))]:
        print(ty, *solve(R, 4, ty, int(sys.argv[1])), flush=True)
