"""The pair 4^11 3^13, y=6, z=1 re-refuted with the line-variable model lv42.py (own ball numbering use, own counters, own weaker symmetry breaking)."""
import sys, os, subprocess, time, lv42
W = os.environ['WORK']; CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'
def model(R, y, z, ty):
    M = len(R); m = lv42.Model(M, ty, max(R), sb=True); c = m.C.c
    for k in m.cnt: c += [[x] for x in m.exact(m.cnt[k], sum(d >= k for d in R) - sum(d >= k for d, f, h in ty))]
    c += [[x] for x in m.exact(m.nl, y - 1 - sum(f for d, f, h in ty))]
    c += [[x] for x in m.exact(m.ns, z - sum(h for d, f, h in ty))]
    return m, c
def solve(R, y, z, ty, to):
    m, c = model(R, y, z, ty); f = W + '/ind_%d.cnf' % os.getpid(); open(f, 'w').write('p cnf %d %d\n' % (m.C.n, len(c)) + ''.join(' '.join(map(str, x)) + ' 0\n' for x in c)); t = time.time()
    r = subprocess.run([CAD, '-q', '-t', str(to), f], capture_output=True, text=True); os.remove(f); v = {10: 'SAT', 20: 'UNSAT'}.get(r.returncode, 'TO')
    if v == 'SAT': val = [int(x) for l in r.stdout.splitlines() if l[0] == 'v' for x in l[1:].split()]; assert lv42.girth8(len(R), m.lines(val))
    return v, round(time.time() - t, 1)
if __name__ == '__main__':
    o3 = (3,0,0); q = next(l.split() for l in open(W + "/ex_19_3_0_1_3_0_0_3_0_0_3_0_0.txt") if l.endswith(" 1\n")); CR = [d for d in range(11, 2, -1) for _ in range(int(q[d-3]))]; CY = int(q[-2])
    print('controls', solve(CR, CY, 1, ((3,0,1),o3,o3,o3), 60), solve([4] + [3]*16, 1, 3, ((3,0,1),(3,0,1),(3,0,1),o3), 60), flush=True)
    R = [4]*11 + [3]*13
    for n in sys.argv[2:]:
        ty = tuple(tuple(map(int, a.split('.'))) for a in n.split()); print(n, *solve(R, 6, 1, ty, int(sys.argv[1])), flush=True)
