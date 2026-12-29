"""Check of the totalizer cardinality encodings in c9lib.py against brute force: for every assignment of n <= 6 literals and
every bound, and for 300 random cases with n <= 20, the formula 'cardinality constraint + the assignment' is satisfiable
exactly when the assignment meets the bound. Requires cadical."""
import itertools, random, subprocess, os, sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c9lib as L
TMP = os.path.join(HERE, 'tmp_lrat'); os.makedirs(TMP, exist_ok=True); f = os.path.join(TMP, 'enc.cnf')
def check(n, m, mode, bits):
    c = L.CNF(); xs = [c.new() for _ in range(n)]
    (c.tot_atleast if mode == 'ge' else c.tot_atmost)(xs, m)
    for x, b in zip(xs, bits): c.add([x if b else -x])
    c.write(f); r = subprocess.run(['cadical', '-q', f], capture_output=True).returncode
    want = (sum(bits) >= m) if mode == 'ge' else (sum(bits) <= m)
    assert (r == 10) == want and r in (10, 20), (n, m, mode, bits, r)
cnt = 0
for n in range(1, 7):
    for m in range(0, n + 2):
        for bits in itertools.product((0, 1), repeat=n):
            for mode in ('ge', 'le'):
                check(n, m, mode, bits); cnt += 1
random.seed(7)
for _ in range(300):
    n = random.randint(1, 20); check(n, random.randint(0, n + 1), random.choice(('ge', 'le')), [random.randint(0, 1) for _ in range(n)]); cnt += 1
os.remove(f)
print('totalizer encodings agree with brute force on %d cases' % cnt)
