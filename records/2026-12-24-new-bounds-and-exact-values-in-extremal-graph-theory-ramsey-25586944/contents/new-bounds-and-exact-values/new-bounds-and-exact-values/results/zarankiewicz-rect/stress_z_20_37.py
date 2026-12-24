"""Stress test for z(20,37;2,2) = 137 (Section 3.5).  Standard library only.   usage: python3 stress_z_20_37.py
1. Independent recomputation: the 20 x 20 matrix M M^T has off-diagonal entries exactly 1 (every two rows share exactly one
   column: a linear space on 20 points with 37 lines), so no 2 x 2 all-ones submatrix; 137 ones.
2. The upper bound by a second route: for e ones in n columns the least sum of C(d,2) is attained by the balanced sequence
   (closed form), compared with C(m,2), here and on a known boundary case, the Fano plane: z(7,7;2,2) = 21.
3. Corrupted matrices are rejected by check_z_20_37.py: a one removed (136 ones), a one added that creates a rectangle,
   a row deleted, a column duplicated.  4. check_z_20_37.py refuses python -O."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__))
M = [[int(c) for c in l.strip()] for l in open(os.path.join(H, 'z_20_37_e137.txt')) if l.strip() and not l.startswith('#')]
G = [[sum(a * b for a, b in zip(M[i], M[j])) for j in range(20)] for i in range(20)]
assert all(G[i][j] == 1 for i in range(20) for j in range(20) if i != j) and sum(map(sum, M)) == 137
print('1. M M^T: every two of the 20 rows share exactly one column; 137 ones')
def least_pairs(e, n):
    q, r = divmod(e, n); return r * (q + 1) * q // 2 + (n - r) * q * (q - 1) // 2
def bound(m, n):
    e = 0
    while least_pairs(e + 1, n) <= m * (m - 1) // 2: e += 1
    return e
assert bound(20, 37) == 137 and least_pairs(138, 37) == 192
fano = ['1101000', '0110100', '0011010', '0001101', '1000110', '0100011', '1010001']
F = [[int(c) for c in r] for r in fano]
assert sum(map(sum, F)) == 21 and all(sum(a * b for a, b in zip(F[i], F[j])) == 1 for i in range(7) for j in range(i + 1, 7)) and bound(7, 7) == 21
print('2. balanced-sequence bound: z(20,37) <= %d; boundary case Fano plane: 21 ones, bound 21' % bound(20, 37))
def run(rows):
    t = tempfile.mkdtemp(); shutil.copy(os.path.join(H, 'check_z_20_37.py'), t)
    open(os.path.join(t, 'z_20_37_e137.txt'), 'w').write('# mutant\n' + ''.join(''.join(map(str, r)) + '\n' for r in rows))
    r = subprocess.run([sys.executable, 'check_z_20_37.py'], cwd=t, capture_output=True, text=True); shutil.rmtree(t); return r
assert run(M).returncode == 0
A = [r[:] for r in M]; i, j = next((i, j) for i in range(20) for j in range(37) if A[i][j]); A[i][j] = 0
Bm = [r[:] for r in M]; i, j = next((i, j) for i in range(20) for j in range(37) if not Bm[i][j]); Bm[i][j] = 1
Cm = [r[:] for r in M[:-1]]
Dm = [r[:-1] + [r[0]] for r in M]
for name, X in (('a one removed', A), ('a one added (creates a rectangle)', Bm), ('a row deleted', Cm), ('a column replaced by a copy of another', Dm)):
    r = run(X); assert r.returncode != 0 and 'RESULT: PASS' not in r.stdout, name; print('3. mutant rejected: ' + name)
r = subprocess.run([sys.executable, '-O', os.path.join(H, 'check_z_20_37.py')], capture_output=True, text=True)
assert r.returncode != 0 and 'python -O' in (r.stdout + r.stderr); print('4. check_z_20_37.py refuses python -O')
print('STRESS: ALL PASS')
