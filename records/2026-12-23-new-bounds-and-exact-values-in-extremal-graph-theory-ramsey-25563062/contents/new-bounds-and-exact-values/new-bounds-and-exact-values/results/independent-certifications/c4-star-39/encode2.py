"""Independent minimal encoder (no pysat, no triangle/matching vars).
Formula F2(P): graph on V={0..45}; C4-free; deg(v) >= 7 for all v (the original hypothesis);
plus the normalisation units of note.md (2-ball of vertex 0, far-vertex WLOG, pattern P).
Usage: encode2.py PATTERN out.cnf     (PATTERN in {X,Y,B}^6, e.g. XXXXXX)"""
import sys
n = 46
var = {}
def x(u, v):
    if u > v: u, v = v, u
    return var[(u, v)]
c = 0
for u in range(n):
    for v in range(u + 1, n):
        c += 1; var[(u, v)] = c
nv = c
clauses = []
# C4-free: for every pair {u,v} and every two other vertices a,b: not (u~a, a~v, v~b, b~u)
for u in range(n):
    for v in range(u + 1, n):
        others = [w for w in range(n) if w != u and w != v]
        for i in range(len(others)):
            for j in range(i + 1, len(others)):
                a, b = others[i], others[j]
                clauses.append([-x(u, a), -x(a, v), -x(v, b), -x(b, u)])
# (each 4-cycle is generated twice, once per diagonal pair; harmless duplicates)
# deg(v) >= 7: sequential counter "at least k" via "at most (45-k)" on negated literals
def atmost(lits, k):
    global nv
    # Sinz sequential counter, s[i][j] = among first i+1 lits at least j+1 true
    m = len(lits); s = []
    for i in range(m):
        row = []
        for j in range(k):
            nv += 1; row.append(nv)
        s.append(row)
    out = []
    out.append([-lits[0], s[0][0]])
    for j in range(1, k): out.append([-s[0][j]])
    for i in range(1, m):
        out.append([-lits[i], s[i][0]])
        out.append([-s[i-1][0], s[i][0]])
        for j in range(1, k):
            out.append([-lits[i], -s[i-1][j-1], s[i][j]])
            out.append([-s[i-1][j], s[i][j]])
        out.append([-lits[i], -s[i-1][k-1]])
    return out
for v in range(n):
    neg = [-x(v, w) for w in range(n) if w != v]
    clauses += atmost(neg, 45 - 7)
# ---- normalisation (note.md, sections 3-4) ----
units = {}
def setedge(u, v, val):
    key = (min(u, v), max(u, v))
    if key in units: assert units[key] == val, key
    units[key] = val
N0 = [1, 2, 3, 4, 5, 6, 7]
for w in range(1, n): setedge(0, w, w in N0)
P = {1: 2, 2: 1, 3: 4, 4: 3, 5: 6, 6: 5}
for i in N0:
    for j in N0:
        if i < j: setedge(i, j, P.get(i) == j)
A = {1: list(range(8, 13)), 2: list(range(13, 18)), 3: list(range(18, 23)), 4: list(range(23, 28)),
     5: list(range(28, 33)), 6: list(range(33, 38)), 7: list(range(38, 44))}
X, Y = 44, 45
for i in N0:
    for w in range(8, n): setedge(i, w, w in A[i])
inner = set()
for i in N0:
    B = A[i]
    pr = [(B[0], B[1]), (B[2], B[3])] + ([(B[4], B[5])] if i == 7 else [])
    inner |= set(pr)
    for p in range(len(B)):
        for q in range(p + 1, len(B)): setedge(B[p], B[q], (B[p], B[q]) in inner)
for i in range(1, 7):
    for a in A[i]:
        for b in A[P[i]]: setedge(a, b, False)
for i in range(1, 7):
    a, b, cc, d, e = A[i]
    for z in (b, cc, d):
        setedge(X, z, False); setedge(Y, z, False)
for z in A[7][1:]: setedge(X, z, False)
for z in A[7][3:]: setedge(Y, z, False)
pat = sys.argv[1]; assert len(pat) == 6
for i in range(1, 7):
    e = A[i][4]; p = pat[i-1]
    setedge(X, e, p in 'XB'); setedge(Y, e, p in 'YB')
for (u, v), val in units.items(): clauses.append([x(u, v) if val else -x(u, v)])
for z in A[7][1:3]: clauses.append([x(X, A[7][0]), -x(Y, z)])
with open(sys.argv[2], 'w') as f:
    f.write('p cnf %d %d\n' % (nv, len(clauses)))
    for cl in clauses: f.write(' '.join(map(str, cl)) + ' 0\n')
print(pat, 'vars', nv, 'clauses', len(clauses))
