"""Independent check (pure Python, mod-3 arithmetic) of the rank-10 F_3 division algebras found by pairs3.
For every solution line: rebuild G1, G2, G3 in original coordinates, verify
  (a) every nonzero w in C3 gives det(G1 diag(w) G2^T) != 0,
  (b) the bilinear map x*y = sum_r (xG1)_r (yG2)_r G3[:,r] has no zero divisors (all 242^2 pairs),
  (c) compute nucleus dimensions of a Kaplansky unital isotope (isotopy invariants);
      the field F_{3^5} would give N_l = N_m = N_r = centre of dimension 5 (associative).
usage: python3 -I verify_f3_solutions.py aut_q3.txt sol_file [max]
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import sys, itertools
from collections import Counter
Q = 3

def load(fn):
    cls = []
    for line in open(fn):
        if line.startswith('CODE '):
            d = line[5:55]
            cls.append([[int(d[i*10+j]) for j in range(10)] for i in range(5)])
    return cls

def codeword(G, m):
    a = [(m // Q**i) % Q for i in range(5)]
    return [sum(a[i]*G[i][j] for i in range(5)) % Q for j in range(10)]

def first_w5_support(G):
    for m in range(1, Q**5):
        w = codeword(G, m)
        if sum(1 for x in w if x) == 5:
            return [j for j in range(10) if w[j]]
    raise ValueError

def det(M):
    M = [r[:] for r in M]; n = len(M); d = 1
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] % Q), None)
        if p is None: return 0
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d = d * M[c][c] % Q
        inv = pow(M[c][c], Q-2, Q)
        for r in range(c+1, n):
            f = M[r][c] * inv % Q
            for j in range(c, n): M[r][j] = (M[r][j] - f*M[c][j]) % Q
    return d % Q

def rank(rows):
    M = [r[:] for r in rows]; rk = 0; ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = next((r for r in range(rk, len(M)) if M[r][c] % Q), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        inv = pow(M[rk][c], Q-2, Q)
        M[rk] = [x*inv % Q for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]; M[r] = [(x - f*y) % Q for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk

def nullspace(rows, n):
    # solve a . rows^T = 0 : rows is list of length-n coefficient vectors (each equation sum_i a_i coef_i)
    M = [r[:] for r in rows]; piv = []; rk = 0
    for c in range(n):
        p = next((r for r in range(rk, len(M)) if M[r][c] % Q), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; inv = pow(M[rk][c], Q-2, Q); M[rk] = [x*inv % Q for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]; M[r] = [(x - f*y) % Q for x, y in zip(M[r], M[rk])]
        piv.append(c); rk += 1
    return n - rk

def vecs(n):
    return [list(v) for v in itertools.product(range(Q), repeat=n)]

def main():
    cls = load(sys.argv[1]); solfn = sys.argv[2]; mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    allv = [v for v in vecs(5) if any(v)]
    stats = Counter(); n = 0
    for line in open(solfn):
        if n >= mx: break
        parts = line.split()
        a, b = int(parts[0]), int(parts[1])
        sig = [int(x) for x in parts[2].split('=')[1].split(',')]
        T = [int(x) for x in parts[3].split('=')[1].split(',')]
        G1 = cls[a]
        G2 = [[0]*10 for _ in range(5)]
        for i in range(5):
            for j in range(10): G2[i][sig[j]] = cls[b][i][j]
        P0 = first_w5_support(G1); F0 = [j for j in range(10) if j not in P0]
        G3 = [[0]*10 for _ in range(5)]
        for i in range(5):
            G3[i][P0[i]] = 1
            for c in range(5): G3[i][F0[c]] = (T[i] // Q**c) % Q
        assert rank(G3) == 5
        # (a) spread-set condition
        bad = 0
        for coef in allv:
            w = [sum(coef[i]*G3[i][j] for i in range(5)) % Q for j in range(10)]
            M = [[sum(G1[i][j]*w[j]*G2[l][j] for j in range(10)) % Q for l in range(5)] for i in range(5)]
            if det(M) == 0: bad += 1
        # (b) product and zero divisors
        def prod(x, y):
            u = [sum(x[i]*G1[i][r] for i in range(5)) % Q for r in range(10)]
            v = [sum(y[i]*G2[i][r] for i in range(5)) % Q for r in range(10)]
            return [sum(u[r]*v[r]*G3[i][r] for r in range(10)) % Q for i in range(5)]
        if n % 25 == 0 or a != b or sig != list(range(10)):
            U = [[sum(x[i]*G1[i][r] for i in range(5)) % Q for r in range(10)] for x in allv]
            V = [[sum(y[i]*G2[i][r] for i in range(5)) % Q for r in range(10)] for y in allv]
            zd = 0
            for u in U:
                for v in V:
                    uv = [u[r]*v[r] for r in range(10)]
                    if not any(sum(uv[r]*G3[i][r] for r in range(10)) % Q for i in range(5)): zd += 1
            stats['zd_checked'] += 1
        else:
            zd = -1
        # (c) unital isotope: x o y = Rinv(x) * Linv(y), with e = e_0
        E = [[int(i == j) for j in range(5)] for i in range(5)]
        e = E[0]
        Rm = [prod(E[i], e) for i in range(5)]   # rows: R_e(e_i)
        Lm = [prod(e, E[i]) for i in range(5)]
        def solve_rows(Mrows, target):  # find x with sum x_i Mrows[i] = target
            for x in itertools.product(range(Q), repeat=5):
                if [sum(x[i]*Mrows[i][c] for i in range(5)) % Q for c in range(5)] == target: return list(x)
        Rinv = [solve_rows(Rm, E[i]) for i in range(5)]  # Rinv(e_i) as coordinate vectors
        Linv = [solve_rows(Lm, E[i]) for i in range(5)]
        def lin(Mrows, x): return [sum(x[i]*Mrows[i][c] for i in range(5)) % Q for c in range(5)]
        C = [[prod(lin(Rinv, E[i]), lin(Linv, E[j])) for j in range(5)] for i in range(5)]  # e_i o e_j
        def op(x, y):
            z = [0]*5
            for i in range(5):
                if x[i]:
                    for j in range(5):
                        if y[j]:
                            c = x[i]*y[j]
                            for k in range(5): z[k] = (z[k] + c*C[i][j][k]) % Q
            return z
        one = prod(e, e)
        assert all(op(one, E[i]) == E[i] and op(E[i], one) == E[i] for i in range(5))
        # nuclei: conditions linear in a
        def nuc(kind):
            eqs = []
            for i in range(5):
                for j in range(5):
                    x, y = E[i], E[j]
                    cols = []
                    for t in range(5):
                        A = E[t]
                        if kind == 'l': d = [(p - q) % Q for p, q in zip(op(op(A, x), y), op(A, op(x, y)))]
                        elif kind == 'm': d = [(p - q) % Q for p, q in zip(op(op(x, A), y), op(x, op(A, y)))]
                        else: d = [(p - q) % Q for p, q in zip(op(op(x, y), A), op(x, op(y, A)))]
                        cols.append(d)
                    for k in range(5): eqs.append([cols[t][k] for t in range(5)])
            return nullspace(eqs, 5)
        comm = all(C[i][j] == C[j][i] for i in range(5) for j in range(5))
        key = (bad, zd, nuc('l'), nuc('m'), nuc('r'), comm)
        stats[key] += 1; n += 1
    print('checked', n, 'solutions')
    print('  full zero-divisor checks performed:', stats.pop('zd_checked', 0), '(zd=-1 means not run for that solution; spread_bad is the equivalent check, run for all)')
    for k, v in sorted(stats.items()):
        print('  spread_bad=%d zero_div_pairs=%d dim(N_l,N_m,N_r)=(%d,%d,%d) unital_isotope_commutative=%s : %d' % (k + (v,)))

main()
