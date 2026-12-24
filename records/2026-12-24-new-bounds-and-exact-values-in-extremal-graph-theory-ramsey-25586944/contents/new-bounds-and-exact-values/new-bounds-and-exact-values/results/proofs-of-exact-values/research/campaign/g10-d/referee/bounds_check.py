"""Independent check of the U table: own closure of the elementary rules over the ledgers, then U >= closure everywhere,
and every monotonicity property that the pruning / threshold clauses rely on.
usage: bounds_check.py m n E Ufile ledger.csv..."""
import csv, sys, os
H = os.path.dirname(os.path.abspath(__file__)) + '/../../../results/bipartite-girth10-rect/'
m, n, E = map(int, sys.argv[1:4])
B = {}                                   # (a,b), a<=b -> proved bound
N = 45
def put(a, b, x):
    k = (min(a, b), max(a, b))
    if x < B.get(k, 10**6): B[k] = x; return True
    return False
for f in [H+'certified_upper.csv', H+'certify/aux_certified.csv'] + sys.argv[5:]:
    for r in csv.DictReader(open(f)):
        if (r.get('cake_lpr_verdict') or r.get('verdict')) == 's VERIFIED UNSAT':
            assert (int(r['m']), int(r['n'])) != (m, n), 'circular: target cell in ledger'
            put(int(r['m']), int(r['n']), int(r['ex']))
for a in range(0, 5):
    for b in range(a, N): put(a, b, 0 if a == 0 else a+b-1)
def dele(u, s):                          # largest e such that removing a min-degree vertex on a side of size s can leave <= u
    e = u
    while True:
        e += 1
        if min(e//s, e) + u < e: return e-1
ch = True
while ch:
    ch = False
    for a in range(5, 30):                 # a <= 4 is settled by the forest bound
        for b in range(a, N):
            for k, s in (((a, b-1), b), ((a-1, b), a)):
                k = (min(k), max(k))
                if k in B: ch |= put(a, b, dele(B[k], s))
            for k in ((a, b+1), (a+1, b)):
                k = (min(k), max(k))
                if k in B: ch |= put(a, b, B[k]-1)
U = {}
for l in open(sys.argv[4]): a, b, x = map(int, l.split()); U[a, b] = U[b, a] = x
bad = [(k, U[k], B.get(k)) for k in U if k[0] <= k[1] and U[k] != 999 and U[k] < B.get(k, 10**6)]
loose = [(k, U[k], B[k]) for k in U if k[0] <= k[1] and k[0] <= m and k[1] <= n and U[k] > B.get(k, 10**6)]
print('entries below my closure (would be unjustified):', bad)
print('entries weaker than my closure (harmless):', loose)
R = [(a, b) for a in range(1, m+1) for b in range(1, n+1)]
print('fail U(a,b)>=U(a,b-1)+1:', [(k, U[k]) for k in R if U[k] < U[k[0], k[1]-1]+1])
print('fail U(a,b)>=U(a-1,b)+1:', [(k, U[k]) for k in R if U[k] < U[k[0]-1, k[1]]+1])
print('sentinels in range:', [k for k in R if U[k] == 999], ' E>m+n-1:', E > m+n-1)
print('U(m,n)=%d U(m-1,n)=%d U(m,n-1)=%d U(m-1,n-1)=%d -> rowmin %d colmin %d edgesum %d' % (U[m,n], U[m-1,n], U[m,n-1], U[m-1,n-1], E-U[m-1,n], E-U[m,n-1], E+1-U[m-1,n-1]))
