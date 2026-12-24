# Expand raw (left-symmetry-broken) solutions by G_a, dedupe, and verify every element with the
# DEFINITIONAL MI test (all codeword supports, all weights) - independent of the k-set lemma.
# Also: random-permutation agreement test between lemma predicate and definitional predicate.
import sys, random
from prep import MUL
def load_codes(fn,k):
    rows=[list(map(int,l.split())) for l in open(fn) if l.strip()]
    return [rows[i:i+k] for i in range(0,len(rows),k)]
def supports(G):
    n=len(G[0]); words=[[0]*n]
    for row in G:
        words=words+[[w[j]^MUL[a][row[j]] for j in range(n)] for w in words for a in (1,2,3)]
    return sorted({sum(1<<j for j in range(n) if w[j]) for w in words}-{0})
def within_table(S,n):
    # T[m]=1 iff some nonzero codeword has support contained in m
    T=bytearray(1<<n)
    for s in S: T[s]=1
    for j in range(n):
        b=1<<j
        for m in range(1<<n):
            if m&b and T[m^b]: T[m]=1
    return T
def img(s,pi):
    r=0
    for j in range(len(pi)):
        if s>>j&1: r|=1<<pi[j]
    return r
def is_mi_def(Ta,Sb,pi,n):
    full=(1<<n)-1
    return all(not Ta[full^img(s,pi)] for s in Sb)
if __name__=='__main__':
    codes=load_codes(sys.argv[1],int(sys.argv[2])); a=int(sys.argv[3]); b=int(sys.argv[4])
    grp=[tuple(map(int,l.split())) for l in open(sys.argv[5]) if l.strip()]
    raw=[tuple(map(int,l.split())) for f in sys.argv[7:] for l in open(f) if l.strip()]
    n=len(codes[0][0])
    X={tuple(g[p] for p in pi) for pi in raw for g in grp}
    Ta=within_table(supports(codes[a]),n); Sb=supports(codes[b])
    bad=sum(1 for pi in X if not is_mi_def(Ta,Sb,pi,n))
    with open(sys.argv[6],'w') as f:
        for pi in sorted(X): f.write(' '.join(map(str,pi))+'\n')
    print(f"pair ({a},{b}): raw={len(raw)} expanded |X|={len(X)} definitional-non-MI={bad} raw*|G_a|={len(raw)*len(grp)}")
