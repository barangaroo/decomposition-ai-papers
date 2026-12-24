# usage: encode.py m n E forbid(4|46) out.cnf [rowdeg coldeg]
# optional: every row has degree >= rowdeg, every column >= coldeg (sound when rowdeg = E - ex(m-1,n), coldeg = E - ex(m,n-1))
# CNF: exists m x n 0/1 matrix, no C4 (and no C6 if 46), >= E ones, rows and columns in non-increasing lex order.
import sys, itertools
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
m,n,E,fam,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5]
pool=IDPool(); x=[[pool.id(('x',i,j)) for j in range(n)] for i in range(m)]
cnf=CNF()
for i,k in itertools.combinations(range(m),2):
    for j,l in itertools.combinations(range(n),2):
        cnf.append([-x[i][j],-x[k][j],-x[i][l],-x[k][l]])
if '6' in fam:
    for R in itertools.combinations(range(m),3):
        for C in itertools.combinations(range(n),3):
            # 6-cycles in K_{3,3} on R x C: fix r0 adjacent to cols ca,cb; r1 on ca and cc; r2 on cb and cc
            r0,r1,r2=R
            for ca,cb,cc in itertools.permutations(C):
                if ca>cb: continue  # cycle r0-ca-r1-cc-r2-cb-r0 counted once per {ca,cb} orientation
                for a,b in ((r1,r2),(r2,r1)):
                    cnf.append([-x[r0][ca],-x[r0][cb],-x[a][ca],-x[a][cc],-x[b][cb],-x[b][cc]])
def lex_ge(a,b):
    # a >=lex b (a, b lists of vars, most significant first); e_t: a and b equal on prefix [0..t)
    eq=[None]*(len(a)+1); 
    prev=None
    for t in range(len(a)):
        # if prefix equal then a_t >= b_t
        if prev is None: cnf.append([a[t],-b[t]])
        else: cnf.append([-prev,a[t],-b[t]])
        e=pool.id(('eq',id(a),t,len(cnf.clauses)))
        # e -> prev, e -> (a_t == b_t)   (only need e implied when prefix equal and equal at t: encode e <- prev & a==b)
        if prev is None:
            cnf.extend([[-a[t],-b[t],e],[a[t],b[t],e]])
        else:
            cnf.extend([[-prev,-a[t],-b[t],e],[-prev,a[t],b[t],e]])
        prev=e
for i in range(m-1): lex_ge(x[i],x[i+1])
cols=[[x[i][j] for i in range(m)] for j in range(n)]
for j in range(n-1): lex_ge(cols[j],cols[j+1])
rd=int(sys.argv[6]) if len(sys.argv)>6 else 0; cd=int(sys.argv[7]) if len(sys.argv)>7 else 0
if rd>n or cd>m: cnf.append([])  # trivially impossible
for i in range(m):
    if rd>0: cnf.extend(CardEnc.atleast(lits=x[i],bound=rd,vpool=pool,encoding=EncType.seqcounter).clauses)
for j in range(n):
    if cd>0: cnf.extend(CardEnc.atleast(lits=[x[i][j] for i in range(m)],bound=cd,vpool=pool,encoding=EncType.seqcounter).clauses)
lits=[x[i][j] for i in range(m) for j in range(n)]
card=CardEnc.atleast(lits=lits,bound=E,vpool=pool,encoding=EncType.seqcounter)
cnf.extend(card.clauses)
cnf.to_file(out)
print(out,pool.top,len(cnf.clauses))
