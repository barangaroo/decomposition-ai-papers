# Encoder: 2-colourings of K_n, x(u,v)=1 means RED.  RED codegree <= RMAX, BLUE codegree <= BMAX.
# (no red K_{2,RMAX+1}, no blue K_{2,BMAX+1}).  Default n=22, RMAX=7, BMAX=4.
import itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

class Enc:
    def __init__(self, n=22, rmax=7, bmax=4, card=EncType.seqcounter):
        self.n=n; self.rmax=rmax; self.bmax=bmax
        self.pool=IDPool(); self.cls=[]
        self.E=list(itertools.combinations(range(n),2))
        # edge vars are 1..C(n,2), in lex order
        self.X={e:self.pool.id(('x',e)) for e in self.E}
        self.card=card
    def x(self,u,v):
        return self.X[(u,v) if u<v else (v,u)]
    def codeg(self):
        n=self.n
        for u,v in self.E:
            ys,zs=[],[]
            for w in range(n):
                if w in (u,v): continue
                a,b=self.x(u,w),self.x(v,w)
                y=self.pool.id(('y',u,v,w)); z=self.pool.id(('z',u,v,w))
                self.cls.append([-a,-b,y]); self.cls.append([a,b,z])
                ys.append(y); zs.append(z)
            self.cls+=CardEnc.atmost(ys,bound=self.rmax,vpool=self.pool,encoding=self.card).clauses
            self.cls+=CardEnc.atmost(zs,bound=self.bmax,vpool=self.pool,encoding=self.card).clauses
    def red_nbrs(self,v): return [self.x(v,w) for w in range(self.n) if w!=v]
    def atmost(self,lits,k):
        self.cls+=CardEnc.atmost(lits,bound=k,vpool=self.pool,encoding=self.card).clauses
    def atleast(self,lits,k):
        self.cls+=CardEnc.atleast(lits,bound=k,vpool=self.pool,encoding=self.card).clauses
    def write(self,fn,extra=[]):
        cl=self.cls+extra
        with open(fn,'w') as f:
            f.write('p cnf %d %d\n'%(self.pool.top,len(cl)))
            for c in cl: f.write(' '.join(map(str,c))+' 0\n')

def check(n,red,rmax,bmax):
    """red: set of frozenset pairs. exact check."""
    R=[[0]*n for _ in range(n)]
    for u,v in itertools.combinations(range(n),2):
        if (u,v) in red or (v,u) in red: R[u][v]=R[v][u]=1
    for u,v in itertools.combinations(range(n),2):
        cr=sum(1 for w in range(n) if w not in(u,v) and R[u][w] and R[v][w])
        cb=sum(1 for w in range(n) if w not in(u,v) and not R[u][w] and not R[v][w])
        if cr>rmax or cb>bmax: return False
    return True
