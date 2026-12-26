"""Referee's own CNF encoder (no pysat): C4-free = one 4-clause per rectangle; cardinalities = totalizer; lex by prefix-equality.
Row types / column types fixed. lex=False drops all symmetry breaking."""
import subprocess,tempfile,os,hashlib,shutil
B='/home/user/decomposition.ai/research/f42-work/bin/'
class E:
    def __init__(s): s.n=0; s.c=[]
    def v(s): s.n+=1; return s.n
    def tot(s,l):
        if len(l)==1: return l
        h=len(l)//2; a=s.tot(l[:h]); b=s.tot(l[h:]); o=[s.v() for _ in l]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j: s.c.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[o[i+j-1]])
                if i+j<len(l): s.c.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-o[i+j]])
        return o
    def eq(s,l,k):
        if k>len(l) or k<0: s.c.append([]); return
        if not l: return
        o=s.tot(l) if 0<k<len(l) else None
        if k==0: s.c+=[[-x] for x in l]
        elif k==len(l): s.c+=[[x] for x in l]
        else: s.c+=[[o[k-1]],[-o[k]]]
    def geq(s,p,q):                       # p >=lex q
        t=None
        for x,y in zip(p,q):
            g=[-t] if t else []; s.c.append(g+[x,-y]); n=s.v(); s.c+= [g+[x,y,n],g+[-x,-y,n]]; t=n
    def c4(s,a):
        P=len(a);L=len(a[0])
        for i in range(P):
            for h in range(i):
                for j in range(L):
                    for k in range(j): s.c.append([-a[i][j],-a[i][k],-a[h][j],-a[h][k]])
def build(P,L,c,r,X,Y,lex=True,extra=True):
    ks=sorted(set(c),reverse=True); rs=sorted(set(r),reverse=True)
    X=sorted(X,key=lambda z:(-sum(z[0]),z[1],z[0])); Y=sorted(Y,key=lambda z:(-sum(z[0]),z[1],z[0]))
    R=[tuple(t) for t,n in X for _ in range(n)]; C=[tuple(u) for u,n in Y for _ in range(n)]
    assert len(R)==P and len(C)==L and sorted(map(sum,R),reverse=True)==list(r) and sorted(map(sum,C),reverse=True)==list(c)
    s=E(); a=[[s.v() for _ in C] for _ in R]
    for i,t in enumerate(R):
        for q,k in enumerate(ks): s.eq([a[i][j] for j in range(L) if sum(C[j])==k],t[q])
    for j,u in enumerate(C):
        for q,k in enumerate(rs): s.eq([a[i][j] for i in range(P) if sum(R[i])==k],u[q])
    s.c4(a)
    if extra and sum(x*(x-1) for x in c)==P*(P-1):      # every row pair meets: definitional and-variables + clause
        for i in range(P):
            for h in range(i):
                z=[]
                for j in range(L):
                    b=s.v(); z.append(b); s.c+=[[-b,a[i][j]],[-b,a[h][j]]]
                s.c.append(z)
    if lex:
        for i in range(P-1):
            if R[i]==R[i+1]: s.geq(a[i],a[i+1])
        for j in range(L-1):
            if C[j]==C[j+1]: s.geq([x[j] for x in a],[x[j+1] for x in a])
    return s,a
def text(s): return f'p cnf {s.n} {len(s.c)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in s.c)
def run(s,tl,proof=False):
    d=tempfile.mkdtemp(dir='/tmp/claude-0/s/905588967860/scratchpad/referee'); f=d+'/f.cnf'; open(f,'w').write(text(s))
    p=subprocess.run([B+'cadical','-q','-t',str(tl),f]+(['--lrat','--binary=false',d+'/p'] if proof else []),capture_output=True,text=True)
    M={int(x) for l in p.stdout.splitlines() if l[:1]=='v' for x in l.split()[1:] if int(x)>0}; v=''
    if proof and p.returncode==20: v=subprocess.run([B+'cake_lpr',f,d+'/p'],capture_output=True,text=True).stdout.strip()
    shutil.rmtree(d); return {10:'SAT',20:'UNSAT'}.get(p.returncode,'TO'),M,v
