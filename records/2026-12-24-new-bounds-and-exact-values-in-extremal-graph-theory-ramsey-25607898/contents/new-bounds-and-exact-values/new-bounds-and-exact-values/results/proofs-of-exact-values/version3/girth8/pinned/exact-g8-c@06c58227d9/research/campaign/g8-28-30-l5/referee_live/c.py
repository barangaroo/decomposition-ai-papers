# are all types of real girth-8 graphs in table()'s initial lists, with the real bounds U?
import os,sys
AUD='/tmp/ref_ml/research/campaign/audit/lp-referee'; os.chdir(AUD); b=open('/tmp/ref_ml/t/b.py').read()
sys.argv=['b','5','0']; exec(b.split("pool=[T")[0]); U0=U
exec(open(AUD+'/lpcheck2.py').read().split("\nif __name__=='__main__':")[0].split("exec(src)")[1])
U=U0; t0=time.time()
while time.time()-t0<60:
    I=set(rnd.sample(range(40),rnd.randint(24,36))); J=set(rnd.sample(range(40),rnd.randint(24,36))); E={(i,j) for i in I for j in J if P[j] in Ls[i]}
    while True:
        a,b=Counter(i for i,_ in E),Counter(j for _,j in E); E2={x for x in E if a[x[0]]>2 and b[x[1]]>2}
        if E2==E: break
        E=E2
    if not E: continue
    I=sorted({i for i,_ in E}); J=sorted({j for _,j in E}); G=[[int((i,j) in E) for j in J] for i in I]; m,n,e=len(I),len(J),len(E)
    if m>n or e>U(m,n): st['skip' if m>n else 'OVER BOUND']+=1; continue
    R=sorted(map(sum,G)); C=sorted(map(sum,zip(*G))); names,row,A,rhs=table(tuple(R),tuple(C)); L={(q[0],q[2]) for q in names}; ty=types(G); st['graphs']+=1; st['gap to bound %d'%(U(m,n)-e)]+=1
    x=Counter((s,fm(T)) for s,k in (('row',0),('col',1)) for T in ty[k]); miss=set(x)-L; st['missing types']+=len(miss)
    pos={(q[0],q[2]):i for i,q in enumerate(names)}
    if not miss:
        v=np.zeros(len(names),dtype=int)
        for k,c in x.items(): v[pos[k]]=c
        z=A@v
        for k,i in row.items(): st['LP row bad']+=(z[i]>rhs(k)) if k[0] in('two','three') else (z[i]!=rhs(k))
print(dict(st))
