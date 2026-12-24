# Descending chain: solve at n, delete a min-target vertex, repair at n-1, repeat.
# usage: chain.py g r m k nstart secs_per_n outdir seed [T]
import sys, subprocess, random, os
g,r,m,k,n0=map(int,sys.argv[1:6]); secs=float(sys.argv[6]); out=sys.argv[7]; seed=int(sys.argv[8]); T=sys.argv[9] if len(sys.argv)>9 else "0.5"
os.makedirs(out,exist_ok=True); B=os.path.join(os.path.dirname(os.path.abspath(__file__)),"bireg")
random.seed(seed)
def load(fn):
    t=open(fn).read().split(); n=int(t[0]); tg=list(map(int,t[1:1+n])); e=int(t[1+n]); return n,tg,[(int(t[2+n+2*i]),int(t[3+n+2*i])) for i in range(e)]
def save(fn,n,tg,E):
    with open(fn,"w") as f: f.write("%d\n%s\n%d\n"%(n," ".join(map(str,tg)),len(E))); f.writelines("%d %d\n"%e for e in E)
n=n0; cur="-"; spec="%d:%d:%d:%d"%(n,r,m,k); fails=0
while True:
    fn=os.path.join(out,"n%d_k%d.txt"%(n,k)); tmp=fn+".try"
    res=subprocess.run([B,str(g),spec,cur,tmp,str(seed+n*1000+fails),str(secs),T],capture_output=True,text=True).stdout.strip()
    print(res,flush=True)
    if "SOLVED" in res:
        os.replace(tmp,fn); fails=0
        nn,tg,E=load(fn)
        # delete a random r-vertex
        cand=[v for v in range(nn) if tg[v]==r]; d=random.choice(cand)
        mp={v:(v if v<d else v-1) for v in range(nn) if v!=d}
        E2=[(mp[a],mp[b]) for a,b in E if a!=d and b!=d]; tg2=[tg[v] for v in range(nn) if v!=d]
        # parity: degree sum must be even; if odd, drop one more r-vertex next round handled by bireg error -> skip to n-2
        nn-=1; n=nn
        if sum(tg2)%2: # remove another r-vertex
            cand=[v for v in range(nn) if tg2[v]==r]; d=random.choice(cand)
            mp={v:(v if v<d else v-1) for v in range(nn) if v!=d}; E2=[(mp[a],mp[b]) for a,b in E2 if a!=d and b!=d]; tg2=[tg2[v] for v in range(nn) if v!=d]; n-=1
        cur=os.path.join(out,"cur.txt"); save(cur,n,tg2,E2); spec="-"
    else:
        fails+=1
        if fails>=3: break
