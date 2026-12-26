# like chain.py but starts from an existing state file
import sys, subprocess, random, os
g,r=int(sys.argv[1]),int(sys.argv[2]); start=sys.argv[3]; secs=sys.argv[4]; out=sys.argv[5]; seed=int(sys.argv[6]); T=sys.argv[7] if len(sys.argv)>7 else "0.5"
os.makedirs(out,exist_ok=True); B=os.path.join(os.path.dirname(os.path.abspath(__file__)),"bireg"); random.seed(seed)
def load(fn):
    t=open(fn).read().split(); n=int(t[0]); tg=list(map(int,t[1:1+n])); e=int(t[1+n]); return n,tg,[(int(t[2+n+2*i]),int(t[3+n+2*i])) for i in range(e)]
def save(fn,n,tg,E):
    with open(fn,"w") as f: f.write("%d\n%s\n%d\n"%(n," ".join(map(str,tg)),len(E))); f.writelines("%d %d\n"%e for e in E)
def delete(n,tg,E):
    while True:
        d=random.choice([v for v in range(n) if tg[v]==r]); mp={v:(v if v<d else v-1) for v in range(n) if v!=d}
        E=[(mp[a],mp[b]) for a,b in E if a!=d and b!=d]; tg=[tg[v] for v in range(n) if v!=d]; n-=1
        if sum(tg)%2==0: return n,tg,E
n,tg,E=load(start); fails=0
n,tg,E=delete(n,tg,E); cur=os.path.join(out,"cur.txt"); save(cur,n,tg,E)
while True:
    fn=os.path.join(out,"n%d.txt"%n); tmp=fn+".try"
    res=subprocess.run([B,str(g),"-",cur,tmp,str(seed*7+n*1000+fails),secs,T],capture_output=True,text=True).stdout.strip()
    print(res,flush=True)
    if "SOLVED" in res:
        os.replace(tmp,fn); fails=0; n,tg,E=load(fn); n,tg,E=delete(n,tg,E); save(cur,n,tg,E)
    else:
        fails+=1
        if fails>=4: break
        n,tg,E=load(os.path.join(out,"n%d.txt"%(n+1)) if os.path.exists(os.path.join(out,"n%d.txt"%(n+1))) else start); n,tg,E=delete(n,tg,E); save(cur,n,tg,E)
