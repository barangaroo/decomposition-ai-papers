#!/usr/bin/env python3
"""Side pairs closed by counting: count63.py N E CADICAL CAKE WORK [a ...]
For each (a, N-a): U(x,y) = published E(x+y) for 17 <= x+y < N (published_values.csv, values only), elementary bounds below that, improved by
min-degree deletion.  Then every cover CNF of certify2.py (profile cover, one p-cover per profile) is refuted with cake_lpr.
Passes only if no p-distribution survives.  Writes covers_a_b.csv and summary.csv."""
import sys,os,csv
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(D))
import rowtypes as R,certify2 as c
def U_values(N,extra={}):
    V={int(r["N"]):int(r["E"]) for r in csv.DictReader(open(os.path.join(D,"published_values.csv")))}; V.update(extra); U={}
    for t in range(2,N):
        for a in range(1,t//2+1):
            b=t-a; o=[a*b]
            if a==1: o.append(b)
            if a==2: o.append(b+1)                       # two rows share at most one column
            if t in V: o.append(V[t])
            for x,y,s in((a-1,b,a),(a,b-1,b)):
                k=(min(x,y),max(x,y))
                if k in U:
                    e=U[k]
                    while (e+1)-(e+1)//s<=U[k]: e+=1
                    o.append(e)
            U[a,b]=min(o)
    return U
def main():
    N,E=int(sys.argv[1]),int(sys.argv[2]); cad,cake,work=sys.argv[3:6]; U=U_values(N)
    def lim(a,b):
        o=[]
        for x,y,s in((a-1,b,a),(a,b-1,b)):
            k=(min(x,y),max(x,y))
            if k in U:
                e=U[k]
                while (e+1)-(e+1)//s<=U[k]: e+=1
                o.append(e)
        return min(o+[a*b])
    cand=[a for a in range(1,N//2+1) if lim(a,N-a)>=E]; print("side pairs not excluded by deletion:",[(a,N-a) for a in cand],flush=True)
    R.CERT.clear(); R.ASSUMED.clear(); R.ASSUMED.update(U)
    for a in ([int(x) for x in sys.argv[6:]] or cand):
        m,n=a,N-a; assert a in cand; PL=c.plan(m,n,E)
        if any(x[3] for x in PL): print((m,n),"NOT closed by counting: cases",sum(len(x[3]) for x in PL),flush=True); continue
        J=[(("profile-cover","*"),("pc",m,n,E,[x[0] for x in PL]))]+[(("p-cover","/".join(map(str,p))),("pv",m,n,p,sorted({t[2] for t in T}),o)) for p,s,T,o in PL]
        with open(os.path.join(D,"covers_%d_%d.csv"%(m,n)),"w") as f:
            f.write("kind,profile,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n"); bad=0
            for j in J:
                r=c.run((j,cad,cake,work,600)); bad+=r[5]!="s VERIFIED UNSAT"; f.write(",".join(map(str,r))+"\n")
        print((m,n),"E=%d"%E,len(J),"covers",("ALL VERIFIED" if not bad else "%d BAD"%bad),flush=True)
        with open(os.path.join(D,"summary.csv"),"a") as f: f.write("%d,%d,%d,%d,%s\n"%(m,n,E,len(J),"all verified" if not bad else "bad"))
if __name__=="__main__": main()
