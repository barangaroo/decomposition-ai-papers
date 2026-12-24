#!/usr/bin/env python3
"""Referee 2: rebuild the full key list from their plan (assumptions as they choose them), compare with the ledger, regenerate
EVERY CNF and compare cnf_sha.  usage: regen.py m n E   (imports the thread's code on purpose)"""
import sys,os,csv,hashlib,collections; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),".."))
import rowtypes as R,certify2 as C,henc
def keys(m,n,E,assumed):
    R.ASSUMED.clear(); R.ASSUMED.update(assumed); pf=lambda p:"/".join(map(str,p)) or "-"
    PL=C.plan(m,n,E); J={("profile-cover","*","*","*"):("pc",m,n,E,[x[0] for x in PL])}
    for p,s,T,o in PL:
        J["p-cover",pf(p),"*","*"]=("pv",m,n,p,sorted({t[2] for t in T}),o)
        for d in o: J["coarse",pf(p),C.pfmt(d),"*"]=("pk",m,n,p,s,T,d)
    return J
def fine(m,n,k,a):
    _,_,_,p,s,T,d=a; L=C.split(m,n,p,s,T,d); J={("type-cover",k[1],k[2],"*"):("tc",m,n,p,s,T,d,L)}
    for l in L:
        dd=[(T[i][0],c) for i,c in sorted(l.items())]; J["cube",k[1],k[2],henc.fmt(p,dd)[1]]=("cu",m,n,p,dd)
    return J
ATOMS={(22,33):{(21,32):72,(22,31):72},(23,31):{(22,27):66,(22,29):69,(22,31):72,(23,30):72},(23,33):{(22,29):69,(22,31):72,(22,33):75,(23,32):75}}
def alljobs(m,n,E):
    led={tuple(r[:4]):r for r in csv.reader(open(os.path.join(C.HERE,"runs_%d_%d.csv"%(m,n)))) if r[0]!="kind"}
    J=keys(m,n,E,ATOMS[m,n])
    for k in [k for k in J if k[0]=="coarse" and led.get(k,[""]*9)[7]!="s VERIFIED UNSAT"]: J.update(fine(m,n,k,J[k]))
    return J,led
def text(enc): return ("p cnf %d %d\n"%(enc.nv,len(enc.cl))+"".join(" ".join(map(str,c+[0]))+"\n" for c in enc.cl)).encode()
if __name__=="__main__":
    m,n,E=map(int,sys.argv[1:4]); J,led=alljobs(m,n,E)
    print(m,n,"planned",len(J),"ledger",len(led),"missing",len(set(J)-set(led)),"extra",len(set(led)-set(J)),flush=True)
    print(" not verified:",[k[:3]+(led[k][7],) for k in J if k in led and led[k][7]!="s VERIFIED UNSAT"],flush=True)
    c=collections.Counter(); bad=0
    for i,(k,a) in enumerate(J.items()):
        ok=hashlib.sha256(text(C.make(a))).hexdigest()==led[k][4]; c[k[0],ok]+=1
        if not ok: print("SHA MISMATCH",k,flush=True)
        if i%500==0: print(i,flush=True)
    print(m,n,"sha comparison (kind, match):",dict(c),flush=True)
