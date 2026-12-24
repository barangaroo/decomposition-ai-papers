#!/usr/bin/env python3
"""Referee's encoder; imports nothing from enc.py.  Model: one variable per possible further LINE (triple of the 19 non-root points).
Points here: ('s',g,l,e) group g, ball line l, end e -> index 4g+2l+e (0..15);  outer 16,17,18.
Split: orbits of the star (set of lines) of outer point 16, which wlog has the largest degree among the outer points.
The positions of the three degree-3 points are NOT split: they are free variables low[v], sum = 3.
usage: own.py list | own.py cnf CASE FILE | own.py run WORK TIMEOUT [cases]"""
import itertools as I, subprocess, sys, time, os
N=19
grp=lambda v: v//4 if v<16 else 100+v
bl=lambda v: v//2 if v<16 else 100+v          # ball line
TR=[t for t in I.combinations(range(N),3) if len({grp(v) for v in t})==3]   # no two points of one group
IDX={t:i+1 for i,t in enumerate(TR)}
def gens():
    G=[]
    def mk(f): G.append([f(v) for v in range(N)])
    for b in range(8): mk(lambda v:v^1 if v<16 and v//2==b else v)
    for g in range(4): mk(lambda v:v^2 if v//4==g else v)
    for g in range(3): mk(lambda v:{g:v+4,g+1:v-4}.get(v//4,v) if v<16 else v)
    mk(lambda v:{17:18,18:17}.get(v,v))
    return G
def ok_star(st):
    nb=[v for t in st for v in t if v!=16]
    return len(set(nb))==len(nb) and len({bl(v) for v in nb})==len(nb)   # one line per pair; two mates both joined to 16 -> 6-cycle
def stars(d):
    th=[t for t in TR if 16 in t]; res=[]
    def rec(i,st):
        if len(st)==d: res.append(frozenset(st)); return
        for j in range(i,len(th)):
            if ok_star(st+[th[j]]): rec(j+1,st+[th[j]])
    rec(0,[]); return res
def orbits(d):
    G=gens(); S=set(stars(d)); reps=[]; tot=len(S)
    while S:
        r=min(S,key=lambda s:sorted(s)); reps.append((sorted(r))); st=[r]; S.discard(r)
        while st:
            x=st.pop()
            for p in G:
                y=frozenset(tuple(sorted(p[v] for v in t)) for t in x)
                if y in S: S.discard(y); st.append(y)
    return tot,reps
def cases(): return [(d,r) for d in (4,3) for r in orbits(d)[1]]
def card(lits,k,new,cl):
    "exactly k of lits, plain forward DP: s[i][j] <-> at least j among the first i"
    prev={0:None}                      # None = true
    n=len(lits); s=[[None]*(k+2) for _ in range(n+1)]
    for i in range(n+1):
        for j in range(k+2):
            s[i][j]= 'T' if j==0 else ('F' if j>i else new())
    def add(*ls):
        c=[]
        for sign,x in ls:
            if x in('T','F'):
                if (x=='T')==(sign>0): return
            else: c.append(sign*x)
        cl.append(c)
    for i in range(1,n+1):
        x=lits[i-1]
        for j in range(1,k+2):
            add((-1,s[i-1][j]),(1,s[i][j])); add((-1,s[i-1][j-1]),(-1,x),(1,s[i][j]))
            add((-1,s[i][j]),(1,s[i-1][j]),(1,x)); add((-1,s[i][j]),(1,s[i-1][j-1]))
    add((1,s[n][k])); add((-1,s[n][k+1]))
def build(case,direct=False,nlines=19):
    d,star=case; top=len(TR); cl=[]
    def new():
        nonlocal top; top+=1; return top
    low=[new() for _ in range(N)]
    J={}
    for a,b in I.combinations(range(N),2): J[a,b]=J[b,a]=new()
    by={p:[] for p in J}
    for t in TR:
        for a,b in I.permutations(t,2): by[a,b].append(IDX[t])
    # C4: two lines with two common points
    for a,b in I.combinations(range(N),2):
        for x,y in I.combinations(by[a,b],2): cl.append([-x,-y])
        for x in by[a,b]: cl.append([-x,J[a,b]])
    # C6 inside the new lines: a,b,c pairwise on lines that are not one common line
    for a,b,c in I.combinations(range(N),3):
        cl.append([-J[a,b],-J[a,c],-J[b,c]]+([IDX[a,b,c]] if (a,b,c) in IDX else []))
    # C6 using one ball line: v joined to both second-level ends of a ball line
    for b in range(8):
        for v in range(N):
            if v//2!=b or v>=16: cl.append([-J[2*b,v],-J[2*b+1,v]])
    # (C6 using two ball lines = a line with two points of one group: not in TR.)
    # degrees on further lines: second level 3-low, outer 4-low : pad with low
    for v in range(N):
        card([IDX[t] for t in TR if v in t]+[low[v]],3 if v<16 else 4,new,cl)
    card(low,3,new,cl)
    for t in TR:
        if 16 in t: cl.append([IDX[t]] if t in star else [-IDX[t]])
    if d==3: cl+= [[low[16]],[low[17]],[low[18]]]
    else: cl.append([-low[16]])
    return top,cl
def write(f,top,cl):
    with open(f,'w') as h: h.write('p cnf %d %d\n'%(top,len(cl))); h.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
def decode(vals):
    "back to a 23x28 graph and BFS girth"
    L=[(100,101,102,103)]+[(100+b//2,2*b,2*b+1) for b in range(8)]+[t for t in TR if IDX[t] in vals]
    adj={}
    for i,l in enumerate(L):
        for v in l: adj.setdefault(('p',v),set()).add(('l',i)); adj.setdefault(('l',i),set()).add(('p',v))
    g=99
    for s in adj:
        D={s:(0,None)}; q=[s]
        for x in q:
            for y in adj[x]:
                if y not in D: D[y]=(D[x][0]+1,x); q.append(y)
                elif D[x][1]!=y: g=min(g,D[x][0]+D[y][0]+1)
    return len(L),sum(map(len,L)),g,L
if __name__=='__main__':
    C=cases()
    if sys.argv[1]=='list':
        for d in (4,3): t,r=orbits(d); print('degree',d,':',t,'stars,',len(r),'orbits')
        for i,c in enumerate(C): print(i,c)
    elif sys.argv[1]=='cnf': write(sys.argv[3],*build(C[int(sys.argv[2])]))
    else:
        W,TO=sys.argv[2:4]; sel=map(int,sys.argv[4:]) if len(sys.argv)>4 else range(len(C))
        B=os.path.dirname(os.path.abspath(__file__))+'/../../../../f42-work/bin/cadical'
        for i in sel:
            f=f'{W}/own{i}.cnf'; write(f,*build(C[i])); t=time.time()
            r=subprocess.run([B,'-q','-t',TO,f],capture_output=True,text=True)
            print(i,C[i][0],{10:'SAT',20:'UNSAT',0:'TIMEOUT'}.get(r.returncode,r.returncode),round(time.time()-t,1),flush=True); os.remove(f)
            if r.returncode==10:
                v={int(x) for l in r.stdout.splitlines() if l[0]=='v' for x in l[1:].split()}; print(decode(v),flush=True)
