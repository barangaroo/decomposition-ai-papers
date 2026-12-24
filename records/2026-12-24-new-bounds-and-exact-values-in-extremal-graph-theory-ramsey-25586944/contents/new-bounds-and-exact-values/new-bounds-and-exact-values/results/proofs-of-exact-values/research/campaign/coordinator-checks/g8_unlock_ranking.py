import json,csv
R=list(csv.DictReader(open('/home/user/decomposition.ai/research/results/bipartite-girth8-rect/exact_table.csv')))
T={(int(r['m']),int(r['n'])):int(r['ex']) for r in R}; NEW={(int(r['m']),int(r['n'])) for r in R if r['new'].startswith('yes')}
line={}
for l in open('new/research/campaign/g8-theory/imp2.jsonl'):
    r=json.loads(l); line.setdefault((r['m'],r['n']),[]).append((r['ub'],r['assumes']))
def run(ext):
    U={}; g=lambda a,b: 0 if min(a,b)<=0 else U[min(a,b),max(a,b)]
    for N in range(2,75):
        for a in range(1,N//2+1):
            b=N-a; u=min(a*b,b+a*a//4,a+b*b//4)
            while u and (u-u//a>g(a-1,b) or u-u//b>g(a,b-1)): u-=1
            u=min(u,ext.get((a,b),10**9)); U[a,b]=u
            for ub,As in sorted(line.get((a,b),[]),key=lambda z:-z[0]):
                if all(g(x,y)<=v for x,y,v in As): U[a,b]=min(U[a,b],ub)
    ok={c for c in T if U[c]==T[c]}
    return U,ok
ext={(22,26):78}; U,ok=run(ext)
print(len(NEW),'new; open new',sorted(NEW-ok,key=sum))
cand=[c for c in T if c not in ok]
print('open table cells',len(cand))
for c in sorted(cand,key=sum):
    U2,o2=run({**ext,c:T[c]}); print(c,'have',U[c],'table',T[c],'gain',len(o2)-len(ok),'new',sorted((o2-ok)&NEW,key=sum))
print('GREEDY')
for i in range(12):
    best=max((c for c in T if c not in ok),key=lambda c:(len(run({**ext,c:T[c]})[1]&NEW)-len(ok&NEW),len(run({**ext,c:T[c]})[1]),-sum(c)))
    ext[best]=T[best]; U,o=run(ext); print(best,'new',len(o&NEW),'table',len(o),'gained',sorted(o-ok,key=sum)); ok=o
