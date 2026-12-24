"""Independent audit of the project's dependency ledgers (own arithmetic, own parser)."""
import csv,re,os,sys
from cells import R
from bounds import Table
P=R+'/bipartite-girth10-rect/'
rd=lambda f:list(csv.DictReader(open(f)))
V={}
for f in ('certified_upper.csv','certify/aux_certified.csv'):
    for r in rd(P+f):
        assert r['cake_lpr_verdict'].strip()=='s VERIFIED UNSAT',r
        k=(int(r['m']),int(r['n'])); assert k not in V; V[k]=int(r['ex'])
print('girth-10 verified cells',len(V))
# deletions (a rows,b cols, number of guaranteed tree edges)
D=dict(rowmin=(1,0,0),colmin=(0,1,0),edgesum=(1,1,1),rowpair=(2,0,0),colpair=(0,2,0),rcr=(2,1,2),crc=(1,2,2),p4=(2,2,3),star31=(3,1,3),star13=(1,3,3),
  p5r=(3,2,4),p5c=(2,3,4),chairr=(2,3,4),chairc=(3,2,4),star14=(1,4,4),star41=(4,1,4))
bad=n=nd=0; dep={k:set() for k in V}; loose=0
for r in rd(P+'certify/degree_bounds.csv'):
    m,nn,E=int(r['m']),int(r['n']),int(r['E'])
    if E!=V[m,nn]+1: print('E mismatch',r); bad+=1
    args={a.split('=')[0].strip('-'):int(a.split('=')[1]) for a in r['encode_args'].split() if '=' in a}
    src={}
    for t in r['derived_from'].split():
        g=re.fullmatch(r'(\w+):ex\((\d+);(\d+)\)<=(\d+)(?:\{mindeg-deletion:ex\((\d+);(\d+)\)<=(\d+)\})?',t)
        if not g: print('UNPARSED',m,nn,t); bad+=1; continue
        src[g[1]]=g.groups()[1:]
    if set(args)!=set(src): print('args/sources differ',m,nn,set(args)^set(src)); bad+=1
    for k,s in src.items():
        a,b,u=map(int,s[:3]); n+=1; da,db,te=D[k]
        if tuple(sorted((a,b)))!=tuple(sorted((m-da,nn-db))): print('WRONG CELL',m,nn,k,s); bad+=1
        if s[3]:
            c,d,v=map(int,s[3:]); nd+=1; key=tuple(sorted((c,d)))
            if V.get(key,10**9)>v: print('NOT VERIFIED',m,nn,k,s); bad+=1
            A,Bq=sorted((a,b)); opts=[]
            if key==tuple(sorted((A-1,Bq))): opts.append(A*v//(A-1))
            if key==tuple(sorted((A,Bq-1))): opts.append(Bq*v//(Bq-1))
            if not opts or min(opts)>u: print('BAD DELETION',m,nn,k,s,opts); bad+=1
        else:
            key=tuple(sorted((a,b)))
            if V.get(key,10**9)>u: print('NOT VERIFIED',m,nn,k,s); bad+=1
        dep[m,nn].add(key)
        if sum(key)>=m+nn: print('NOT WELL FOUNDED',m,nn,key); bad+=1
        if args.get(k,0)>E+te-u: print('BOUND TOO STRONG',m,nn,k,args[k],E+te-u); bad+=1
print('girth-10 cited bounds',n,'of which via one min-degree deletion',nd,'errors',bad)
txt=open(P+'certify/deps.csv').read()+open(P+'certify/degree_bounds.csv').read()
print('mentions of McKay/exact_table/E(N) in deps:',len(re.findall(r'(?i)mckay|afzaly|exact_table|E\(N\)|list',txt)))
seen=set(); st=[k for k in V]
# deps.csv agrees with degree_bounds.csv
for r in rd(P+'certify/deps.csv'):
    k=(int(r['m']),int(r['n'])); c={tuple(sorted(map(int,x))) for x in re.findall(r'ex\((\d+),(\d+)\)',r['dependencies'])}
    if not dep[k]<=c or any(x not in V for x in c if x in dep[k]): print('deps.csv differs',k,c^dep[k])
# girth 8 ledger
bad=n=0; W={}
rows=[r for r in rd(R+'/sat-certification/certified_cells.csv')]
for r in rows: 
    W[r['fam'],int(r['m']),int(r['n'])]=int(r['value'])
    if r['check'].strip()!='s VERIFIED UNSAT' or int(r['unsat_at'])!=int(r['value'])+1: print('row',r); bad+=1
val=lambda f,a,b: W.get((f,min(a,b),max(a,b)))
for r in rows:
    f,m,nn,E=r['fam'],int(r['m']),int(r['n']),int(r['unsat_at'])
    for d,c,k in((r['rowdeg'],r['dep_rows'],(m-1,nn)),(r['coldeg'],r['dep_cols'],(m,nn-1))):
        if int(d or 0)>0:
            n+=1; v=val(f,*k)
            if c=='' or v!=int(c) or int(d)>E-v: print('BAD',f,m,nn,d,c,v); bad+=1
print('girth-8/C4 ledger cited bounds',n,'errors',bad)
# compare every ledger value with our own table
for fam,X in(('g10',V),('g8',{k[1:]:v for k,v in W.items() if k[0]=='46'})):
    T=Table(fam)
    for r in rd(f'cert_{fam}.csv'):
        if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
    print(fam,'ledger cells',len(X),'re-proved by us',sum(T.U(*k)<=v for k,v in X.items()),'ours below ledger (would be a contradiction)',[k for k,v in X.items() if T.U(*k)<v],'not yet',sorted((k for k,v in X.items() if T.U(*k)>v),key=sum))
