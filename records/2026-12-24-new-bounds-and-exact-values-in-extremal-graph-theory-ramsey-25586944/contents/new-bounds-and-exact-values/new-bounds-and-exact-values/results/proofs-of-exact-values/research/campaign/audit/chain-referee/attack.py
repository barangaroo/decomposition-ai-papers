#!/usr/bin/env python3
"""attack.py CHAINDIR WORK TMP : try to make g8-chain/chain.py accept something false (default options, as the README runs it)."""
import csv,os,re,shutil,sys
CH,W,TMP=map(os.path.abspath,sys.argv[1:4]); sys.path.insert(0,CH)
import chain as C, adapters as A
T={A.key(int(r["m"]),int(r["n"])):int(r["ex"]) for r in csv.DictReader(open(C.REPO+"/"+C.RES[0]+"/exact_table.csv"))}; L=C.lower(T)
B=dict([(l,b) for b,ls in C.SRC for l in ls]); P='research/campaign/'
def run(edit=None,only=None):
    shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(W,TMP); 
    if edit: edit(TMP)
    A.defects.clear(); A.progress.clear()
    where={k:TMP+'/'+b.replace('/','_') for k,b in B.items() if os.path.isdir(TMP+'/'+b.replace('/','_')+'/'+P+k)}
    imps=C.load(where); S=[i for i in imps if i['ref']]; V,_=C.solve(S,T)
    bad=[c for c in V if V[c]<L.get(c,0)]
    return list(A.defects)+[('below graph',c) for c in bad],V,imps
d0,V0,I0=run(); print('baseline: defects',len(d0),'strict proved',sum(V0[c]==T[c] for c in T))
def show(name,edit):
    d,V,_=run(edit); print('%-66s %s'%(name,'DETECTED '+str(d[0])[:90] if d else 'NOT DETECTED; strict proved %d'%sum(V[c]==T[c] for c in T)),flush=True)
def sub(path,f):
    def e(t): p=t+'/'+path; s=open(p).read(); u=f(s); assert u!=s; open(p,'w').write(u)
    return e
g8b='claude_exact-g8-b/'+P+'g8-b/'; g8d='claude_exact-g8-d/'+P+'g8-d/'
hx=re.compile('[0-9a-f]{64}')
def onehash(s):   # every CNF hash of the file replaced by the first one
    h=hx.search(s).group(0); return '\n'.join(hx.sub(h,l,count=1) for l in s.split('\n'))
show('A1 all CNF hashes of (15,18) replaced by one other hash',sub(g8b+'types_15_18_49.csv',onehash))
show('A2 all hashes of (15,18) replaced by random hex',sub(g8b+'types_15_18_49.csv',lambda s:hx.sub(lambda m:os.urandom(32).hex(),s)))
show('A3 proof hash = sha256 of the empty file',sub(g8b+'types_15_18_49.csv',lambda s:'\n'.join(re.sub(r'(,[0-9a-f]{64},)[0-9a-f]{64}',r'\1e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',l) for l in s.split('\n'))))
def forged(m,n,e):   # a new, complete-looking type file in a refereed ledger's folder, never mentioned in certified.csv
    def ed(t):
        lo=e-V0[A.key(m,n-1)]
        with open(t+'/'+g8b+'types_%d_%d_%d.csv'%(m,n,e),'w') as f:
            f.write(open(t+'/'+g8b+'types_15_18_49.csv').readline())
            hd=open(t+'/'+g8b+'types_15_18_49.csv').readline().strip().split(',')
            for ty in A.multisets(n,e,lo,m):
                r=dict(type='"'+','.join('%dx%d'%p for p in ty)+'"',cnf_sha=os.urandom(32).hex(),proof_sha=os.urandom(32).hex(),verdict=A.OK); f.write(','.join(r.get(h,'0') for h in hd)+'\n')
    return ed
show('A4 forged type file for the open cell (18,23)<=63 dropped into g8-b',forged(18,23,64))
show('A5 the same for a FALSE bound (18,23)<=62',forged(18,23,63))
show('A6 (17,18) types: rows copied under a wrong rowmin (file says nothing)',sub(g8d+'types_17_18_53.csv',lambda s:s.replace('VERIFIED UNSAT','VERIFIED UNSAT ',1)))
# circularity and wrong direction
def imp(*a,**k):
    try: V,_=C.solve([i for i in I0 if i['ref']]+[A.imp(*a,**k)],T); return 'accepted' if V!=V0 else 'ignored'
    except C.Circular as x: return 'refused: '+str(x)
print('C1 same-order input            ',imp(18,23,63,[((19,22),64)],'x',True,1))
print('C2 larger input                ',imp(18,23,63,[((18,24),65)],'x',True,1))
print('C3 unproved input              ',imp(18,23,63,[((17,23),61)],'x',True,1))
# rows produced after their referee's report: g8-e (19,22) had 0 of 1267 cases then
for drop in ([(19,22)],[(19,22),(17,25)]):
    S=[i for i in I0 if i['ref'] and not(i['src']=='g8-e' and (i['m'],i['n']) in drop)]; V,_=C.solve(S,T); q=[c for c in T if V0[c]==T[c]!=V[c]]
    print('strict without g8-e',drop,':',sum(V[c]==T[c] for c in T),'cells; lost',q)
print("implications in 'all' that are not refereed:",{s:sum(1 for i in I0 if i['src']==s and not i['ref']) for s in {i['src'] for i in I0 if not i['ref']}})
