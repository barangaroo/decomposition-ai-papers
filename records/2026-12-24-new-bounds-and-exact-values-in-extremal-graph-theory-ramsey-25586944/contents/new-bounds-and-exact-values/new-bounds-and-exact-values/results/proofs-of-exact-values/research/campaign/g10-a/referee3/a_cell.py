import sys,json,pickle,time; from ref_u import *
z=json.load(open(GA+'/combo_23_32/roots_840.json')); prior=[tuple(x) for x in z['key'][1]]
U=ubounds(known(prior),24,33)
sub=[(a,b) for a in range(1,24) for b in range(1,33) if (a,b)!=(23,32)]
# which prior cells matter
base=[U[x] for x in sub]; big=[p for p in prior if not((p[0]<=23 and p[1]<=32))]; print('prior cells that are not subcells of 23x32:',big)
V=ubounds(known(prior,drop=big),24,33); print('dropping them changes any bound used:',[V[x] for x in sub]!=base)
need=[p for p in prior if p not in big and [ubounds(known(prior,drop=[p]),24,33)[x] for x in sub]!=base]; print('prior cells whose removal changes U on subcells:',need)
print('U(22,32),U(23,31),U(23,30),U(23,29),U(22,31),U(22,30),U(22,29)',[U[x] for x in((22,32),(23,31),(23,30),(23,29),(22,31),(22,30),(22,29))])
import os; os.chdir(TH); sys.path.insert(0,TH); import chain,local
c0=chain.ledger(); 
for f in os.listdir('imp_23_32'):
    if f.endswith('.json'): r=json.load(open('imp_23_32/'+f)); c0[r['m'],r['n']]=r['ex']
W=chain.bounds(c0); print('their U differs from mine on subcells at',[(x,W[x],U[x]) for x in sub if W[x]!=U[x]])
t=time.time(); c=local.Cell(23,32,76,{k:v for k,v in W.items() if k!=(23,32) and k!=(32,23)}); print('Cell',len(c.ty),{k:len(g) for k,g in c.g.items()},len(c.cf),'%.0fs'%(time.time()-t),flush=True)
ty=[tuple(t[1]) for t in c.ty]; g={(int(k),j):tuple(sorted(ty[int(u)] for u in r)) for k,G in c.g.items() for j,r in enumerate(G)}
cf=[(int(t),[(int(k),int(j)) for k,j in ch],int(s)) for t,ch,s in c.cf]; mem={(int(k),j):[int(u) for u in r] for k,G in c.g.items() for j,r in enumerate(G)}
pickle.dump(dict(ty=ty,cf=cf,mem=mem),open(HERE+'/cell.pkl','wb')); th={(ty[t],tuple(sorted((k,g[k,j]) for k,j in ch))) for t,ch,_ in cf}; assert len(th)==len(cf)
s='23 32 76\n'+'\n'.join(' '.join(str(U[a,b]) if (a,b)!=(23,32) else '0' for b in range(1,33)) for a in range(1,24))
t=time.time(); o=subprocess.run([HERE+'/enum3'],input=s,capture_output=True,text=True,check=True); print(o.stderr,'%.0fs'%(time.time()-t))
T=[];Q=[];F=set()
for l in o.stdout.split('\n'):
    w=l.split()
    if not w: continue
    v=tuple(map(int,w[1:]))
    if w[0]=='T':T.append(v)
    elif w[0]=='Q':Q.append((v[0],tuple(sorted(T[i] for i in v[1:]))))
    elif w[0]=='F':F.add((T[v[0]],tuple(sorted(Q[q] for q in v[1:]))))
assert o.stdout.rstrip().endswith('END')
print('mine',len(F),'theirs',len(th),'missing from theirs',len(F-th),'extra in theirs',len(th-F))
