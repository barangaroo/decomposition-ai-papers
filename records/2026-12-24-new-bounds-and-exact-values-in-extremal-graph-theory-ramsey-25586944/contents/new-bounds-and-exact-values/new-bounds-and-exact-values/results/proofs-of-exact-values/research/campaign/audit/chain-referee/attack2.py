#!/usr/bin/env python3
"""attack2.py CHAINREPO WORK TMP TEST : one attack on the later parts of chain.py (pins, hash cache, balls, claims), through its real main().
Everything happens on copies in TMP.  Only the ledgers named by the test are loaded, to keep each run short."""
import contextlib,io,json,os,re,shutil,subprocess,sys
REPO,W,TMP,TEST=map(str,sys.argv[1:5]); REPO,W=map(os.path.abspath,(REPO,W)); TMP=os.path.abspath(TMP)+'/'+TEST; SELF=os.path.abspath(__file__)
CH=TMP+'/repo/research/campaign/g8-chain'; CW=TMP+'/work'; P='/research/campaign/'
RUN='''
import sys,json; sys.path.insert(0,%r); import chain as C, adapters as A
only=json.loads(sys.argv[1]); B=dict([(l,b) for b,ls in C.SRC for l in ls]); w=%r
where={k:w+'/'+b.replace('/','_') for k,b in B.items() if k in only['dirs']}
C.checkout=lambda *a:where
cells=set(map(tuple,only['cells'])); keep=lambda L:[i for i in L if (i['m'],i['n']) in cells]
def load(wh):
    out=[]
    for k,f in (('g8-b',A.g8b),('g8-d',A.g8d),('g8-theory',A.g8theory)):
        if k in wh:
            try: out+=f(wh[k])
            except Exception as x: A.defects.append(('adapter',k,str(x)[-150:]))
    return keep(out)
C.load=load; loc=C.local; C.local=lambda:keep(loc()) if only.get('local') else []
C.blockers=lambda *a:{}; C.solve=lambda S,t,cap=0:({c:v for c,v in t.items()},{c:('T',{}) for c in t})   # table logic was refereed before; here: which implications count
sr=C.set_ref
def set_ref(I):
    sr(I); print('IMPLICATIONS',[(i['src'],i['m'],i['n'],i['ub'],'REFEREED' if i['ref'] else 'not refereed') for i in I]); return I
C.set_ref=set_ref
sys.argv=['chain.py','--no-fetch','--work',w,'--out',w]+sys.argv[2:]; sys.exit(C.main())
'''%(CH,CW)
def fresh(*branches):
    shutil.rmtree(TMP,ignore_errors=True); os.makedirs(TMP+'/repo/research/campaign'); os.makedirs(CW); shutil.copytree(REPO+'/research/campaign/g8-chain',CH); os.symlink(REPO+'/research/results',TMP+'/repo/research/results')
    for b in branches: shutil.copytree(W+'/'+b,CW+'/'+b)
def run(only,*a):
    r=subprocess.run([sys.executable,'-B','-c',RUN,json.dumps(only),*a],capture_output=True,text=True)
    keep=[l for l in (r.stdout+r.stderr[-600:]).splitlines() if re.search(r'IMPLIC|CNF hashes|DEFECTS|^  \(|pinned|not refereed at|PROVISIONAL|^(strict|all)|Error',l)]
    print('\n'.join('    '+l[:230] for l in keep if 'types_1[89]' not in l)); return r
def edit(p,f): s=open(p).read(); u=f(s); assert u!=s,'edit had no effect'; open(p,'w').write(u)
CA=TMP+'/cache'
if TEST=='encoder_dep':
    fresh(); o=dict(dirs=[],cells=[(21,21)],local=1); print('warm cache'); run(o,'--hashes','all','--cache',CA)
    fn=re.search(r'from encode_type import (.*)',open(CH+'/encode_loc.py').read()).group(1); print('  encode_loc.py imports from encode_type:',fn)
    edit(CH+'/encode_type.py',lambda s:s.replace('def lex','def lex',1) if False else re.sub(r'(def write|def parse)',r'raise SystemExit("this encoder no longer works")\n\1',s,count=1))
    print('encode_type.py broken on purpose, same cache'); run(o,'--hashes','all','--cache',CA); print('same, without cache'); run(o,'--hashes','all')
if TEST=='theory_row':
    fresh('claude_exact-g8-theory'); f=CW+'/claude_exact-g8-theory'+P+'g8-theory/implications.jsonl'; L=[json.loads(l) for l in open(f)]
    i=min((k for k,r in enumerate(L) if len(r['profiles'])>=2 and all('rows' not in x for x in r['profiles'])),key=lambda k:(L[k]['m']+L[k]['n'],len(L[k]['profiles']))); r=L[i]; o=dict(dirs=['g8-theory'],cells=[(r['m'],r['n'])])
    print('line',i+1,'cell',r['m'],r['n'],'profiles',len(r['profiles'])); run(o,'--hashes','all','--cache',CA)
    q=r['profiles']; q[0]['profile'],q[1]['profile']=q[1]['profile'],q[0]['profile']; open(f,'w').write('\n'.join(json.dumps(x) for x in L)+'\n')
    print('hashes of two profiles exchanged, same cache'); run(o,'--hashes','all','--cache',CA); print('without cache'); run(o,'--hashes','all')
if TEST=='pin_noreferee':
    fresh('claude_exact-g8-d'); o=dict(dirs=['g8-d'],cells=[(18,18)]); print('before'); run(o); print('--pin without --by'); run(o,'--pin','g8-d types','--cell','18,18'); print('after'); run(o); print('    last pin line:',open(CH+'/refereed.csv').read().splitlines()[-1][:200])
if TEST=='altered_after_pin':
    fresh('claude_exact-g8-d'); o=dict(dirs=['g8-d'],cells=[(17,18)]); print('before'); run(o); f=CW+'/claude_exact-g8-d'+P+'g8-d/types_17_18_53.csv'
    edit(f,lambda s:s+'\n'); print('one empty line added'); run(o)
if TEST=='unclaimed_file':
    fresh('claude_exact-g8-b'); d=CW+'/claude_exact-g8-b'+P+'g8-b/'; sys.path.insert(0,CH); import adapters as A
    hd=open(d+'types_15_18_49.csv').readline(); 
    with open(d+'types_18_23_64.csv','w') as g:
        g.write(hd)
        for t in A.multisets(23,64,2,18): x=dict(type='"'+','.join('%dx%d'%p for p in t)+'"',cnf_sha=os.urandom(32).hex(),proof_sha=os.urandom(32).hex(),verdict=A.OK); g.write(','.join(x.get(h,'0') for h in hd.strip().split(','))+'\n')
    run(dict(dirs=['g8-b'],cells=[(18,23)]))
if TEST=='balls':
    fresh(); sys.path.insert(0,CH); import adapters as A
    p=CH+'/pairs/pairs_21_22_69.csv'; R=A.rows(p); t=R[0]['type']; D,Q=t.split('|'); print('pair',t,'rows in file',len(R)); hd=open(p).readline()
    edit(p,lambda s:'\n'.join(s.split('\n')[:1]+[l for l in s.split('\n')[1:] if t not in l])); o=dict(dirs=[],cells=[(21,22)],local=1)
    sys.path.insert(0,CH+'/ball'); import ball; dd,rr=ball.parse(D),ball.parse(Q); roots={r:len(ball.types(dd,rr,r)[0]) for r in ['%s%dd2'%(s,x) for s,Z in(('r',rr),('c',dd)) for x in sorted(set(Z))]}; root=min(roots,key=roots.get); N=roots[root]; print('root',root,'balls',N)
    def put(idx,rt=root):
        with open(p.replace('pairs_21','balls_21'),'w') as g:
            g.write('type,cnf_sha,proof_sha,verdict\n')
            for k in idx: g.write('"%s|%s|%s|%d|x",%s,%s,%s\n'%(D,Q,rt,k,os.urandom(32).hex(),os.urandom(32).hex(),A.OK))
    import chain as C
    def state(nm):
        A.defects.clear(); L=[i for i in A.pairs(p,'g8-chain',True,A.LOC)]; C.fsha.cache_clear(); C.set_ref(L); print('    %-44s pair covered: %-5s refereed: %s defects: %d'%(nm,(A.parse(D),A.parse(Q)) in L[0]['pairs'],L[0]['ref'],len(A.defects)))
    put(range(N)); state('all balls, invented hashes'); r=run(o,'--hashes','all')
    put(range(N-1)); state('last ball missing'); put([0]*N); state('one ball repeated N times'); put(list(range(N))+[N]); state('one index too many')
    if N>1: put([k for k in range(N) if k]+[N]); state('first ball replaced by index N')
if TEST=='no_regen':
    sys.path.insert(0,REPO+'/research/campaign/g8-chain'); import chain as C, adapters as A; B=dict([(l,b) for b,ls in C.SRC for l in ls]); w={k:W+'/'+b.replace('/','_') for k,b in B.items() if os.path.isdir(W+'/'+b.replace('/','_')+P+k)}; A.g8hard=lambda r:[]
    I=C.set_ref(C.load(w)+C.local()); S={}
    for i in I: S.setdefault((i['src'],i['ref']),[0,0]); S[i['src'],i['ref']][0]+=i['n_cnf']; S[i['src'],i['ref']][1]+=len(i['regen'])
    for k,v in sorted(S.items()): print('    %-36s refereed=%-5s CNF records %6d, regenerated by --hashes all %6d%s'%(*k,*v,'   <== GAP' if v[0]>v[1] else ''))
shutil.rmtree(TMP,ignore_errors=True)
