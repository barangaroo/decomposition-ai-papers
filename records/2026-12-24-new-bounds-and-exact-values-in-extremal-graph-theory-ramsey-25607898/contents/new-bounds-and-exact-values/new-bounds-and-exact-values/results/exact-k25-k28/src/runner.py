# on-the-fly cube runner: generate cube CNF, solve with CaDiCaL (LRAT), check with cake_lpr, record, delete CNF.
import sys, subprocess, hashlib, os, time, gzip, shutil, networkx as nx
import cubegen
if os.environ.get('USE4'): cubegen.USE4.add(sys.argv[1])
ROOTSH='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
T='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools'
c=sys.argv[1]; a=int(sys.argv[2]); b=int(sys.argv[3]); res=sys.argv[4]; work=sys.argv[5]
os.makedirs(work,exist_ok=True)
P=cubecase=cubegen.case_params(c)
gs=subprocess.run([cubegen.GENG,'-q']+P['geng'],capture_output=True,text=True).stdout.split()
keep=[(s,G) for s in gs for G in [nx.from_graph6_bytes(s.encode())] if P['filt']([d for _,d in G.degree()])]
done=set()
if os.path.exists(res):
    done={l.split()[0] for l in open(res)}
e,D=cubegen.base(c); body=('\n'.join(' '.join(map(str,cl))+' 0' for cl in e.cls)+'\n').encode()
IDX=[int(t) for t in os.environ['IDX'].split(',')] if os.environ.get('IDX') else range(a,min(b,len(keep)))
for k in IDX:
    name='c%s_%04d'%(c,k)
    if name in done: continue
    if os.environ.get('CLAIM'):
        try: os.close(os.open(os.path.join(work,name+'.claim'),os.O_CREAT|os.O_EXCL))
        except FileExistsError: continue
    s,G=keep[k]
    Es={(min(x,y),max(x,y)) for x,y in G.edges()}
    units=[(-e.x(i+1,j+1) if (i,j) in Es else e.x(i+1,j+1)) for i in range(D) for j in range(i+1,D)]
    data=('c cube case %s H=%s\np cnf %d %d\n'%(c,s,e.pool.top,len(e.cls)+len(units))).encode()+body+''.join('%d 0\n'%u for u in units).encode()
    cnf=os.path.join(work,name+'.cnf'); prf=os.path.join(work,name+'.lrat')
    open(cnf,'wb').write(data); csha=hashlib.sha256(data).hexdigest()[:16]
    t0=time.time()
    out=subprocess.run(['timeout',os.environ.get('TL','600'),'nice','-n',os.environ.get('NICE','10'),T+'/cadical/build/cadical','-q','--lrat','--binary=false',cnf,prf],capture_output=True,text=True).stdout
    t1=time.time()
    st=[l for l in out.splitlines() if l.startswith('s ')]
    st=st[0] if st else 's ?'
    if st=='s UNSATISFIABLE':
        chk=subprocess.run([ROOTSH+'/src/cake.sh',cnf,prf],capture_output=True,text=True).stdout.strip().replace('\n',' ')
        psz=os.path.getsize(prf)
        with open(prf,'rb') as fi, gzip.open(prf+'.gz','wb',compresslevel=1) as fo: shutil.copyfileobj(fi,fo)
        psha=hashlib.sha256(open(prf,'rb').read()).hexdigest()[:16]; os.remove(prf)
    else:
        chk='-'; psz=0; psha='-'
        if 'SATISFIABLE' in st: os.rename(cnf,cnf+'.SAT'); open(res+'.SAT','a').write(name+'\n'+out)
    if os.path.exists(prf): os.remove(prf)
    if os.path.exists(cnf): os.remove(cnf)
    with open(res,'a') as f:
        f.write('%s %s | %s | H=%s solve_s=%.2f proof_bytes=%d proof_sha256_16=%s cnf_sha256_16=%s\n'%(name,st,chk,s,t1-t0,psz,psha,csha))
print('done',c,a,b)
