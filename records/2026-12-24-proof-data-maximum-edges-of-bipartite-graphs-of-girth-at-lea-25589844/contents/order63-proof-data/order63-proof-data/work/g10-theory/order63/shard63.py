"""(31,32)@91, one-sided, rows as roots: solve given roots under the hypothesis that all roots of BASE.json are dead.
shard63.py run BASE.json ROOTS.json TL RESULT.json [procs]      (needs G10WORK; run from research/campaign/g10-theory; about 3 minutes start-up)
BASE.json: {"sat": [{side,config,..}], "pending": [configs]}: 'pending' roots are listed last and are NOT refuted yet. Entries get after = len(BASE.sat), so they count only once every pending root is refuted
and stands inside that prefix. The live set depends only on the SET of dead roots, not on their order."""
import sys,json,os,hashlib,time;sys.path.insert(0,'.')
import chain,wide,local
from multiprocessing import Pool
H=lambda L:hashlib.sha256(json.dumps(L).encode()).hexdigest()
W=os.environ.get('G10WORK','/tmp')
def cell():
    led,cert,own=wide.load('order63/out',json.load(open('order63/assumed.json')));U=chain.bounds(cert,63,62);U[31,32]=U[32,31]=91;return local.Cell(31,32,91,U)
def job(a): return a[0],local.certify(a[1],a[2],W,heap=1800)
if __name__=='__main__':
    B=json.load(open(sys.argv[2]));c=cell();assert len(c.cf)==219648;k=len(B['sat']);L=c.live({x['config'] for x in B['sat']});print('after',k,'pending',B['pending'],'live',len(L),H(L)[:16],flush=True)
    if 'live' in B: assert B['live']==H(L),'different live set'
    if sys.argv[1]=='prep':
        ty=lambda i:c.ty[c.cf[i][0]][1];R=sorted((i for i in L if len(ty(i))!=3),key=lambda i:c.cf[i][2]);print([(i,ty(i),c.cf[i][2]) for i in R],'lp without them',c.lp(c.live({x['config'] for x in B['sat']}|set(R)),lambda i:1)[0])
        B['live']=H(L);json.dump(B,open(sys.argv[2],'w'));json.dump(R,open(sys.argv[3],'w'));sys.exit()
    R=json.load(open(sys.argv[3]));S=set(L);out=[]
    with Pool(int(sys.argv[6]) if len(sys.argv)>6 else 4) as P:
        for i,q in P.imap_unordered(job,[(i,c.spec(i,L),int(sys.argv[4])) for i in R if i in S]):
            print(time.strftime('%H:%M:%S'),i,q['rc'],q['verdict'],q['seconds'],flush=True)
            if q['rc']==20 and q['verdict']=='s VERIFIED UNSAT': q.pop('rc');out.append(dict(side=0,config=i,after=k,**q));json.dump(dict(after=k,pending=B['pending'],live=H(L),sat=out),open(sys.argv[5],'w'))
    print('DONE',len(out),'of',len(R))
