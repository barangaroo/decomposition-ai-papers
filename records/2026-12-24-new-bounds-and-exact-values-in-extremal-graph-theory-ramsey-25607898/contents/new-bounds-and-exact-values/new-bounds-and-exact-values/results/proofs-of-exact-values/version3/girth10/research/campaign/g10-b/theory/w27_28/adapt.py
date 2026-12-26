"""adaptive one-sided finish of (27,28)@77. adapt.py T S START.json OUT.json : START/OUT = {"sat":[...]} in final file order; every new entry has after = number of
entries whose live set its CNF used (always a prefix). EXTRA.json (list of entries with after <= len at arrival) is appended when it appears.  Order and planning need no trust."""
import sys,json,pickle,collections,time,os,subprocess; T,S,START,OUT=sys.argv[1:5]; sys.path.insert(0,T); import local
from multiprocessing import Pool
A=pickle.load(open(S+'/an28.pkl','rb'))[1][0];ty=lambda i:''.join(map(str,A.ty[A.cf[i][0]][1]));sl=lambda i:A.cf[i][2];W=S+'/gwA';os.makedirs(W,exist_ok=True)
BASE={'2223':3,'2233':6,'2333':9,'34':.6,'33':.25,'44':.3}
def job(a): return a[0],a[1],local.certify(a[2],a[3],W,heap=2000)
inf=lambda M:not M or A.lp(M,lambda i:1)[0]=='inf'
def plan(d,assume,hard,t_end):
    """cheap set of live roots that makes the LP infeasible, given that 'assume' die elsewhere"""
    cost=lambda i:hard.get(i,(5 if sl(i)==0 else 120*1.6**(sl(i)-1))*BASE.get(ty(i),1));D=set(d)|assume;L=A.live(D);P=[];mem={i:{u for q in A.cf[i][1] for u in A.members(q)} for i in L}
    while not inf(L):
        n=collections.defaultdict(list);[n[ty(i)].append(i) for i in L];g=collections.defaultdict(list)
        for i in L:
            for q in set(A.cf[i][1]): g[ty(i),q].append(i)
        hit=collections.Counter(u for i in L for u in mem[i]);hq=collections.Counter(q for i in L for q in set(A.cf[i][1]))
        C=[(hit[A.cf[I[0]][0]]/sum(map(cost,I)),I) for I in n.values()]+[(hq[k[1]]/sum(map(cost,I)),I) for k,I in g.items() if len(I)<len(n[k[0]])]
        best=None
        for _,I in sorted(C,key=lambda c:-c[0])[:6 if time.time()<t_end else 1]:
            M=A.live(D|set(I));x=(len(L)-len(M))/sum(map(cost,I))
            if best is None or x>best[0]: best=(x,I,M)
        P+=best[1];D|=set(best[1]);L=best[2]
    for i in sorted(P,key=lambda i:-cost(i)):
        if time.time()>t_end: break
        Z=[j for j in P if j!=i]
        if inf(A.live(set(d)|assume|set(Z))): P=Z
    return sorted(P,key=cost)
def pjob(a): return plan(*a)
if __name__=='__main__':
    t0=time.time();log=lambda *a:print(time.strftime('%H:%M:%S'),*a,flush=True);sat=json.load(open(START))['sat'];dead={r['config'] for r in sat};L=A.live(dead);LS=set(L)
    TL0=int(os.environ.get('TL0','90'));REPLAN=os.environ.get('REPLAN','1')=='1';GD={70884,70595,70619,70535,70559,70561,70568,70596,70626,70650,70652,70782};EX=S+'/extra28.json';hard={};N=[i for i in json.load(open(S+'/need_now3.json'))];run={};tl={};last=0;pl=None;taken=0;n0=len(sat)
    log('start',n0,'live',len(L),'todo',len(N))
    with Pool(4) as P,Pool(1) as Q:
        while True:
            ch=False
            for i in [i for i in run if run[i].ready()]:
                _,k,q=run.pop(i).get()
                if q['rc']==10: log('SAT!',i);sys.exit()
                if q['rc']==20 and q['verdict']=='s VERIFIED UNSAT':
                    q.pop('rc');sat.append(dict(side=0,config=i,after=k,**q));dead.add(i);ch=True
                else: hard[i]=3*tl[i];log('timeout',ty(i),'slack',sl(i),i,tl[i])
            if os.path.exists(EX):
                E=json.load(open(EX))
                for r in E:
                    if r['config'] not in dead: assert r['after']<=len(sat) and r['verdict']=='s VERIFIED UNSAT';sat.append(r);dead.add(r['config']);ch=True;log('g10-d entry',r['config'])
            if ch:
                L=A.live(dead);LS=set(L);json.dump({'sat':sat},open(OUT+'.tmp','w'));os.replace(OUT+'.tmp',OUT)
                if len(sat)-last>=10: last=len(sat);log('refuted',len(sat),'live',len(L),'todo',sum(i in LS for i in N));
                if inf(L): log('LP INFEASIBLE with',len(sat),'entries, live',len(L));P.terminate();Q.terminate();break
            if REPLAN and pl is None and len(sat)-taken>=25: taken=len(sat);pl=Q.apply_async(pjob,((set(dead),GD-dead,dict(hard),time.time()+90),))
            if pl is not None and pl.ready(): N=pl.get();pl=None;log('new plan:',len(N),dict(collections.Counter((ty(i),sl(i)) for i in N)))
            zero=[i for i in L if sl(i)==0 and i not in run and i not in hard and ty(i) not in('2333','2233')]
            todo=zero+[i for i in N if i in LS and i not in run and sl(i)>0 or i in N and i in hard and i in LS and i not in run]
            todo.sort(key=lambda i:hard.get(i,0)>0)
            while todo and len(run)<4:
                i=todo.pop(0);tl[i]=min(1800,int(hard[i])) if i in hard else TL0;run[i]=P.apply_async(job,((i,len(sat),A.spec(i,L),tl[i]),))
            if not run and pl is None:
                if not (GD-dead) and REPLAN: taken=0
                elif not todo: log('only g10-d roots left');[time.sleep(1) for _ in range(30)]
            time.sleep(.1)
