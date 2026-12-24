import sys,pickle,json,time,os;sys.path.insert(0,'.')
import local,joint
from multiprocessing import Pool
import queue
S='/tmp/claude-0/s/178926247526/scratchpad';A,B,L=pickle.load(open(S+'/two_small.pkl','rb'));m=pickle.load(open(S+'/two_map.pkl','rb'));C=[A,B];W=S+'/w14'
def job(a): z,sp,tl,k=a;return z,k,local.certify(sp,tl,W,heap=1800)
if __name__=='__main__':
    os.makedirs(W,exist_ok=True);J=joint.Joint(A,B);sl=lambda z:C[z[0]].cf[z[1]][2]
    F=json.load(open(S+'/fin_a.json'));ord_=[dict(side=x['side'],small=x['small'],after=0,**{k:x[k] for k in('verdict','cnf_sha','proof_sha','proof_bytes','seconds')}) for x in F];NP=4;done={};run=set();Q=queue.Queue()
    dead={(x['side'],x['small']) for x in ord_};closed=False
    with Pool(NP) as P:
        while True:
            X=J.live(dead);r=J.lp(X,lambda z:1) if X[0] and X[1] else ('inf',0)
            if r[0]=='inf': closed=True;break
            Z=sorted([(x,i) for x in(0,1) for i in X[x] if (x,i) not in run and done.get((x,i),0)<6000 and sl((x,i))<=6],key=lambda z:(done.get(z,0),z!=(0,10),sl(z)))
            while len(run)<NP and Z:
                z=Z.pop(0);tl=min(6000,4*done[z]) if done.get(z) else 100
                if z==(0,10): tl=6000
                done[z]=tl;run.add(z);P.apply_async(job,((z,C[z[0]].spec(z[1],X[z[0]]),tl,len(ord_)),),callback=Q.put,error_callback=lambda e:print('ERR',e,flush=True))
            z,k,q=Q.get();run.discard(z)
            if q['rc']==20 and q['verdict']=='s VERIFIED UNSAT':
                q.pop('rc');ord_.append(dict(side=z[0],small=z[1],after=k,**q));dead.add(z);json.dump(ord_,open(S+'/fin_c.json','w'))
            Y=J.live(dead);print(time.strftime('%H:%M:%S'),z,m[z[0]][z[1]],'slack',sl(z),'tl',done[z],q['verdict'][:20],q['seconds'],'live',[len(x) for x in Y],flush=True)
        P.terminate()
    print('CLOSED' if closed else 'OPEN',len(ord_));print('DONE')
