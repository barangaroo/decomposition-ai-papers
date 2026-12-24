# my re-proof: rebuild every refuted configuration's CNF, compare the hash, prove it again and have cake_lpr check the proof
import sys,time,os
sys.path.insert(0,os.getcwd()); import referee_check as R, local
I,K=map(int,os.environ.get('SHARD','0/1').split('/'))      # SHARD=i/k: every k-th refutation, for parallel runs
for c in sys.argv[1:]:
    j,U,L=R.load(f'cells/{c}.json'); t=time.time(); n=ok=0; bad=[]
    for i,((_,_,V),live,x) in enumerate(R.replay_specs(j,U,L)):
        if i%K!=I: continue
        q=local.certify(V.spec(x['config'],live),600,R.WORK,f'mine{os.getpid()}',1500); n+=1
        good=q['verdict']=='s VERIFIED UNSAT' and q['rc']==20 and q['cnf_sha']==x['cnf_sha']; ok+=good
        if not good: bad.append((x['config'],q['verdict'],q['rc'],q['cnf_sha']==x['cnf_sha']))
        if n%40==0: print(c,n,ok,round(time.time()-t),flush=True)
    print('DONE',c,'refuted configs',n,'re-proved with equal CNF hash',ok,'bad',bad[:5],round(time.time()-t),'s',flush=True)
