"""Check 4: CNF hash of all 840 roots (freshly compiled enc.cpp, my live sets), then solver+checker on a sample incl. after>0."""
import sys,json,os,random,hashlib,subprocess,pickle; from ref_u import *; from sv import *
sys.path.insert(0,TH); import local
z=json.load(open(GA+'/combo_23_32/roots_840.json')); U=ubounds(known([tuple(x) for x in z['key'][1]]),23,32); U.pop((23,32))
c=local.Cell(23,32,76,U); Z=pickle.load(open(HERE+'/cell.pkl','rb'))
assert [(int(t),[(int(k),int(j)) for k,j in ch],int(s)) for t,ch,s in c.cf]==Z['cf']; LA={int(k):v for k,v in json.load(open('live_after.json')).items()}
R=z['sat']; enc=lambda s:subprocess.run([HERE+'/enc3'],input=s.encode(),capture_output=True,check=True).stdout
random.seed(3); late=[i for i,r in enumerate(R) if r['after']]; idx=late+random.sample(range(828),188); random.shuffle(idx); good=0
for i in idx:
    s=enc(c.spec(R[i]['config'],LA[R[i]['after']])); g=hashlib.sha256(s).hexdigest()==R[i]['cnf_sha']; good+=g
    if not g: print('HASH DIFFERS',i,flush=True)
print('CNF hashes regenerated',len(idx),'match',good,'late entries included',len(late),flush=True)
run=late+random.sample(range(828),40); ok=ph=0
for n,i in enumerate(run):
    f=W+'r.cnf'; open(f,'wb').write(enc(c.spec(R[i]['config'],LA[R[i]['after']]))); assert sha(f)==R[i]['cnf_sha']; v,h,nb,t=solve(f,900); ok+=v=='s VERIFIED UNSAT'; ph+=h==R[i]['proof_sha']
    print(n,i,R[i]['config'],R[i]['after'],v,h==R[i]['proof_sha'],'%.1f'%t,flush=True); os.remove(f)
print('verified',ok,'of',len(run),'proof hash equal',ph,'DONE')
