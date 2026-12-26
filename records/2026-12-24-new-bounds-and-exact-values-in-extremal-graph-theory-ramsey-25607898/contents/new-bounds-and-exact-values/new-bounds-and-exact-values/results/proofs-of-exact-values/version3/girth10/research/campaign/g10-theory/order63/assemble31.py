"""Write out/31_32_e91.json: assemble31.py STEPS.json [SPLIT.json]     STEPS = stage-2 entries [{side,small,after,...}] of fin3.py (rows side only); SPLIT = record of the case split of 208147.
Stage 1 ('sat'): one-sided refutations, 'after' counts inside stage 1. Stage 2 ('sat2'): two-sided; every CNF uses the two-sided live set after all of stage 1 and the first 'after' entries of stage 2.
Final: two-sided LP certificate over the full lists (rows 31x32: 219648, columns 32x31: 461178 configurations)."""
import sys,json;sys.path.insert(0,'.')
import chain,wide,local,joint,hashlib,split
AS=json.load(open('order63/assumed.json'));led,cert,own=wide.load('order63/out',AS);own=[x for x in own if x[:2]!=[31,32]];cert.pop((31,32),None);U=chain.bounds(cert,63,62);U[31,32]=U[32,31]=91
A=local.Cell(31,32,91,U);B=local.Cell(32,31,91,U,lim_cols=8e6,lim_cfg=6e6);print(len(A.cf),len(B.cf),flush=True);J=joint.Joint(A,B)
P=json.load(open('order63/state_31_32.json'))['sat'];assert all(x['after']<=k for k,x in enumerate(P));d={(0,x['config']) for x in P};m=J.live(d);print('stage 1',len(P),'live one-sided',len(A.live({i for _,i in d})),'two-sided',[len(x) for x in m])
S=[]
for x in json.load(open(sys.argv[1])): assert x['side']==0;S.append(dict(side=0,config=m[0][x['small']],**{k:v for k,v in x.items() if k not in('side','small')}))
if len(sys.argv)>2: r=json.load(open(sys.argv[2]));r.pop('rc',None);S.append(dict(side=0,config=208147,after=3,**{k:v for k,v in r.items() if k not in('side','config','after')}))
h=lambda s:hashlib.sha256(local.encode(s)).hexdigest()
for k,x in enumerate(S):
    L=J.live(d|{(0,y['config']) for y in S[:x['after']]});sp=A.spec(x['config'],L[0]);assert x['after']<=k and x['config'] in L[0] and h(sp)==x['cnf_sha'],x['config']
    if 'leaves' in x: assert split.check(x,sp)
    print('stage 2',x['config'],'hash equal','leaves %d'%len(x['leaves']) if 'leaves' in x else '',flush=True)
L=J.live(d|{(0,y['config']) for y in S});r=J.lp(L,lambda z:1);print('final live',[len(x) for x in L],r[0])
pr=sorted([a,b] for a,b in cert if a+b<=63 and (a,b) not in led)
if r[0]=='inf': json.dump(dict(m=31,n=32,ex=90,e=91,mode='two-stage',side=0,configs=[len(A.cf),len(B.cf)],sat=P,sat2=S,farkas=r[1],final_live=[len(x) for x in L],prior=pr,assumed=AS,inputs=own,complete=True),open('order63/out/31_32_e91.json','w'));print('WRITTEN')
