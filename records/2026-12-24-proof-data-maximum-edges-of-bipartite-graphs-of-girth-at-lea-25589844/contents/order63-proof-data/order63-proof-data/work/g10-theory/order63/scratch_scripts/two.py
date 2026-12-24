import sys,pickle,json,time;sys.path.insert(0,'.')
import numpy as np
from collections import Counter
import chain,wide,local,joint
S='/tmp/claude-0/s/178926247526/scratchpad'
led,cert,own=wide.load('order63/out',json.load(open('order63/assumed.json')));U=chain.bounds(cert,63,62);U[31,32]=U[32,31]=91;t0=time.time()
A,L0=pickle.load(open(S+'/c3132.pkl','rb'));P=json.load(open('order63/out/31_32_91.partial'))['sat'];d={x['config'] for x in P};LA=A.live(d);print('A live',len(LA))
o=local.Cell.configs;local.Cell.configs=lambda s:None
B=local.Cell(32,31,91,U,lim_cols=8e6);print('B row types',len(B.ty),'column types',{k:len(g) for k,g in B.g.items()},round(time.time()-t0),flush=True)
J=joint.Joint(A,B);pr={J.pr[0][i] for i in LA};print('projections',len(pr),None in pr)
keep={}
for k,j in pr-{None}: keep.setdefault(k,[]).append(j)
B.g={k:B.g[k][sorted(v)] for k,v in keep.items()};local.Cell.configs=o;B.configs();print('B configs',len(B.cf),round(time.time()-t0),flush=True)
J=joint.Joint(A,B);L=J.live({(0,i) for i in d});print('two-sided live',[len(x) for x in L]);r=J.lp(L,lambda z:1+J.c[z[0]].cf[z[1]][2]);print('LP',r[0])
nm=lambda C,t:''.join(map(str,C.ty[t][1]))
for i in L[1]: print(i,B.ty[B.cf[i][0]][1],'slack',B.cf[i][2],[f"{k}:"+'/'.join(nm(B,u) for u in B.members((k,j))) for k,j in B.cf[i][1]])
print([i for i in L[0]]);pickle.dump((A,B,L),open(S+'/two.pkl','wb'))
