import math,struct,torch as T
from torch import nn
def _cl(gs,r):
 I=T.eye(r);q,s=[I],{tuple(I.round().int().flatten().tolist())}
 for a in q:
  for g in gs:
   b=a@g;k=tuple(b.round().int().flatten().tolist())
   if k not in s:s.add(k);q.append(b)
 return q
def reconstruct(g,device="cpu"):
 r,af,gk,p=struct.unpack_from("<4B",g,0)
 if gk==0:
  n=p;th=2*math.pi*T.arange(n)/n;c,s=th.cos(),th.sin()
  R=T.stack([T.stack([c,-s],-1),T.stack([s,c],-1)],-2)
  if af&2:R=T.cat([R,T.diag(T.tensor([1.,-1.])).unsqueeze(0)@R],0)
 else:
  ng=p;o=4;gs=[]
  for _ in range(ng):
   v=T.tensor([int(b)-1 for b in g[o:o+r*r]],dtype=T.float32).view(r,r);o+=r*r;gs.append(v)
  ms=_cl(gs,r)
  if af&4:
   jj=T.arange(4);v0=1-2*(jj//2);v1=1-2*(jj%2);V=T.stack([v0,v1,v0*v1]).float();vs=[tuple(V[:,i].int().tolist()) for i in range(4)]
   ms.sort(key=lambda M:tuple(vs.index(tuple((M@V[:,i]).round().int().tolist())) for i in range(4)))
  else:
   ms.sort(key=lambda M:tuple(M.round().int().flatten().tolist()))
  R=T.stack(ms,0)
 G=len(R);hd=4*(r**3);W1,b1,W2=T.zeros(hd,2*G),T.zeros(hd),T.zeros(G,hd)
 rl=bool(af&1);ep=1/25;si=1.0 if rl else ep;so=1.0 if rl else 1/(4*(2/math.pi)**.5*ep*ep)
 if rl:b1.fill_(-1.0)
 q=0
 for i in range(r):
  for j in range(r):
   for k in range(r):
    for a in (1,-1):
     for b in (1,-1):
      W1[q,:G]=si*a*R[:,i,j];W1[q,G:]=si*b*R[:,j,k];W2[:,q]=so*(a*b)*R[:,i,k];q+=1
 m=nn.Sequential(nn.Linear(2*G,hd),nn.ReLU() if rl else nn.GELU(),nn.Linear(hd,G))
 with T.no_grad():m[0].weight.copy_(W1);m[0].bias.copy_(b1);m[2].weight.copy_(W2);m[2].bias.zero_()
 return m.to(device)
