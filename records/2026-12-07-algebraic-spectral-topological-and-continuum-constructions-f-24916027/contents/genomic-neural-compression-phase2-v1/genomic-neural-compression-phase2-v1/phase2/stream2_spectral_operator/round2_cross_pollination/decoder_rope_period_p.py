import math,struct,torch as T
from torch import nn
F=nn.functional
class _RP(nn.Module):
 def __init__(s,v,d,per,ro):
  super().__init__();s.v,s.d,s.per,s.ro=v,d,per,ro;L,K,M=nn.Linear,nn.LayerNorm,nn.ModuleList
  s.em,s.lf,s.hd=nn.Embedding(v,d),K(d),L(d,v)
  s.bs=M([M([K(d),L(d,3*d),L(d,d),K(d),L(d,32),L(32,d)]) for _ in range(2)])
 def forward(s,x):
  x=s.em(x);b,n,d=x.shape;h=d//2;dv=x.device
  om=(10**4)**(-T.arange(float(h),device=dv)/h)
  if s.ro:om=om.clone();om[h-(s.v+1)//2-2]=2*math.pi/s.per
  ag=T.arange(float(n),device=dv)[:,None]*om[None];c,sn=ag.cos(),ag.sin()
  rt=lambda z:T.cat((z[...,:h]*c-z[...,h:]*sn,z[...,:h]*sn+z[...,h:]*c),-1)
  for l1,qv,pr,l2,f1,f2 in s.bs:
   q,k,v=qv(l1(x)).view(b,n,3,1,d).permute(2,0,3,1,4)
   x=x+pr(F.scaled_dot_product_attention(rt(q),rt(k),v,None,0,True).transpose(1,2).flatten(2));x=x+f2(F.gelu(f1(l2(x))))
  return s.hd(s.lf(x))
def reconstruct(g,device="cpu"):
 v,d,per,ro,sp,b1,b2=struct.unpack_from("<2H5B",g,0);vh=(v+1)//2;sl=2*vh+2;h=d//2;p=d-4;m=_RP(v,d,per,ro)
 with T.no_grad():
  for x in m.parameters():x.zero_()
  E=T.zeros(v,d)
  for t in range(1,v):
   if t==sp:E[t,2*vh]=8;E[t,2*vh+1]=-8
   else:r=t%vh;sg=1.0 if t<vh else -1.0;E[t,r]=8*sg;E[t,r+vh]=-8*sg
  E[:,p]=1;E[:,p+1]=-1;E[:,p+2]=1;E[:,p+3]=-1;E[sp,p+2]=-1;E[sp,p+3]=1;m.em.weight.copy_(E)
  for b in m.bs:b[0].weight.fill_(1);b[3].weight.fill_(1)
  m.lf.weight.fill_(1);om=(10**4)**(-T.arange(float(h))/h)
  W0=T.zeros(3*d,d);ns=min(96,h-vh-2);c1=float(b1);sh=float(per-1)
  for r in range(ns):
   cs,sn=math.cos(sh*float(om[r])),math.sin(sh*float(om[r]))
   W0[r,p]=c1*cs;W0[r,p+1]=-c1*cs;W0[r+h,p]=-c1*sn;W0[r+h,p+1]=c1*sn;W0[d+r,p]=c1;W0[d+r,p+1]=-c1
  W0[2*d:2*d+sl,:sl]=T.eye(sl);m.bs[0][1].weight.copy_(W0)
  P0=T.zeros(d,d);P0[sl:2*sl,:sl]=8*T.eye(sl);m.bs[0][2].weight.copy_(P0)
  W1=T.zeros(3*d,d);c2=float(b2)
  for r in range(vh):rp=h-vh+r;W1[rp,r]=c2;W1[rp,r+vh]=-c2;W1[d+rp,sl+r]=c2;W1[d+rp,sl+r+vh]=-c2
  rt_=h-vh-1;ct=4 if ro else 12;W1[rt_,p]=ct;W1[rt_,p+1]=-ct;W1[d+rt_,p+2]=ct;W1[d+rt_,p+3]=-ct
  if ro:
   rp_=h-vh-2;cp=12*c2;ap=4*math.pi/per;cq,sq=math.cos(ap),math.sin(ap)
   W1[rp_,p]=cp*cq;W1[rp_,p+1]=-cp*cq;W1[rp_+h,p]=-cp*sq;W1[rp_+h,p+1]=cp*sq;W1[d+rp_,p]=cp;W1[d+rp_,p+1]=-cp
  W1[2*d:2*d+sl,:sl]=T.eye(sl);m.bs[1][1].weight.copy_(W1)
  P1=T.zeros(d,d);P1[2*sl:3*sl,:sl]=20*T.eye(sl);m.bs[1][2].weight.copy_(P1)
  H=T.zeros(v,d)
  for t in range(1,v):
   if t!=sp:r=t%vh;sg=1.0 if t<vh else -1.0;H[t,2*sl+r]=sg;H[t,2*sl+r+vh]=-sg
  m.hd.weight.copy_(H)
 return m.to(device)
