import struct,numpy as N,torch as T
from torch import nn
F,U,A,Z,R,u8,f3=nn.functional,struct.unpack_from,N.arange,N.zeros,range,N.uint8,N.float32
def _gf(m,p):
 q=1<<m;e=A(q);a,b,M,t,c=e[:,None],e[None],Z((q,q),int),Z(q,u8),e
 for _ in R(m):M^=-(b&1)&a;u=a<<1;a=u^-(u>>m)&p;b=b>>1
 for _ in R(m):t^=c.astype(u8);c=M[c,c]
 return M,t
def _w2m(m,p):
 q=1<<m;M,t=_gf(m,p);tt=t[M];x,y=N.divmod(A(q*q),q);q0=tt[x,y]
 m2,m3=M[(M[2]==1).argmax()],M[(M[3]==1).argmax()];f=lambda u,v:tt[u[:,None],v]
 bits=q0[:,None]^q0^f(m2[x],x)^f(m3[x],y)^f(m3[y],x)^f(m2[y],y)
 return T.from_numpy((1-2*bits.astype(f3))/q)
def _tile(W,r,c):
 n=len(W);O=T.zeros(r,c)
 for j in R(0,c,n):
  k=min(n,c-j);O[:,j:j+k]=W[:r,:k]
 return O/(O.norm(dim=1,keepdim=True).clamp(min=1/1000))
class _PCL(nn.Module):
 def __init__(s,di,hi,do,cm,cp,ni,cf):
  super().__init__();s.ni,s.cf=ni,cf;W=_w2m(cm,cp)
  s.W1=nn.Parameter(_tile(W,hi,di)*cf[0],requires_grad=False)
  s.b1=nn.Parameter(T.zeros(hi),requires_grad=False)
  s.W2=nn.Parameter(_tile(W,do,hi)*((do/hi)**.5),requires_grad=False)
  s.b2=nn.Parameter(T.zeros(do),requires_grad=False)
 def forward(s,x):return T.tanh(x@s.W1.t()+s.b1)@s.W2.t()+s.b2
 @T.no_grad()
 def adapt_step(s,xb,yb,lm,cls=True):
  bs=len(xb);a,bt,e1,e2,la=s.cf[1],s.cf[2],s.cf[3]*lm,s.cf[4]*lm,s.cf[5]
  h1=T.tanh(xb@s.W1.t()+s.b1);s1=h1.clone()
  for _ in R(s.ni):
   yh=s1@s.W2.t()+s.b2;po=F.softmax(yh,-1) if cls else yh
   s1=s1+a*(-(s1-h1)+bt*(yb-po)@s.W2)
  yh=s1@s.W2.t()+s.b2;eo=yb-(F.softmax(yh,-1) if cls else yh);ez=(s1-h1)*(1-h1*h1)
  s.W2.add_((eo.t()@s1)/bs-la*s.W2,alpha=e2);s.b2.add_(eo.mean(0)-la*s.b2,alpha=e2)
  s.W1.add_((ez.t()@xb)/bs-la*s.W1,alpha=e1);s.b1.add_(ez.mean(0)-la*s.b1,alpha=e1)
def reconstruct(g,device="cpu"):
 di,hi,do,cm,cp,ni=U("<3H3B",g,0);cf=[float(v)for v in U("<6e",g,9)]
 return _PCL(di,hi,do,cm,cp,ni,cf).to(device)
