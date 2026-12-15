import itertools as IT,math as M,struct as S,numpy as N,torch as T
nn,F,R,ct,su,fb,fn=T.nn,T.nn.functional,range,T.cat,S.unpack,N.frombuffer,T.from_numpy
fl,rl=F.linear,F.relu
def _p(t):return nn.Parameter(t,requires_grad=False)
def _rm(a,b):return rl(a+b-1.)+rl(-a-b-1.)-rl(a-b-1.)-rl(-a+b-1.)
def _ew(r):
 ws,bs=[],[]
 for p in R(8):
  if (r>>p)&1:a=((p>>2)&1,(p>>1)&1,p&1);ws.append([2.*a[0]-1.,2.*a[1]-1.,2.*a[2]-1.]);bs.append(1.-float(a[0]+a[1]+a[2]))
 return (T.tensor(ws),T.tensor(bs)) if ws else (T.zeros(1,3),T.full((1,),-2.))
class _OpCA(nn.Module):
 def __init__(s,m,pr,df,hc,fg,ex,vs):
  super().__init__();s.m,s.pr,s.df,s.hc,s.fg,s.ex=m,pr,df,hc,fg,ex
  if m in (0,1):s.ea,s.eb,s.ei,s.w0,s.w1,s.b1,s.w2,s.b2,s.wo,s.bo=[_p(t) for t in vs]
  elif m==2:
   if fg&1:s.ms=_p(vs[0]);s.tau=float(vs[1].item());s.od,s.k=int(vs[0].shape[0]),int(vs[0].shape[1])
   else:V=vs[0];sc=float((V[:,0]*V[:,0]).sum().item());s.ms=_p(T.stack([(V[list(p)].T@V)/sc for p in IT.permutations(R(V.shape[0]))],0));s.k,s.od,s.tau=V.shape[1],int(s.ms.shape[0]),1.
  else:
   w1,b1=_ew(int(vs[0]));s.w1,s.b1=_p(w1),_p(b1);s.h2=bool(int(vs[1]))
   if s.h2:w2,b2=_ew(int(vs[1]));s.w2,s.b2=_p(w2),_p(b2)
 def _c(s,a,b):
  z=ct([a,b],-1);y=fl(z,s.w0)
  return y+fl(rl(fl(z,s.w1,s.b1)),s.w2,s.b2) if s.hc>0 else y
 def _e(s,x):
  if s.fg&1:return s.ea[x.long()]
  xf=x.float()
  if s.pr==1:q=xf.shape[1]//2;xf=rl(xf[:,:q]+xf[:,q:]-1.)
  return fl(xf.unsqueeze(-1) if xf.ndim==2 else xf,s.ea,s.eb)
 def _pd(s,h):
  B,L,d=h.shape;Q=1<<max(0,(L-1).bit_length())
  return ct([h,s.ei.view(1,1,d).expand(B,Q-L,d)],1) if Q>L else h
 def _st(s,x,w,b,ci):
  xp=ct([x[:,-1:],x,x[:,:1]],-1) if ci else F.pad(x,(1,1))
  z=xp[:,:-2,None]*w[:,0]+xp[:,1:-1,None]*w[:,1]+xp[:,2:,None]*w[:,2]+b
  return (rl(float(4)*z-1.)-rl(float(4)*z-2.)).sum(-1)
 def forward(s,x):
  if s.m==0:
   c=s._pd(s._e(x))
   while c.shape[1]>1:c=s._c(c[:,0::2],c[:,1::2])
   r=c[:,0]
   if s.fg&2:return -(r-T.arange(s.ex,device=r.device,dtype=r.dtype)).abs()
   o=fl(r,s.wo,s.bo);return o.squeeze(-1) if o.shape[-1]==1 else o
  if s.m==1:
   h=s._e(x);L=h.shape[1];h=s._pd(h);B,Q,d=h.shape;u,c=[h],h
   while c.shape[1]>1:c=s._c(c[:,0::2],c[:,1::2]);u.append(c)
   dn=s.ei.view(1,1,d).expand(B,1,d)
   for lv in reversed(u[:-1]):dn=T.stack([dn,s._c(dn,lv[:,0::2])],2).reshape(B,lv.shape[1],d)
   o=fl(s._c(dn,h)[:,:L],s.wo,s.bo);return o.squeeze(-1) if o.shape[-1]==1 else o
  if s.m==2:
   ix=T.stack([x[:,:s.od].argmax(-1),x[:,s.od:].argmax(-1)],1) if (x.is_floating_point() and x.shape[-1]==2*s.od) else x.long()
   H=s.ms[ix];B,L,k,_=H.shape;Q=1<<max(0,(L-1).bit_length())
   if Q>L:H=ct([H,T.eye(k,device=H.device).view(1,1,k,k).expand(B,Q-L,k,k)],1)
   while H.shape[1]>1:H=(H[:,0::2]@H[:,1::2]) if (s.fg&1) else _rm(H[:,0::2].unsqueeze(-1),H[:,1::2].unsqueeze(-3)).sum(-2)
   pr=H[:,0].reshape(B,k*k);al=s.ms.reshape(s.od,k*k)
   return -s.tau*(pr.pow(2).sum(-1,True)+al.pow(2).sum(-1,True).T-2.*(pr@al.T)) if (s.fg&1) else pr@al.T
  h=x.float();L=h.shape[-1];ci=bool(s.fg&1)
  if s.h2:
   for _ in R((L-1)//2+1):h=s._st(h,s.w1,s.b1,ci)
   for _ in R(L//2+1):h=s._st(h,s.w2,s.b2,ci)
   return h.mean(-1)-0.25
  for _ in R((1<<max(0,(L-1).bit_length()))-1):h=s._st(h,s.w1,s.b1,ci)
  return h
def _u(b,o,c,dt):return fn(fb(b[o:o+c*(2 if dt=="<i2" else 1)],dt,c).astype("f4").copy())
def reconstruct(gb,device="cpu"):
 b=bytes(gb)
 if b[:4]!=b"RT01":raise ValueError()
 m,pr,df,hc,fg,ex=su("<6B",b[4:10]);o=10
 if m in (0,1):
  vi,vo,sd=su("<3B",b[o:o+3]);o+=3;sc=1./float(max(1,sd));vs=[]
  for sh in [((vi,df) if (fg&1) else (df,vi)),(df,),(df,),(df,2*df),(hc,2*df),(hc,),(df,hc),(df,),(vo,df),(vo,)]:
   c=int(M.prod(sh));vs.append((_u(b,o,c,"<i2")*sc).reshape(sh));o+=2*c
  return _OpCA(m,pr,df,hc,fg,ex,vs).to(device)
 if m==2:
  if fg&1:sc,tau=su("<2f",b[o:o+8]);o+=8;return _OpCA(m,pr,df,hc,fg,ex,[(_u(b,o,ex*df*df,"<i1")*sc).reshape(ex,df,df),T.tensor(tau)]).to(device)
  return _OpCA(m,pr,df,hc,fg,ex,[_u(b,o,df*hc,"<i1").reshape(df,hc)]).to(device)
 return _OpCA(m,pr,df,hc,fg,ex,list(su("<2B",b[o:o+2]))).to(device)
