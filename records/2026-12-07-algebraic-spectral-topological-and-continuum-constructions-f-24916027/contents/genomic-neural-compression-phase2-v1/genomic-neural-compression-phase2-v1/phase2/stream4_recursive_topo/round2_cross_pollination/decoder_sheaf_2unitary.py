import struct as S,numpy as N,torch as T
nn,R,su,fb,fn=T.nn,range,S.unpack,N.frombuffer,T.from_numpy
def _p(t):return nn.Parameter(t,requires_grad=False)
def _gf(m,p):
 q=1<<m;e=N.arange(q);a,b,M,t,c=e[:,None],e[None],N.zeros((q,q),int),N.zeros(q,N.uint8),e
 for _ in R(m):M^=-(b&1)&a;u=a<<1;a=u^-(u>>m)&p;b=b>>1
 for _ in R(m):t^=c.astype(N.uint8);c=M[c,c]
 return M,t
def _w2m(m,p,ef,fg):
 q=1<<m;d=q*q;M,t=_gf(m,p);tt=t[M];xc,yc=N.divmod(N.arange(d),q);q0=tt[xc,yc];f=lambda u,v:tt[u[:,None],v]
 out=[]
 for ab,sg in ef:
  a,b,c,e=ab&3,(ab>>2)&3,(ab>>4)&3,(ab>>6)&3
  bt=q0[:,None]^q0^f(M[a,xc],xc)^f(M[b,xc],yc)^f(M[c,yc],xc)^f(M[e,yc],yc)
  W=(1.0-2.0*bt.astype(N.float64))/float(q)
  if fg&2:
   s1=N.array([1.0 if ((sg>>k)&1)==0 else -1.0 for k in R(q)],dtype=N.float64)
   s2=N.array([1.0 if ((sg>>(k+q))&1)==0 else -1.0 for k in R(q)],dtype=N.float64)
   W=N.kron(s1,s2)[:,None]*W
  out.append(W)
 return N.stack(out,0)
def _cob(nv,edges,Rs):
 ne,d=len(edges),int(Rs.shape[-1]);dl=T.zeros((ne*d,nv*d),dtype=T.float64);ey=T.eye(d,dtype=T.float64)
 for ei,(u,v) in enumerate(edges):dl[ei*d:(ei+1)*d,v*d:(v+1)*d]=ey;dl[ei*d:(ei+1)*d,u*d:(u+1)*d]=-Rs[ei]
 return dl
class _Sheaf2U(nn.Module):
 def __init__(s,nv,st,dt,edges,Rs64,fg):
  super().__init__();s.nv,s.st,s.dt,s.fg=nv,st,dt,fg;d=int(Rs64.shape[-1]);s.d=d
  dl=_cob(nv,edges,Rs64);n0,n1=dl.shape[1],dl.shape[0]
  DF=T.zeros((n0+n1,n0+n1),dtype=T.float64);DF[:n0,n0:]=-dl.T;DF[n0:,:n0]=dl
  I=T.eye(n0+n1,dtype=T.float64);Uc=T.linalg.solve(I-0.5*dt*DF,I+0.5*dt*DF)
  Ut=I.clone();bp=Uc;k=int(st)
  while k>0:
   if k&1:Ut=Ut@bp
   bp=bp@bp;k>>=1
  s.Rs,s.dl,s.Uc,s.Ut,s.n0,s.n1=_p(Rs64.float()),_p(dl.float()),_p(Uc.float()),_p(Ut.float()),n0,n1
 def forward(s,x):
  z=T.cat([x,T.zeros((x.shape[0],s.n1),device=x.device,dtype=x.dtype)],-1) if x.shape[-1]==s.n0 else x
  return z@s.Ut.T
def reconstruct(gb,device="cpu"):
 b=bytes(gb)
 if b[:4]!=b"SH2U":raise ValueError()
 m,p,nv,fg,ne,st,dt=su("<4B2Hf",b[4:16]);raw=fb(b[16:16+4*ne],"<u1",4*ne).reshape(ne,4).copy()
 edges=[(int(r[0]),int(r[1])) for r in raw];ef=[(int(r[2]),int(r[3])) for r in raw]
 Rs64=fn(_w2m(m,p,ef,fg));return _Sheaf2U(int(nv),int(st),float(dt),edges,Rs64,int(fg)).to(device)
