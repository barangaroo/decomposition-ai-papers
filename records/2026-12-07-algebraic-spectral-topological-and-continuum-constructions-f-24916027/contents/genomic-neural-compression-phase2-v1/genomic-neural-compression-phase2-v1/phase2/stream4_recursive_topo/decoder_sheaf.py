import itertools as IT,math as M,struct as S,numpy as N,torch as T
nn,F,R,su,fb,fn=T.nn,T.nn.functional,range,S.unpack,N.frombuffer,T.from_numpy
def _p(t):return nn.Parameter(t,requires_grad=False)
def _gm(gk,p1,p2,V):
 if gk==0:return T.tensor([[[1.]],[[-1.]]])
 if gk==1:a=(2.*M.pi/float(p1))*T.arange(p1,dtype=T.float32);c,s=T.cos(a),T.sin(a);return T.stack([T.stack([c,-s],-1),T.stack([s,c],-1)],-2)
 sc=float((V[:,0]*V[:,0]).sum().item());return T.stack([(V[list(p)].T@V)/sc for p in IT.permutations(R(p1))],0)
def _cob(nv,edges,Rs):
 ne,d=len(edges),int(Rs.shape[-1]);dl=T.zeros((ne*d,nv*d),device=Rs.device,dtype=Rs.dtype);ey=T.eye(d,device=Rs.device,dtype=Rs.dtype)
 for ei,(u,v) in enumerate(edges):dl[ei*d:(ei+1)*d,v*d:(v+1)*d]=ey;dl[ei*d:(ei+1)*d,u*d:(u+1)*d]=-Rs[ei]
 return dl
def _slap(Rs,ci):
 B,L,d,_=Rs.shape;nv=L if ci else (L+1);Lp=T.zeros((B,nv,nv,d,d),device=Rs.device,dtype=Rs.dtype);ey=T.eye(d,device=Rs.device,dtype=Rs.dtype)
 for t in R(L):
  u,v,Rt=t,(t+1)%nv,Rs[:,t];Lp[:,u,u]=Lp[:,u,u]+Rt.transpose(-1,-2)@Rt;Lp[:,v,v]=Lp[:,v,v]+ey;Lp[:,u,v]=Lp[:,u,v]-Rt.transpose(-1,-2);Lp[:,v,u]=Lp[:,v,u]-Rt
 return Lp.permute(0,1,3,2,4).reshape(B,nv*d,nv*d)
def _sp(Rs):
 B,L,d,_=Rs.shape;Q=1<<max(0,(L-1).bit_length());ey=T.eye(d,device=Rs.device,dtype=Rs.dtype).view(1,1,d,d)
 H=T.cat([Rs,ey.expand(B,Q-L,d,d)],1) if Q>L else Rs;u,c=[H],H
 while c.shape[1]>1:c=c[:,1::2]@c[:,0::2];u.append(c)
 dn=ey.expand(B,1,d,d)
 for lv in reversed(u[:-1]):dn=T.stack([dn,lv[:,0::2]@dn],2).reshape(B,lv.shape[1],d,d)
 return (H@dn)[:,:L]
class _SheafNet(nn.Module):
 def __init__(s,m,gk,p1,p2,fg,vs):
  super().__init__();s.m,s.gk,s.p1,s.p2,s.fg=m,gk,p1,p2,fg
  s.ms=_p(_gm(gk,p1,p2,vs[0]));s.d,s.od=int(s.ms.shape[-1]),int(s.ms.shape[0])
  if m==1:s.tau=float(vs[1].item()) if len(vs)>1 else float(16)
  elif m==2:
   nv,steps,dt,e_uv,e_g=vs[1],vs[2],vs[3],vs[4],vs[5]
   dl=_cob(nv,e_uv,s.ms[e_g]);d6=dl.double();n0,n1=d6.shape[1],d6.shape[0]
   DF=T.zeros((n0+n1,n0+n1),dtype=T.float64);DF[:n0,n0:]=-d6.T;DF[n0:,:n0]=d6
   I=T.eye(n0+n1,dtype=T.float64);Uc=T.linalg.solve(I-0.5*dt*DF,I+0.5*dt*DF)
   Ut=I.clone();bp=Uc;k=int(steps)
   while k>0:
    if k&1:Ut=Ut@bp
    bp=bp@bp;k>>=1
   s.dl,s.Uc,s.Ut,s.n0,s.n1=_p(dl),_p(Uc.float()),_p(Ut.float()),n0,n1
 def forward(s,x):
  if s.m==0:
   Rs=s.ms[x.long()]
   if s.fg&1:return T.linalg.eigvalsh(_slap(Rs,True))[:,:s.d]
   U=_sp(Rs);B,L,d,_=U.shape;return U.reshape(B,L,d*d)@s.ms.reshape(s.od,d*d).T
  if s.m==1:
   ky,vl,gs=x[:,0],x[:,1],x[:,2];U=_sp(s.ms[gs.long()]);B,Tl,d,_=U.shape
   K=F.one_hot(ky.long(),s.fg).float();w=F.softmax((K[:,-1:]@K[:,:-1].transpose(-1,-2))*s.tau,-1)
   Vt=(U[:,-1:].expand(-1,Tl-1,-1,-1)@U[:,:-1].transpose(-1,-2))@s.ms[vl[:,:-1].long()]
   return (w.squeeze(1).unsqueeze(-1).unsqueeze(-1)*Vt).sum(1).reshape(B,d*d)@s.ms.reshape(s.od,d*d).T
  z=T.cat([x,T.zeros((x.shape[0],s.n1),device=x.device,dtype=x.dtype)],-1) if x.shape[-1]==s.n0 else x
  return z@s.Ut.T
def reconstruct(gb,device="cpu"):
 b=bytes(gb)
 if b[:4]!=b"SH01":raise ValueError()
 m,gk,p1,p2,fg,nv=su("<6B",b[4:10]);o=10;vs=[]
 if gk==2:c=p1*p2;vs.append(fn(fb(b[o:o+c],"<i1",c).astype("f4").copy().reshape(p1,p2)));o+=c
 else:vs.append(None)
 if m==1 and nv>0:vs.append(fn(fb(b[o:o+4],"<f4",1).copy()))
 elif m==2:
  nvr,ne,st,dt=su("<BHHf",b[o:o+9]);o+=9
  raw=fb(b[o:o+3*ne],"<u1",3*ne).reshape(ne,3).copy()
  vs.extend([int(nvr),int(st),float(dt),[(int(r[0]),int(r[1])) for r in raw],T.from_numpy(raw[:,2].astype("i8"))])
 return _SheafNet(m,gk,p1,p2,fg,vs).to(device)
