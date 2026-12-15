import struct,numpy as N,torch as T
from torch import nn
F,U,A,Z,u8,f3=nn.functional,struct.unpack_from,N.arange,N.zeros,N.uint8,N.float32
B,S=lambda x:x.astype(u8),lambda x:T.from_numpy((1-2*x.astype(f3)).astype(f3))
class _N(nn.Module):
 def __init__(s,t,a):
  super().__init__();s.t,s.a=t,a;L,K,M,Q,P,z=nn.Linear,nn.LayerNorm,nn.ModuleList,nn.ParameterList,nn.Parameter,T.zeros
  if t==0:s.ls=M([L(i,o) for i,o in zip(a[2:],a[3:])])
  elif t==1:ic,k,nc,p,*c=a;s.cs=M([nn.Conv2d(i,o,k,padding=k//2) for i,o in zip([ic]+c,c)]);s.hd=L(c[-1]*p*p,nc)
  elif t==2:v,d,_,nl,df,_=a;s.em,s.lf,s.hd=nn.Embedding(v,d),K(d),L(d,v);s.bs=M([M([K(d),L(d,3*d),L(d,d),K(d),L(d,df),L(df,d)]) for _ in range(nl)])
  else:nd,p,*c=a;cs=list(zip(c,c[1:]));q=lambda *x:Q([P(z(o,i,*x)) for i,o in cs]);s.sa,s.sb,s.sp,s.pw=q(p),q(p,nd),Q([P(z(p)) for _ in cs]),M([L(i,o) for i,o in cs])
 def forward(s,x):
  t,a,dv,g=s.t,s.a,x.device,F.gelu;ar=lambda n:T.arange(float(n),device=dv)
  if t==0:
   x=x.flatten(1) if a[1] else x
   for l in s.ls[:-1]:x=(F.relu,g,T.tanh,F.silu)[a[0]](l(x))
   return s.ls[-1](x)
  if t==1:
   for c in s.cs:x=F.max_pool2d(F.relu(c(x)),2)
   p=a[3];return s.hd(x.mean((-2,-1)) if p==1 else F.interpolate(x,p,None,"bilinear",False).flatten(1))
  if t==2:
   _,d,nh,_,_,ca=a;hd=d//nh;h=hd//2;x=s.em(x);b,n=x.shape[:2];ag=ar(n)[:,None]*(10**4)**(-ar(h)/h)
   c,sn=ag.cos(),ag.sin();rt=lambda z:T.cat((z[...,:h]*c-z[...,h:]*sn,z[...,:h]*sn+z[...,h:]*c),-1)
   for l1,qv,pr,l2,f1,f2 in s.bs:
    q,k,v=qv(l1(x)).view(b,n,3,nh,hd).permute(2,0,3,1,4)
    x=x+pr(F.scaled_dot_product_attention(rt(q),rt(k),v,None,0,ca>0).transpose(1,2).flatten(2));x=x+f2(g(f1(l2(x))))
   return s.hd(s.lf(x))
  nd,h,E,ff=a[0],x,T.einsum,T.fft;dm=tuple(range(-nd,0));sp=x.shape[-nd:];r=sp[0]//2;L=len(s.pw)
  wf=ar(r+1)[None] if nd==1 else T.stack([w.flatten() for w in T.meshgrid((ar(sp[0])+r)%sp[0]-r,ar(sp[1]//2+1),indexing="ij")]);w2=(wf**2).sum(0)
  for i,(sa,sb,sp_,pw) in enumerate(zip(s.sa,s.sb,s.sp,s.pw)):
   dn=1+F.softplus(sp_)[:,None]*w2/4;H=T.complex(sa@(1/dn),E("oipd,dpf->oif",sb,wf[:,None]/dn))
   xh=ff.rfftn(h,None,dm);h=ff.irfftn(E("oif,bif->bof",H,xh.flatten(2)).view(len(h),-1,*xh.shape[2:]),sp,dm)+pw(h.movedim(1,-1)).movedim(-1,1)
   if i<L-1:h=g(h)
  return x+h if h.shape==x.shape else h
def _gf(m,p):
 q=1<<m;e=A(q);a,b,M,t,c=e[:,None],e[None],Z((q,q),int),Z(q,u8),e
 for _ in range(m):M^=-(b&1)&a;u=a<<1;a=u^(-(u>>m)&p);b=b>>1
 for _ in range(m):t^=B(c);c=M[c,c]
 return M,t
def reconstruct(g,device="cpu"):
 _,a,fl,na,ng,nc_=U("<6B",g,0);o=6+2*na;aa,ga=U(f"<{na}H",g,6),U(f"<{ng}H",g,o);o+=2*ng;ps=[]
 for _ in range(nc_):
  bw,n,sc,nb_=U("<BHeH",g,o);o+=7;k=1<<(bw-32);fr=list(g[o:o+k]);o+=k;b=g[o:o+nb_];o+=nb_
  cd,lt=N.cumsum([0]+fr).tolist(),N.repeat(A(k),fr).tolist();x,p,u=U("<I",b,0)[0],4,N.empty(n,f3)
  for i in range(n):
   r=x&255;s=lt[r];u[i]=s;x=fr[s]*(x>>8)+r-cd[s]
   while x<65536 and p<nb_:x=(x<<8)|b[p];p+=1
  ps.append(T.from_numpy((u-(k//2-1))*f3(sc)))
 m=_N(a,aa);d,gm,gp,_,cm,cp=ga;tm=sorted(m.state_dict().items());tot=sum(v.numel() for _,v in tm)
 qc=1<<cm;Mc,tc=_gf(cm,cp);tt=tc[Mc];iv=N.argmax(Mc==1,1);ec=A(qc*qc);xc,yc=ec//qc,ec%qc;q0=tt[xc,yc];m2,m3=Mc[iv[2]],Mc[iv[3]];f=lambda u,v:tt[u[:,None],v]
 wc=S(q0[:,None]^q0^f(m2[xc],xc)^f(m3[xc],yc)^f(m3[yc],xc)^f(m2[yc],yc))/qc;ms=len(wc);M,t=_gf(gm,gp);q=1<<gm;e=A(q);x2=M[e,e];x3,x5=M[x2,e],M[M[x2,x2],e]
 nc,nb=-(-d//ms),-(-tot//ms);u=F.pad(ps[0][:d],(0,nc*ms-d)).view(nc,ms);sr=(ms/min(d,ms))**.5;gs=ps[1] if fl&4 else T.ones(len(tm))
 def _gs(ro):
  bs,rs=Z((nb,q),u8),A(nb)+ro;r1,r2=(rs%(q-1))+1,rs//(q-1)
  for j in range(gm):bs^=B(r1[:,None]>>j&1)*t[M[1<<j,x3]]^B(r2[:,None]>>j&1)*t[M[1<<j,x5]]
  return S(bs)
 th=(u[T.arange(nb)%nc]*_gs(0)@wc).reshape(-1)[:tot];t0=(_gs(nb+ms)@wc).reshape(-1)[:tot] if fl&2 else 0;sd,o={},0
 for i,(k,v) in enumerate(tm):
  sh,nm,d2=v.shape,v.numel(),v.ndim>1;k2=(2/(nm//sh[0]))**.5 if d2 else 1/10
  sd[k]=(th[o:o+nm]*(k2*gs[i]*sr)+(t0[o:o+nm]*k2 if fl&2 and d2 else 0)+(a==2 and not d2 and "w" in k)).reshape(sh);o+=nm
 m.load_state_dict(sd);return m.to(device)
