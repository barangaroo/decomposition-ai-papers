import struct,numpy as N,torch as T
nn=T.nn;F,U,A,Z,R,u8,f3=nn.functional,struct.unpack_from,N.arange,N.zeros,range,N.uint8,N.float32
B,S=lambda x:x.astype(u8),lambda x:T.from_numpy(1-2*x.astype(f3))
class _N(nn.Module):
 def __init__(s,t,a):
  super().__init__();s.a=t,a;L,K,M,Q,P,z=nn.Linear,nn.LayerNorm,nn.ModuleList,nn.ParameterList,nn.Parameter,T.zeros
  if t<1:s.l=M([L(i,o)for i,o in zip(a[2:],a[3:])])
  elif t<2:i,k,c,p,*cs=a;s.c=M([nn.Conv2d(u,v,k,1,k//2)for u,v in zip([i]+cs,cs)]);s.h=L(cs[-1]*p*p,c)
  elif t<3:v,d,_,nl,f,_=a;s.e,s.f,s.h=nn.Embedding(v,d),K(d),L(d,v);s.b=M([M([K(d),L(d,3*d),L(d,d),K(d),L(d,f),L(f,d)])for _ in R(nl)])
  else:n,p,*c=a;z_=list(zip(c,c[1:]));q=lambda *x:Q([P(z(o,i,*x))for i,o in z_]);s.u,s.v,s.p,s.w=q(p),q(p,n),Q([P(z(p))for _ in z_]),M([L(i,o)for i,o in z_])
 def forward(s,x):
  (t,a),dv,g=s.a,x.device,F.gelu;ar=lambda n:T.arange(float(n),device=dv)
  if t<1:
   if a[1]:x=x.flatten(1)
   for l in s.l[:-1]:x=(F.relu,g,T.tanh,F.silu)[a[0]](l(x))
   return s.l[-1](x)
  if t<2:
   for c in s.c:x=F.max_pool2d(F.relu(c(x)),2)
   p=a[3];return s.h(x.mean((-2,-1))if p<2 else F.interpolate(x,p,mode="bilinear").flatten(1))
  if t<3:
   _,d,nh,_,_,ca=a;hd=d//nh;h=hd//2;x=s.e(x);b,n=x.shape[:2];om=(10**4)**(-ar(h)/h)
   if ca&2:om[-1]=T.pi
   ag=ar(n)[:,None]*om;c,sn=ag.cos(),ag.sin();rt=lambda z:T.cat((z[...,:h]*c-z[...,h:]*sn,z[...,:h]*sn+z[...,h:]*c),-1)
   for l in s.b:
    q,k,v=l[1](l[0](x)).view(b,n,3,nh,hd).permute(2,0,3,1,4)
    x=x+l[2](F.scaled_dot_product_attention(rt(q),rt(k),v,None,0,ca&1>0).transpose(1,2).flatten(2));x=x+l[5](g(l[4](l[3](x))))
   return s.h(s.f(x))
  nd,h,E=a[0],x,T.einsum;dm=tuple(R(-nd,0));sp=x.shape[-nd:];r=sp[0]//2
  wf=ar(r+1)[None]if nd<2 else T.stack(T.meshgrid((ar(sp[0])+r)%sp[0]-r,ar(sp[1]//2+1),indexing="ij")).flatten(1);w2=(wf**2).sum(0)
  for i,(sa,sb,q_,pw)in enumerate(zip(s.u,s.v,s.p,s.w)):
   id_=1/(1+F.softplus(q_)[:,None]*w2/4);H=T.complex(sa@id_,E("oipd,dpf->oif",sb,wf[:,None]*id_))
   xh=T.fft.rfftn(h,None,dm);h=T.fft.irfftn(E("oif,bif->bof",H,xh.flatten(2)).view(len(h),-1,*xh.shape[2:]),sp,dm)+pw(h.movedim(1,-1)).movedim(-1,1)
   if i+1<len(s.w):h=g(h)
  return x+h if h.shape==x.shape else h
def _gf(m,p):
 q=1<<m;e=A(q);a,b,M,t,c=e[:,None],e[None],Z((q,q),int),Z(q,u8),e
 for _ in R(m):M^=-(b&1)&a;u=a<<1;a=u^-(u>>m)&p;b=b>>1
 for _ in R(m):t^=B(c);c=M[c,c]
 return M,t
def reconstruct(g,device="cpu"):
 _,a,fl,na,ng,n_=U("<6B",g,0);o=6+2*na;aa,ga=U(f"<{na}H",g,6),U(f"<{ng}H",g,o);o+=2*ng;ps=[]
 for _ in R(n_):
  bw,lq,n,sc,nb=U("<2BHeH",g,o);o+=8;k=1<<bw
  w=N.exp(-lq/32*abs(A(k)-k//2+1));s=w/w.sum()*(256-k);fa=1+s.astype(int);fa[(fa-1-s).argsort(0,"stable")[:256-fa.sum()]]+=1
  fr,cd,lt=[x.tolist()for x in(fa,N.r_[0,fa].cumsum(),A(k).repeat(fa))];x,p,e_,u=U("<I",g,o)[0],o+4,o+nb,Z(n,f3);o=e_
  for i in R(n):
   r=x&255;s=lt[r];u[i]=s;x=fr[s]*(x>>8)+r-cd[s]
   while x<1<<16 and p<e_:x=x<<8|g[p];p+=1
  ps.append(T.from_numpy((u-k//2+1)*f3(sc)))
 m=_N(a,aa);d,gm,gp,cm,cp=ga;tm=sorted(m.state_dict().items());tot=sum(v.numel()for _,v in tm)
 qc=1<<cm;Mc,tc=_gf(cm,cp);tt=tc[Mc];xc,yc=N.divmod(A(qc*qc),qc);q0=tt[xc,yc];m2,m3=Mc[(Mc[2]==1).argmax()],Mc[(Mc[3]==1).argmax()];f=lambda u,v:tt[u[:,None],v]
 wc=S(q0[:,None]^q0^f(m2[xc],xc)^f(m3[xc],yc)^f(m3[yc],xc)^f(m2[yc],yc))/qc;ms=len(wc);M,t=_gf(gm,gp);q=1<<gm;e=A(q);x2=M[e,e];x3=M[x2,e];x5=M[x2,x3]
 nc,nb=-(-d//ms),-(-tot//ms);u=F.pad(ps[0],(0,nc*ms-d)).view(nc,ms);sr=(ms/min(d,ms))**.5;gs=1+ps[1]if fl&4 else T.ones(len(tm))
 def _gs(ro):
  bs,rs=Z((nb,q),u8),A(nb)+ro;r1,r2=rs%(q-1)+1,rs//(q-1)
  for j in R(gm):bs^=B(r1[:,None]>>j&1)*t[M[1<<j,x3]]^B(r2[:,None]>>j&1)*t[M[1<<j,x5]]
  return S(bs)
 h1=u[A(nb)%nc]*_gs(0)@wc;th=((h1*(1+ps[-1])*_gs(nb)@wc.T)if fl&8 else h1).flatten()[:tot]
 t0=(_gs(2*nb)@wc).flatten()[:tot]if fl&2 else 0;sd,o={},0
 for i,(k,v)in enumerate(tm):
  nm,d2=v.numel(),v.ndim>1;k2=(2*len(v)/nm)**.5 if d2 else 1/10;j=o+nm
  sd[k]=(th[o:j]*(k2*gs[i]*sr)+(t0[o:j]*k2 if fl&2*d2 else 0)+(a==2)*(not d2)*("w"in k)).view(v.shape);o=j
 m.load_state_dict(sd);return m.to(device)
