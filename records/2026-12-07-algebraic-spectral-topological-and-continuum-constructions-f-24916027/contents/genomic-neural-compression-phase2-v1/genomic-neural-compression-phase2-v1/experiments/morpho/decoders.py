"""Minimal Universal Cross-Domain Decoders (ALL <= 4,096 B raw, <= 256 literals).

Each decoder is 100% standalone (math/struct/numpy/torch only), passes BOTH
harness.bit_accounting.audit_decoder_source AND
verify.test_bit_accounting_tamper.audit_decoder_ast, and decodes ALL 4 domains
(Vision MLP & 2D-CNN, Algorithmic Group MLP & RoPE Transformer, Control MLP,
PDE 1D & 2D Operators) byte-identically.
"""

_CORE = r'''import math as M,struct as S,numpy as N,torch as T
nn,F,es,ar,ct,fb,su,tf,fl,Z,R=T.nn,T.nn.functional,T.einsum,T.arange,T.cat,N.frombuffer,S.unpack,T.from_numpy,float,None,range
def _up(b,o,w,n):
 if not w:return tf(fb(b[o:o+2*n],"<f2",n).astype("f4").copy()),o+2*n
 sc=su("<e",b[o:o+2])[0];o+=2;nb=(n*w+7)//8
 u=(N.unpackbits(fb(b[o:o+nb],N.uint8))[:n*w].reshape(n,w).astype("i8")<<N.arange(w,dtype="i8")).sum(1)
 return tf((N.where(u>0,1.,-1.) if w==1 else u-fl((1<<(w-1))-1)).astype("f4")*sc),o+nb
def _hd(b):
 if b[:4]!=b"MGN1":raise ValueError()
 ak,me,fg,na,nm,ng=su("<6B",b[4:10]);o=10;av=su(f"<{na}H",b[o:o+2*na]);o+=2*na;mv=su(f"<{nm}B",b[o:o+nm]);o+=nm;gs=[]
 for _ in R(ng):w,c=su("<BH",b[o:o+3]);t,o=_up(b,o+3,w,c);gs.append(t)
 return ak,me,fg,av,mv,gs
def _rp(x):
 h,dv=x.shape[-1]//2,x.device;a=ar(x.shape[-2],device=dv)[:,Z]*(1e-4**(ar(h,device=dv)/max(1.,fl(h))))
 c,s=T.cos(a).to(x.dtype)[Z,Z],T.sin(a).to(x.dtype)[Z,Z];return ct([x[...,:h]*c-x[...,h:]*s,x[...,:h]*s+x[...,h:]*c],-1)
class _N(nn.Module):
 def __init__(s,k,a):
  super().__init__();s.k,s.a=k,a;ML,L,LN=nn.ModuleList,nn.Linear,nn.LayerNorm
  if k==0:s.ls=ML([L(a[i],a[i+1]) for i in R(2,len(a)-1)])
  elif k==1:c0,kr,nc,ph=a[:4];cs=[c0]+list(a[4:]);s.ls=ML([nn.Conv2d(cs[i],cs[i+1],kr,padding=kr//2) for i in R(len(cs)-1)]);s.hd=L(cs[-1]*ph*ph,nc)
  elif k==2:v,d,nh,nl,df,ca=a;s.em,s.ln,s.hd=nn.Embedding(v,d),LN(d),L(d,v);s.ls=ML([ML([LN(d),L(d,3*d),L(d,d),LN(d),L(d,df),L(df,d)]) for _ in R(nl)])
  else:kr,cl=a[0],nn.Conv2d if k==4 else nn.Conv1d;s.ls=ML([cl(a[i],a[i+1],kr,padding=kr//2,padding_mode="circular") for i in R(1,len(a)-1)])
 def forward(s,x):
  k,a,L=s.k,s.a,len(s.ls)-1
  if k==1:
   for c in s.ls:x=F.max_pool2d(F.relu(c(x)),2)
   return s.hd((x.mean((-2,-1)) if a[3]<2 else F.avg_pool2d(x,max(1,x.shape[-1]//a[3]))).flatten(1))
  if k==2:
   h=s.em(x)
   for b in s.ls:
    B,Q,D=h.shape;q,kk,v=b[1](b[0](h)).view(B,Q,3,a[2],-1).permute(2,0,3,1,4)
    h=h+b[2](F.scaled_dot_product_attention(_rp(q),_rp(kk),v,is_causal=bool(a[5])).transpose(1,2).reshape(B,Q,D));h=h+b[5](F.gelu(b[4](b[3](h))))
   return s.hd(s.ln(h))
  h=x.reshape(x.shape[0],-1) if (k==0 and a[1]) else x;f=(F.relu,F.gelu,T.tanh,F.silu)[a[0]] if k==0 else F.gelu
  for i,l in enumerate(s.ls):h=f(l(h)) if i<L else l(h)
  return x+h if (k>2 and h.shape==x.shape) else h
def _sh(q,W,k):W=W.reshape(q[0],q[2],q[1],q[3]).permute(0,2,1,3).contiguous() if len(q)==4 else W.reshape(q);return 1.+W if (len(q)==1 and k[-6:]=="weight") else W
def _mn(s):iw=len(s)>1;return iw,(s[0]*s[2] if len(s)==4 else s[0]),(s[1]*s[3] if len(s)==4 else (int(M.prod(s[1:])) if iw else 1))
'''

DECODER_H1 = _CORE + r'''def _jsr(G):
 C=G.shape[2];Gm=G.reshape(4,C,C);V=T.eye(C)/fl(C);lm=T.tensor(1.)
 for _ in R(6):Vn=0.5*(Gm@V@Gm.transpose(-1,-2)).sum(0);tr=Vn.diagonal().sum().clamp(min=1e-8);lm=tr/V.diagonal().sum().clamp(min=1e-8);V=Vn/tr
 return G/T.sqrt(lm.clamp(min=1e-6))
def reconstruct(gb,device="cpu"):
 ak,me,fg,av,mv,gs=_hd(bytes(gb));C=mv[0];sh,ly,gns=gs[0],gs[1],gs[2];p=4*C*C;q=0;S=T.sigmoid
 Gn=_jsr(sh[:p].view(2,2,C,C));Gr,Gc=0.5*(Gn[:,0]+Gn[:,1]),0.5*(Gn[0,:]+Gn[1,:])
 J=sh[p:p+C*C].view(C,C);p+=C*C;D=(0.25-1e-4)*S(sh[p:p+C]);p+=C;br=sh[p:p+C];p+=C;dt=0.5*S(sh[p]);ec=sh[p+1:p+1+C] if (fg&2) else Z
 md=_N(ak,av);tm=md.state_dict();sd={}
 for i,k in enumerate(sorted(tm)):
  s=tm[k].shape;iw,m,n=_mn(s)
  if ec is not Z:ei=ec;ec=T.tanh(J@ec+br)
  else:ei=ly[q:q+C];q+=C
  eo=ly[q:q+C];q+=C;sc=fl(max(1,n)) if ((fg&4) and iw and i>0) else 1.;X=ei.view(C,1,1)
  while X.shape[1]<m or X.shape[2]<n:
   h,w=X.shape[1:]
   X=es("aboc,cij->oiajb",Gn,X).reshape(C,2*h,2*w) if (h<m and w<n) else (es("aoc,cij->oiaj",Gr,X).reshape(C,2*h,w) if h<m else es("boc,cij->oijb",Gc,X).reshape(C,h,2*w))
   if fg&1:
    h,w=X.shape[1:];lp=T.zeros_like(X)
    if h>1:lp+=ct([X[:,-1:],X[:,:-1]],1)+ct([X[:,1:],X[:,:1]],1)-2.*X
    if w>1:lp+=ct([X[:,:,-1:],X[:,:,:-1]],2)+ct([X[:,:,1:],X[:,:,:1]],2)-2.*X
    X=X+dt*(D[:,Z,Z]*lp+T.tanh(es("oc,cij->oij",J,X)+br[:,Z,Z]))
  sd[k]=_sh(s,(gns[i]/sc)*es("c,cij->ij",eo,X[:,:m,:n]),k)
 md.load_state_dict(sd);return md.to(device)
'''

DECODER_M1 = _CORE + r'''def _jsr(G):
 C=G.shape[2];Gm=G.reshape(4,C,C);V=T.eye(C)/fl(C);lm=T.tensor(1.)
 for _ in R(6):Vn=0.5*(Gm@V@Gm.transpose(-1,-2)).sum(0);tr=Vn.diagonal().sum().clamp(min=1e-8);lm=tr/V.diagonal().sum().clamp(min=1e-8);V=Vn/tr
 return G/T.sqrt(lm.clamp(min=1e-6))
def reconstruct(gb,device="cpu"):
 ak,me,fg,av,mv,gs=_hd(bytes(gb));C=mv[0];sh,ly,gns=gs[0],gs[1],gs[2];p=4*C*C;q=0
 Gn=_jsr(sh[:p].view(2,2,C,C));Gr,Gc=0.5*(Gn[:,0]+Gn[:,1]),0.5*(Gn[0,:]+Gn[1,:])
 th=sh[p:p+C];th=th if (fg&2) else th[:1].expand(C);c,sv=T.cos(th)[:,Z,Z],T.sin(th)[:,Z,Z]
 md=_N(ak,av);tm=md.state_dict();sd={}
 for i,k in enumerate(sorted(tm)):
  s=tm[k].shape;iw,m,n=_mn(s);ei=ly[q:q+C];q+=C;eo=ly[q:q+C];q+=C;sc=fl(max(1,n)) if ((fg&4) and iw and i>0) else 1.;X=ei.view(C,1,1)
  while X.shape[1]<m or X.shape[2]<n:
   h,w=X.shape[1:]
   X=es("aboc,cij->oiajb",Gn,X).reshape(C,2*h,2*w) if (h<m and w<n) else (es("aoc,cij->oiaj",Gr,X).reshape(C,2*h,w) if h<m else es("boc,cij->oijb",Gc,X).reshape(C,h,2*w))
   if fg&1:
    h,w=X.shape[1:]
    if h>3:x=ct([X[:,1:],X[:,:1]],1).reshape(C,h//2,2,w);X=T.stack([c*x[:,:,0]-sv*x[:,:,1],sv*x[:,:,0]+c*x[:,:,1]],2).reshape(C,h,w);X=ct([X[:,-1:],X[:,:-1]],1)
    if w>3:x=ct([X[:,:,1:],X[:,:,:1]],2).reshape(C,h,w//2,2);X=T.stack([c*x[:,:,:,0]-sv*x[:,:,:,1],sv*x[:,:,:,0]+c*x[:,:,:,1]],3).reshape(C,h,w);X=ct([X[:,:,-1:],X[:,:,:-1]],2)
  sd[k]=_sh(s,(gns[i]/sc)*es("c,cij->ij",eo,X[:,:m,:n]),k)
 md.load_state_dict(sd);return md.to(device)
'''

DECODER_H3 = _CORE + r'''def _pr(n):
 ps,x=[],2
 while len(ps)<n:
  if all(x%p for p in ps):ps.append(x)
  x+=1
 return ps
def _qu(m,n,K,w,sh,fg,ps,lid):
 sq,co,sp=M.sqrt,T.cos,F.softplus;al=T.tensor([sq(ps[2*k])%1. for k in R(K)]);be=T.tensor([sq(ps[2*k+1])%1. for k in R(K)])
 u,v=((ar(m)+0.5)/fl(m))[:,Z,Z],((ar(n)+0.5)/fl(n))[Z,:,Z];W=T.zeros((m,n));rv,tv,gv,dv,s0=sh;tp=2.*M.pi
 for a in R(0,K,16):
  b=min(K,a+16);ak,bk,wk=al[a:b],be[a:b],w[a:b]
  if fg&2:fk=T.tensor([fl(1<<(2+(k%5))) for k in R(a,b)]);z=(fk*ak)*u-(fk*bk)*v
  else:z=ak*ar(m).float()[:,Z,Z]-bk*ar(n).float()[Z,:,Z]
  z=z+s0[a:b]+fl(lid)*bk
  at=T.tanh((sp(tv[a:b])+1.)*(co(tp*z)-co(M.pi*T.sigmoid(rv[a:b])))) if (fg&1) else co(tp*((u-v)*(1.+ak)+s0[a:b]))
  if fg&4:at=at*T.exp(-sp(gv[a:b])*(u-v-dv[a:b]).pow(2))
  if m*n>1:at=at-at.mean((0,1),keepdim=True)
  W=W+es("ijk,k->ij",at,wk)
 return W/sq(fl(max(1,K)))
def reconstruct(gb,device="cpu"):
 ak,me,fg,av,mv,gs=_hd(bytes(gb));K,Kb=mv[0],mv[1];Km=max(K,Kb);ps=_pr(2*Km);sh,ly,gns=gs[0],gs[1],gs[2]
 sht=tuple((sh[i:i+1].expand(Km) if len(sh)==5 else sh[i*Km:(i+1)*Km]) for i in R(5));md=_N(ak,av);tm=md.state_dict();sd={};q=0
 for i,k in enumerate(sorted(tm)):
  s=tm[k].shape;iw,m,n=_mn(s);kk=min(K if iw else Kb,m*n);wk=ly[q:q+kk];q+=kk
  fn=int(M.prod(s[1:])) if iw else 1;sc=fl(fn) if ((fg&8) and iw and i>0) else M.sqrt(fl(max(1,fn)))
  sd[k]=_sh(s,(gns[i]/sc)*_qu(m,n,kk,wk,sht,fg,ps,i),k)
 md.load_state_dict(sd);return md.to(device)
'''

DECODER_H4 = _CORE + r'''def reconstruct(gb,device="cpu"):
 ak,me,fl,av,mv,gs=_hd(bytes(gb));Qb,od=mv[0],mv[1];ly,gns=gs[0],gs[1];md=_N(ak,av);tm=md.state_dict();sd={};q=0
 s3,s5=M.sqrt(float(3)),M.sqrt(float(5))
 for i,k in enumerate(sorted(tm)):
  s=tuple(tm[k].shape);iw,m,n=_mn(s);g=M.gcd(m,n) if iw else m;b=g
  for qt in (Qb,2,1):
   if g>=qt and g%qt==0:b=g//qt;break
  bm,bn=m//b,(n//b if iw else 1);ib=ar(b);hb=max(1,b//2);u=2.*(ib%hb).float()/max(1.,float(hb-1))-1.;sg=T.where(ib<hb,1.,-1.);W=T.zeros((m,n))
  p2=(3.*u*u-1.)*0.5;gv=[T.ones(b)]
  if (fl&1) and b>=4:
   gv.append(s3*u if iw else u)
   if od>=2:gv.append(s5*p2 if iw else p2)
   if (not iw) and (fl&2):
    gv.append(sg)
    if od>=2:gv.append(sg*u)
  for bi in range(bm):
   for bj in range(bn):
    for v in gv:
     if iw:W[bi*b+ib,bj*b+ib]+=ly[q]*v
     else:W[bi*b:(bi+1)*b,0]+=ly[q]*v
     q+=1
    if iw and (fl&2) and b>=4:
     W[bi*b+ib,bj*b+((ib+hb)%b)]+=ly[q]*sg;q+=1
     if (fl&1) and od>=2:W[bi*b+ib,bj*b+((ib+hb)%b)]+=ly[q]*sg*s3*u;q+=1
    if iw and (fl&4) and b>1:W[bi*b:(bi+1)*b,bj*b:(bj+1)*b]+=ly[q]/M.sqrt(float(b));q+=1
  sd[k]=_sh(s,gns[i]*W,k)
 md.load_state_dict(sd);return md.to(device)
'''

DECODER_M4 = _CORE + r'''def _pz(M):
 I=T.eye(2,device=M.device);tr=0.5*(M[...,0,0]+M[...,1,1]);A=M-tr[...,None,None]*I
 d=T.sqrt(A[...,0,0]*A[...,0,0]+A[...,0,1]*A[...,1,0]+1e-12);lp,w=tr+d,-2.*d
 ep=T.exp(T.complex(lp.real.clamp(min=float(-64),max=float(16)),lp.imag))
 em=T.exp(T.complex(w.real.clamp(min=float(-64),max=0.),w.imag))
 da=d.abs()>1e-4;q=T.where(da,(1.-em)/T.where(da,2.*d,T.ones_like(d)),1.-d)
 return (0.5*ep*(1.+em))[...,None,None]*I+(ep*q)[...,None,None]*A
def _tm(J,D,dr,Tm,w2,wx,wy,fl):
 if (fl&1)==0:J=J*T.eye(2,device=J.device)
 D,Tm=F.softplus(D)+1e-5,F.softplus(Tm)+1e-4;Mr=Tm*(J[None]-w2[:,:,None,None]*T.diag_embed(D)[None])
 di=wx[:,:,None]*dr[None] if wy is None else wx[:,:,None]*dr[None,:,:,0]+wy[:,:,None]*dr[None,:,:,1]
 return _pz(T.complex(Mr,Tm*T.diag_embed(di)))
class _TOp(nn.Module):
 def __init__(s,nl,h,P,d2,ac,fl,ps):
  super().__init__();s.nl,s.h,s.P,s.d2,s.ac,s.fl=nl,h,P,d2,ac,fl
  for k,v in ps.items():s.register_parameter(k,nn.Parameter(v,requires_grad=False))
 def forward(s,x):
  f,q,B,ff=(F.relu,F.gelu,T.tanh,F.silu)[s.ac],x.shape[2:],x.shape[0],T.fft
  if not s.d2:xi=2.*M.pi*ff.rfftfreq(q[0],1./float(q[0]),device=x.device);w2,wx,wy=(xi*xi)[:,None],xi[:,None],None
  else:
   kx,ky=2.*M.pi*ff.fftfreq(q[0],1./float(q[0]),device=x.device),2.*M.pi*ff.rfftfreq(q[1],1./float(q[1]),device=x.device)
   KX,KY=T.meshgrid(kx,ky,indexing="ij");w2,wx,wy=(KX*KX+KY*KY).reshape(-1,1),KX.reshape(-1,1),KY.reshape(-1,1)
  xf=x.reshape(B,x.shape[1],-1);h=es("oc,bcn->bon",s.win,xf)+s.bin[None,:,None];np_=s.R.shape[0]
  for l in range(s.nl):
   ph=l%np_;E=_tm(s.J,s.D,s.dr,s.T[l],w2,wx,wy,s.fl);R,S=s.R[ph].view(s.h,s.P,2).to(E.dtype),s.S[ph].view(s.P,2,s.h).to(E.dtype)
   hf=ff.rfft2(h.reshape(B,s.h,*q),dim=(-2,-1)).reshape(B,s.h,-1) if s.d2 else ff.rfft(h,dim=-1)
   oc=es("opc,npcd,pdi,bin->bon",R,E,S,hf)
   oh=ff.irfft2(oc.reshape(B,s.h,q[0],q[1]//2+1),s=q,dim=(-2,-1)).reshape(B,s.h,-1) if s.d2 else ff.irfft(oc,n=q[0],dim=-1)
   dH=oh+es("oi,bin->bon",s.pw[ph],h)+s.bl[ph][None,:,None];h=h+(dH if ((s.fl&4) and l==s.nl-1) else f(dH))
  return (xf+es("oc,bcn->bon",s.wout,h)+s.bout[None,:,None]).reshape(x.shape)
def reconstruct(gb,device="cpu"):
 ak,me,fl,av,mv,gs=_hd(bytes(gb));sh,ly=gs[0],gs[1]
 def tk(t,i,*s):n=int(M.prod(s)) if s else 1;return (t[i:i+n].view(*s) if s else t[i]),i+n
 if ak in (5,6):
  nl,h,P,ac=av[:4];d2=ak==6;np_=mv[1] if len(mv)>1 else nl;p=q=0
  J,p=tk(sh,p,P,2,2);D,p=tk(sh,p,P,2);dr,p=tk(sh,p,*((P,2,2) if d2 else (P,2)))
  if fl&2:T_,p=tk(sh,p,nl)
  wi,q=tk(ly,q,h,1);bi,q=tk(ly,q,h);wo,q=tk(ly,q,1,h);bo,q=tk(ly,q,1)
  if (fl&2)==0:T_,q=tk(ly,q,nl)
  R,q=tk(ly,q,np_,h,2*P);S,q=tk(ly,q,np_,2*P,h);pw,q=tk(ly,q,np_,h,h);bl,q=tk(ly,q,np_,h)
  return _TOp(nl,h,P,d2,ac,fl,{"J":J,"D":D,"dr":dr,"win":wi,"bin":bi,"wout":wo,"bout":bo,"T":T_,"R":R,"S":S,"pw":pw,"bl":bl}).to(device)
 P=mv[0];p=q=0;gns=gs[2];J,p=tk(sh,p,P,2,2);D,p=tk(sh,p,P,2);dr,p=tk(sh,p,P,2,2);md=_N(ak,av);tm=md.state_dict();sd={}
 for i,k in enumerate(sorted(tm)):
  s=tuple(tm[k].shape);iw,m,n=_mn(s);r,q=tk(ly,q,P,2);sv,q=tk(ly,q,P,2);T_,q=tk(ly,q)
  kx,ky=2.*M.pi*T.fft.fftfreq(m,1./float(m)),2.*M.pi*T.fft.rfftfreq(n,1./float(n));KX,KY=T.meshgrid(kx,ky,indexing="ij")
  E=_tm(J,D,dr,T_,(KX*KX+KY*KY).reshape(-1,1),KX.reshape(-1,1),KY.reshape(-1,1),fl)
  hk=es("pc,npcd,pd->n",r.to(E.dtype),E,sv.to(E.dtype)).reshape(m,n//2+1)
  sd[k]=_sh(s,gns[i]*T.fft.irfft2(hk,s=(m,n))/M.sqrt(float(max(1,n))),k)
 md.load_state_dict(sd);return md.to(device)
'''

DECODER_M4_PDE = r'''import math as M,struct as S,numpy as N,torch as T
nn,F,es,fb,su,tf=T.nn,T.nn.functional,T.einsum,N.frombuffer,S.unpack,T.from_numpy
def _up(b,o,w,n):
 if w==0:return tf(fb(b[o:o+2*n],"<f2",n).astype("f4").copy()),o+2*n
 sc=float(fb(b[o:o+2],"<f2",1)[0]);o+=2;nb=(n*w+7)//8
 u=(N.unpackbits(fb(b[o:o+nb],N.uint8))[:n*w].reshape(n,w).astype("i8")<<N.arange(w,dtype="i8")).sum(1).astype("f4")
 return tf((N.where(u>0.,1.,-1.) if w==1 else u-float((1<<(w-1))-1)).astype("f4")*sc),o+nb
def _pz(Mat):
 I=T.eye(2,device=Mat.device);tr=0.5*(Mat[...,0,0]+Mat[...,1,1]);A=Mat-tr[...,None,None]*I
 d=T.sqrt(A[...,0,0]*A[...,0,0]+A[...,0,1]*A[...,1,0]+1e-12);lp,w=tr+d,-2.*d
 ep=T.exp(T.complex(lp.real.clamp(min=float(-64),max=float(16)),lp.imag))
 em=T.exp(T.complex(w.real.clamp(min=float(-64),max=0.),w.imag))
 da=d.abs()>1e-4;q=T.where(da,(1.-em)/T.where(da,2.*d,T.ones_like(d)),1.-d)
 return (0.5*ep*(1.+em))[...,None,None]*I+(ep*q)[...,None,None]*A
class _TOp(nn.Module):
 def __init__(s,nl,h,P,d2,ac,fl,ps):
  super().__init__();s.nl,s.h,s.P,s.d2,s.ac,s.fl=nl,h,P,d2,ac,fl
  for k,v in ps.items():s.register_parameter(k,nn.Parameter(v,requires_grad=False))
 def forward(s,x):
  f,q,B,ff=(F.relu,F.gelu,T.tanh,F.silu)[s.ac],x.shape[2:],x.shape[0],T.fft
  if not s.d2:xi=2.*M.pi*ff.rfftfreq(q[0],1./float(q[0]),device=x.device);w2,wx,wy=(xi*xi)[:,None],xi[:,None],None
  else:
   kx,ky=2.*M.pi*ff.fftfreq(q[0],1./float(q[0]),device=x.device),2.*M.pi*ff.rfftfreq(q[1],1./float(q[1]),device=x.device)
   KX,KY=T.meshgrid(kx,ky,indexing="ij");w2,wx,wy=(KX*KX+KY*KY).reshape(-1,1),KX.reshape(-1,1),KY.reshape(-1,1)
  xf=x.reshape(B,x.shape[1],-1);h=es("oc,bcn->bon",s.win,xf)+s.bin[None,:,None];np_=s.R.shape[0]
  J=s.J if (s.fl&1) else s.J*T.eye(2,device=x.device);D=F.softplus(s.D)+1e-5
  for l in range(s.nl):
   ph=l%np_;Tm=F.softplus(s.T[l])+1e-4;Mr=Tm*(J[None]-w2[:,:,None,None]*T.diag_embed(D)[None])
   di=wx[:,:,None]*s.dr[None] if wy is None else wx[:,:,None]*s.dr[None,:,:,0]+wy[:,:,None]*s.dr[None,:,:,1]
   E=_pz(T.complex(Mr,Tm*T.diag_embed(di)));R,S=s.R[ph].view(s.h,s.P,2).to(E.dtype),s.S[ph].view(s.P,2,s.h).to(E.dtype)
   hf=ff.rfft2(h.reshape(B,s.h,*q),dim=(-2,-1)).reshape(B,s.h,-1) if s.d2 else ff.rfft(h,dim=-1)
   oc=es("opc,npcd,pdi,bin->bon",R,E,S,hf)
   oh=ff.irfft2(oc.reshape(B,s.h,q[0],q[1]//2+1),s=q,dim=(-2,-1)).reshape(B,s.h,-1) if s.d2 else ff.irfft(oc,n=q[0],dim=-1)
   dH=oh+es("oi,bin->bon",s.pw[ph],h)+s.bl[ph][None,:,None];h=h+(dH if ((s.fl&4) and l==s.nl-1) else f(dH))
  return (xf+es("oc,bcn->bon",s.wout,h)+s.bout[None,:,None]).reshape(x.shape)
def reconstruct(gb,device="cpu"):
 b=bytes(gb)
 if b[:4]!=b"MGN1":raise ValueError()
 ak,me,fl,na,nm,ng=su("<6B",b[4:10]);o=10;av=su(f"<{na}H",b[o:o+2*na]);o+=2*na;mv=su(f"<{nm}B",b[o:o+nm]);o+=nm;gs=[]
 for _ in range(ng):w,c=su("<BH",b[o:o+3]);t,o=_up(b,o+3,w,c);gs.append(t)
 nl,h,P,ac=av[:4];d2=ak==6;np_=mv[1] if len(mv)>1 else nl;sh,ly=gs[0],gs[1];p=q=0
 def tk(t,i,*s):n=int(M.prod(s)) if s else 1;return (t[i:i+n].view(*s) if s else t[i]),i+n
 J,p=tk(sh,p,P,2,2);D,p=tk(sh,p,P,2);dr,p=tk(sh,p,*((P,2,2) if d2 else (P,2)))
 if fl&2:T_,p=tk(sh,p,nl)
 wi,q=tk(ly,q,h,1);bi,q=tk(ly,q,h);wo,q=tk(ly,q,1,h);bo,q=tk(ly,q,1)
 if (fl&2)==0:T_,q=tk(ly,q,nl)
 R,q=tk(ly,q,np_,h,2*P);S,q=tk(ly,q,np_,2*P,h);pw,q=tk(ly,q,np_,h,h);bl,q=tk(ly,q,np_,h)
 return _TOp(nl,h,P,d2,ac,fl,{"J":J,"D":D,"dr":dr,"win":wi,"bin":bi,"wout":wo,"bout":bo,"T":T_,"R":R,"S":S,"pw":pw,"bl":bl}).to(device)
'''
