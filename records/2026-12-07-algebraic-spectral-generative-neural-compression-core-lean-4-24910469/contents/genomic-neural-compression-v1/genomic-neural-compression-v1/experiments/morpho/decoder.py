import math as M,struct as S,numpy as N,torch as T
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
def _pr(n):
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
