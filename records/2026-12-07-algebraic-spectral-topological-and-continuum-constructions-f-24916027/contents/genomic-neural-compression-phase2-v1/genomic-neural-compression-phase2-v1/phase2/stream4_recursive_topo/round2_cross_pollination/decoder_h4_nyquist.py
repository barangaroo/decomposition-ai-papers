import math as M,struct as S,numpy as N,torch as T
nn,F,ar,ct,fb,su,tf,fl,Z,R=T.nn,T.nn.functional,T.arange,T.cat,N.frombuffer,S.unpack,T.from_numpy,float,None,range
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
def _rp(x,ny):
 h,dv=x.shape[-1]//2,x.device;w=1e-4**(ar(h,device=dv)/max(1.,fl(h)))
 if ny:w=w.clone();w[-1]=M.pi
 a=ar(x.shape[-2],device=dv)[:,Z]*w
 c,s=T.cos(a).to(x.dtype)[Z,Z],T.sin(a).to(x.dtype)[Z,Z];return ct([x[...,:h]*c-x[...,h:]*s,x[...,:h]*s+x[...,h:]*c],-1)
class _N(nn.Module):
 def __init__(s,k,a,ny=0):
  super().__init__();s.k,s.a,s.ny=k,a,ny;ML,L,LN=nn.ModuleList,nn.Linear,nn.LayerNorm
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
    h=h+b[2](F.scaled_dot_product_attention(_rp(q,s.ny),_rp(kk,s.ny),v,is_causal=bool(a[5])).transpose(1,2).reshape(B,Q,D));h=h+b[5](F.gelu(b[4](b[3](h))))
   return s.hd(s.ln(h))
  h=x.reshape(x.shape[0],-1) if (k==0 and a[1]) else x;f=(F.relu,F.gelu,T.tanh,F.silu)[a[0]] if k==0 else F.gelu
  for i,l in enumerate(s.ls):h=f(l(h)) if i<L else l(h)
  return x+h if (k>2 and h.shape==x.shape) else h
def _sh(q,W,k):W=W.reshape(q[0],q[2],q[1],q[3]).permute(0,2,1,3).contiguous() if len(q)==4 else W.reshape(q);return 1.+W if (len(q)==1 and k[-6:]=="weight") else W
def _mn(s):iw=len(s)>1;return iw,(s[0]*s[2] if len(s)==4 else s[0]),(s[1]*s[3] if len(s)==4 else (int(M.prod(s[1:])) if iw else 1))
def reconstruct(gb,device="cpu"):
 ak,me,fg,av,mv,gs=_hd(bytes(gb));Qb,od=mv[0],mv[1];ly,gns=gs[0],gs[1];md=_N(ak,av,ny=int(bool(fg&8)));tm=md.state_dict();sd={};q=0
 s3,s5=M.sqrt(fl(3)),M.sqrt(fl(5))
 for i,k in enumerate(sorted(tm)):
  s=tuple(tm[k].shape);iw,m,n=_mn(s);g=M.gcd(m,n) if iw else m;b=g
  for qt in (Qb,2,1):
   if g>=qt and g%qt==0:b=g//qt;break
  bm,bn=m//b,(n//b if iw else 1);ib=ar(b);hb=max(1,b//2);ir=ib%hb;dc=(fg&16) and b>=4 and hb>=3
  ms=(ir<hb-1).float() if dc else T.ones(b);mn=(ir==hb-1).float();u=(2.*ir.float()/max(1.,fl(hb-(2 if dc else 1)))-1.)*ms;sg=T.where(ib<hb,1.,-1.);W=T.zeros((m,n))
  p2=M.sqrt(fl(hb))*mn if dc else (fl(3)*u*u-1.)*0.5;gv=[ms]
  if (fg&1) and b>=4:
   gv.append(s3*u if iw else u)
   if od>=2:gv.append((p2 if dc else s5*p2) if iw else p2)
   if (not iw) and (fg&2):
    gv.append(sg*ms)
    if od>=2:gv.append(sg*(mn if dc else u))
  for bi in range(bm):
   for bj in range(bn):
    for v in gv:
     if iw:W[bi*b+ib,bj*b+ib]+=ly[q]*v
     else:W[bi*b:(bi+1)*b,0]+=ly[q]*v
     q+=1
    if iw and (fg&2) and b>=4:
     W[bi*b+ib,bj*b+((ib+hb)%b)]+=ly[q]*sg*ms;q+=1
     if (fg&1) and od>=2:W[bi*b+ib,bj*b+((ib+hb)%b)]+=ly[q]*sg*(M.sqrt(fl(hb))*mn if dc else s3*u);q+=1
    if iw and (fg&4) and b>1:W[bi*b:(bi+1)*b,bj*b:(bj+1)*b]+=ly[q]/M.sqrt(fl(b));q+=1
  sd[k]=_sh(s,gns[i]*W,k)
 md.load_state_dict(sd);return md.to(device)
