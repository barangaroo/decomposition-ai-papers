import math as M,struct as S,numpy as N,torch as T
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
