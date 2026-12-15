import struct,torch as T
from torch import nn
class _D(nn.Module):
 def __init__(s):
  super().__init__();s.e=nn.Embedding(2,2);s.r=nn.RNN(2,3,nonlinearity="relu",batch_first=True);s.o=nn.Linear(3,2)
  with T.no_grad():
   s.e.weight.copy_(T.eye(2));s.r.weight_ih_l0.zero_();s.r.weight_hh_l0.zero_();s.r.bias_ih_l0.zero_();s.r.bias_hh_l0.zero_()
   s.r.weight_ih_l0[0,0]=1;s.r.weight_ih_l0[0,1]=-1;s.r.weight_ih_l0[1,0]=-1;s.r.weight_ih_l0[1,1]=1
   s.r.weight_hh_l0[0,0]=1;s.r.weight_hh_l0[1,0]=-1;s.r.weight_hh_l0[2,1]=1;s.r.weight_hh_l0[2,2]=1
   s.o.weight[0].fill_(1);s.o.weight[1].fill_(-1);s.o.bias[0]=-1/2;s.o.bias[1]=1/2
 def forward(s,x):return s.o(s.r(s.e(x.long()))[0][:,-1,:])
def reconstruct(g,device="cpu"):
 n,k,fl=struct.unpack_from("<2HB",g,0)
 if fl==0:
  h=n+1 if k==0 else 2
  m=nn.Sequential(nn.Linear(n,h),nn.ReLU(),nn.Linear(h,2))
  with T.no_grad():
   m[0].weight.fill_(1)
   if k==0:
    m[0].bias.copy_(-T.arange(h,dtype=T.float32))
    w=T.tensor([1]+[2*((-1)**i) for i in range(1,h)],dtype=T.float32)
   else:
    m[0].bias.copy_(T.tensor([-(k-1),-k],dtype=T.float32))
    w=T.tensor([1,-1],dtype=T.float32)
   m[2].weight[1].copy_(w);m[2].weight[0].copy_(-w);m[2].bias[1]=0;m[2].bias[0]=1
 elif fl==1:
  h=n+1;m=nn.Sequential(nn.Linear(2*n,n),nn.ReLU(),nn.Linear(n,h),nn.ReLU(),nn.Linear(h,2))
  with T.no_grad():
   m[0].weight.zero_();I=T.eye(n);m[0].weight[:,:n]=I;m[0].weight[:,n:]=I;m[0].bias.fill_(-1)
   m[2].weight.fill_(1);m[2].bias.copy_(-T.arange(h,dtype=T.float32))
   w=T.tensor([1]+[2*((-1)**i) for i in range(1,h)],dtype=T.float32)
   m[4].weight[1].copy_(w);m[4].weight[0].copy_(-w);m[4].bias[1]=0;m[4].bias[0]=1
 else:
  m=_D()
 return m.to(device)
