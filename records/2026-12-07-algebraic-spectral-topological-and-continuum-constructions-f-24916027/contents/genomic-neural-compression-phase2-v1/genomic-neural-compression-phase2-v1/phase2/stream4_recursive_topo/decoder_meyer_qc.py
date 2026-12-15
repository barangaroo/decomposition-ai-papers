import math as M, struct as S, numpy as N, torch as T
nn, F, R = T.nn, T.nn.functional, range

def _primes(n):
 ps, x = [], 2
 while len(ps) < n:
  if all(x % p for p in ps): ps.append(x)
  x += 1
 return ps

def _slopes(skind, K):
 if skind == 0:
  # Noble / Markoff-optimal golden-ratio family (1/phi and SL2(Z) Fibonacci-shifted noble slopes)
  phi = (1.0 + M.sqrt(5)) / 2.0
  al, be = [], []
  for k in R(K):
   a, b = k + 1, k + 2
   al.append(((a * phi + 1.0) / (b * phi + 1.0)) % 1.0)
   be.append(((b * phi + 1.0) / ((b + 1) * phi + 1.0)) % 1.0)
  return T.tensor(al, dtype=T.float32), T.tensor(be, dtype=T.float32)
 if skind == 1:
  # Phase 1 prime square roots sqrt(p_k) mod 1
  ps = _primes(2 * K)
  al = T.tensor([M.sqrt(ps[2 * k]) % 1.0 for k in R(K)], dtype=T.float32)
  be = T.tensor([M.sqrt(ps[2 * k + 1]) % 1.0 for k in R(K)], dtype=T.float32)
  return al, be
 if skind == 2:
  # Metallic means mu_m = (sqrt(m^2 + 4) - m) / 2 = [0; m, m, ...] (bounded partial quotients!)
  al = T.tensor([((M.sqrt(float((2 * k + 1) ** 2 + 4)) - float(2 * k + 1)) * 0.5) for k in R(K)], dtype=T.float32)
  be = T.tensor([((M.sqrt(float((2 * k + 2) ** 2 + 4)) - float(2 * k + 2)) * 0.5) for k in R(K)], dtype=T.float32)
  return al, be
 # Rational adversary p/q (for rank-collapse falsification!)
 q = max(2, skind)
 al = T.tensor([(float((2 * k + 1) % q) / float(q)) for k in R(K)], dtype=T.float32)
 be = T.tensor([(float((2 * k + 2) % q) / float(q)) for k in R(K)], dtype=T.float32)
 return al, be

def _meyer_atom(m, n, al, be, s0, r, beta, wmode, cmode, dv):
 if cmode == 0:
  ii = T.arange(m, device=dv, dtype=T.float32)[:, None, None]
  jj = T.arange(n, device=dv, dtype=T.float32)[None, :, None]
  z = al[None, None, :] * ii - be[None, None, :] * jj + s0[None, None, :]
 else:
  uu = ((T.arange(m, device=dv, dtype=T.float32) + 0.5) / float(m))[:, None, None]
  vv = ((T.arange(n, device=dv, dtype=T.float32) + 0.5) / float(n))[None, :, None]
  z = al[None, None, :] * uu - be[None, None, :] * vv + s0[None, None, :]
 if wmode == 0:
  # Exact sharp Meyer cut-and-project indicator window on T = R/Z
  d = T.abs((z + 0.5) % 1.0 - 0.5)
  at = (d <= (0.5 * r)).float() - r
 elif wmode == 1:
  at = T.tanh(beta * (T.cos(2.0 * M.pi * z) - M.cos(M.pi * r)))
 else:
  at = T.where(T.cos(2.0 * M.pi * z) >= 0.0, 1.0, -1.0)
 return at

class _MeyerNet(nn.Module):
 def __init__(s, skind, wmode, cmode, K, dims, coeffs, r, beta, s0):
  super().__init__()
  s.skind, s.wmode, s.cmode, s.K, s.dims = skind, wmode, cmode, K, dims
  al, be = _slopes(skind, K)
  ws, bs = [], []
  o = 0
  for i in R(len(dims) - 1):
   ni, no = dims[i], dims[i + 1]
   wk = coeffs[o:o+K]; o += K
   at = _meyer_atom(no, ni, al, be, s0 + float(i) * be, r, beta, wmode, cmode, wk.device)
   W = T.einsum("ijk,k->ij", at, wk) / M.sqrt(float(max(1, K * ni)))
   ws.append(nn.Parameter(W, requires_grad=False))
   bs.append(nn.Parameter(T.zeros(no), requires_grad=False))
  s.ws, s.bs = nn.ParameterList(ws), nn.ParameterList(bs)

 def forward(s, x):
  h = x.reshape(x.shape[0], -1)
  L = len(s.ws) - 1
  for i in R(len(s.ws)):
   h = F.linear(h, s.ws[i], s.bs[i])
   if i < L: h = F.gelu(h)
  return h

def reconstruct(gb, device="cpu"):
 b = bytes(gb)
 if b[:4] != b"MQ01": raise ValueError()
 skind, wmode, cmode, K, nd, _ = S.unpack("<6B", b[4:10]); o = 10
 dims = list(S.unpack(f"<{nd}H", b[o:o+2*nd])); o += 2 * nd
 r, beta = S.unpack("<2f", b[o:o+8]); o += 8
 s0 = T.from_numpy(N.frombuffer(b[o:o+4*K], "<f4", K).copy()); o += 4 * K
 nc = K * (nd - 1)
 coeffs = T.from_numpy(N.frombuffer(b[o:o+4*nc], "<f4", nc).copy())
 return _MeyerNet(skind, wmode, cmode, K, dims, coeffs, r, beta, s0).to(device)
