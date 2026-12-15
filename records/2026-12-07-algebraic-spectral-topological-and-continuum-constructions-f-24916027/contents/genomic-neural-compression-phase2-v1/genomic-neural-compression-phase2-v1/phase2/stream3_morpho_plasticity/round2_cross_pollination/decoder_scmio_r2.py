import math, struct, numpy as N, torch as T, torch.nn as nn

def _phi(H, B):
  u = (T.arange(H, dtype=T.float32) + 0.5) / float(H)
  w = T.full((H,), 1.0 / float(H))
  cols, s2 = [T.ones(H)], math.sqrt(2.0)
  for k in range(1, B + 1):
    a = 2.0 * math.pi * float(k) * u
    cols.extend([s2 * T.cos(a), s2 * T.sin(a)])
  return T.stack(cols, 1), w

def _didx(Bi):
  m = 2 * Bi + 1
  ri = [r for r in range(m) for c in range(m) if ((r + 1) // 2) ** 2 + ((c + 1) // 2) ** 2 <= Bi * Bi]
  ci = [c for r in range(m) for c in range(m) if ((r + 1) // 2) ** 2 + ((c + 1) // 2) ** 2 <= Bi * Bi]
  return ri, ci

def _dproj(x, Bi, ri, ci):
  pr, wr = _phi(x.shape[-2], Bi)
  pc, wc = _phi(x.shape[-1], Bi)
  Ur, Uc = (pr * wr.unsqueeze(1)).to(x.device), (pc * wc.unsqueeze(1)).to(x.device)
  return T.matmul(Ur.t(), T.matmul(x, Uc))[..., ri, ci].flatten(1)

def _rans(g, o, n, bw, lq, nb):
  k, z0 = 1 << bw, (1 << bw) // 2 - 1
  w = N.exp(-(float(lq) / float(32)) * N.abs(N.arange(k) - z0))
  s = w / w.sum() * float(256 - k)
  fa = 1 + s.astype(int)
  rem = 256 - int(fa.sum())
  if rem > 0:
    fa[(fa - 1 - s).argsort(0, "stable")[:rem]] += 1
  fr, cd, lt = fa.tolist(), N.r_[0, fa].cumsum().tolist(), N.arange(k).repeat(fa).tolist()
  x, p, e = struct.unpack_from("<I", g, o)[0], o + 4, o + nb
  out = N.zeros(n, dtype=N.float32)
  for i in range(n):
    r = x & 255
    sym = lt[r]
    out[i] = float(sym - z0)
    x = fr[sym] * (x >> 8) + r - cd[sym]
    while x < (1 << 16) and p < e:
      x = (x << 8) | g[p]
      p += 1
  return T.from_numpy(out)

class _Net(nn.Module):
  def __init__(self, dims, aid, kind, Bi, Bq):
    super().__init__()
    self.cfg = (aid, kind, Bi, Bq)
    self.ri, self.ci = _didx(Bi) if kind >= 1 else ([], [])
    self.rq, self.cq = _didx(Bq) if kind == 2 else ([], [])
    self.ls = nn.ModuleList([nn.Linear(dims[i], dims[i + 1]) for i in range(len(dims) - 1)])

  def forward(self, x):
    aid, kind, Bi, Bq = self.cfg
    if kind >= 1:
      if x.ndim == 2:
        s = math.isqrt(x.shape[1])
        x = x.view(x.shape[0], 1, s, s)
      elif x.ndim == 3:
        x = x.unsqueeze(1)
      fs = [_dproj(x, Bi, self.ri, self.ci)]
      if kind == 2:
        h2, w2 = x.shape[-2] // 2, x.shape[-1] // 2
        for rs, re in ((0, h2), (h2, x.shape[-2])):
          for cs, ce in ((0, w2), (w2, x.shape[-1])):
            fs.append(_dproj(x[..., rs:re, cs:ce], Bq, self.rq, self.cq))
      x = T.cat(fs, 1)
    elif x.ndim > 2:
      x = x.flatten(1)
    for i, l in enumerate(self.ls):
      x = l(x)
      if i + 1 < len(self.ls):
        x = T.relu(x) if aid == 0 else (T.tanh(x) if aid == 1 else nn.functional.gelu(x))
    return x

def reconstruct(g, device="cpu", override_width=None):
  assert g[:4] == b"SR20"
  kind, aid, B, Bi, Bq, bw, lq, nh = struct.unpack_from("<8B", g, 4)
  din, dout, H0, nb = struct.unpack_from("<4H", g, 12)
  o, H, M = 20, (int(override_width) if override_width is not None else int(H0)), 2 * B + 1
  U, wq = _phi(H, B)
  UW = U * wq.unsqueeze(1)
  ei = din if kind == 0 else (len(_didx(Bi)[0]) * din if kind == 1 else (len(_didx(Bi)[0]) + 4 * len(_didx(Bq)[0])) * din)
  ns = [M * ei, M] + [v for _ in range(1, nh) for v in (M * M, M)] + [dout * M, dout]
  scs = struct.unpack_from(f"<{len(ns)}e", g, o)
  o += 2 * len(ns)
  qm = float(max(1, (1 << (bw - 1)) - 1))
  fl = _rans(g, o, sum(ns), bw, lq, nb)
  ts, pos = [], 0
  for n, sc in zip(ns, scs):
    ts.append(fl[pos:pos + n] * (float(sc) / qm))
    pos += n
  net = _Net([ei] + [H] * nh + [dout], aid, kind, Bi, Bq)
  with T.no_grad():
    net.ls[0].weight.copy_(U @ ts[0].view(M, ei))
    net.ls[0].bias.copy_(U @ ts[1])
    ti = 2
    for li in range(1, nh):
      net.ls[li].weight.copy_(U @ (ts[ti].view(M, M) @ UW.t()))
      net.ls[li].bias.copy_(U @ ts[ti + 1])
      ti += 2
    net.ls[-1].weight.copy_(ts[ti].view(dout, M) @ UW.t())
    net.ls[-1].bias.copy_(ts[ti + 1])
  return net.to(device)
