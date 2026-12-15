import math, struct, numpy as np, torch, torch.nn as nn, torch.nn.functional as F

def _up(g):
    _, aid, flg, na, ng, nc = struct.unpack_from("<BBBBBB", g, 0)
    o = 6
    aa = list(struct.unpack_from(f"<{na}H", g, o)); o += 2 * na
    ga = list(struct.unpack_from(f"<{ng}H", g, o)); o += 2 * ng
    ps = []
    for _ in range(nc):
        bw, n = struct.unpack_from("<BH", g, o); o += 3
        if bw == 16:
            v = np.frombuffer(g[o:o + 2 * n], "<f2", n).astype(np.float32); o += 2 * n
        else:
            (sc,) = struct.unpack_from("<e", g, o); o += 2
            nb = (n * bw + 7) // 8
            b = np.frombuffer(g[o:o + nb], np.uint8); o += nb
            u = b[:n].astype(np.uint32) if bw == 8 else np.sum(np.unpackbits(b, bitorder="little")[:n * bw].reshape(n, bw).astype(np.uint64) << np.arange(bw, dtype=np.uint64), 1).astype(np.uint32)
            v = (np.where(u > 0, 1.0, -1.0) if bw == 1 else u.astype(np.float32) - float((1 << (bw - 1)) - 1)) * float(sc)
        ps.append(torch.from_numpy(v.astype(np.float32)))
    return aid, flg, aa, ga, ps

class _N(nn.Module):
    def __init__(self, aid, a):
        super().__init__()
        self.aid, self.a = aid, a
        if aid == 0:
            self.ls = nn.ModuleList([nn.Linear(a[i], a[i + 1]) for i in range(2, len(a) - 1)])
        elif aid == 1:
            ic, k, nc, ph, *cs = a
            self.cs = nn.ModuleList([nn.Conv2d(ic if not i else cs[i - 1], c, k, padding=k // 2) for i, c in enumerate(cs)])
            self.hd = nn.Linear(cs[-1] * ph * ph, nc)
        elif aid == 2:
            v, dm, nh, nl, df, ca = a
            self.em = nn.Embedding(v, dm)
            self.bs = nn.ModuleList([nn.ModuleList([nn.LayerNorm(dm), nn.Linear(dm, 3 * dm), nn.Linear(dm, dm), nn.LayerNorm(dm), nn.Linear(dm, df), nn.Linear(df, dm)]) for _ in range(nl)])
            self.lf, self.hd = nn.LayerNorm(dm), nn.Linear(dm, v)
        else:
            nd, k, *cs = a
            cls = nn.Conv1d if nd == 1 else nn.Conv2d
            self.cs = nn.ModuleList([cls(cs[i], cs[i + 1], k, padding=k // 2, padding_mode="circular") for i in range(len(cs) - 1)])

    def forward(self, x):
        aid, a = self.aid, self.a
        if aid == 0:
            if a[1]: x = x.reshape(x.shape[0], -1)
            fn = (F.relu, F.gelu, torch.tanh, F.silu)[a[0]]
            for i, l in enumerate(self.ls): x = fn(l(x)) if i < len(self.ls) - 1 else l(x)
            return x
        if aid == 1:
            for c in self.cs: x = F.max_pool2d(F.relu(c(x)), 2)
            ph = a[3]
            return self.hd(x.mean((-2, -1)) if ph == 1 else F.interpolate(x, (ph, ph), mode="bilinear", align_corners=False).flatten(1))
        if aid == 2:
            _, dm, nh, _, _, ca = a
            hd = dm // nh; h = hd // 2; x = self.em(x)
            b, t, d = x.shape
            ag = torch.arange(t, device=x.device, dtype=torch.float32)[:, None] * torch.exp(-math.log(float(10 ** 4)) * torch.arange(h, device=x.device, dtype=torch.float32) / max(1.0, float(h)))[None]
            rc, rs = torch.cos(ag).to(x.dtype)[None, None], torch.sin(ag).to(x.dtype)[None, None]
            for l1, qkv, pr, l2, f1, f2 in self.bs:
                q, k, v = qkv(l1(x)).reshape(b, t, 3, nh, hd).permute(2, 0, 3, 1, 4)
                q = torch.cat((q[..., :h] * rc - q[..., h:] * rs, q[..., :h] * rs + q[..., h:] * rc), -1)
                k = torch.cat((k[..., :h] * rc - k[..., h:] * rs, k[..., :h] * rs + k[..., h:] * rc), -1)
                x = x + pr(F.scaled_dot_product_attention(q, k, v, is_causal=bool(ca)).transpose(1, 2).reshape(b, t, d))
                x = x + f2(F.gelu(f1(l2(x))))
            return self.hd(self.lf(x))
        h = x
        for i, c in enumerate(self.cs): h = F.gelu(c(h)) if i < len(self.cs) - 1 else c(h)
        return x + h if h.shape == x.shape else h

def _ch(c, n):
    t = torch.linspace(-1.0, 1.0, n) if n > 1 else torch.zeros(1)
    t0, t1 = torch.ones_like(t), t
    y = c[0] * t0 + (c[1] * t1 if len(c) > 1 else 0.0)
    for w in c[2:]:
        t2 = 2.0 * t * t1 - t0; y = y + w * t2; t0, t1 = t1, t2
    return y

def reconstruct(genome_bytes, device="cpu"):
    aid, flg, aa, ga, ps = _up(genome_bytes)
    m = _N(aid, aa); ka, rd = ga; md, shf, t2 = flg & 1, flg & 2, flg & 4
    pi, wi, tp = 0, 0, 2.0 * math.pi
    if shf: om = ps[pi].reshape(ka, 2); pi += 1
    tmpl, sd = m.state_dict(), {}
    for k in sorted(tmpl.keys()):
        sh, lp = tuple(tmpl[k].shape), ps[pi]; pi += 1
        if len(sh) < 2:
            sd[k] = _ch(lp, sh[0]) + (1.0 if ("lf." in k or ".0." in k or ".3." in k) and "weight" in k and aid == 2 else 0.0)
            continue
        rm, rn = sh[0], int(math.prod(sh[1:]))
        ii = torch.arange(rm, dtype=torch.float32) / float(max(1, rm))
        if t2 and not wi and rn % 2 == 0:
            hn = rn // 2; jj = (torch.arange(rn, dtype=torch.float32) % float(hn)) / float(max(1, hn)); is2 = (torch.arange(rn) >= hn).float()
        else:
            jj = torch.arange(rn, dtype=torch.float32) / float(max(1, rn)); is2 = None
        if not md:
            c_ = lp.reshape(ka, (4 if is2 is not None else 2) + (0 if shf else 2))
            o_, c_ = (om, c_) if shf else (c_[:, :2], c_[:, 2:])
            ph = tp * (o_[:, 0][None, None] * ii[:, None, None] + o_[:, 1][None, None] * jj[None, :, None])
            a0 = torch.cos(ph + c_[:, 1][None, None]) * c_[:, 0][None, None]
            w = (((1.0 - is2[None, :, None]) * a0 + is2[None, :, None] * torch.cos(ph + c_[:, 3][None, None]) * c_[:, 2][None, None]) if is2 is not None else a0).sum(-1)
            w = w * math.sqrt(2.0 / float(max(1, rn * ka)))
        else:
            mn = min(rm, rn); d_ = _ch(lp[:ka], mn); ix = torch.arange(mn, dtype=torch.float32)
            a1, a2 = tp * ii[:, None] * ix[None], tp * ix[:, None] * jj[None]
            w = (((torch.cos(a1) + torch.sin(a1)) / math.sqrt(float(max(1, rm)))) * d_[None]) @ ((torch.cos(a2) + torch.sin(a2)) / math.sqrt(float(max(1, rn))))
            if rd:
                df = lp[ka:].reshape(rd, 4)
                w = w + (torch.cos(tp * df[:, 0][None] * ii[:, None] + df[:, 1][None]) @ torch.cos(tp * df[:, 2][None] * jj[:, None] + df[:, 3][None]).T) / float(rd)
            w = w * math.sqrt(2.0 * float(max(rm, rn)) / float(max(1, rn)))
        sd[k] = w.reshape(sh); wi += 1
    m.load_state_dict(sd)
    return m.to(device)
