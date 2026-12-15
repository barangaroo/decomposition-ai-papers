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
        elif aid == 3:
            nd, k, *cs = a
            cls = nn.Conv1d if nd == 1 else nn.Conv2d
            self.cs = nn.ModuleList([cls(cs[i], cs[i + 1], k, padding=k // 2, padding_mode="circular") for i in range(len(cs) - 1)])
        else:
            nd, np_, *cs = a
            self.sa = nn.ParameterList([nn.Parameter(torch.zeros(cs[i + 1], cs[i], np_)) for i in range(len(cs) - 1)])
            self.sb = nn.ParameterList([nn.Parameter(torch.zeros(cs[i + 1], cs[i], np_, nd)) for i in range(len(cs) - 1)])
            self.sp = nn.ParameterList([nn.Parameter(torch.zeros(np_)) for _ in range(len(cs) - 1)])
            self.pw = nn.ModuleList([nn.Linear(cs[i], cs[i + 1]) for i in range(len(cs) - 1)])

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
        if aid == 3:
            h = x
            for i, c in enumerate(self.cs): h = F.gelu(c(h)) if i < len(self.cs) - 1 else c(h)
            return x + h if h.shape == x.shape else h
        nd = a[0]; h = x; dm = (-1,) if nd == 1 else (-2, -1); sp = x.shape[-nd:]
        ws = [torch.fft.rfftfreq(sp[0], 1.0 / float(sp[0]), device=x.device)] if nd == 1 else [torch.fft.fftfreq(sp[0], 1.0 / float(sp[0]), device=x.device)[:, None].expand(sp[0], sp[1] // 2 + 1), torch.fft.rfftfreq(sp[1], 1.0 / float(sp[1]), device=x.device)[None].expand(sp[0], sp[1] // 2 + 1)]
        w2 = sum(w * w for w in ws).reshape(-1)
        wf = [w.reshape(-1) for w in ws]
        for i, pw in enumerate(self.pw):
            dn = 1.0 + (F.softplus(self.sp[i]) * 0.25)[:, None] * w2[None]
            hr = torch.einsum("oip,pf->oif", self.sa[i], 1.0 / dn)
            hi = sum(torch.einsum("oip,pf->oif", self.sb[i][..., j], wf[j][None] / dn) for j in range(nd))
            xh = torch.fft.rfftn(h, dim=dm)
            yh = torch.einsum("oif,bif->bof", torch.complex(hr, hi), xh.reshape(h.shape[0], h.shape[1], -1)).reshape(h.shape[0], -1, *xh.shape[-nd:])
            ys = torch.fft.irfftn(yh, s=sp, dim=dm)
            yp = pw(h.movedim(1, -1)).movedim(-1, 1)
            h = F.gelu(ys + yp) if i < len(self.pw) - 1 else (ys + yp)
        return x + h if h.shape == x.shape else h

def _ch(c, n):
    t = torch.linspace(-1.0, 1.0, n) if n > 1 else torch.zeros(1)
    t0, t1 = torch.ones_like(t), t
    y = c[0] * t0 + (c[1] * t1 if len(c) > 1 else 0.0)
    for w in c[2:]:
        t2 = 2.0 * t * t1 - t0; y = y + w * t2; t0, t1 = t1, t2
    return y

def _bf(x, a, b, om, ps, rev=False):
    n = x.shape[-1]; k = int(round(math.log2(n)))
    u = torch.arange(n // 2, dtype=torch.float32) / float(n // 2)
    cp = torch.cos(2.0 * math.pi * om[:, None] * u[None] + ps[:, None])
    for j in range(k):
        sk = float(j) / float(max(1, k - 1))
        ag = a[0] + a[1] * sk + ((b[:, 0] + b[:, 1] * sk)[:, None] * cp).sum(0)
        st = 1 << (k - 1 - j if rev else j)
        z = x.reshape(*x.shape[:-1], -1, 2, st)
        c, s = torch.cos(ag).reshape(-1, st), torch.sin(ag).reshape(-1, st)
        x = torch.stack((c * z[..., 0, :] - s * z[..., 1, :], s * z[..., 0, :] + c * z[..., 1, :]), -2).reshape(x.shape)
    return x

def reconstruct(genome_bytes, device="cpu"):
    aid, flg, aa, ga, ps = _up(genome_bytes)
    m = _N(aid, aa)
    sw, pf, qd = ga; ch, dh, shd, fo = flg & 1, flg & 2, flg & 4, flg & 8
    om = ps[0] if fo else torch.arange(1, pf + 1, dtype=torch.float32)
    pi = 1 if fo else 0
    if shd:
        bs = ps[pi]; pi += 1
        bl0 = bs[2:2 + 2 * pf].reshape(pf, 2); br0 = bs[4 + 2 * pf:4 + 4 * pf].reshape(pf, 2)
        pl0, pr0 = bs[4 + 4 * pf:4 + 5 * pf], bs[4 + 5 * pf:4 + 6 * pf]
    tmpl, sd = m.state_dict(), {}
    for k in sorted(tmpl.keys()):
        sh, lp = tuple(tmpl[k].shape), ps[pi]; pi += 1
        if len(sh) < 2:
            sd[k] = _ch(lp, sh[0]) + (1.0 if ("lf." in k or ".0." in k or ".3." in k) and "weight" in k and aid == 2 else 0.0)
            continue
        rm, rn = sh[0], int(math.prod(sh[1:]))
        nm = 1 << max(1, int(math.ceil(math.log2(max(2, rm)))))
        nn_ = 1 << max(1, int(math.ceil(math.log2(max(2, rn)))))
        o = 0
        if shd:
            al = bs[:2] + lp[:2]; ar = bs[2 + 2 * pf:4 + 2 * pf] + lp[2:4]; o = 4; bl, br, pl, pr = bl0, br0, pl0, pr0
        else:
            al, bl, pl = lp[:2], lp[2:2 + 2 * pf].reshape(pf, 2), lp[2 + 2 * pf:2 + 3 * pf]; o = 2 + 3 * pf
            ar, br, pr = lp[o:o + 2], lp[o + 2:o + 2 + 2 * pf].reshape(pf, 2), lp[o + 2 + 2 * pf:o + 2 + 3 * pf]; o += 2 + 3 * pf
        dc = lp[o:o + qd]; o += qd
        qc = lp[o:o + 3] if ch else None; o += 3 if ch else 0
        gl = lp[o] if dh else None; o += 1 if dh else 0
        sc = lp[o]; y = torch.eye(nn_)
        for si in range(sw): y = _bf(y, ar, br, om, pr, bool(si & 1))
        if ch:
            hh = nn_ // 2; jj = torch.arange(hh, dtype=torch.float32) / float(hh)
            ph = 2.0 * math.pi * (qc[0] * jj * jj + qc[1] * jj + qc[2])
            z = y.reshape(nn_, hh, 2); c, s = torch.cos(ph), torch.sin(ph)
            y = torch.stack((c * z[..., 0] - s * z[..., 1], s * z[..., 0] + c * z[..., 1]), -1).reshape(nn_, nn_)
        y = y * _ch(dc, nn_)[None]
        for si in range(sw): y = _bf(y, al, bl, om, pl, bool(si & 1))
        if rm < nn_:
            pf_ = F.one_hot(torch.arange(nn_) % rm, rm).float().T
            w = (pf_ / pf_.sum(1, keepdim=True).sqrt()) @ y.T[:, :rn]
        else:
            w = y.T.repeat((rm + nn_ - 1) // nn_, 1)[:rm, :rn] * (float(nn_) / float(rm)) ** 0.5
        if dh:
            ag = 2.0 * math.pi * (torch.arange(rm, dtype=torch.float32)[:, None] / float(rm)) * (torch.arange(rn, dtype=torch.float32)[None] / float(rn)) * float(min(rm, rn))
            w = w + gl * ((torch.cos(ag) + torch.sin(ag)) / math.sqrt(float(max(rm, rn))))
        sd[k] = (w * sc * math.sqrt(2.0 * float(nn_) / float(max(1, rn)))).reshape(sh)
    m.load_state_dict(sd)
    return m.to(device)
