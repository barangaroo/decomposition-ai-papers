import math, struct, numpy as np, torch, torch.nn as nn, torch.nn.functional as F

def _rans_dec(b, n, k, fr):
    cdf = np.zeros(k, np.int64); cdf[1:] = np.cumsum(fr[:-1])
    lut = np.repeat(np.arange(k, dtype=np.uint32), fr)
    x = int.from_bytes(b[:4], "little"); p = 4; lim = 1 << 16; u = np.empty(n, np.uint32)
    for i in range(n):
        r = x & 255; s = int(lut[r]); u[i] = s
        x = int(fr[s]) * (x >> 8) + r - int(cdf[s])
        while x < lim and p < len(b): x = (x << 8) | b[p]; p += 1
    return u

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
        elif bw >= 32:
            rbw = bw - 32; k = 1 << rbw
            (sc, nb) = struct.unpack_from("<eH", g, o); o += 4
            fr = np.frombuffer(g[o:o + k], np.uint8, k).astype(np.int64); o += k
            u = _rans_dec(g[o:o + nb], n, k, fr); o += nb
            v = (np.where(u > 0, 1.0, -1.0) if rbw == 1 else u.astype(np.float32) - float((1 << (rbw - 1)) - 1)) * float(sc)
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

def _fw(x):
    n, h = x.shape[-1], 1
    while h < n:
        z = x.reshape(*x.shape[:-1], -1, 2, h)
        x = torch.stack((z[..., 0, :] + z[..., 1, :], z[..., 0, :] - z[..., 1, :]), -2).reshape(*x.shape[:-1], n); h *= 2
    return x * (float(n) ** -0.5)

def _gfm(a, b, q, poly):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1
        if a & q: a ^= poly
        b >>= 1
    return r

def _gold_signs(m, poly, nb, r_off=0):
    q = 1 << m
    tr = []
    for x in range(q):
        s, c = 0, x
        for _ in range(m): s ^= c; c = _gfm(c, c, q, poly)
        tr.append(s)
    x2 = [_gfm(x, x, q, poly) for x in range(q)]
    x3 = [_gfm(x2[x], x, q, poly) for x in range(q)]
    x5 = [_gfm(x2[x2[x]], x, q, poly) for x in range(q)]
    t3 = np.array([[tr[_gfm(1 << j, x3[x], q, poly)] for x in range(q)] for j in range(m)], np.uint8)
    t5 = np.array([[tr[_gfm(1 << j, x5[x], q, poly)] for x in range(q)] for j in range(m)], np.uint8)
    rs = np.arange(nb, dtype=np.int64) + int(r_off)
    r1 = (rs % (q - 1)) + 1
    r2 = rs // (q - 1)
    bits = np.zeros((nb, q), np.uint8)
    for j in range(m):
        bits ^= ((r1[:, None] >> j) & 1).astype(np.uint8) * t3[j][None]
        bits ^= ((r2[:, None] >> j) & 1).astype(np.uint8) * t5[j][None]
    return torch.from_numpy(np.where(bits == 0, 1.0, -1.0).astype(np.float32))

def _ct(k, m, poly):
    q = 1 << m; n = q ** k
    mt = np.array([[_gfm(u, v, q, poly) for v in range(q)] for u in range(q)], np.int64)
    iv = [0] + [next(v for v in range(1, q) if mt[u, v] == 1) for u in range(1, q)]
    tr = []
    for u in range(q):
        s, c = 0, u
        for _ in range(m): s ^= c; c = int(mt[c, c])
        tr.append(s)
    tt = np.array([[tr[int(mt[u, v])] for v in range(q)] for u in range(q)], np.uint8)
    dg = np.stack([(np.arange(n) // (q ** (k - 1 - p))) % q for p in range(k)], 1)
    qx = np.zeros(n, np.uint8); qy = np.zeros(n, np.uint8); qxy = np.zeros((n, n), np.uint8)
    for a in range(k):
        for b in range(a + 1, k):
            qx ^= tt[mt[iv[a ^ b], dg[:, a]], dg[:, b]]; qy ^= tt[mt[iv[(k + a) ^ (k + b)], dg[:, a]], dg[:, b]]
        for b in range(k):
            qxy ^= tt[mt[iv[a ^ (k + b)], dg[:, a]][:, None], dg[:, b][None]]
    return torch.from_numpy((np.where((qx[:, None] ^ qy[None] ^ qxy) == 0, 1.0, -1.0) / math.sqrt(float(n))).astype(np.float32))

def reconstruct(genome_bytes, device="cpu"):
    aid, flg, aa, ga, ps = _up(genome_bytes)
    m = _N(aid, aa); d, gm, gpoly, ck, cm, cpoly = ga; z = ps[0]; gs = ps[1] if (flg & 4) else None
    tmpl = m.state_dict(); ks = sorted(tmpl.keys()); tot = sum(int(tmpl[k].numel()) for k in ks)
    wc = _ct(ck, cm, cpoly) if (flg & 1) else None
    ms = wc.shape[0] if wc is not None else (1 << gm)
    nc = max(1, (d + ms - 1) // ms)
    u = torch.zeros(nc * ms); u[:d] = z[:d]; u = u.reshape(nc, ms)
    nb = (tot + ms - 1) // ms
    sg = _gold_signs(gm, gpoly, nb, 0)
    ub = u[torch.arange(nb) % nc] * sg
    th = (ub @ wc if wc is not None else _fw(ub)).reshape(-1)[:tot]
    if flg & 2:
        s0 = _gold_signs(gm, gpoly, nb, nb + ms)
        t0 = (s0 @ wc if wc is not None else _fw(s0)).reshape(-1)[:tot]
    else:
        t0 = None
    sd, off = {}, 0
    for idx, k in enumerate(ks):
        sh = tuple(tmpl[k].shape); nm = int(tmpl[k].numel())
        fi = int(math.prod(sh[1:])) if len(sh) >= 2 else max(1, nm)
        sc = (math.sqrt(2.0 / float(fi)) if len(sh) >= 2 else 1.0 / float(10)) * (float(gs[idx]) if gs is not None else 1.0)
        sl = th[off:off + nm] * (sc * math.sqrt(float(ms) / float(max(1, min(d, ms)))))
        if t0 is not None and len(sh) >= 2: sl = sl + t0[off:off + nm] * math.sqrt(2.0 / float(fi))
        if len(sh) == 1 and ("lf." in k or ".0." in k or ".3." in k) and "weight" in k and aid == 2: sl = sl + 1.0
        sd[k] = sl.reshape(sh); off += nm
    m.load_state_dict(sd)
    return m.to(device)
