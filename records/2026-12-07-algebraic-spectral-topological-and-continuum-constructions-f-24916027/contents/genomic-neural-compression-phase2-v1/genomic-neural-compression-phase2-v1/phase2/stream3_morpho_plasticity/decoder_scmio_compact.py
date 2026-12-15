import math, struct, zlib, lzma, torch, torch.nn as nn

def _u(b, n, bits, sc):
    if bits == 0:
        return torch.zeros(n)
    q = (1 << (bits - 1)) - 1
    out = []
    acc = nb = pos = 0
    m = (1 << bits) - 1
    while len(out) < n:
        while nb < bits:
            acc = (acc << 8) | b[pos]
            pos += 1
            nb += 8
        nb -= bits
        out.append(((acc >> nb) & m) - q)
    return torch.tensor(out, dtype=torch.float32) * (sc / max(1, q))

def _phi1d(H, B):
    u = (torch.arange(H, dtype=torch.float32) + 0.5) / float(H)
    w = torch.full((H,), 1.0 / float(H))
    cols = [torch.ones(H)]
    s2 = math.sqrt(2.0)
    for k in range(1, B + 1):
        a = 2.0 * math.pi * float(k) * u
        cols.append(s2 * torch.cos(a))
        cols.append(s2 * torch.sin(a))
    return torch.stack(cols, dim=1), w

def _phi2d_mat(R, C, Bi, dev):
    # Separable 2D periodic Fourier basis on [0,1]^2 with midpoint quadrature
    pr, wr = _phi1d(R, Bi)
    pc, wc = _phi1d(C, Bi)
    return (pr * wr.unsqueeze(1)).to(dev), (pc * wc.unsqueeze(1)).to(dev)

class _Act(nn.Module):
    def __init__(self, aid):
        super().__init__()
        self.aid = aid
    def forward(self, x):
        if self.aid == 0:
            return torch.relu(x)
        if self.aid == 1:
            return torch.tanh(x)
        if self.aid == 2:
            return torch.nn.functional.gelu(x)
        return x * torch.sigmoid(x)

class _SCMIO_Net(nn.Module):
    def __init__(self, dims, aid, kind, Bi):
        super().__init__()
        self.kind = kind
        self.Bi = Bi
        self.ls = nn.ModuleList([nn.Linear(dims[i], dims[i + 1]) for i in range(len(dims) - 1)])
        self.act = _Act(aid)
    def forward(self, x):
        if self.kind == 1:
            if x.ndim == 2:
                s = math.isqrt(x.shape[1])
                x = x.view(x.shape[0], 1, s, s)
            elif x.ndim == 3:
                x = x.unsqueeze(1)
            R, C = x.shape[-2], x.shape[-1]
            Ur, Uc = _phi2d_mat(R, C, self.Bi, x.device)
            # Project [N, ch, R, C] -> [N, ch, Mr, Mc] via continuous 2D quadrature
            z = torch.matmul(Ur.t(), torch.matmul(x, Uc))
            x = z.flatten(1)
        elif x.ndim > 2:
            x = x.flatten(1)
        for i, l in enumerate(self.ls):
            x = l(x)
            if i + 1 < len(self.ls):
                x = self.act(x)
        return x

def reconstruct(g, device="cpu", override_width=None):
    assert g[:4] == b"SC20"
    cm = g[4]
    raw = g[5:] if cm == 0 else (zlib.decompress(g[5:]) if cm == 1 else lzma.decompress(g[5:]))
    off = 0
    kind, aid, B, Bi, bw, n_hid = struct.unpack_from(">BBBBBB", raw, off)
    off += 6
    din, dout, H0 = struct.unpack_from(">HHH", raw, off)
    off += 6
    H = int(override_width) if override_width is not None else int(H0)
    M = 2 * B + 1
    U, wq = _phi1d(H, B)
    UW = U * wq.unsqueeze(1)
    eff_in = ((2 * Bi + 1) ** 2) * din if kind == 1 else din
    def rd(n):
        nonlocal off
        sc, = struct.unpack_from(">e", raw, off)
        off += 2
        nb = (n * bw + 7) // 8
        t = _u(raw[off:off + nb], n, bw, float(sc))
        off += nb
        return t
    dims = [eff_in] + [H] * n_hid + [dout]
    net = _SCMIO_Net(dims, aid, kind, Bi)
    with torch.no_grad():
        A1 = rd(M * eff_in).view(M, eff_in)
        b1 = rd(M)
        net.ls[0].weight.copy_(U @ A1)
        net.ls[0].bias.copy_(U @ b1)
        for li in range(1, n_hid):
            K = rd(M * M).view(M, M)
            bl = rd(M)
            net.ls[li].weight.copy_(U @ (K @ UW.t()))
            net.ls[li].bias.copy_(U @ bl)
        Ao = rd(dout * M).view(dout, M)
        bo = rd(dout)
        net.ls[-1].weight.copy_(Ao @ UW.t())
        net.ls[-1].bias.copy_(bo)
    return net.to(device)
