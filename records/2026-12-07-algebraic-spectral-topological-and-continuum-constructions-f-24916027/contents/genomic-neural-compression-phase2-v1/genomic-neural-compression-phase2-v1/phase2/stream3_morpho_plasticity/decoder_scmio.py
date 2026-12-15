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

def _phi(H, B, qmode):
    if qmode == 0:
        u = (torch.arange(H, dtype=torch.float32) + 0.5) / float(H)
        w = torch.full((H,), 1.0 / float(H))
    else:
        u = torch.linspace(0.0, 1.0, H)
        w = torch.full((H,), 1.0 / float(H))
    cols = [torch.ones(H)]
    s2 = math.sqrt(2.0)
    for k in range(1, B + 1):
        a = 2.0 * math.pi * float(k) * u
        cols.append(s2 * torch.cos(a))
        cols.append(s2 * torch.sin(a))
    return torch.stack(cols, dim=1), w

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

class _SCMIO_MLP(nn.Module):
    def __init__(self, dims, act_id, flat):
        super().__init__()
        self.flat = flat
        self.ls = nn.ModuleList([nn.Linear(dims[i], dims[i + 1]) for i in range(len(dims) - 1)])
        self.act = _Act(act_id)
    def forward(self, x):
        if self.flat and x.ndim > 2:
            x = x.flatten(1)
        for i, l in enumerate(self.ls):
            x = l(x)
            if i + 1 < len(self.ls):
                x = self.act(x)
        return x

def reconstruct(g, device="cpu", override_width=None):
    assert g[:4] == b"SCM1"
    cm = g[4]
    raw = g[5:] if cm == 0 else (zlib.decompress(g[5:]) if cm == 1 else lzma.decompress(g[5:]))
    off = 0
    kind, aid, qm, B, bw, flat, n_hid = struct.unpack_from(">BBBBBBB", raw, off)
    off += 7
    din, dout, H0 = struct.unpack_from(">HHH", raw, off)
    off += 6
    H = int(override_width) if override_width is not None else int(H0)
    M = 2 * B + 1
    U, wq = _phi(H, B, qm)
    UW = U * wq.unsqueeze(1)
    def rd(n):
        nonlocal off
        sc, = struct.unpack_from(">e", raw, off)
        off += 2
        nb = (n * bw + 7) // 8
        t = _u(raw[off:off + nb], n, bw, float(sc))
        off += nb
        return t
    dims = [din] + [H] * n_hid + [dout]
    net = _SCMIO_MLP(dims, aid, bool(flat))
    with torch.no_grad():
        A1 = rd(M * din).view(M, din)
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
