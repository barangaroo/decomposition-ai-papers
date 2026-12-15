import math, struct, torch as T, torch.nn.functional as F

def _orth(M, it):
    tr = M.shape[0] > M.shape[1]
    X = M.t() if tr else M
    X = X / (X.norm() + 1e-6)
    I = T.eye(X.shape[0], device=X.device, dtype=X.dtype)
    for _ in range(it):
        X = 0.5 * (float(3) * I - X @ X.t()) @ X
    return X.t().contiguous() if tr else X.contiguous()

def _dct(n, k, d):
    i = T.arange(n, dtype=T.float32, device=d).unsqueeze(1)
    j = T.arange(k, dtype=T.float32, device=d).unsqueeze(0)
    return T.cos(math.pi * (i + 0.5) * j / float(n))

def _seed(din, hid, smooth, d):
    ph = 0.5 * (1.0 + math.sqrt(float(5)))
    if smooth:
        W = _dct(hid, 2, d) @ _dct(din, 2, d).t()
        return W / (W.norm() / math.sqrt(float(hid)) + 1e-6)
    s = math.isqrt(din)
    if s * s == din and s >= 8:
        g = T.linspace(-1.0, 1.0, s, device=d)
        yy, xx = T.meshgrid(g, g, indexing="ij")
        h = T.arange(hid, dtype=T.float32, device=d)
        th = h * (math.pi * (ph - 1.0))
        rd = 0.5 + (h % float(8)) * 0.5
        dx = xx.unsqueeze(0) - 0.5 * T.cos(h * ph).view(-1, 1, 1)
        dy = yy.unsqueeze(0) - 0.5 * T.sin(h * ph).view(-1, 1, 1)
        xr = dx * T.cos(th).view(-1, 1, 1) + dy * T.sin(th).view(-1, 1, 1)
        W = (T.exp(-(dx * dx + dy * dy) * 2.0) * T.cos(math.pi * rd.view(-1, 1, 1) * xr + (h % 2.0).view(-1, 1, 1) * (0.5 * math.pi))).view(hid, din)
        return _orth(W, 10)
    i = T.arange(hid, dtype=T.float32, device=d).unsqueeze(1)
    j = T.arange(din, dtype=T.float32, device=d).unsqueeze(0)
    W = (1.0 + (i % float(4)) * 0.5) * T.cos(2.0 * math.pi * (i + 1.0) * (j + 1.0) * (ph - 1.0))
    return _orth(W, 10) * math.sqrt(float(hid) / float(max(1, din)))

def reconstruct(g, device="cpu"):
    assert g[:4] == b"PC20"
    mode, hid, steps, relax = struct.unpack_from(">BHHB", g, 4)
    e1, e2, lam, alpha, sc2 = [float(v) for v in struct.unpack_from(">5e", g, 10)]
    def adapt_and_predict(ep):
        with T.no_grad():
            sx, sy, qx = ep["support_x"], ep["support_y"], ep["query_x"]
            is_cls = "n_classes" in ep
            d = sx.device
            if sx.ndim > 2:
                sx, qx = sx.flatten(1), qx.flatten(1)
            din = sx.shape[1]
            dout = int(ep["n_classes"]) if is_cls else sy.shape[1]
            W1, b1 = _seed(din, hid, mode == 1, d), T.zeros(hid, device=d)
            W2, b2 = _orth(_dct(dout, hid, d), 8) * sc2, T.zeros(dout, device=d)
            Y = F.one_hot(sy.long(), dout).float() if is_cls else sy.float()
            if mode == 4:
                return T.tanh(qx @ W1.t() + b1) @ W2.t() + b2
            n = float(sx.shape[0])
            for _ in range(steps):
                h1 = T.tanh(sx @ W1.t() + b1)
                x1 = h1.clone()
                for _ in range(relax):
                    x1 = x1 + alpha * ((Y - (x1 @ W2.t() + b2)) @ W2 - (x1 - h1))
                er = Y - (x1 @ W2.t() + b2)
                W2 = (1.0 - lam) * W2 + (e2 / n) * (er.t() @ x1)
                b2 = b2 + (e2 / n) * er.sum(0)
                g1 = (x1 - h1) * (1.0 - h1 * h1)
                W1 = (1.0 - lam) * W1 + (e1 / n) * (g1.t() @ sx)
                b1 = b1 + (e1 / n) * g1.sum(0)
            return T.tanh(qx @ W1.t() + b1) @ W2.t() + b2
    return adapt_and_predict
