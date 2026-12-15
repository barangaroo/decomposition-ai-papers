import math, struct, torch

def _dct_orth(m, n, device="cpu"):
    k = max(m, n)
    i = torch.arange(k, dtype=torch.float32, device=device).unsqueeze(1)
    j = torch.arange(k, dtype=torch.float32, device=device).unsqueeze(0)
    M = torch.cos(math.pi * (j + 0.5) * i / float(k)) * math.sqrt(2.0 / float(k))
    M[0].mul_(1.0 / math.sqrt(2.0))
    return M[:m, :n].contiguous()

def _gabor_2d_morpho(n_filt, sz, device="cpu"):
    xs = torch.linspace(-1.0, 1.0, sz, device=device)
    yy, xx = torch.meshgrid(xs, xs, indexing="ij")
    rows = []
    phi = 0.5 * (1.0 + math.sqrt(float(5)))
    for k in range(n_filt):
        th = 2.0 * math.pi * ((float(k) * (phi - 1.0)) % 1.0)
        freq = (float(3) + float(9) * (float((k * 7) % 13) / float(12))) * 0.5
        cx = (float(-13) + float(26) * (float((k * 11 + 3) % 17) / float(16))) / float(20)
        cy = (float(-13) + float(26) * (float((k * 13 + 5) % 19) / float(18))) / float(20)
        sig = (float(7) + float(9) * (float(k % 5) / float(4))) / float(25)
        xr = (xx - cx) * math.cos(th) + (yy - cy) * math.sin(th)
        yr = -(xx - cx) * math.sin(th) + (yy - cy) * math.cos(th)
        env = torch.exp(-(xr * xr + yr * yr) / (2.0 * sig * sig))
        ph = 0.0 if (k % 2 == 0) else (0.5 * math.pi)
        f = env * torch.cos(math.pi * freq * xr + ph)
        f = f - f.mean()
        rows.append((f / f.norm().clamp(min=1e-6)).reshape(-1))
    W = torch.stack(rows, dim=0)
    # Pure MPS-native Newton-Schulz polar orthogonalization (zero CPU fallback!)
    X = W / W.norm().clamp(min=1e-6)
    eye = torch.eye(n_filt, device=device)
    for _ in range(10):
        X = 0.5 * (float(3) * eye - X @ X.t()) @ X
    return X.contiguous()

def _smooth_regime1_seed(m, n, device="cpu"):
    u = torch.linspace(-1.0, 1.0, m, device=device).unsqueeze(1)
    v = torch.linspace(-1.0, 1.0, n, device=device).unsqueeze(0)
    W = torch.exp(-2.0 * (u - v) * (u - v)) - 0.5 * torch.exp(-float(3) * 0.5 * (u + v) * (u + v))
    return W * (math.sqrt(float(min(m, n))) / W.norm().clamp(min=1e-6))

def reconstruct(g, device="cpu"):
    assert g[:4] == b"PCM1"
    rule_id, seed_id, n_inf, n_coeff = struct.unpack_from(">BBBB", g, 4)
    coeffs = list(struct.unpack_from(f">{n_coeff}e", g, 8))
    return {
        "rule_id": int(rule_id),
        "seed_id": int(seed_id),
        "n_inf": int(n_inf),
        "coeffs": [float(c) for c in coeffs],
        "genome_raw_bits": len(g) * 8,
    }

decode_plasticity_genome = reconstruct

def build_seed_weights(din, hid, dout, seed_id, vision_2d=False, device="cpu"):
    sz = math.isqrt(din)
    if seed_id == 0:
        W1 = _gabor_2d_morpho(hid, sz, device=device) if (vision_2d and sz * sz == din and sz >= 4) else _dct_orth(hid, din, device=device)
        W2 = _dct_orth(dout, hid, device=device) * math.sqrt(float(dout) / float(hid))
    elif seed_id == 1:
        W1 = _smooth_regime1_seed(hid, din, device=device)
        W2 = _smooth_regime1_seed(dout, hid, device=device) * math.sqrt(float(dout) / float(hid))
    else:
        W1 = _dct_orth(hid, din, device=device)
        W2 = _dct_orth(dout, hid, device=device) * math.sqrt(float(dout) / float(hid))
    return W1, torch.zeros(hid, device=device), W2, torch.zeros(dout, device=device)
