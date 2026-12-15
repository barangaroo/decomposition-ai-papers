import math, struct, torch, torch.nn.functional as F

def _det_seed_2d(C, k, device="cpu"):
    # Deterministic non-PRNG quadratic-phase chirp seed breaking spatial/channel symmetry
    i = torch.arange(C, dtype=torch.float32, device=device).unsqueeze(1)
    j = torch.arange(k * k, dtype=torch.float32, device=device).unsqueeze(0)
    phi = 0.5 * (1.0 + math.sqrt(float(5)))
    W = torch.sin(2.0 * math.pi * ((i + 1.0) * (j + 1.0) * (phi - 1.0) + 0.5 * (i * i + j * j) / float(C + k * k)))
    W = W - W.mean(dim=1, keepdim=True)
    return (W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)).contiguous()

def _laplacian_2d(W4):
    # Discrete 5-point 2D spatial Laplacian with replicate boundary padding
    p = F.pad(W4, (1, 1, 1, 1), mode="replicate")
    return p[:, :, :-2, 1:-1] + p[:, :, 2:, 1:-1] + p[:, :, 1:-1, :-2] + p[:, :, 1:-1, 2:] - float(4) * W4

def self_assemble_sh_stiefel(g, C, k, device="cpu"):
    assert g[:4] == b"HAM1" and g[4] == 0
    steps, = struct.unpack_from(">H", g, 5)
    a_sh, k0, a_iso, a_dw, lr = struct.unpack_from(">5e", g, 7)
    a_sh, k0, a_iso, a_dw, lr = float(a_sh), float(k0), float(a_iso), float(a_dw), float(lr)
    W = _det_seed_2d(C, k, device=device).clone().detach().requires_grad_(True)
    eye = torch.eye(C, device=device)
    c2 = 1.0 / float(k * k)
    energies = []
    for t in range(int(steps)):
        W4 = W.view(C, 1, k, k)
        sh_res = _laplacian_2d(W4) + (k0 * k0) * W4
        e_sh = 0.5 * a_sh * sh_res.pow(2).sum()
        G = W @ W.t()
        e_iso = 0.25 * a_iso * (G - eye).pow(2).sum()
        e_dw = 0.25 * a_dw * (W.pow(2) - c2).pow(2).sum()
        E = e_sh + e_iso + e_dw
        if t in (0, int(steps) // 2, int(steps) - 1):
            energies.append(float(E.item()))
        grad, = torch.autograd.grad(E, W)
        with torch.no_grad():
            W.sub_(grad.clamp(-float(5), float(5)), alpha=lr)
            W.sub_(W.mean(dim=1, keepdim=True))
    with torch.no_grad():
        W_out = W.detach()
        W_out = W_out / W_out.norm(dim=1, keepdim=True).clamp(min=1e-6)
    return W_out.view(C, 1, k, k).contiguous(), energies

def self_assemble_frame(g, M, N, device="cpu"):
    assert g[:4] == b"HAM1" and g[4] == 1
    steps, p_exp = struct.unpack_from(">HB", g, 5)
    a_iso, a_coh, lr = struct.unpack_from(">3e", g, 8)
    a_iso, a_coh, lr = float(a_iso), float(a_coh), float(lr)
    i = torch.arange(M, dtype=torch.float32, device=device).unsqueeze(1)
    j = torch.arange(N, dtype=torch.float32, device=device).unsqueeze(0)
    phi = 0.5 * (1.0 + math.sqrt(float(5)))
    W = torch.cos(2.0 * math.pi * ((i + 1.0) * (j + 1.0) * (phi - 1.0) + (i * i) / float(M + 1)))
    W = (W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)).clone().detach().requires_grad_(True)
    eye_m = torch.eye(M, device=device)
    eye_n = torch.eye(N, device=device)
    scale_iso = float(M) / float(N)
    energies = []
    for t in range(int(steps)):
        Wn = W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)
        G_m = Wn @ Wn.t()
        off = G_m * (1.0 - eye_m)
        e_coh = (a_coh / float(2 * p_exp)) * off.abs().pow(2 * int(p_exp)).sum()
        G_n = Wn.t() @ Wn
        e_iso = 0.25 * a_iso * (G_n - scale_iso * eye_n).pow(2).sum()
        E = e_coh + e_iso
        if t in (0, int(steps) // 2, int(steps) - 1):
            energies.append(float(E.item()))
        grad, = torch.autograd.grad(E, W)
        with torch.no_grad():
            W.sub_(grad.clamp(-float(5), float(5)), alpha=lr)
    with torch.no_grad():
        Wn = W.detach() / W.detach().norm(dim=1, keepdim=True).clamp(min=1e-6)
    return Wn.contiguous(), energies

def reconstruct(g, device="cpu"):
    if g[4] == 0:
        return self_assemble_sh_stiefel(g, 32, 7, device=device)[0]
    return self_assemble_frame(g, 64, 32, device=device)[0]
