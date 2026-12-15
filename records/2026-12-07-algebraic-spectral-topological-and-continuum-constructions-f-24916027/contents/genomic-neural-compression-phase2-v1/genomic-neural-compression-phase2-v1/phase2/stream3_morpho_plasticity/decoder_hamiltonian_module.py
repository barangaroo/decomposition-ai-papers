import math, struct, torch, torch.nn as nn, torch.nn.functional as F

def _lap2d(W4):
    p = F.pad(W4, (1, 1, 1, 1), mode="replicate")
    return p[:, :, :-2, 1:-1] + p[:, :, 2:, 1:-1] + p[:, :, 1:-1, :-2] + p[:, :, 1:-1, 2:] - float(4) * W4

def _assemble_sh(C, k, steps, a_sh, k0, a_iso, a_dw, lr, dev):
    i = torch.arange(C, dtype=torch.float32, device=dev).unsqueeze(1)
    j = torch.arange(k * k, dtype=torch.float32, device=dev).unsqueeze(0)
    phi = 0.5 * (1.0 + math.sqrt(float(5)))
    W = torch.sin(2.0 * math.pi * ((i + 1.0) * (j + 1.0) * (phi - 1.0) + 0.5 * (i * i + j * j) / float(C + k * k)))
    W = W - W.mean(dim=1, keepdim=True)
    with torch.enable_grad():
        W = (W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)).clone().detach().requires_grad_(True)
        eye = torch.eye(C, device=dev)
        c2 = 1.0 / float(k * k)
        for _ in range(steps):
            W4 = W.view(C, 1, k, k)
            sh = _lap2d(W4) + (k0 * k0) * W4
            G = W @ W.t()
            E = 0.5 * a_sh * sh.pow(2).sum() + 0.25 * a_iso * (G - eye).pow(2).sum() + 0.25 * a_dw * (W.pow(2) - c2).pow(2).sum()
            g, = torch.autograd.grad(E, W)
            with torch.no_grad():
                W.sub_(g.clamp(-float(5), float(5)), alpha=lr)
                W.sub_(W.mean(dim=1, keepdim=True))
    with torch.no_grad():
        Wo = W.detach()
        Wo = Wo / Wo.norm(dim=1, keepdim=True).clamp(min=1e-6)
    return Wo.view(C, 1, k, k).contiguous()

def _assemble_frame(M, N, steps, p_exp, a_iso, a_coh, lr, dev):
    i = torch.arange(M, dtype=torch.float32, device=dev).unsqueeze(1)
    j = torch.arange(N, dtype=torch.float32, device=dev).unsqueeze(0)
    phi = 0.5 * (1.0 + math.sqrt(float(5)))
    W = torch.cos(2.0 * math.pi * ((i + 1.0) * (j + 1.0) * (phi - 1.0) + (i * i) / float(M + 1)))
    with torch.enable_grad():
        W = (W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)).clone().detach().requires_grad_(True)
        em = torch.eye(M, device=dev)
        en = torch.eye(N, device=dev)
        sc = float(M) / float(N)
        for _ in range(steps):
            Wn = W / W.norm(dim=1, keepdim=True).clamp(min=1e-6)
            off = (Wn @ Wn.t()) * (1.0 - em)
            E = (a_coh / float(2 * p_exp)) * off.abs().pow(2 * p_exp).sum() + 0.25 * a_iso * (Wn.t() @ Wn - sc * en).pow(2).sum()
            g, = torch.autograd.grad(E, W)
            with torch.no_grad():
                W.sub_(g.clamp(-float(5), float(5)), alpha=lr)
    with torch.no_grad():
        Wo = W.detach()
        return (Wo / Wo.norm(dim=1, keepdim=True).clamp(min=1e-6)).contiguous()

def reconstruct(g, device="cpu"):
    assert g[:4] == b"HM20"
    mode = g[4]
    if mode == 0:
        C, k, steps = struct.unpack_from(">BBH", g, 5)
        a_sh, k0, a_iso, a_dw, lr = struct.unpack_from(">5e", g, 9)
        W = _assemble_sh(C, k, steps, float(a_sh), float(k0), float(a_iso), float(a_dw), float(lr), device)
        mod = nn.Conv2d(1, C, kernel_size=k, padding=k // 2, bias=False).to(device)
        with torch.no_grad():
            mod.weight.copy_(W)
        return mod
    M, N, steps, p_exp = struct.unpack_from(">BBHB", g, 5)
    a_iso, a_coh, lr = struct.unpack_from(">3e", g, 10)
    W = _assemble_frame(M, N, steps, p_exp, float(a_iso), float(a_coh), float(lr), device)
    mod = nn.Linear(N, M, bias=False).to(device)
    with torch.no_grad():
        mod.weight.copy_(W)
    return mod
