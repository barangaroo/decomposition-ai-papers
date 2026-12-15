import struct, torch as T

def _poly2(x):
    # Generic degree-2 basis [1, x, x_i * x_j (i <= j)] for arbitrary state dim d
    B, d = x.shape
    cols = [T.ones(B, 1, device=x.device, dtype=x.dtype), x]
    for i in range(d):
        cols.append(x[:, i:i + 1] * x[:, i:])
    return T.cat(cols, dim=1)

def reconstruct(g, device="cpu"):
    assert g[:4] == b"WM20"
    mode, steps, horizon = struct.unpack_from(">BHB", g, 4)
    eta, lam, gamma, gain = [float(v) for v in struct.unpack_from(">4e", g, 8)]
    def adapt_and_predict(ep):
        with T.no_grad():
            o, a, no, r = ep["support_obs"], ep["support_act"], ep["support_next_obs"], ep["support_rew"]
            d = o.device
            s_sc = o.abs().max(0).values.clamp(min=1.0)
            a_sc = a.abs().max(0).values.clamp(min=1.0)
            on, non, an = o / s_sc, no / s_sc, a / a_sc
            F_dyn = T.cat([_poly2(on), an, on * an], dim=1)
            F_rew = _poly2(on)
            W_dyn = T.zeros(on.shape[1], F_dyn.shape[1], device=d)
            W_rew = T.zeros(1, F_rew.shape[1], device=d)
            if mode != 4:
                d_tgt = non - on
                n = float(o.shape[0])
                for _ in range(steps):
                    W_dyn = (1.0 - lam) * W_dyn + (eta / n) * ((d_tgt - F_dyn @ W_dyn.t()).t() @ F_dyn)
                    W_rew = (1.0 - lam) * W_rew + (eta / n) * ((r - F_rew @ W_rew.t()).t() @ F_rew)
            else:
                # Zero-plasticity control: fixed constant-gain linear feedback on raw observations
                W_dyn = None
            acts = T.linspace(-1.0, 1.0, 3, device=d)
            plans = [(a0, a1) for a0 in acts for a1 in acts]
            def pol(obs):
                B = obs.shape[0]
                if W_dyn is None:
                    return (obs[:, 0:1] * 0.0 + obs[:, -1:] * 0.5)
                sn0 = obs / s_sc
                best_v = T.full((B,), -1e9, device=d)
                best_a = T.zeros(B, device=d)
                mid = max(1, horizon // 2)
                for a0, a1 in plans:
                    sn = sn0.clone()
                    val = T.zeros(B, device=d)
                    disc = 1.0
                    for h in range(horizon):
                        ac = (a0 if h < mid else a1).expand(B, 1)
                        fd = T.cat([_poly2(sn), ac, sn * ac], dim=1)
                        sn = (sn + fd @ W_dyn.t()).clamp(-2.0, 2.0)
                        val = val + disc * (_poly2(sn) @ W_rew.t()).squeeze(-1)
                        disc = disc * gamma
                    better = val > best_v
                    best_v = T.where(better, val, best_v)
                    best_a = T.where(better, a0, best_a)
                return (best_a * gain).unsqueeze(-1)
            return pol(ep["probe_obs"]) if "probe_obs" in ep else pol
    return adapt_and_predict
