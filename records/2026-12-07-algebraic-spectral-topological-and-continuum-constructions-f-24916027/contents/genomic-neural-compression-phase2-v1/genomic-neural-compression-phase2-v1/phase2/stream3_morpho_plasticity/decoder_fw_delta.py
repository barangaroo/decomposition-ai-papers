import struct, torch as T, torch.nn.functional as F

def reconstruct(g, device="cpu"):
    assert g[:4] == b"FW20"
    mode, steps = struct.unpack_from(">BH", g, 4)
    e_seq, e_ep, inh = [float(v) for v in struct.unpack_from(">3e", g, 7)]
    def adapt_and_predict(ep):
        with T.no_grad():
            sx, sy, sm = ep["support_x"], ep["support_y"], ep["support_mask"]
            qx, V = ep["query_x"], int(ep["vocab_size"])
            d = sx.device
            def ret(inp):
                B, L = inp.shape
                M = T.zeros(B, V, V, device=d)
                ar = T.arange(B, device=d)
                for t in range((L - 2) // 2):
                    k = inp[:, 2 * t].clamp(0, V - 1)
                    v = inp[:, 2 * t + 1].clamp(0, V - 1)
                    pr = M[ar, :, k]
                    M[ar, :, k] = pr + e_seq * (F.one_hot(v, V).float() - pr)
                return M[ar, :, inp[:, -1].clamp(0, V - 1)]
            hs, hq = ret(sx), ret(qx)
            out = T.zeros(qx.shape[0], qx.shape[1], V, device=d)
            if mode == 4:
                out[:, -1, :] = hq
                return out
            W = T.zeros(V, V, device=d)
            Y = F.one_hot(sy[sm].clamp(0, V - 1), V).float()
            for _ in range(steps):
                for i in range(hs.shape[0]):
                    W = W + e_ep * T.outer(Y[i] - W @ hs[i], hs[i])
            un = (1.0 - (hq @ hs.sum(0).clamp(max=1.0)).clamp(max=1.0)).unsqueeze(-1)
            out[:, -1, :] = hq @ W.t() - inh * un * Y.sum(0).clamp(max=1.0).unsqueeze(0)
            return out
    return adapt_and_predict
