"""Compact standalone zero-training algebraic ReLU circuit compiler (Phase 2 Stream 1).

Generates exact 2-layer ReLU MLPs from 2-8 byte algebraic genomes with ZERO training,
ZERO PRNG, and ZERO task-name branching:
  - family 0 (Rank-1 Alternating/Step ReLU Functional):
      genome = [0, n_lo, n_hi, t0_lo, t0_hi, cnt_lo, cnt_hi, alt_flag] (8 bytes, n <= 65535)
      -> W1 = 1_{count x n}, b1_k = -(t0 + k),
      W2 = alternating (+1, -2, +2, ...) if alt_flag else (+1, -1).
  - family 1 (Symmetric-Group Binary Permutation-Rep 1-ReLU Matrix Multiplier):
      genome = [1, d] (2 bytes) -> lexicographic permutations of {0..d-1}, binary
      matrices P_p, and exact 1-ReLU multiplication a*b = ReLU(a + b - 1) folded into
      Linear(2*|S_d|, d^3) -> ReLU -> Linear(d^3, |S_d|).
"""
import torch
import torch.nn as nn


def _lex_perms(elems):
    if len(elems) <= 1:
        return [tuple(elems)]
    out = []
    for i in range(len(elems)):
        head = elems[i]
        rest = elems[:i] + elems[i + 1 :]
        for tail in _lex_perms(rest):
            out.append((head,) + tail)
    return out


class AlgebraicReluMLP(nn.Module):
    def __init__(self, in_dim, hid_dim, out_dim):
        super().__init__()
        self.fc1 = nn.Linear(in_dim, hid_dim, bias=True)
        self.fc2 = nn.Linear(hid_dim, out_dim, bias=False)

    def forward(self, x):
        return self.fc2(torch.relu(self.fc1(x)))


def reconstruct(genome, device="cpu"):
    fam = int(genome[0])
    if fam == 0:
        n = int(genome[1]) | (int(genome[2]) << 8)
        t0 = int(genome[3]) | (int(genome[4]) << 8)
        count = int(genome[5]) | (int(genome[6]) << 8)
        alt = int(genome[7])
        model = AlgebraicReluMLP(n, count, 1)
        with torch.no_grad():
            model.fc1.weight.fill_(1.0)
            model.fc1.bias.copy_(-torch.arange(t0, t0 + count, dtype=torch.float32))
            if alt:
                w2 = torch.tensor(
                    [1.0] + [2.0 * (-1.0 if (k % 2 == 1) else 1.0) for k in range(1, count)],
                    dtype=torch.float32,
                )
            else:
                w2 = torch.tensor([1.0, -1.0][:count], dtype=torch.float32)
            model.fc2.weight.copy_(w2.view(1, count))
        return model.to(device)

    if fam == 1:
        d = int(genome[1])
        perms = _lex_perms(list(range(d)))
        order = len(perms)
        hid = d * d * d
        e_rep = torch.zeros((order, d * d), dtype=torch.float32)
        for idx, p in enumerate(perms):
            for col, row in enumerate(p):
                e_rep[idx, row * d + col] = 1.0

        w1_mat = torch.zeros((hid, 2 * d * d), dtype=torch.float32)
        w_mid = torch.zeros((d * d, hid), dtype=torch.float32)
        h_idx = 0
        for r in range(d):
            for c in range(d):
                out_pos = r * d + c
                for k in range(d):
                    w1_mat[h_idx, r * d + k] = 1.0
                    w1_mat[h_idx, d * d + k * d + c] = 1.0
                    w_mid[out_pos, h_idx] = 1.0
                    h_idx += 1

        model = AlgebraicReluMLP(2 * order, hid, order)
        with torch.no_grad():
            w1_l = w1_mat[:, : d * d] @ e_rep.T
            w1_r = w1_mat[:, d * d :] @ e_rep.T
            model.fc1.weight.copy_(torch.cat([w1_l, w1_r], dim=1))
            model.fc1.bias.fill_(-1.0)
            model.fc2.weight.copy_(e_rep @ w_mid)
        return model.to(device)

    raise ValueError(f"Unsupported algebraic family id: {fam}")
