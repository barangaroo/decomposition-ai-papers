#!/usr/bin/env python3
"""Draw Figure 1 of the paper and write the data it plots (fig1_data.json).

Panel (a): the exact value C_alpha(r; d) / log r of Theorem 2 against the order alpha:
(2 alpha - 1)/(alpha - 1) at alpha = 2, 3, ..., 8 and +infinity at every other alpha > 0.
Panel (b): M_alpha(V_m Psi_m) / log 2 for the controlled-Hadamard family
V_m = |0><0| (x) I + |1><1| (x) H^{(x) m} on the stabilizer input |+> (x) |0^m>, m = 1..8,
computed by summing |<Psi'|P|Psi'>|^{2 alpha} over all 4^{m+1} Pauli operators (double precision).
For alpha = 2, 3 the values approach 3 and 5/2 (Theorem 2); for alpha = 1/2, 1 they grow
without bound, linearly in m (Theorem 2, part 2a).
Usage: python3 make_fig1.py   (numpy for the data; matplotlib to draw fig1.pdf)
"""
import json
import math

import numpy as np

ALPHAS = [0.5, 1.0, 2.0, 3.0]
MS = list(range(1, 9))


def walsh(v):
    """Unnormalized Walsh-Hadamard transform along the last axis (length 2^n)."""
    v = v.copy()
    h = 1
    n = v.shape[-1]
    while h < n:
        v = v.reshape(v.shape[:-1] + (n // (2 * h), 2, h))
        a = v[..., 0, :].copy()
        b = v[..., 1, :].copy()
        v[..., 0, :] = a + b
        v[..., 1, :] = a - b
        v = v.reshape(v.shape[:-3] + (n,))
        h *= 2
    return v


def pauli_expectations_abs(psi):
    """|<psi| X^a Z^b |psi>| for all a, b in F_2^n (array indexed [a, b])."""
    n_states = psi.shape[0]
    idx = np.arange(n_states)
    out = np.empty((n_states, n_states))
    for a in range(n_states):
        g = np.conj(psi[idx ^ a]) * psi  # <x+a| ... |x> products; sum_x (-1)^{b.x} g(x)
        out[a] = np.abs(walsh(g.astype(complex)))
    return out


def stabilizer_moment(psi, alpha):
    e = pauli_expectations_abs(psi)
    return float(np.sum(e ** (2 * alpha)) / psi.shape[0])


def m1(psi):
    e2 = pauli_expectations_abs(psi) ** 2
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(e2 > 0, e2 * np.log(e2), 0.0)
    return float(-np.sum(t) / psi.shape[0])


def controlled_hadamard_output(m):
    dim = 2 ** m
    s0 = np.zeros(dim, dtype=complex)
    s0[0] = 1.0
    s1 = np.full(dim, 2 ** (-m / 2), dtype=complex)
    # control qubit is the most significant bit: index = c * 2^m + x
    return np.concatenate([s0, s1]) / math.sqrt(2)


def data():
    rows = {}
    for alpha in ALPHAS:
        vals = []
        for m in MS:
            psi = controlled_hadamard_output(m)
            if alpha == 1.0:
                val = m1(psi) / math.log(2)
            else:
                val = math.log(stabilizer_moment(psi, alpha)) / ((1 - alpha) * math.log(2))
            vals.append(val)
        rows[str(alpha)] = vals
    # exact checks of the computation against Theorem 2 (asserted)
    assert abs(rows["2.0"][3] - math.log(128 / 23) / math.log(2)) < 1e-12  # P_2 = 23/128 at m = 4
    for m_idx, m in enumerate(MS):
        assert rows["2.0"][m_idx] <= 3 + 1e-12 and rows["3.0"][m_idx] <= 2.5 + 1e-12
    return {"m": MS, "alpha": ALPHAS, "M_over_log2": rows,
            "integer_alpha": list(range(2, 9)),
            "capacity_over_log_r": [(2 * a - 1) / (a - 1) for a in range(2, 9)]}


def draw(d):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 2.9))
    # panel (a)
    ax1.axhspan(3.55, 3.95, color="0.85")
    ax1.text(4.3, 3.75, r"$+\infty$ for every $\alpha\notin\{2,3,\dots\}$", ha="center", va="center", fontsize=8)
    ax1.plot(d["integer_alpha"], d["capacity_over_log_r"], "ko", ms=5, label=r"$(2\alpha-1)/(\alpha-1)$, approached as $m\to\infty$")
    for a, c in zip(d["integer_alpha"][:3], d["capacity_over_log_r"][:3]):
        ax1.annotate(f"{c:.3g}", (a, c), textcoords="offset points", xytext=(6, 4), fontsize=8)
    ax1.axhline(2, color="0.5", ls=":", lw=1)
    ax1.set_xlim(0, 8.6)
    ax1.set_ylim(1.5, 4.0)
    ax1.set_xlabel(r"Rényi order $\alpha$")
    ax1.set_ylabel(r"$C_\alpha(r;d)\,/\,\log r$")
    ax1.set_title("(a) exact capacity (Theorem 2)", fontsize=9)
    ax1.legend(loc="lower right", fontsize=7, frameon=False)
    # panel (b)
    styles = {"0.5": ("s--", r"$\alpha=1/2$"), "1.0": ("^-.", r"$\alpha=1$"),
              "2.0": ("o-", r"$\alpha=2$"), "3.0": ("D-", r"$\alpha=3$")}
    for k, (st, lab) in styles.items():
        ax2.plot(d["m"], d["M_over_log2"][k], st, color="k", ms=4, lw=1, label=lab)
    ax2.axhline(3, color="0.5", ls=":", lw=1)
    ax2.axhline(2.5, color="0.5", ls=":", lw=1)
    ax2.text(8.1, 3.0, "3", va="center", fontsize=8)
    ax2.text(8.1, 2.5, "5/2", va="center", fontsize=8)
    ax2.set_xlabel(r"number $m$ of target qubits")
    ax2.set_ylabel(r"$M_\alpha(V_m\Psi_m)$ in bits")
    ax2.set_title(r"(b) controlled-$H^{\otimes m}$ on $|{+}\rangle|0^m\rangle$", fontsize=9)
    ax2.legend(loc="upper left", fontsize=7, frameon=False)
    fig.tight_layout()
    fig.savefig("fig1.pdf")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions. Run python3 without -O.")
    d = data()
    json.dump(d, open("fig1_data.json", "w"), indent=1)
    try:
        draw(d)
    except ImportError:
        print("matplotlib not available; fig1.pdf not redrawn")
    print("fig1 data written:", {k: [round(x, 4) for x in v] for k, v in d["M_over_log2"].items()})
