import os
#!/usr/bin/env python3
"""Clean-room exact (Fraction) implementation of Section 6 of arXiv:2610.10599 v1.

Written only from the manuscript text (main.tex, Section 6); no author code consulted.
Run: python3 -I v1_certificate.py
"""
from fractions import Fraction as F
from math import comb, floor
import json, sys, time

ALPHA = F(1067, 250)
R = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]
T = 128
TSQ = 160            # number of squarings
S = 2 ** 320         # inner grid
S2 = 2 ** 160        # final grid
EPS = F(1, 100000)


def D(z, s):
    # floor(s z)/s ; Fraction floor is exact
    return F((z * s).__floor__(), s)


def U(z, s):
    return -D(-z, s)


def nu(j):
    return sum(((1 - a * b) ** j for a in R for b in R), F(0)) / 16


def I(x, t, s=S):
    """I_t(x) as defined: I_0(x)=[max(0,1+x),1/(1-x)], I_{t+1}(x)=[D_s(l^2),U_s(u^2)] with [l,u]=I_t(x/2)."""
    y = x / (2 ** t)
    l = max(F(0), 1 + y)
    u = 1 / (1 - y)
    for _ in range(t):
        l, u = D(l * l, s), U(u * u, s)
    return l, u


def lam(z):
    return -sum((z ** h / h for h in range(1, 33)), F(0)) - z ** 33 / (1 - z)


def main():
    t0 = time.time()
    xs = [F(3, 2) * ALPHA * (nu(j) - 1) for j in range(T + 1)]
    assert all(x <= 0 for x in xs)
    lo, up = [], []
    for x in xs:
        l, u = I(x, TSQ)
        lo.append(D(l, S2))
        up.append(U(u, S2))
        assert 0 <= lo[-1] <= up[-1]
    Ls = []
    for k in range(1, T + 1):
        acc = F(0)
        for j in range(k + 1):
            c = (-1) ** j * comb(k, j)
            acc += c * (lo[j] if c >= 0 else up[j])
        Ls.append(acc)
    V = -sum((max(F(0), Lk) ** 2 / k for k, Lk in enumerate(Ls, 1)), F(0))
    W = -(2 * ALPHA / 64) * sum((lam(a * b * c) for a in R for b in R for c in R), F(0))
    tot = V + W
    ok = tot <= -EPS
    neg = [k for k, Lk in enumerate(Ls, 1) if Lk < 0]
    width = max(u - l for l, u in zip(lo, up))

    def dec(q, n=40):
        sgn = '-' if q < 0 else ''
        q = abs(q)
        ip = q.numerator // q.denominator
        fp = q - ip
        digs = ''.join(str(int(d)) for d in [0])
        s = []
        for _ in range(n):
            fp *= 10
            d = fp.numerator // fp.denominator
            s.append(str(d)); fp -= d
        return f"{sgn}{ip}." + ''.join(s) + "(trunc)"

    out = {
        "V_num": str(V.numerator), "V_den": str(V.denominator),
        "W_num": str(W.numerator), "W_den": str(W.denominator),
        "VW_num": str(tot.numerator), "VW_den": str(tot.denominator),
        "V_dec": dec(V), "W_dec": dec(W), "VW_dec": dec(tot),
        "VW_plus_eps_dec": dec(tot + EPS),
        "check_VW_le_minus_1e-5": ok,
        "negative_Lk_indices": neg,
        "max_enclosure_width_l_u": dec(width, 60),
        "L_k_min_positive": dec(min(Lk for Lk in Ls if Lk > 0), 60),
        "L_128": dec(Ls[-1], 60),
        "seconds": round(time.time() - t0, 2),
    }
    # also save the enclosures for later comparison
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "enclosures_v1.json"), "w") as f:
        json.dump({"l": [[str(a.numerator), str(a.denominator)] for a in lo],
                   "u": [[str(a.numerator), str(a.denominator)] for a in up],
                   "L": [[str(a.numerator), str(a.denominator)] for a in Ls]}, f)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "result_v1.json"), "w") as f:
        json.dump(out, f, indent=1)
    for k, v in out.items():
        if not k.endswith(("_num", "_den")):
            print(k, v)
    print("bits V_den", V.denominator.bit_length(), "VW_den", tot.denominator.bit_length())


if __name__ == "__main__":
    main()
