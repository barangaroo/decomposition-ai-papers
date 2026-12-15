"""Clean-room interval arithmetic for the v2 functional (verifier V4).

All stored quantities are decimal fixed-point intervals: a pair of Python
integers (lo, hi) meaning lo/10^P <= x <= hi/10^P.  Every operation rounds
outward explicitly (floor for lower ends, ceiling for upper ends), so each
interval provably contains the true real number.  Additions/subtractions of
same-scale integers are exact.  The exponential enclosure internally uses a
binary fixed-point scale 2^B (shift instead of division) and converts back
to decimal scale with outward rounding.

Target functional (from SatFinal/PolynomialCriterion.lean, Quadratic.lean,
SatKUpper/ContinuousCriterion.lean, k = 3 i.e. r = 2):
  m_h      = E R^h,  R ~ rho(r) = (140/1989)(1-r)^(1/3)(24-34r+37r^2)
  rho_j    = sum_l (-1)^l C(j,l) m_l^2               (= E(1-R1R2)^j)
  e_j      = exp(a (rho_j - 1)),  a = 3 alpha / 2
  s_h      = sum_j (-1)^j C(h,j) e_j                 (sideMoment)
  C        = sum_{h>=1} m_h^3 / h                    (correction)
  Psi(P)   = - sum_h c_h s_h^2 + 2 alpha C,  P(x) = sum c_h x^h
  Psi_T    = - sum_{k=1}^T s_k^2/k + 2 alpha C      (Taylor P)
"""
import sys
from fractions import Fraction

try:
    sys.set_int_max_str_digits(0)
except AttributeError:
    pass

ALPHA_V2 = Fraction(853357, 200000)


def cdiv(a, b):
    """ceil(a/b) for integer b > 0."""
    return -((-a) // b)


# ---------------------------------------------------------------- moments
def beta_moments(P, N):
    """B_h = B(h+1, 4/3) = int_0^1 r^h (1-r)^(1/3) dr, h = 0..N+2, as intervals.
    B_0 = 3/4, B_{h+1} = B_h (h+1)/(h+7/3) = B_h (3h+3)/(3h+7)."""
    S = 10 ** P
    Blo = [0] * (N + 3)
    Bhi = [0] * (N + 3)
    Blo[0] = (3 * S) // 4
    Bhi[0] = cdiv(3 * S, 4)
    for h in range(N + 2):
        Blo[h + 1] = (Blo[h] * (3 * h + 3)) // (3 * h + 7)
        Bhi[h + 1] = cdiv(Bhi[h] * (3 * h + 3), 3 * h + 7)
    return Blo, Bhi


def q_factor(h):
    """Exact rational Q_h with m_h = (140/1989) B_h Q_h:
    Q_h = 24 - 34 f + 37 f g, f = (3h+3)/(3h+7), g = (3h+6)/(3h+10).
    Returned as (num, den) of positive integers."""
    a, b, c, d = 3 * h + 3, 3 * h + 7, 3 * h + 6, 3 * h + 10
    num = 24 * b * d - 34 * a * d + 37 * a * c
    den = b * d
    return num, den


def moments(P, N):
    """m_h = E R^h for h = 0..N as decimal intervals at scale 10^P."""
    Blo, Bhi = beta_moments(P, N)
    mlo, mhi = [], []
    for h in range(N + 1):
        num, den = q_factor(h)
        assert num > 0
        mlo.append((Blo[h] * 140 * num) // (1989 * den))
        mhi.append(cdiv(Bhi[h] * 140 * num, 1989 * den))
    return mlo, mhi, Blo, Bhi


def moment_exact(h):
    """Exact rational m_h, by direct Beta integrals (for cross-checks)."""
    B = [Fraction(3, 4)]
    for i in range(h + 2):
        B.append(B[-1] * Fraction(3 * i + 3, 3 * i + 7))
    return Fraction(140, 1989) * (24 * B[h] - 34 * B[h + 1] + 37 * B[h + 2])


# ---------------------------------------------------------- difference table
def diff_table(lo, hi, K):
    """Given intervals x_l (l = 0..K), return intervals of
    y_k = sum_l (-1)^l C(k,l) x_l for k = 0..K, via the forward-difference
    table D^{k+1}_l = D^k_l - D^k_{l+1}.  Integer arithmetic, exact; the
    interval rule [a]-[b] = [a.lo-b.hi, a.hi-b.lo] is applied at each step."""
    lo = list(lo[:K + 1])
    hi = list(hi[:K + 1])
    assert len(lo) == K + 1
    outlo, outhi = [lo[0]], [hi[0]]
    for k in range(1, K + 1):
        nlo = [a - b for a, b in zip(lo, hi[1:])]
        nhi = [a - b for a, b in zip(hi, lo[1:])]
        lo, hi = nlo, nhi
        outlo.append(lo[0])
        outhi.append(hi[0])
    return outlo, outhi


# ------------------------------------------------------------- exponential
def _exp_pos_bin(Y, S, B, k, upper):
    """Bound on 2^B * exp(y), y = Y/S >= 0, via Taylor on z = y/2^k and k
    squarings.  upper=False gives a lower bound, True an upper bound."""
    if not upper:
        Z = (Y << (B - k)) // S              # Z <= 2^B z
        one = 1 << B
        t, s, n = one, one, 1
        while t > 0:
            t = ((t * Z) >> B) // n          # t_n <= 2^B z^n/n!
            s += t
            n += 1
        # truncated sum of nonnegative terms <= 2^B exp(z)
        for _ in range(k):
            s = (s * s) >> B
        return s
    else:
        Z = cdiv(Y << (B - k), S)            # Z >= 2^B z
        one = 1 << B
        t, s, n = one, one, 1
        while True:
            t = cdiv(-((-(t * Z)) >> B), n)  # t_n >= 2^B z^n/n!
            s += t
            n += 1
            if t <= 1:
                break
        # remainder sum_{m>N} z^m/m! <= (z^N/N!) * (z/(N+1))/(1-z) <= z^N/N!
        # (valid since z <= 1/2), and 2^B z^N/N! <= t <= 1.
        s += 1
        for _ in range(k):
            s = -((-(s * s)) >> B)
        return s


def exp_neg_interval(Ylo, Yhi, P, B, k):
    """Interval for exp(-y), y in [Ylo, Yhi]/10^P, y >= 0, at scale 10^P."""
    S = 10 ** P
    assert 0 <= Ylo <= Yhi
    up = _exp_pos_bin(Yhi, S, B, k, upper=True)    # >= 2^B exp(y_hi)
    lw = _exp_pos_bin(Ylo, S, B, k, upper=False)   # <= 2^B exp(y_lo)
    Elo = (S << B) // up                           # <= S exp(-y_hi)
    Ehi = cdiv(S << B, lw)                         # >= S exp(-y_lo)
    return Elo, Ehi


def exp_params(P, ymax=8):
    """Binary precision and number of squarings for target 10^-P."""
    bits = int(P * 3.3219280948873626) + 1
    k = max(12, int(bits ** 0.5))
    B = bits + k + 80
    return B, k


# ----------------------------------------------------------- side moments
def side_moments(alpha, P, T, mom=None):
    """Intervals of s_h for h = 0..T at scale 10^P, alpha a Fraction."""
    S = 10 ** P
    if mom is None:
        mom = moments(P, T)
    mlo, mhi = mom[0], mom[1]
    qlo = [(x * x) // S for x in mlo[:T + 1]]
    qhi = [cdiv(x * x, S) for x in mhi[:T + 1]]
    rlo, rhi = diff_table(qlo, qhi, T)
    # clamp with the a-priori truth 0 <= rho_j <= 1 (rho_j = E(1-R1R2)^j)
    rlo = [max(0, x) for x in rlo]
    rhi = [min(S, x) for x in rhi]
    a = Fraction(3, 2) * alpha
    an, ad = a.numerator, a.denominator
    B, k = exp_params(P)
    elo, ehi = [], []
    for j in range(T + 1):
        # y = a (1 - rho_j) >= 0
        Ylo = (an * (S - rhi[j])) // ad
        Yhi = cdiv(an * (S - rlo[j]), ad)
        Ylo = max(Ylo, 0)
        lo_, hi_ = exp_neg_interval(Ylo, Yhi, P, B, k)
        elo.append(lo_)
        ehi.append(min(hi_, S))
    slo, shi = diff_table(elo, ehi, T)
    slo = [max(0, x) for x in slo]     # truth: s_h = E(1-Z)^h in [0,1]
    shi = [min(S, x) for x in shi]
    return slo, shi, (rlo, rhi), (elo, ehi)


def squares(slo, shi, P):
    S = 10 ** P
    wlo = [(max(x, 0) ** 2) // S for x in slo]
    whi = [cdiv(x * x, S) for x in shi]
    return wlo, whi


# -------------------------------------------------------------- correction
def correction(H, P2=60):
    """Rigorous [lo, hi] (Fractions) for C = sum_{h>=1} m_h^3/h.
    Explicit sum to H; tail h > H bounded by
      m_h <= K B_h,  K = 27*140/1989  (since 0 <= 24-34r+37r^2 <= 27 on [0,1]),
      B_h <= B_H ((H+7/3)/(h+7/3))^(4/3)
        (B_{i+1}/B_i = 1-(4/3)/(i+7/3) <= exp(-(4/3)/(i+7/3)) and
         sum_{i=H}^{h-1} 1/(i+7/3) >= log((h+7/3)/(H+7/3))),
      so tail <= K^3 B_H^3 (H+7/3)^4 sum_{h>H} h^-5 <= K^3 B_H^3 (H+7/3)^4/(4H^4)."""
    S = 10 ** P2
    mlo, mhi, Blo, Bhi = moments(P2, H)
    S2 = S * S
    lo = 0
    hi = 0
    for h in range(1, H + 1):
        lo += (mlo[h] ** 3) // (h * S2)
        hi += cdiv(mhi[h] ** 3, h * S2)
    K = Fraction(27 * 140, 1989)
    BH = Fraction(Bhi[H], S)
    tail = K ** 3 * BH ** 3 * (Fraction(H) + Fraction(7, 3)) ** 4 / (4 * Fraction(H) ** 4)
    return Fraction(lo, S), Fraction(hi, S) + tail, tail
