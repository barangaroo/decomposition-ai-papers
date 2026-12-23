"""Draw Figure 1 (TikZ) from the exact definitions of the ranges in Theorem 1.

The certified pairs are the integer points (N, m) with 279 <= N <= 788, 19 m < 2 N and m^10 > N^6; below the curve
m = N^(3/5) the star bound applies, above the line m = 2N/19 the cited density theorem applies. The pairs that use
the Cayley-only bound, (780..788, 82), and the first pair without a certificate, (789, 83), are taken from the
output of verify/author_check.py and verify/stress.py (also listed in values.json). Writes fig1.tex.
"""
import os
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

SX, SY = 0.0125, 0.07          # cm per unit of N and of m
NMAX, MMAX = 830, 92


def lo(N):                     # smallest m with m^10 > N^6
    m = 1
    while m**10 <= N**6:
        m += 1
    return m


def hi(N):                     # largest m with 19 m < 2 N
    return (2*N - 1)//19


cert = [(N, lo(N), hi(N)) for N in range(279, 789) if lo(N) <= hi(N)]
assert cert[0][0] == 286 and sum(h - l + 1 for _, l, h in cert) == 6762
ints = [(N, 82) for N in range(780, 789)]
assert all(lo(N) <= 82 <= hi(N) for N, _ in ints) and lo(789) <= 83 <= hi(789)

P = lambda N, m: f'({N*SX:.4f},{m*SY:.4f})'
out = [r'\begin{tikzpicture}[font=\footnotesize]']
# dense range (cited theorem) and star range, lightly hatched by line style only
out.append(r'\draw[thick] ' + ' -- '.join(P(N, 2*N/19) for N in range(0, 801, 10)) + ';')
out.append(r'\draw[thick,dashed] ' + ' -- '.join(P(N, N**0.6) for N in range(0, 801, 5)) + ';')
# certified region: upper and lower integer boundaries
poly = [P(N, h + 0.5) for N, _, h in cert] + [P(N, l - 0.5) for N, l, _ in reversed(cert)]
out.append(r'\fill[black!22] ' + ' -- '.join(poly) + ' -- cycle;')
out.append(r'\draw[black!60] ' + ' -- '.join(poly) + ' -- cycle;')
# order bounds
for N, style, lab in ((640, 'densely dotted', '640'), (788, 'thick', '788')):
    out.append(rf'\draw[{style}] {P(N, 0)} -- {P(N, MMAX - 4)};')
    out.append(rf'\node[above] at {P(N, MMAX - 4)} {{$N={lab}$}};')
for N, m in ints:
    out.append(rf'\node[draw,regular polygon,regular polygon sides=3,inner sep=0.6pt,fill=white] at {P(N, m)} {{}};')
out.append(rf'\node[cross out,draw,thick,inner sep=1.3pt] at {P(789, 83)} {{}};')
# axes
out.append(rf'\draw[->] (0,0) -- {P(NMAX, 0)};')
out.append(rf'\node at {P(415, -14)} {{order $N=|G|$}};')
out.append(rf'\draw[->] (0,0) -- {P(0, MMAX)} node[above right] {{$m=|A|$}};')
for N in range(0, 801, 200):
    out.append(rf'\draw {P(N, 0)} -- ++(0,-0.08) node[below] {{{N}}};')
for m in range(0, 81, 20):
    out.append(rf'\draw {P(0, m)} -- ++(-0.08,0) node[left] {{{m}}};')
# labels
out.append(rf'\node[anchor=west,align=left] at {P(300, 76)} {{$19m\ge 2N$: density theorem\\ of Liu (Lean, cited)}};')
out.append(rf'\node[anchor=north west,align=left] at {P(300, 300**0.6 - 8)} {{$m^{{10}}\le N^6$: star bound\\ (Lemma~\ref{{lem:star}})}};')
out.append(rf'\draw[black!60] {P(660, 16)} -- {P(720, 62)};')
out.append(rf'\node[anchor=west,align=left,fill=white,inner sep=1pt] at {P(590, 12)} {{shaded: 6762 pairs\\ with certificates}};')
# inset: the integer pairs near the corner (N, m) = (788, 82)
N0, N1, M0, M1 = 776, 791, 78, 85
X0, Y0, WX, WY = 40, 52, 170, 28                     # inset frame in (N, m) units of the main plot
I = lambda N, m: P(X0 + (N - N0)*WX/(N1 - N0), Y0 + (m - M0)*WY/(M1 - M0))
out.append(rf'\draw[black!35,very thin] {P(N0 - 3, M0 - 3)} rectangle {P(N1 + 3, M1 + 3)};')
out.append(rf'\draw[black!60] {P(X0, Y0)} rectangle {P(X0 + WX, Y0 + WY)};')
out.append(rf'\draw[thick] {I(N0, 2*N0/19)} -- {I(N1, 2*N1/19)};')
for N in range(N0, N1 + 1):
    for m in range(M0, M1 + 1):
        if not (lo(N) <= m <= hi(N)):
            continue
        if N > 788:
            if (N, m) == (789, 83):
                out.append(rf'\node[cross out,draw,thick,inner sep=1.3pt] at {I(N, m)} {{}};')
            continue
        if (N, m) in ints:
            out.append(rf'\node[draw,regular polygon,regular polygon sides=3,inner sep=0.8pt,fill=white] at {I(N, m)} {{}};')
        else:
            out.append(rf'\fill {I(N, m)} circle (0.8pt);')
for N in (780, 788):
    out.append(rf'\node[below,font=\scriptsize] at {I(N, M0)} {{{N}}};')
out.append(rf'\node[font=\scriptsize,anchor=west] at {P(X0 - 4, Y0 + WY + 4)} {{inset: $776\le N\le 791$, $78\le m\le 85$}};')
out.append(r'\end{tikzpicture}')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fig1.tex'), 'w').write('\n'.join(out) + '\n')
print(f'fig1.tex: {len(cert)} values of N with certified pairs, {sum(h - l + 1 for _, l, h in cert)} pairs')
