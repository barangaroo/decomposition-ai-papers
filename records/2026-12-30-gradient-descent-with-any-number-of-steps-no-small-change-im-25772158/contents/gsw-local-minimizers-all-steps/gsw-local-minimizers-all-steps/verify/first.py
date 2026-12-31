"""Computer part of the proof of Theorem 1, in ball arithmetic (Arb through python-flint).
  first.py [tree|rate|chain|region|hand|all] [--mutate CHI|ORDER|SMALL]
tree: all joins inside blocks with at most 64 leaves, and the start of the induction (Proposition 13)      rate: starting values of Lemma 4
chain: all best schedules up to 8000 steps (Propositions 15(i) and 16)      region: the two covers in Proposition 15(ii)      hand: constants in the proofs
Every verdict is a comparison of balls that is certainly true; an undecided comparison counts as a failure."""
import sys
from flint import arb, ctx
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
ctx.prec = 200
ARG = [x for x in sys.argv[1:] if not x.startswith('--')]
MUT = sys.argv[sys.argv.index('--mutate')+1] if '--mutate' in sys.argv else ''
if MUT: ARG = [x for x in ARG if x != MUT]
R = arb; one = R(1); s = 1+R(2).sqrt(); a = 1/s; p0 = s.log()/R(2).log()
CHI = R('0.95') if MUT == 'CHI' else R('0.5')
class Bad(Exception): pass
def need(c, msg):
    if not c: raise Bad(msg)
def J(x, y): return (x+y+(x*x+6*x*y+y*y).sqrt())/2
def G(B, A): return B+2*A+(-B+(B*B+8*A*B).sqrt())/2
_A = {1: one}
def A(L):
    if L not in _A: _A[L] = J(A(L//2), A(L-L//2))
    return _A[L]
def parts(L):
    p, r = L//2, L-L//2
    return (r, p) if MUT == 'ORDER' else (p, r)
def z(L): p, r = parts(L); return A(p)*A(r)/A(L)
def lam(L, nu): return (1/z(L)-1/nu)/(1/z(L)+1/A(L))
# ---- vectors of T (w_e = 0) for the block of L leaves
_T = {}
def mix(L, l):
    """rows of l*(all ones)+(1-l)*T_L"""
    if L == 1: return dict(xi=[one], ga=[one], om=[R(0)], m=[R(0)], al=[R(0)], ta=[R(0)])
    T = Tm(L); q = {k: [l+(1-l)*x for x in T[k]] for k in ('xi', 'ga')}
    q['om'] = T['om']
    for k in ('m', 'al', 'ta'): q[k] = [l*w+(1-l)*x for w, x in zip(T['om'], T[k])]
    return q
def Tm(L):
    if L in _T: return _T[L]
    p, r = parts(L); zz = z(L); f = A(L)/A(p); lp = lam(p, zz) if p > 1 else None; lr = lam(r, zz) if r > 1 else None
    for l in (lp, lr): need(l is None or (l > 0 and l < 1), f'weight at {L}')
    if p > 1 and r > 1: need(CHI*CHI < lp*lr/((1-lp)*(1-lr)), f'positivity at {L}')
    P, Q = mix(p, lp), mix(r, lr); X = CHI
    for i in range(p-1):
        for x in Q['xi']: need(f*P['m'][i]+P['al'][i]*x+X*(P['om'][i]-P['al'][i])*(1-x) > 0, f'(6) at {L}')
    for i in range(r-1):
        for g in P['ga']: need(Q['m'][i]/f+Q['ta'][i]*g+X*(Q['om'][i]-Q['ta'][i])*(1-g) > 0, f'(7) at {L}')
    ep, er = P['xi'][-1], Q['xi'][-1]; c = A(L)-A(p); o = R(0)
    T = dict(xi=[f*x for x in P['xi']]+[-(ep*x+X*(1-ep)*(1-x)) for x in Q['xi']],
             ga=[-f*(g*er+X*(1-g)*(1-er)) for g in P['ga']]+Q['ga'],
             om=[w+c for w in P['om'][:-1]]+[c]+Q['om'],
             m=[f*f*x for x in P['m'][:-1]]+[o]+Q['m'],
             al=[-f*(x*er+X*(w-x)*(1-er)) for x, w in zip(P['al'][:-1], P['om'])]+[o]+Q['al'],
             ta=[f*x for x in P['ta'][:-1]]+[o]+[-(ep*x+X*(1-ep)*(w-x)) for x, w in zip(Q['ta'], Q['om'])])
    _T[L] = T; return T
def tree():
    """all joins with L <= 64; start of the induction on [32, 64]"""
    for L in range(2, 65): Tm(L)
    d = [A(L+1)/A(L)-1 for L in range(31, 65)]; need(all(32*x < R('1.4') for x in d), 'ratio'); print('  max 32 d', max(float(32*x) for x in d))
    ext = {k: -9. for k in ('lam', 'eps', 'u', 'Xi', '-ga', '-xi', 'ga')}
    for L in range(32, 65):
        for K in (L-1, L, L+1):
            nu = A(L)*A(K)/J(A(L), A(K)); l = lam(L, nu); q = mix(L, l)
            need(abs(l-R('0.5')) < R('0.28')/32, f'lam {L}'); need(abs(3*q['xi'][-1]-1) < R('1.2')/32, f'eps {L}')
            for x in q['xi']: need(x > 0 and x < R('8.9'), f'xi {L}')
            for g in q['ga'][:-1]: need(g > R('0.03') and g < R('1.04'), f'gamma {L}')
            for i in range(L-1):
                w = q['om'][i]; need(w > 0 and w < A(L), 'omega')
                for k in ('al', 'ta'): need(q[k][i] > 0 and q[k][i] < w, k); need(3*q[k][i]-w > -R('2.4')/32*w, f'3{k} {L}')
                need(q['m'][i] > R('0.49')*w, f'm {L}')
            up = lambda k, v: ext.__setitem__(k, max(ext[k], float(v)))
            up('lam', 32*abs(l-R('0.5'))); up('eps', 32*abs(3*q['xi'][-1]-1)); [up('Xi', x) for x in q['xi']]; [up('-xi', -x) for x in q['xi']]; [(up('-ga', -g), up('ga', g)) for g in q['ga'][:-1]]
            [up('u', 32*(1-3*q[k][i]/q['om'][i])) for i in range(L-1) for k in ('al', 'ta')]
    print('  extremes on [32,64]:', {k: round(v, 4) for k, v in ext.items()})
    print('tree: all joins up to 64 leaves and the starting bounds hold')
PHI = R('0.9928')
def rate():
    """PHI L^p <= A(L) <= L^p for all L, by J on nearly equal parts; starting octave [1024,2048)"""
    lo = min((A(L)/R(L)**p0 for L in range(1, 2048)), key=float); print('  min A(L)/L^p for L < 2048', lo.str(8))
    for L in range(1, 2048): need(A(L)/R(L)**p0 > R('0.99281'), 'phi low'); need(L & (L-1) == 0 or A(L) < R(L)**p0, f'phi up {L}')
    print('rate: starting values hold; the doubling step is proved in the paper (Lemma 4)')
def best(N):
    """all best schedules (as chains of leaf numbers) for n <= N; ties kept"""
    B = [one]; pre = [None]
    fl = [1.0]; Af = [0.]+[float(A(L)) for L in range(1, N+1)]
    for n in range(1, N+1):
        v = []
        for L in range(1, n+1): b, x = fl[n-L], Af[L]; v.append(b+2*x+(-b+(b*b+8*x*b)**.5)/2)
        m = max(v); c = [L for L in range(1, n+1) if v[L-1] > m*(1-1e-11)]      # double precision only discards clear losers
        w = {L: G(B[n-L], A(L)) for L in c}; top = max(w.values(), key=float); keep = [L for L in c if not w[L] < top]
        B.append(top); fl.append(float(top)); pre.append(keep)
    return B, pre

N0 = 8000; SHOW = (1, 2, 5, 10, 25, 50, 100, 500, 1000, 8000)
V0, V1, LB = R('0.33'), R('0.68'), R('0.44')
def lam_a(L, u): return (1-z(L)/(u*A(L)))/(1+z(L)/A(L))
_E = {}
def ballmin(v):
    m = v[0]
    for x in v[1:]: m = arb.min(m, x)
    return m
def ballmax(v):
    m = v[0]
    for x in v[1:]: m = arb.max(m, x)
    return m
def bnd(L):
    """bounds for T of a block: xi (min), xi of the last point, gamma (min, max), rows (m, tau)/omega, alpha/omega (min, max)"""
    if L in _E: return _E[L]
    if L < 64:
        T = Tm(L); n = range(L-1); q = [(T['m'][i]/T['om'][i], T['ta'][i]/T['om'][i]) for i in n]; al = [T['al'][i]/T['om'][i] for i in n]
        lo, hi = ballmin, ballmax
        _E[L] = (lo(T['xi']), T['xi'][-1], lo(T['ga'][:-1]), hi(T['ga'][:-1]), q, lo(al), hi(al))
    else:   # Corollary 14 of the paper
        _E[L] = (R('-0.51'), -one/3+R(0, 0.001), R('-0.88'), R('1.08'), [(R(0), R('-0.36')), (R(0), one)], R('-0.36'), one)
    return _E[L]
sub, sup = arb.min, arb.max
def chain():
    """every best schedule with n <= N0: weights, cross inequalities (chi = 0) at every joining step"""
    B, pre = best(N0); need(all(len(p) == 1 for p in pre[1:]), 'ties'); print('  the numbers L_j are unique for n <=', N0)
    st = {0: None}; ex = {k: 9. for k in ('lb', 'la', 'g', 'four', 'five', 'umin', '-umax')}; first = set()
    for n in range(1, N0+1):
        L = pre[n][0]; b = n-L; AL = A(L); Bb = B[b]; y = (-Bb+(Bb*Bb+8*AL*Bb).sqrt())/4; u = y/AL
        if b == 0: gb = (one, one); ab = (one, one); lb = None; first.add(L)
        else:
            yb, g, al = st[b]; lb = (1/yb-1/y)/(1/yb+1/Bb); need(lb > 0 and lb < 1, f'joining weight at {n}')
            gb = (sub(lb+(1-lb)*g[0], one), sup(lb+(1-lb)*g[1], one)); ab = (lb+(1-lb)*al[0], 1-(1-lb)*(1-al[1]))
            need(ab[0] >= 0 and ab[1] <= 1, f'alpha at {n}'); need(gb[0] > R('-0.3') and gb[1] < R('1.15'), f'gamma at {n}'); ex['lb'] = min(ex['lb'], float(lb)); ex['g'] = min(ex['g'], float(gb[0]))
        if L > 1:
            la = lam_a(L, u); need(la > 0 and la < 1, f'block weight at {n}'); xi, xn, g0, g1, rows, a0, a1 = bnd(L); ex['la'] = min(ex['la'], float(la))
            xl = sub(la+(1-la)*xi, one); xn = la+(1-la)*xn
            if b:
                v = lb/u+(ab[0]*xl if xl > 0 else ab[1]*xl); need(v > 0, f'(6) at {n}'); ex['four'] = min(ex['four'], float(v))
            for m, ta in rows:
                for g in gb: v = la+(1-la)*m+g*(la+(1-la)*ta)/u; need(v > 0, f'(7) at {n}'); ex['five'] = min(ex['five'], float(v))
            ga = [la+(1-la)*g0, la+(1-la)*g1]; aa = [la+(1-la)*a0, 1-(1-la)*(1-a1)]
        else:
            xn = one; ga = []; aa = []
            if b: need(lb/u+ab[0] > 0, f'(6) at {n}')
        need(u > V0 and u < V1, f'u at {n}'); ex['umin'] = min(ex['umin'], float(u)); ex['-umax'] = min(ex['-umax'], -float(u))
        x = xn/u; gT = [-x*gb[0], -x*gb[1], -x]+ga; aT = [R(0)]+aa+([-x*ab[1]*u*u if x > 0 else -x*ab[1]] if b else [])
        lo, hi = ballmin, ballmax
        st[n] = (y, (lo(gT), hi(gT)), (lo(aT), hi(aT)))
    print('  first blocks (leaves):', sorted(first), {k: round(v, 4) for k, v in ex.items()}); need(first <= {1, 2}, 'first block')
    for N in SHOW:
        c, n = [], N
        while n: c.append(pre[n][0]); n -= pre[n][0]
        print(f'  N={N}: worst case {float((1/B[N]).mid()):.10g}, blocks {c[::-1]}')
    print('chain: all best schedules up to', N0, 'steps pass')
def region():
    """u = u_j in [V0,V1], share t = l/(l+r) <= 1/2: either v = u_{j+1} < V1 and weight > LB, or another choice is better"""
    d = one/4000; W = [(R(i)/200) for i in range(20, 101, 2)]
    pw = [((t-d)**p0, (1-t-d)**p0) for t in W]
    def beaten(B, val):
        if PHI*G(B, one) > val: return True
        return any(PHI*G(G(B, x), y) > val for x, y in pw)
    # (i) one block with v <= V0 after any B
    n = 500; h = V0/n
    for i in range(n):
        v = R(h*(i+R('0.5')))+R(0, float(h)*0.5001); B = 2*v*v/(1-v); lo, hi = B.lower(), B.upper(); lo = lo if lo > 0 else R(0)
        val = G(hi, one); low = lambda x, y: G(G(lo, x), y)
        if lo > 0: need(any(PHI*low(x, y) > val for x, y in pw), f'(i) at v = {float(v):.4f}')
        else: need(PHI*G(2*pw[-1][0], pw[-1][1]) > val, '(i) at v = 0')      # G(B, x) >= 2x
    print('  (i) a block with u <', V0.str(3), 'is never best')
    # (ii)
    cnt = [0, 0]; todo = []
    nu, nt = 34, 50
    for i in range(nu):
        for j in range(nt): todo.append((V0+(V1-V0)*i/nu, V0+(V1-V0)*(i+1)/nu, R(j)/(2*nt), R(j+1)/(2*nt), 0))
    while todo:
        u0, u1, t0, t1, dep = todo.pop(); cnt[0] += 1
        # v grows with u and with t (q = ((1-t)/t)^p times a factor in [PHI, 1/PHI]); weight falls with v
        good = False
        if True:
            q = ((1-t1)/t1)**p0*(PHI if MUT != 'SMALL' else R('0.9')); c = 1/(q*(1-u1)); v = (-c+(c*c+4*c).sqrt())/2
            if v < V1:
                U = u0.union(u1); lb = (1/U-v*(1-u0)/(1-v))/(1/u0+(1-u0)/2); good = bool(lb > LB)
        if good: continue
        val = G(G(2*u1*u1/(1-u1)*t1**p0, t1**p0), (1-t0)**p0); Bl = 2*u0*u0/(1-u0)*(t0**p0 if t0 > 0 else R(0))
        if t0 > 0 and beaten(Bl, val): cnt[1] += 1; continue
        need(dep < 12, f'(ii) undecided at u={float(u0):.4f} t={float(t0):.4f}')
        um, tm = (u0+u1)/2, (t0+t1)/2; todo += [(x, y, w, zz, dep+1) for x, y in ((u0, um), (um, u1)) for w, zz in ((t0, tm), (tm, t1))]
    print('  (ii) boxes', cnt[0], 'excluded by a better choice', cnt[1]); print('region: for blocks l <= r with r >= 2000: u_{j+1} in (0.33, 0.68) and joining weight > 0.44')

def hand():
    """the numerical inequalities in the proofs of Propositions 13, 15, 16 and Corollary 14, at their worst values"""
    e = one/64; l0, E, U = R('0.28'), R('1.2'), R('2.4'); d = R('1.4'); k = d*d*e; f1 = s*(1+d*e)
    need((a*(d/2+k)+a*a*k/2)/(1+a*a-a*a*k*e) < l0 and a*(d/2)/(1-d/2*e)/(1+a*a) < l0, 'weight'); lm = one/2+l0*e
    need(4*l0+lm/2*(2*E)**2*e < E, 'eps'); need(4*l0+lm*2*E < U, 'alpha, tau'); X = R('8.9'); q = X/32
    need(lm+lm*f1*X < 2*X, 'Xi'); need(1-4*l0*e-lm/2*(3*E*q+2*E*e) > 0, 'xi'); br = 2+2*E*e*R('2.12')
    need(1-lm-lm*f1/6*br > R('0.03'), 'gamma'); need(2*s*R('0.49')-U*q > 0, '(6)'); need(R('0.98')/f1-R('0.04') > 0, '(7)')
    need((2+3*E*q+2*E*e)/6 < R('0.51') and (2*E*e)**2/6 < R('0.001') and f1/6*br < R('0.88') and (2+4*E*e)/6 < R('0.36'), 'T')
    de = a*a; dl = de*(1-k*e); la0 = (1-de/V0)/(1+de); la1 = (1-dl/V1)/(1+dl); need(la0 > R('0.409') and la1 < R('0.64'), 'block weight')
    xmax = s*s/(12*(2-R(2).sqrt()))+R('0.01'); need(xmax < R('0.84'), 'x')
    need(R('0.001')*(1-la0)/V0+k*e*de*(1/V0+1)*4/(3*V0) < R('0.01'), 'the 0.01 in x')
    need(LB-(1-LB)*xmax*R('1.15') > -(V0-de)/(1+de), '(7) chain'); need(la0-R('0.51')*(1-la0) > 0, '(6) chain'); need(la0-(1-la0)*(one/3+R('0.001')) > 0, 'xi_n')
    c = (2*V1**2/(1-V1)/(2*PHI))**(1/p0); need(R(N0)/(2+c) > 2300, 'size of r'); rho = ((1-V0)/V0**2/(1-V1)/PHI)**(1/p0); need(2000/rho > 64, 'size of l'); print('  r >', (R(N0)/(2+c)).str(6), ' r/l <', rho.str(4))
    print('hand: all numerical inequalities of the proofs hold')
def main():
    todo = {'tree': tree}
    todo.update({k: globals()[k] for k in ('rate', 'chain', 'region', 'hand') if k in globals()})
    names = list(todo) if not ARG or ARG == ['all'] else ARG; ok = True
    for n in names:
        try: todo[n]()
        except Bad as e: ok = False; print(n, 'FAILED:', e)
    if ok and len(names) == len(todo) and not MUT: print('FIRST PROGRAM: tree, rate, chain, region and hand all hold')
    sys.exit(0 if ok else 1)
if __name__ == '__main__': main()
