if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Independent construction of inputs (stdlib only).
# E0: extended binary Golay code G24, shortened at 5 coordinates -> even [19,7,8].
# Writes the 19 punctured [18,7] codes of E0, plus positive-control codes from
# Karatsuba-type evaluation maps for F_{2^3} (rank 6) and F_{2^4} (rank 9).
import itertools, os, sys
out = sys.argv[1]

def rref(rows, n):
    rows = [r for r in rows]
    piv = 0; res = []
    for c in range(n):
        p = next((i for i in range(len(rows)) if rows[i] >> c & 1), None)
        if p is None: continue
        pr = rows.pop(p)
        rows = [r ^ pr if r >> c & 1 else r for r in rows]
        res = [r ^ pr if r >> c & 1 else r for r in res]
        res.append(pr)
    return res

def span(g):
    ws = [0]
    for r in g: ws = ws + [w ^ r for w in ws]
    return ws

def wd(ws, n):
    e = [0] * (n + 1)
    for w in ws: e[bin(w).count('1')] += 1
    return {i: c for i, c in enumerate(e) if c}

# cyclic Golay [23,12,7], g(x) = x^11+x^10+x^6+x^5+x^4+x^2+1
g = sum(1 << e for e in (0, 2, 4, 5, 6, 10, 11))
G23 = [g << i for i in range(12)]
G24 = [r | ((bin(r).count('1') & 1) << 23) for r in G23]
W24 = span(G24)
assert wd(W24, 24) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, wd(W24, 24)
# shorten at coordinates 19..23
sub = [w for w in W24 if w >> 19 == 0]
assert len(sub) == 128
E0 = rref(sub, 19)
assert len(E0) == 7
print('E0 weight distribution', wd(span(E0), 19))
os.makedirs(out, exist_ok=True)

def puncture(rows, j, n):
    res = []
    for r in rows:
        low = r & ((1 << j) - 1); high = r >> (j + 1)
        res.append(low | (high << j))
    return res

for j in range(19):
    P = rref(puncture(E0, j, 19), 18)
    assert len(P) == 7
    ws = span(P)
    print('puncture', j, wd(ws, 18))
    with open(os.path.join(out, f'f2_7_punct{j:02d}.txt'), 'w') as f:
        f.write('18 7 7\n' + '\n'.join(map(str, P)) + '\n')

# positive controls: evaluation code from a set of linear forms (each form = bitmask on k vars)
def forms_code(forms, k):
    n = len(forms)
    rows = []
    for i in range(k):
        r = 0
        for j, fm in enumerate(forms):
            if fm >> i & 1: r |= 1 << j
        rows.append(r)
    return n, rows

# F_8: Karatsuba-like forms for degree-2 poly product: a0,a1,a2,a0+a1,a0+a2,a1+a2
f8 = [0b001, 0b010, 0b100, 0b011, 0b101, 0b110]
# F_16: two-level Karatsuba: (a0,a1,a0+a1),(a2,a3,a2+a3),(a0+a2,a1+a3,a0+a1+a2+a3)
f16 = [0b0001, 0b0010, 0b0011, 0b0100, 0b1000, 0b1100, 0b0101, 0b1010, 0b1111]
for name, forms, k in (('ctrl_f2_3', f8, 3), ('ctrl_f2_4', f16, 4)):
    n, rows = forms_code(forms, k)
    print(name, n, k, wd(span(rows), n))
    with open(os.path.join(out, name + '.txt'), 'w') as f:
        f.write(f'{n} {k} {k}\n' + '\n'.join(map(str, rows)) + '\n')
