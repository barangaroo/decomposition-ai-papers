# exact checker from a cadical model: decode x vars (ids 1..C(N,2) in lex order) and verify codegrees
import sys, itertools
def verify(N, m, n, model):
    E = list(itertools.combinations(range(N), 2)); red = {e for i, e in enumerate(E) if (i + 1) in model}
    R = lambda a, b: (min(a, b), max(a, b)) in red
    for u, v in E:
        cr = sum(1 for w in range(N) if w not in (u, v) and R(u, w) and R(v, w))
        cb = sum(1 for w in range(N) if w not in (u, v) and not R(u, w) and not R(v, w))
        if cr > n - 1 or cb > m - 1: return False
    return True
