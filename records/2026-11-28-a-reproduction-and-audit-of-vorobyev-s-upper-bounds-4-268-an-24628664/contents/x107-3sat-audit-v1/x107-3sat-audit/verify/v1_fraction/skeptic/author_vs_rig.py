import json, sys
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60
src = open(sys.argv[2]).read().replace('if __name__ == "__main__":', 'if False:')
g = {}; exec(compile(src, sys.argv[2], 'exec'), g)
a = json.load(open(sys.argv[1]))
b = g['rig_bracket'](F(1067, 250))
d = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
Va, Wa, Pa = (F(a[k]['exact']) for k in ('vertex_upper', 'edge_upper', 'psi_upper'))
print("Va - site_hi(rig) =", d(Va - b['site_hi']), " (>=0 needed)", Va >= b['site_hi'])
print("Wa - cl_hi(rig)   =", d(Wa - b['cl_hi']), Wa >= b['cl_hi'])
print("Pa - psi_hi(rig)  =", d(Pa - b['psi_hi']), Pa >= b['psi_hi'])
