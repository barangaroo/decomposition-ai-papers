import json, sys
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec=60
a=json.load(open(sys.argv[1])); m=json.load(open('result_v1.json'))
fx=lambda s:F(s)
Va=fx(a['vertex_upper']['exact']); Wa=fx(a['edge_upper']['exact']); Pa=fx(a['psi_upper']['exact'])
V=F(int(m['V_num']),int(m['V_den'])); W=F(int(m['W_num']),int(m['W_den'])); P=V+W
d=lambda q: Decimal(q.numerator)/Decimal(q.denominator)
print("author Va+Wa==Pa:", Va+Wa==Pa, " certified_negative:", a['certified_negative'])
print("author psi_upper <= -1e-5:", Pa <= F(-1,100000))
print("V(mine)-Va(author) =", d(V-Va))
print("W(mine)-Wa(author) =", d(W-Wa))
print("P(mine)-Pa(author) =", d(P-Pa))
print("author Va", d(Va)); print("author Wa", d(Wa)); print("author Pa", d(Pa))
print("author width", d(fx(a['max_moment_interval_width']['exact'])), "digits",a['digits'],"exp_terms",a['exp_terms'])
