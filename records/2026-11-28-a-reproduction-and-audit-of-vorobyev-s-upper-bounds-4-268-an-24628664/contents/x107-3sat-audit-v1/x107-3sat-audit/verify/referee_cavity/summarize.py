"""Collect all numerical estimates (all [EST], non-rigorous) into results.json."""
import json, glob
out = {}
def zero(a1, p1, a2, p2):
    s = (p2 - p1) / (a2 - a1); return a1 - p1 / s, s
# (a) three-point, T=128 optimum
o = {a: json.load(open('opt3_%s.json' % a))[a] for a in ('4.2665', '4.267', '4.2675')}
z, s = zero(4.267, o['4.267']['psi128'], 4.2675, o['4.2675']['psi128'])
out['a_three_point_T128'] = dict(opt=o, zero_alpha=z, slope=s)
# three-point law optimal at 4.267, evaluated at T=640
t = {}
for line in open('eval3_T.log'):
    a, rest = line.split(' ', 1); t[a] = eval(rest)
z2, s2 = zero(4.2665, float(t['4.2665'][640]), 4.267, float(t['4.267'][640]))
out['a_three_point_law_at_T640'] = dict(values=t, zero_alpha=z2, slope=s2)
# (c) v2
v = {a: json.load(open('v2eval_%s_1024.json' % a)) for a in ('4.266775', '4.266785', '4.266795')}
p = {a: float(v[a]['psi']['1024']) for a in v}
z3, s3 = zero(4.266775, p['4.266775'], 4.266795, p['4.266795'])
out['c_v2_T1024'] = dict(psi1024=p, zero_alpha_T1024=z3, slope=s3, corr=v['4.266785']['corr'])
# (b) populations
pops = {}
for f in sorted(glob.glob('pd/a*.pop.eval_G300_T1024.json')):
    d = json.load(open(f)); ps = d['psi']
    zz, ss = zero(4.2667, ps['4.2667']['1024'], 4.2675, ps['4.2675']['1024'])
    pops[f] = dict(psi1024={a: ps[a]['1024'] for a in ps}, zero_alpha_T1024=zz, slope=ss,
                   cdf_1_minus_r=d['cdf_1_minus_r'], frac_zero=d['frac_zero'], mean=d['mean'])
out['b_population_laws'] = pops
json.dump(out, open('results.json', 'w'), indent=1)
print(json.dumps({k: {kk: vv for kk, vv in v.items() if 'zero' in kk or kk == 'slope'} if k != 'b_population_laws' else {f: (x['zero_alpha_T1024'], x['slope']) for f, x in v.items()} for k, v in out.items()}, indent=1))
