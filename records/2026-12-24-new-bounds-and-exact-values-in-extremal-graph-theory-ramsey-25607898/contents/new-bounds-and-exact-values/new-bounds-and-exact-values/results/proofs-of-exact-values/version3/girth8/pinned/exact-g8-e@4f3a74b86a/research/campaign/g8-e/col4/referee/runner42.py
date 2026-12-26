import sys; sys.path.insert(0, '..'); import run42, enc42
print('realisable ->', run42.certify([4] + [3]*16, 1, 3, ((3,0,1),(3,0,1),(3,0,1),(3,0,0)), 60)[3])
R = [4]*11 + [3]*13
print('unsat ->', run42.certify(R, 6, 1, ((4,3,0),(3,0,1),(3,0,0),(3,0,0)), 60)[3], '| short limit ->', run42.certify(R, 6, 1, ((4,1,0),(3,1,0),(3,0,0),(3,0,0)), 2)[3])
T = enc42.roots(R, 6, 1); print('names distinct', len({run42.name(t) for t in T}) == len(T))
