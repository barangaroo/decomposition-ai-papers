import planted, enc4
n = g = mixed = 0
for M in (24, 27, 30):
    for t in enc4.types([6]*4 + [5]*6 + [4]*8 + [3]*(M - 18), 9):
        B = enc4.Ball(M, t); G = B.generators(); planted.gencheck(M, t, B, G); n += 1; g += len(G); mixed += any(f and d - 1 - f for d, f in t)
        assert sorted(x for q, l in B.lines for x in l) + B.outer == list(range(4, M)) and all(sum(q == i for q, l in B.lines) == t[i][0] - 1 and sum(q == i and len(l) == 3 for q, l in B.lines) == t[i][1] for i in range(4))
print('balls', n, 'with a root of mixed line sizes', mixed, 'generators', g, 'all are involutions fixing the typed ball; numbering is a partition')
