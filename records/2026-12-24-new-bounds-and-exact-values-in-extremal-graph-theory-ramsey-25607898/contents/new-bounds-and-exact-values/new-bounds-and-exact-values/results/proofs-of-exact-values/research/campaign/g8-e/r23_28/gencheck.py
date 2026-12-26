import enc
ball={frozenset((0,1,2,3))}|{frozenset((g,4+4*g+a,5+4*g+a)) for g in range(4) for a in (0,2)}
G=enc.generators()
for p in G: assert sorted(p)==list(range(23)) and all(p[p[i]]==i for i in range(23)) and {frozenset(p[x] for x in l) for l in ball}==ball
print(len(G),'generators: involutions preserving the ball')
