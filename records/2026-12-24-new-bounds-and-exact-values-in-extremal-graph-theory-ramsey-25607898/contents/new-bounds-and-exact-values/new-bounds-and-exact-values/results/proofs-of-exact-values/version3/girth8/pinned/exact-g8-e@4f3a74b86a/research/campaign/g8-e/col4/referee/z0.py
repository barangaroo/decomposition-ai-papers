"""z=0: enc42 against enc4, clause list against clause list; type and root lists too."""
import sys, random; sys.path.insert(0, '..'); import enc4, enc42
rnd = random.Random(1); n = c = 0
for i in range(60):
    M = rnd.randrange(20, 29); R = sorted((rnd.choice([3, 3, 4, 4, 5]) for _ in range(M)), reverse=True); y = rnd.randrange(1, 9); up = lambda t: tuple((d, f, 0) for d, f in t)
    assert [up(t) for t in enc4.types(R, y)] == enc42.types(R, y, 0) and [up(t) for t in enc4.roots(R, y)] == enc42.roots(R, y, 0); c += 1
    for t in rnd.sample(enc4.types(R, y), min(2, len(enc4.types(R, y)))): assert enc4.build(R, y, t) == enc42.build(R, y, 0, up(t)); n += 1
print('types/roots equal for', c, 'pairs; build() identical (same variables, clauses, order) for', n, 'types')
