"""compare.py trees.txt cubes.csv|enum_output.txt : compare as unordered rooted trees (own canonical form, own parser)."""
import csv, re, sys
def mine(l):
    return tuple(sorted((int(c.split(':')[0]), tuple(sorted((int(r), tuple(sorted(map(int, q.split('.')))) if q else ()) for r, q in re.findall(r'(\d+)\(([\d.]*)\)', c.split(':')[1])))) for c in l.strip().split(' ; ')))
def theirs(l):
    out = []
    for c in l.split('|')[1].split(';'):
        if not c.strip(): continue
        rows = [list(map(int, x.split())) for x in re.findall(r'\(([^)]*)\)', c)]
        assert all(len(r) == r[0] for r in rows); e = int(c.split('(')[0]); assert len(rows) == e-1
        out.append((e, tuple(sorted((r[0], tuple(sorted(r[1:]))) for r in rows))))
    return tuple(sorted(out))
A = [mine(l) for l in open(sys.argv[1])]
f = sys.argv[2]; B = [r['cube'] for r in csv.DictReader(open(f))] if f.endswith('.csv') else open(f).read().splitlines()
B = [theirs(l) for l in B]; a, b = set(A), set(B)
print('mine', len(A), 'distinct', len(a), '| list', len(B), 'distinct', len(b), '| missing from list', len(a-b), '| extra in list', len(b-a))
for t in list(a-b)[:5]: print('MISSING', t)
for t in list(b-a)[:5]: print('EXTRA', t)
sys.exit(1 if a-b else 0)
