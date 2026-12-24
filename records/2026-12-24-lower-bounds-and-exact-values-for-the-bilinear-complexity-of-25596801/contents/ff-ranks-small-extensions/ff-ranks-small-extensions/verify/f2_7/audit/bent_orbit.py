if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Independent check of the uniqueness of the even [19,7,8]_2 code (auditor's own code).
# Given the (hand-checked) structural part of Step 2 -- E = RM(1,4) + <f1,f2> on 16 coords,
# with T3 patterns 110 / 101 / 011, and f1, f2, f1+f2 all bent cosets -- every such E is
# equivalent to every other iff the group AGL(4,2) x S3 (acting on 16 coords and on T3)
# is transitive on the set of admissible ordered pairs (f1 coset, f2 coset).
import itertools

pts = list(range(16))  # x in F_2^4 as 4-bit int
def tt(f):  # truth table bitmask from function
    return sum(1 << x for x in pts if f(x))
def par(v): return bin(v).count('1') & 1
RM1 = set()
for a in range(16):
    for c in (0, 1):
        RM1.add(tt(lambda x, a=a, c=c: par(a & x) ^ c))
assert len(RM1) == 32
def canon(f): return min(f ^ r for r in RM1)
cosets = sorted({canon(f) for f in range(1 << 16)})
assert len(cosets) == 2048
def wts(f): return {bin(f ^ r).count('1') for r in RM1}
bent = [c for c in cosets if wts(c) <= {6, 10}]
print('bent cosets:', len(bent))
bset = set(bent)
pairs = [(a, b) for a in bent for b in bent if a != b and canon(a ^ b) in bset]
print('ordered admissible pairs:', len(pairs))

# AGL(4,2) generators acting on coordinates: x -> Mx + t
def matvec(M, x):  # M as list of 4 column ints
    y = 0
    for i in range(4):
        if x >> i & 1: y ^= M[i]
    return y
gens_maps = []
gens_maps.append([x ^ 1 for x in pts])                              # translation
gens_maps.append([matvec([2, 4, 8, 1], x) for x in pts])           # cyclic shift of basis
gens_maps.append([matvec([1 ^ 2, 2, 4, 8], x) for x in pts])       # transvection e1 -> e1+e2
gens_maps.append([matvec([2, 1, 4, 8], x) for x in pts])           # swap e1,e2
def act(perm, f):
    return sum(1 << perm[x] for x in pts if f >> x & 1)
def gens_pairs(p):
    a, b = p
    for g in gens_maps:
        yield (canon(act(g, a)), canon(act(g, b)))
    # S3 on T3 = {16,17,18}; f1 has pattern 110 (on 16,17), f2 pattern 101 (on 16,18)
    yield (b, a)                 # swap 17 <-> 18
    yield (a, canon(a ^ b))      # swap 16 <-> 17: pattern 101 -> 011, i.e. f2 -> f1+f2 ... and 110 stays
seen = {pairs[0]}; stack = [pairs[0]]
while stack:
    p = stack.pop()
    for q in gens_pairs(p):
        if q not in seen:
            seen.add(q); stack.append(q)
print('orbit size of first pair under <AGL(4,2), S3>:', len(seen), 'of', len(pairs))
assert seen <= set(pairs)
