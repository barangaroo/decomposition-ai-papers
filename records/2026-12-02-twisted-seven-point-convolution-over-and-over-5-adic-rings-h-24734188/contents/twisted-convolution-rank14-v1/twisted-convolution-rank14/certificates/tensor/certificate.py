"""Recover a literal XOR/AND circuit by truth-table row reduction, then replay it."""
import json
from itertools import combinations
from pathlib import Path

N = 7
MODULUS = 0x83
BETA = 9
WEDGES = [2048, 32, 1310720, 924, 1066560, 1550336, 1311289, 655789, 309981, 707051, 1551867]


def field_product(a, b):
    polynomial = 0
    for i in range(N):
        if (b >> i) & 1:
            polynomial ^= a << i
    for i in range(2*N-2, N-1, -1):
        if polynomial >> i & 1:
            polynomial ^= MODULUS << (i-N)
    return polynomial


def parity(x):
    return bin(x).count('1') % 2


def bitdot(mask, x):
    return parity(mask & x)


def parity_pair(mask1, mask2):
    pairs = list(combinations(range(N), 2))
    return sum(((((mask1 >> a) * (mask2 >> b)) ^ ((mask2 >> a) * (mask1 >> b))) & 1) << i
               for i,(a,b) in enumerate(pairs))


def table():
    basis = [BETA]
    for _ in range(1,N):
        basis.append(field_product(basis[-1],basis[-1]))
    elements = [0]
    for b in basis:
        elements += [v^b for v in elements]
    assert len(set(elements)) == 2**N
    def fifth(x):
        square = field_product(x,x)
        return field_product(x,field_product(square,square))
    return [elements.index(fifth(x)) for x in elements]


def circuit(gates, truth, cyclic=False):
    rows = {}
    terms = [sum(bitdot(a,x)*bitdot(b,x) << x for x in range(2**N)) for a,b in gates]
    terms += [sum((x>>i & 1) << x for x in range(2**N)) for i in range(N)]
    def reduce(value, combo=0):
        while value and (value.bit_length()-1) in rows:
            h,c = rows[value.bit_length()-1]
            value ^= h
            combo ^= c
        return value,combo
    for j,term in enumerate(terms):
        value,combo = reduce(term,1<<j)
        if value:
            rows[value.bit_length()-1]=(value,combo)
    coefficients=[]
    for i in range(N):
        value,combo=reduce(sum((y>>i&1)<<x for x,y in enumerate(truth)))
        assert value==0
        coefficients.append(combo)
    if cyclic:
        # The two gate banks and the linear input bank all rotate by one.
        coefficients = coefficients[:1]
        for _ in range(1,N):
            previous = coefficients[-1]
            next_mask = 0
            for start in (0,7,14):
                part = (previous >> start) & 127
                next_mask |= (((part << 1) & 127) | (part >> 6)) << start
            coefficients.append(next_mask)
    for x,y in enumerate(truth):
        gateword = sum((bitdot(a,x)&bitdot(b,x)) << j for j,(a,b) in enumerate(gates))
        gateword |= x << len(gates)
        assert sum(bitdot(c,gateword)<<j for j,c in enumerate(coefficients)) == y
    return dict(gates=gates, output_masks=coefficients)


def rotated(pair):
    a,b=pair
    out=[]
    for _ in range(N):
        out.append([a,b])
        a=((a<<1)&127)|(a>>6)
        b=((b<<1)&127)|(b>>6)
    return out


def main():
    pairs = {parity_pair(a,b):[a,b] for a,b in combinations(range(1,128),2)}
    truth = table()
    small=circuit([pairs[x] for x in WEDGES],truth)
    cyclic=circuit(rotated((6,7))+rotated((98,103)),truth,cyclic=True)
    directions = [x<<7|y for x,y in enumerate(truth)]
    sphere = set(directions)
    assert len({a^b for a,b in combinations(sphere,2)}) == 128*127//2
    triples = [0]*2**14
    for a,b,c in combinations(directions,3):
        triples[a^b^c] += 1
    assert all(v==(0 if t in sphere else 21) for t,v in enumerate(triples))
    available_pairs = {a^b for a,b in combinations(directions[1:],2)}
    counts = {j:0 for j in (62,63)}
    for t,m in enumerate(triples):
        if t not in sphere:
            counts[3*m-int(t in available_pairs)] += 1
    assert counts=={62:8001,63:8255}
    filename=Path(__file__).with_name("gold7.json")
    witness=dict(field_modulus=MODULUS, normal_generator=BETA, power=5,
                 one_layer=small, frobenius_cyclic=cyclic)
    if filename.exists():
        assert json.loads(filename.read_text())==witness
    else:
        filename.write_text(json.dumps(witness,indent=2)+"\n")
    print("All 128 outputs match x^5 on both circuits, lengths 11 and 14.")
    print("All 16,256 outside targets have 21 triples; pair-cut histogram",counts)

if __name__=="__main__":
    main()
