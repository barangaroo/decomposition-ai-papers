"""Exact replay of the conic construction on all ternary tensor coordinates."""
from fractions import Fraction
from math import prod


for d in range(2, 13):
    nodes = [x for x in range(-d, d + 1) if x]
    constant = prod(-x for x in nodes)
    weights = {a: Fraction(-constant, a*a*prod(a-b for b in nodes if b != a))
               for a in nodes}
    for y_count in range(d + 1):
        for z_count in range(d - y_count + 1):
            exponent = y_count + 2*z_count
            tensor_entry = sum(c*a**exponent for a, c in weights.items())
            assert tensor_entry == (y_count == 1 and z_count == 0)
    assert all(weights.values())
print('All ternary tensor coordinates agree in degrees 2 through 12.')
