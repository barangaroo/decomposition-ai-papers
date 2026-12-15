#!/usr/bin/env python3
"""check_fib.py takes R_cov(A_11^4)^2 = 19/16 as input and checks that the 11-dim Schur block
equals the reference Gram matrix G_num/G_den written in the colouring certificate.  This script
checks that this reference Gram matrix is exactly the Gram matrix of the Delaunay certificate
verified by check_delaunay.py.  Run from the package root:  python3 verify/check_link.py"""
import json
from fractions import Fraction as F
A = json.load(open('data/d11_gamma_A11_r3_orbit_cert.json'))
GA = [[F(int(x), int(A['G_den'])) for x in r] for r in A['G_num']]
for f in ['data/chi_d13_k1240029_fib.json', 'data/chi_d14_k4251528_fib.json']:
    C = json.load(open(f))
    b = [b for b in C['blocks'] if b['type'] == 'certified_orbit_block'][0]
    GB = [[F(int(x), int(b['G_den'])) for x in r] for r in b['G_num']]
    assert GB == GA, f
    assert F(b['R_cov2_exact']) == F(19, 16)
    print('ok', f, ': reference block = Gram of the A_11^4 Delaunay certificate, R^2 = 19/16')
