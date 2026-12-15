"""Export explicit bilinear schemes for T_n = F_3[x]/(x^n), n = 6..24 (Coupled CRT-Jet family).

Uses the builder in the X-47 campaign (src/run_h08_f3.py) and the boundary gadgets J_2, J_2_3, J_3
read from the P-022 certificates. Parameter rule as in the campaign's C++ cross-checker.
Run from the lab root:  python3 <this file> <out_dir>
"""
import json, os, sys
LAB = os.getcwd()
sys.path.insert(0, os.path.join(LAB, "02_DISCOVERIES/campaigns/x47-block-shortening/src"))
import run_h08_f3 as h  # noqa: E402

out = sys.argv[1]
p022 = os.path.join(LAB, "02_DISCOVERIES/results/E2-finite-field-rank/f3-truncated-polynomial-ranks/data")
g = h.extract_verified_boundary_gadgets(p022)
quads = [[1, 0, 1], [2, 1, 1], [2, 2, 1]]
cubics = [[c0, c1, c2, 1] for c0 in (1, 2) for c1 in (0, 1, 2) for c2 in (0, 1, 2)
          if all((c0 + c1 * x + c2 * x * x + x ** 3) % 3 for x in (0, 1, 2))]
assert len(cubics) == 8
for n in range(6, 25):
    target = 3 * n - 5 if n <= 8 else 4 * n - 13
    k = 2 if n <= 8 else 3
    m = n - k
    em1 = ep1 = einf = 1
    nc = 0
    if n <= 8:
        gname, nq = "J_2", n - 5
    elif n == 9:
        gname, nq = "J_2_3", 3
    else:
        nq = 3
        delta = 2 * n - 18
        nc = min(8, delta // 3)
        rem = delta - 3 * nc
        gname = "J_2_3"
        if rem % 2:
            gname, rem = "J_3", rem - 1
        a = min(2, rem); em1 += a; rem -= a
        a = min(2, rem); ep1 += a; rem -= a
        a = min(2, rem); einf += a; rem -= a
        assert rem == 0
    k0, kk, bterms = g[gname]
    assert kk == k
    terms = h.build_coupled_crt_jet_scheme(n, m, k0, k, bterms, em1, ep1, einf, quads[:nq], cubics[:nc])
    assert len(terms) == target, (n, len(terms), target)
    obj = {"algebra": "F_3[x]/(x^%d)" % n, "field": "GF(3)", "dims": [n, n, n], "rank": len(terms),
           "convention": "sum_r a_r[i] b_r[j] c_r[k] = 1 if i+j == k else 0 (mod 3), 0 <= i,j,k < n",
           "construction": {"family": "Coupled CRT-Jet", "m": m, "k": k, "boundary_gadget": gname,
                            "exp_x_minus_1": em1, "exp_x_plus_1": ep1, "exp_inf": einf,
                            "quadratics": quads[:nq], "cubics": cubics[:nc]},
           "terms": [{"a": [x % 3 for x in t["a"]], "b": [x % 3 for x in t["b"]], "c": [x % 3 for x in t["c"]]} for t in terms]}
    json.dump(obj, open(os.path.join(out, "T%02d_F3_rank%d.json" % (n, len(terms))), "w"))
    print(n, len(terms))
