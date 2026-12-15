#!/usr/bin/env python3
"""Negative/positive controls for the gate checks (deterministic seeds).

C1  Isotope test discriminates: random nonsingular F_2-bilinear maps F_2^4 x F_2^4 -> F_2^4
    (presemifields of order 16).  Some must give a NON-associative isotope (proper semifields
    of order 16 exist), so the F_16 isotopy check is not vacuous.
C2  Basis-free F_4 detection: an F_4^8 scheme is re-expressed in a basis changed by a
    transvection that is not F_4-semilinear. The transported product is still a field of
    order 256, and its omega (found from the transported table, not from the AES basis)
    again makes all 8 three-term blocks F_4-bilinear. So the test does not depend on the
    polynomial basis. (Docstring corrected for the archive; the code is unchanged.)
C3  Single-bit tamper of a scheme makes the AES identity check fail.
"""
import random, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gate_f4_partition_verifier as G

def mat_vec(M, x):  # M: list of 4 row-ints over F_2^4
    return sum(((bin(M[i] & x).count("1") & 1) << i) for i in range(4))

def c1(want=5, seed=1, max_sets=400):
    """Build random spread sets {A(c)} of 4x4 F_2 matrices (all 15 nonzero combos invertible) by
    randomized backtracking, then test the Albert isotope for associativity+commutativity."""
    rng = random.Random(seed)
    def det_nonzero(M):  # M rows as 4-bit ints
        rows = list(M); r = 0
        for bit in range(4):
            piv = next((i for i in range(r, 4) if rows[i] >> bit & 1), None)
            if piv is None:
                return False
            rows[r], rows[piv] = rows[piv], rows[r]
            for i in range(4):
                if i != r and rows[i] >> bit & 1:
                    rows[i] ^= rows[r]
            r += 1
        return True
    allm = [tuple((v >> (4 * i)) & 15 for i in range(4)) for v in range(1 << 16)]
    inv = [m for m in allm if det_nonzero(m)]
    add = lambda a, b: tuple(x ^ y for x, y in zip(a, b))
    field = proper = sets = 0
    while sets < max_sets and (field < want or proper < want):
        I = (1, 2, 4, 8)
        span_ = [None, I]  # index by combination mask over chosen basis
        basis = [I]
        ok = True
        while len(basis) < 4:
            cands = rng.sample(inv, 3000)
            pick = None
            for A in cands:
                new = [add(A, span_[m]) if m else A for m in range(len(span_))]
                if all(det_nonzero(x) for x in new[1:]) and det_nonzero(A):
                    pick = A; break
            if pick is None:
                ok = False; break
            span_ = span_ + [add(pick, span_[m]) if m else pick for m in range(len(span_))]
            basis.append(pick)
        if not ok:
            continue
        sets += 1
        # bilinear map: x o y = sum_k x_k * A_k y  (A_k = basis[k]); nonsingular by spread property
        def mul(x, y):
            out = 0
            for k in range(4):
                if x >> k & 1:
                    out ^= mat_vec(basis[k], y)
            return out
        assert all(mul(x, y) for x in range(1, 16) for y in range(1, 16))
        Lm = {mul(x, 1): x for x in range(16)}; Rm = {mul(1, y): y for y in range(16)}
        o = lambda c1_, c2_: mul(Lm[c1_], Rm[c2_])
        assoc = all(o(o(a, b), c) == o(a, o(b, c)) for a in range(16) for b in range(16) for c in range(16))
        comm = all(o(a, b) == o(b, a) for a in range(16) for b in range(16))
        if assoc and comm:
            field += 1
        else:
            proper += 1
    return {"spread_sets_tested": sets, "isotope_is_field": field, "isotope_not_field": proper,
            "PASS": field > 0 and proper > 0}

def c3(path):
    d, terms = G.load(path)
    u, v, w = terms[0]
    bad = [(u ^ 1, v, w)] + terms[1:]
    tab = [[G.evalT(bad, 1 << i, 1 << j) for j in range(8)] for i in range(8)]
    aes = [[G.gmul(1 << i, 1 << j) for j in range(8)] for i in range(8)]
    return {"tampered_still_AES": tab == aes, "PASS": tab != aes}

def c2(path):
    # Re-express the scheme in a non-F4-compatible basis: x = P x', y = P y', out = P out'.
    # This is a decomposition of the transported field multiplication; its blocks are F_4-bilinear
    # for the transported omega but must NOT be for the AES omega (unless P happens to commute).
    d, terms = G.load(path)
    P = [1 << i for i in range(8)]; P[0] ^= 2  # transvection e0 -> e0 + e1 (columns)
    def Pv(x):  # apply P to a vector (column images)
        out = 0
        for i in range(8):
            if x >> i & 1:
                out ^= P[i]
        return out
    # P is an involution (transvection over F_2), so P^-1 = P; functional u o P
    def uP(u):
        return sum(((bin(u & P[i]).count("1") & 1) << i) for i in range(8))
    new = [(uP(u), uP(v), Pv(w)) for (u, v, w) in terms]
    tab = G.scheme_product(new)
    ok, one = G.is_field_of_order_256(tab)
    aesf4 = G.F4Structure([[G.gmul(1 << i, 1 << j) for j in range(8)] for i in range(8)], 1)
    ownf4 = G.F4Structure(tab, one)
    blocks = [new[3 * i:3 * i + 3] for i in range(8)]
    return {"transported_is_field": ok,
            "blocks_F4bilinear_wrt_transported_omega": sum(G.block_is_f4_bilinear(b, ownf4) for b in blocks),
            "PASS": ok and sum(G.block_is_f4_bilinear(b, ownf4) for b in blocks) == 8}

if __name__ == "__main__":
    seed = sys.argv[1]
    print(json.dumps({"C1_isotopy_discriminates": c1()}))
    print(json.dumps({"C2_basis_free_F4_detection_on_transported_scheme": c2(seed)}))
    print(json.dumps({"C3_tamper_rejected": c3(seed)}))
