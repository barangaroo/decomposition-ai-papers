"""Mutation controls, tilted polygon perturbations and a lost endpoint layer."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import executable

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")


def subprocess_checks():
    for program in ("check.py", "verify.py"):
        def call(args, optimized=False):
            cmd = [executable, "-B"] + (["-O"] if optimized else []) + [program, *args]
            return run(cmd, cwd=Path(__file__).parent, capture_output=True, text=True,
                       timeout=45)

        for args, values in (([], (90, 720)), (["--base"], (2, 16))):
            result = call(args)
            assert result.returncode == 0, result
            assert all(str(n) in result.stdout.split() for n in values), result
            for mutation in ("--mutate", "--off-center"):
                result = call([*args, mutation])
                assert result.returncode and "AssertionError" in result.stderr, result
        result = call([], optimized=True)
        assert result.returncode and "Assertions required." in result.stderr, result
        print(f"{program} passed both sizes and rejected four mutations and -O.")


def polygon(e, t):
    # In one quadrant integrate the lower of the two heights up to u=t.
    assert e < t < 1/e
    x = (t-e)/(1-e*e)
    y = (1-e*t)/(1-e*e)
    assert 0 < x < t and 0 < y < 1 and x + e*y == t and e*x + y == 1
    area = x - e*x*x/2 + (t-x)**2/(2*e)
    # Repeat as a transformed polygon with determinant -5.
    corners = [(0, 0), (t, 0), (x, y), (0, 1)]
    pts = [(a+2*b, 3*a+b) for a, b in corners]
    twice = sum(a*d-b*c for (a, b), (c, d) in zip(pts, pts[1:]+pts[:1]))
    assert twice == -10*area
    # The two terms are the means of |v|/t and |u| in the strips.
    slope = -1/(2*t)-t/2
    assert (area/t-1)/e == (slope+e)/(1-e*e)
    assert slope != -t/2 and slope != -1/(2*t)
    return slope


def perturbations():
    count = 0
    for power in range(5, 12):
        e = Q(1, 2**power)
        for j in range(-3, 4):
            t = Q(2)**j
            left, mid, right = (polygon(e, t*s) for s in (Q(1, 2), Q(1), Q(2)))
            assert 2*mid > left + right
            count += 3
        # k=0. For e|v| on [-1,1] the sublevel fraction is min(t/e,1).
        # The negative part after subtracting 1 and dividing by e
        # has integral -1/2 independent of e. Trapezoids are exact here.
        step = e/13
        vals = [(min(i*step/e, 1)-1)/e for i in range(14)]
        assert sum(step*(a+b)/2 for a, b in zip(vals, vals[1:])) == Q(-1, 2)
    assert count == 147
    print(f"Checked {count} tilted polygon evaluations and 7 shrinking layers.")


def escaped_layers():
    # Integrate (t^n-T^n)/(t+L)^(n+3) on t >= T using two substitutions.
    from math import comb, factorial
    count = 0
    for n in range(1, 11):
        for T in [1, 2, 4, 8, 16, 64, 128, 1024, 65536]:
            def mass(L):
                # v = 1/(t+L)
                b = Q(1)/(T+L)
                phi = sum(comb(n, i)*(-L)**i*b**(i+2)/(i+2)
                          for i in range(n+1)) - T**n*b**(n+2)/(n+2)
                # x = (t-T)/(t+L)
                other = sum(comb(n, i)*T**(n-i)*b**(n+2-i) *
                            Q(factorial(i)*factorial(n+1-i), factorial(n+2))
                            for i in range(1, n+1))
                assert phi == other and phi > 0
                return phi
            base = mass(Q(1))
            for L in [Q(1, 2), Q(2), Q(5)]:
                change = mass(L)/base
                bound = ((T+1)/(T+L))**(n+3)
                assert min(1, bound) < change < max(1, bound)
                count += 1
    assert count == 270
    print(f"Recomputed {count} tail integrals by two substitutions.")


def lift_fit():
    # f(x)=(|x|-e)_+ and g(y)=e|y| on [-1,1]. In the chosen
    # coordinates the optimal dilation on either comparison is 1+e.
    count = 0
    for power in range(1, 11):
        e = Q(1, 2**power)
        c = 1+e
        # first-quadrant vertices, one list per body, used in every check below
        Pq = [(e, 1), (c, 0)]
        Dq = [(0, 1), (1, 1-e)]
        Cf = [(0, 1, 1), (0, -1, 1)] + [(a, b, c) for a in (1, -1) for b in (1, -1)]
        Cg = [(1, 0, 1), (-1, 0, 1)] + [(a*e, b, 1) for a in (1, -1) for b in (1, -1)]
        assert len(Pq) == len(set(Pq)) == 2 and len(Dq) == len(set(Dq)) == 2, "quadrant list"
        assert set(Pq) == {v for v in polygon_vertices(Cf) if v[0] >= 0 and v[1] >= 0}
        assert set(Dq) == {v for v in polygon_vertices(Cg) if v[0] >= 0 and v[1] >= 0}
        # each listed point lies on the boundary of its body
        assert all(max(0, abs(x)-e) + abs(s) == 1 for x, s in Pq)
        assert all(e*abs(y) + abs(s) == 1 and abs(y) <= 1 for y, s in Dq)
        # B(h) in B(f): the vertices (1,0), (0,1) of B(h) lie in B(f)
        assert all(max(0, x-e)+s <= 1 for x, s in [(0, 1), (1, 0)])
        # B(f) in (1+e)B(h), sharp: the gauge |x|+|s| of B(h) peaks at c on the vertices of B(f)
        assert max(x+s for x, s in Pq) == c
        # B(f*) in B(h*) = [-1,1]^2
        assert all(abs(y) <= 1 and abs(s) <= 1 for y, s in Dq)
        # B(h*)/(1+e) in B(f*), sharp: the gauge of B(f*) at the corner (1,1) is e+1 = c
        assert max(e*1 + 1, 1) == c and 1/c <= 1 and e/c+1/c == 1
        count += 1
    assert count == 10
    print(f"Checked {count} paired inclusions with sharp dilation for the selected models.")


def coverage():
    from math import factorial
    # Independent of the counters inside check.py and verify.py: compare the
    # cases each program actually ran with the sets enumerated here.
    from argparse import Namespace
    import check
    import verify
    for short in (False, True):
        nmax = 1 if short else 12
        splits = {(p, n-p) for n in range(1, nmax+1) for p in range(n+1)}
        if short:
            splits = {(0, 1), (1, 0)}
        lifts = {(p, q, m) for p, q in splits for m in range(1, 9)}
        inv_c = sum((p >= 1) + (q >= 1) for p, q in splits)
        inv_v = sum((p >= 1) + 2*(q >= 1) for p, q in splits)
        rc, rv = {}, {}
        check.run(short, False, False, rc)
        verify.replay(Namespace(base=short, mutate=False, off_center=False), rv)
        for rec, inv in ((rc, inv_c), (rv, inv_v)):
            assert rec["splits"] == splits, "split set"
            assert rec["lifts"] == lifts, "lift set (m must run over 1..8)"
            assert rec["inverse"] == inv, "inverse-moment tests"
            assert len(rec["inverse_values"]) == inv, "inverse-moment values"
            # multiplicities: each (k, l, m) with m = 1..8 exactly once
            assert sorted(rec["lift_list"]) == sorted(lifts), "lift multiplicities"
        # Recompute every inverse moment (r = -1) here and compare with the values the
        # two programs computed and tested: the "direct" values of verify.py by
        # factorials (beta integrals), the others by closed-form rationals.
        expect_c, expect_v = set(), set()
        for p, q in splits:
            if p >= 1:   # E[1/G] for G gamma of shape p+1 is 1/p
                expect_c.add((p, q, "primal", Q(1, p)))
                expect_v.add((p, q, "primal", Q(1, p)))
            if q >= 1:
                # combined dual value (p+2)/(q(p+1)): E[1/X] = 1/q for X gamma of shape q+1,
                # times E[L^-1] E[Y] = (p+2)/(p+1) for L, Y gamma of shape p+2
                expect_c.add((p, q, "dual", Q(p+2, q*(p+1))))
                expect_v.add((p, q, "ratio", Q(p+2, p+1)))
                # beta integral B(q, p+3)/B(q+1, p+2) by factorials
                beta = lambda x, y: Q(factorial(x-1)*factorial(y-1), factorial(x+y-1))
                expect_v.add((p, q, "direct", beta(q, p+3)/beta(q+1, p+2)))
        assert sorted(rc["inverse_values"]) == sorted(expect_c), "inverse-moment values (check.py)"
        assert sorted(rv["inverse_values"]) == sorted(expect_v), "inverse-moment values (verify.py)"
    assert len(splits) == 2 and inv_c == 2 and inv_v == 3
    full = {(p, n-p) for n in range(1, 13) for p in range(n+1)}
    assert len(full) == 90
    ic = sum((p >= 1) + (q >= 1) for p, q in full)
    iv = sum((p >= 1) + 2*(q >= 1) for p, q in full)
    assert (ic, iv) == (156, 234)
    print(f"Case sets: {len(full)} splits and {8*len(full)} lifts with m=1..8 in both programs; "
          f"{ic} and {iv} inverse-moment tests.")


def polygon_check(vertices, constraints):
    # vertices: list of points; constraints: list of (a, b, c) meaning a*x+b*s <= c.
    # Each vertex must satisfy every constraint, have two independent active
    # constraints, and every constraint must be attained by some vertex.
    for x, s in vertices:
        assert all(a*x + b*s <= c for a, b, c in constraints), ("outside", x, s)
        act = [(a, b) for a, b, c in constraints if a*x + b*s == c]
        assert any(a1*b2 - a2*b1 != 0 for a1, b1 in act for a2, b2 in act), ("not a vertex", x, s)
    for a, b, c in constraints:
        assert max(a*x + b*s for x, s in vertices) == c, ("facet missed", a, b, c)


def polygon_vertices(constraints):
    # Independent enumeration: intersect every pair of defining lines in exact
    # rationals and keep the intersection points that satisfy all constraints.
    pts = set()
    for i, (a1, b1, c1) in enumerate(constraints):
        for a2, b2, c2 in constraints[i+1:]:
            det = a1*b2 - a2*b1
            if det == 0:
                continue
            x, s = Q(c1*b2 - c2*b1, 1)/det, Q(a1*c2 - a2*c1, 1)/det
            if all(a*x + b*s <= c for a, b, c in constraints):
                pts.add((x, s))
    return pts


def lift_vertices():
    # Full vertex lists of B(f), B(f*) for f(x)=(|x|-e)_+ and of the models
    # B(h), B(h*) for h(x)=|x|, checked against their defining inequalities.
    count = 0
    for power in range(1, 11):
        e = Q(1, 2**power)
        c = 1 + e
        Bf = [(c, 0), (e, 1), (-e, 1), (-c, 0), (-e, -1), (e, -1)]
        Cf = [(0, 1, 1), (0, -1, 1)] + [(a, b, c) for a in (1, -1) for b in (1, -1)]
        Bg = [(1, 1-e), (0, 1), (-1, 1-e), (-1, e-1), (0, -1), (1, e-1)]
        Cg = [(1, 0, 1), (-1, 0, 1)] + [(a*e, b, 1) for a in (1, -1) for b in (1, -1)]
        Bh = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        Ch = [(a, b, 1) for a in (1, -1) for b in (1, -1)]
        Bhs = [(1, 1), (-1, 1), (-1, -1), (1, -1)]
        Chs = [(1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1)]
        for V, C in ((Bf, Cf), (Bg, Cg), (Bh, Ch), (Bhs, Chs)):
            assert len(set(V)) == len(V), "repeated vertex"
            assert set(V) == polygon_vertices(C), "vertex list differs from the enumeration"
            polygon_check(V, C)
        inside = lambda pts, C, k=Q(1): all(a*x + b*s <= c*k for x, s in pts for a, b, c in C)
        # B(h) in B(f) in (1+e)B(h), and 1+e is the least such factor.
        assert inside(Bh, Cf) and inside(Bf, Ch, c) and not inside(Bf, Ch, c - Q(1, 10**6))
        # B(h*)/(1+e) in B(f*) in B(h*), and 1+e is the least such factor.
        assert inside(Bg, Chs) and inside(Bhs, Cg, c) and not inside(Bhs, Cg, c - Q(1, 10**6))
        count += len(Bf) + len(Bg)
    assert count == 120
    print(f"Checked {count} vertices of the two lifted bodies against their inequalities.")


if __name__ == "__main__":
    subprocess_checks()
    coverage()
    perturbations()
    escaped_layers()
    lift_vertices()
    lift_fit()
