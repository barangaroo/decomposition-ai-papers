"""Checker for the K_7 Ramsey multiplicity certificate (Python standard library only).

usage:
  python3 verify/verify.py             # fast checks (a few seconds)
  python3 verify/verify.py --recount   # also recompile verify/gate/gate_count.c with `cc`
                                       # and recount the candidate from the certificate
                                       # (about 8 minutes on 2 threads)

Fast checks
  1. certificate file: SHA-256, shape, integer entries in [0, D], A[0] = D
  2. structure: round(A/D) = [Q'(z) = 0] at all 1024 points, where Q' is the
     PR #495 bent function; the changed elements (W, G, 56 further) and their values
  3. the three symmetry generators are bijective linear maps of F_2^10 preserving A
  4. exact assembly of t(K7,W)+t(K7,1-W) from the shipped exponent-vector counts
     (counts/*.red, counts/*.blue, produced by verify/gate/gate_count.c), after
     checking that the weight classes named in each count file are exactly the
     fractional values of the corresponding input
  5. exact comparisons (Fractions) and the decimal statements of the paper
The fast mode trusts the shipped counts; --recount regenerates the candidate's
counts from the certificate and compares them term by term.
"""
import hashlib, json, os, subprocess, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CERT = os.path.join(ROOT, "data", "certificate.json")
CERT_SHA = "d80c144ba8d9e9c96c4f79f932db3c7c9b5a2ebe2d900865fc275890fbf05951"

T_NUM = 4545648809953912583815503993005848708142035591887082968909811566318638901415446055918273739245005623789029050287333623
T_DEN = 7205759403792793600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
# published numerators (ratio to 2^-20 is n / (2^137 5^119))
N_PR495 = 17340789262384175766202131160955524551429761381999546842924002029216323978028668915928247117391967396260902910231148178438673
N_DEM2026 = 17892498547396301571433305579749092102520027990047780351849883673706825992735643221635982037755183738424912302444299812642873

FAILS = []


def check(cond, msg):
    print(("PASS  " if cond else "FAIL  ") + msg)
    if not cond:
        FAILS.append(msg)


def dec(x, digits):
    """truncated decimal expansion of a nonnegative Fraction"""
    q = x.numerator * 10 ** digits // x.denominator
    s = str(q).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


# ---- the PR #495 / [Dem2026] sets, written from the text descriptions ----
def b(z, i):
    return (z >> i) & 1


def n1(z):
    return sum(1 for i in range(4) if b(z, 2 * i) ^ b(z, 2 * i + 1))


def n2(z):
    return sum(1 for i in range(4) if b(z, 2 * i) and b(z, 2 * i + 1))


def Q(z):
    return (n2(z) + (b(z, 8) | b(z, 9))) % 2


def inF(z):
    return (b(z, 8) == 1 and n1(z) == 0 and n2(z) % 2 == 0) or (b(z, 8) == 0 and b(z, 9) == 1 and n1(z) == 4)


def inG(z):
    return (b(z, 8) == 1 and n1(z) == 0 and n2(z) % 2 == 1) or (b(z, 8) == 0 and b(z, 9) == 0 and n1(z) == 4)


def inW(z):
    return z != 0 and b(z, 8) == 0 and b(z, 9) == 0 and n1(z) == 0 and n2(z) % 2 == 0


def Qp(z):
    return Q(z) ^ (1 if (inF(z) or inG(z)) else 0)


def load_cert():
    raw = open(CERT, "rb").read()
    check(hashlib.sha256(raw).hexdigest() == CERT_SHA, "certificate SHA-256 = " + CERT_SHA)

    def nofloat(s):
        raise ValueError("float literal in certificate")
    c = json.loads(raw.decode(), parse_float=nofloat)
    n, D, A = int(c["n"]), int(c["D"]), c["A"]
    ok = n == 10 and D == 10 ** 6 and len(A) == 1024 and all(isinstance(a, int) and 0 <= a <= D for a in A)
    check(ok, "shape: n = 10, D = 10^6, 1024 integer entries in [0, D]")
    check(A[0] == D, "A[0] = D (red inside the blocks)")
    return c, n, D, A


def structure(c, n, D, A):
    N = 1 << n
    check(sum(1 for z in range(N) if Q(z) == 0) == 496, "Q has 496 zeros (including 0)")
    F = [z for z in range(N) if inF(z)]; G = [z for z in range(N) if inG(z)]; W = [z for z in range(N) if inW(z)]
    check((len(F), len(G), len(W)) == (32, 32, 7), "|F| = 32, |G| = 32, |W| = 7")
    check(all(((2 * A[z] + D) // (2 * D)) == (1 - Qp(z)) for z in range(N)),
          "round(A/D) = [Q'(z) = 0] at all 1024 points, Q' = Q xor 1_{F u G}")
    check(all(A[z] == D for z in W), "(a) all 7 elements of W have A = 10^6 (full red)")
    gv = sorted(set(A[z] for z in G))
    check(gv == [123482, 124524, 125587], "(b) values on G: %s (PR #495: 144024)" % gv)
    print("      G class sizes:", {v: sum(1 for z in G if A[z] == v) for v in gv})
    rest = [z for z in range(N) if Qp(z) == 1 and not inG(z) and A[z] != 0]
    rv = sorted(set(A[z] for z in rest))
    check(len(rest) == 56 and rv == [4519, 13719, 14225, 14434],
          "(c) %d further Q'=1 elements with values %s" % (len(rest), rv))
    print("      their class sizes:", {v: sum(1 for z in rest if A[z] == v) for v in rv})
    others = [z for z in range(N) if not (inW(z) or inG(z) or z in rest)]
    check(all(A[z] == (D if Qp(z) == 0 else 0) for z in others),
          "every other element has A = D if Q' = 0 and A = 0 if Q' = 1 (as in PR #495)")


def symmetries(c, n, A):
    gens = c.get("symmetry_generators", [])
    check(len(gens) == 3, "three symmetry generators declared")
    for k, g in enumerate(gens):
        def img(z):
            r = 0
            for i in range(n):
                if (z >> i) & 1:
                    r ^= g[i]
            return r
        images = [img(z) for z in range(1 << n)]
        bij = len(set(images)) == (1 << n)
        pres = all(A[images[z]] == A[z] for z in range(1 << n))
        check(bij and pres, "generator %d is a bijective linear map with A(g z) = A(z)" % (k + 1))


def read_input(path):
    with open(path) as f:
        n, D = map(int, f.readline().split())
        A = [int(x) for x in f.readline().split()]
    return n, D, A


def colour_density(path, n_expect, D_expect, A, blue):
    with open(path) as f:
        head = f.readline().split()
        n, D = int(head[3]), int(head[5])
        classes = [int(x) for x in f.readline().split()[1:]]
        terms = []
        for line in f:
            p = line.split()
            assert p[0] == "term"
            terms.append((int(p[1]), [int(x) for x in p[2:2 + len(classes)]], int(p[2 + len(classes)])))
    w = [D - a for a in A] if blue else A
    frac = sorted(set(x for x in w if 0 < x < D))
    check(n == n_expect and D == D_expect and sorted(classes) == frac,
          "%s: header n, D and weight classes match the input" % os.path.basename(path))
    N = 1 << n
    tot = Fraction(0)
    for m, e, cnt in terms:
        num = 1; den = 1
        for v, k in zip(classes, e):
            num *= v ** k; den *= D ** k
        tot += Fraction(N, m) * cnt * Fraction(num, den)
    return tot / Fraction(N) ** 7


def assemble(label):
    n, D, A = read_input(os.path.join(ROOT, "data", "inputs", label + ".txt"))
    tr = colour_density(os.path.join(ROOT, "counts", label + ".red"), n, D, A, False)
    tb = colour_density(os.path.join(ROOT, "counts", label + ".blue"), n, D, A, True)
    return A, tr, tb


def main():
    c, n, D, A = load_cert()
    structure(c, n, D, A)
    symmetries(c, n, A)

    Ain, tr, tb = assemble("cand")
    check(Ain == A and int(open(os.path.join(ROOT, "data", "inputs", "cand.txt")).readline().split()[1]) == D,
          "data/inputs/cand.txt is the certificate's A and D")
    t = tr + tb
    r = t * 2 ** 20
    print("      t_red  =", tr.numerator, "/", tr.denominator)
    print("      t_blue =", tb.numerator, "/", tb.denominator)
    print("      t      =", t.numerator, "/", t.denominator)
    print("      t*2^20 =", r.numerator, "/", r.denominator)
    print("      t*2^20 = %s..." % dec(r, 40))
    check(t == Fraction(T_NUM, T_DEN), "t equals the stated exact fraction")
    check(dec(r, 30) == "0.661478961403759979848910587753", "30-digit truncation 0.661478961403759979848910587753")
    check(r <= Fraction("0.6614789615") and r < Fraction("0.66147896141"),
          "t*2^20 <= 0.6614789615 and < 0.66147896141")

    _, pr, pb = assemble("pr495"); rp = (pr + pb) * 2 ** 20
    _, dr, db = assemble("dem2026"); rd = (dr + db) * 2 ** 20
    check(rp == Fraction(N_PR495, 2 ** 137 * 5 ** 119), "PR #495 rebuild reproduces its published numerator exactly")
    check(rd == Fraction(N_DEM2026, 2 ** 137 * 5 ** 119), "[Dem2026] rebuild reproduces its published numerator exactly")
    print("      PR #495   t*2^20 = %s..." % dec(rp, 30))
    print("      [Dem2026] t*2^20 = %s..." % dec(rd, 30))
    check(r < rp, "strictly below PR #495 (exact); gap = %.4e, relative %.3e" % (float(rp - r), float((rp - r) / rp)))
    check(r < rd, "strictly below [Dem2026] (exact); gap = %.7f" % float(rd - r))
    print("      share of the [Dem2026] gap due to PR #495: %.5f of %.5f" % (float(rd - rp), float(rd - r)))
    check(r < Fraction("0.6869") and r < Fraction("0.835"), "below DFL2012 0.6869 and JST1996 0.835")

    if "--recount" in sys.argv:
        recount(n, D, A)

    print()
    print("ALL CHECKS PASS" if not FAILS else "%d CHECK(S) FAILED" % len(FAILS))
    sys.exit(1 if FAILS else 0)


def recount(n, D, A):
    import tempfile, time
    gdir = os.path.join(HERE, "gate")
    tmp = tempfile.mkdtemp(prefix="k7recount_")
    exe = os.path.join(tmp, "gate_count")
    subprocess.run(["cc", "-O3", "-Wall", "-pthread", os.path.join(gdir, "gate_count.c"), "-o", exe], check=True)
    inp = os.path.join(tmp, "cand.txt")
    with open(inp, "w") as f:
        f.write("%d %d\n%s\n" % (n, D, " ".join(map(str, A))))
    for col in ("red", "blue"):
        t0 = time.time()
        out = subprocess.run([exe, inp, col, "2"], capture_output=True, text=True, check=True).stdout
        new = sorted(out.strip().split("\n"))
        old = sorted(open(os.path.join(ROOT, "counts", "cand." + col)).read().strip().split("\n"))
        check(new == old, "recount %s from the certificate equals counts/cand.%s (%d lines, %.0f s)"
              % (col, col, len(new), time.time() - t0))


if __name__ == "__main__":
    main()
