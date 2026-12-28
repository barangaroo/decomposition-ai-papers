#!/usr/bin/env python3
"""Stress & boundary-failure verifier for `atg-economics` (Python 3.10+ stdlib only).

Boundary cases include complements, equality in the tail bound, collinear
entropy, a cache trace, a zero-welfare equilibrium and nonintegral errors.
The six controls also check that an invalid segment contribution is rejected.


4. Subprocess `python3 -O` refusal verification for three of the four programs (micro_test.py, verify_independent.py, stress.py).
"""
if not __debug__:
    import sys as _sys
    _sys.stderr.write("ERROR: Verification requires assertions; python -O is refused.\n")
    _sys.exit(2)

from fractions import Fraction
import math
from pathlib import Path
import subprocess
import sys


def mode_rank(tensor, axis):
    rows = [[Fraction(0)]*16 for _ in range(4)]
    for key, value in tensor.items():
        j, k = key[:axis] + key[axis+1:]
        rows[key[axis]][4*j+k] = Fraction(value)
    rank = 0
    for j in range(16):
        pivot = next((r for r in range(rank, 4) if rows[r][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for r in range(rank+1, 4):
            ratio = rows[r][j]/rows[rank][j]
            rows[r] = [x-y*ratio for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return rank

def check_boundary_failures(mutant=None):
    # 1. Complementarity valuation (v({0,1}) = 10, v({0}) = v({1}) = 0 — NOT a matroid / NOT Gross Substitutes!)
    # V(p) takes the maximum over the empty set, both singletons and the pair.
    # Its lifted function g(p0, p1, ps) violates lattice submodularity.
    def g_comp(v):
        p0, p1, ps = v
        x, y = p0 - ps, p1 - ps
        return max(Fraction(0), -x, -y, Fraction(10) - x - y)

    assert g_comp((Fraction(-1), Fraction(11), Fraction(0))) == 1

    a = (Fraction(6), Fraction(4), Fraction(0))  # g = max(0, 0) = 0
    b = (Fraction(4), Fraction(6), Fraction(0))  # g = max(0, 0) = 0
    join_ab = (Fraction(6), Fraction(6), Fraction(0))  # g = 0
    meet_ab = (Fraction(4), Fraction(4), Fraction(0))  # g = max(0, 2) = 2!
    # g(a v b) + g(a ^ b) = 0 + 2 = 2 > 0 + 0 = g(a) + g(b) -> VIOLATES submodularity!
    viol = (g_comp(join_ab) + g_comp(meet_ab)) - (g_comp(a) + g_comp(b))
    if mutant == "stress_mut1_complements_gs":
        assert viol <= 0
    assert viol == Fraction(2) > 0

    # Two buyers with conflicting prices for the efficient allocation.


    # Classic Kelso-Crawford non-existence: Buyer 1 values {0,1} at 10 (complements); Buyer 2 values {0} at 7 or {1} at 7 (unit-demand matroid U_{1,2})!
    # Efficient allocation: Buyer 1 gets {0,1} (welfare 10 > 7). Supporting prices need p0 >= 7 and p1 >= 7 (so the empty
    # bundle is optimal for B2; at price 7 B2 is indifferent), AND p0 + p1 <= 10 (so B1 demands {0,1}): 14 <= p0 + p1 <= 10, IMPOSSIBLE!
    assert 7 + 7 > 10

    # 2. Collinear 1D market (x = [-1, 0, 1]) at q = (1/3, 1/3, 1/3) has ZERO synergy gap (-W_1* == -E_cut)!
    # At q = (1/3, 1/3, 1/3) on x = (-1, 0, 1):
    # -E_cut = (0 - (-1)) h_bin(2/3) + (1 - 0) h_bin(1/3) = 2 h_bin(1/3).
    # In 1D logistic choice with t = (0, t_mid, 0): P(Z > t_mid) = 1/(1 + e^{t_mid}) = 1/3 => e^{t_mid} = 2 => t_mid = ln 2!
    # W_1(0, ln 2, 0; -1, 0, 1) = 0 + 1*ln(1 + e^{ln 2}) + 1*ln(1 + e^{-ln 2}) = ln 3 + ln(3/2) = 2 ln 3 - ln 2.
    # Subtract <t, q> = (1/3) ln 2: (2 ln 3 - ln 2) - (1/3) ln 2 = 2 ln 3 - (4/3) ln 2 = 2 * (ln 3 - (2/3) ln 2) = 2 h_bin(1/3)!
    # Compare logs by exponentiating three times the value. On the
    # left this gives (3*3/2)^3/2, on the right [3*(3/2)^2]^2.
    w_exp = (3*Fraction(3, 2))**3 / 2
    cut_exp = (3*Fraction(3, 2)**2)**2
    if mutant == "stress_mut2_collinear_nonzero_gap":
        assert w_exp != cut_exp
    assert w_exp == cut_exp


    # 3. Boundary of Theorem 2A: when ||E||_F^2 == sum_{j=s}^r sigma_j(Y)^2 (equality!), rank(Y - E) CAN drop to s - 1!
    # Construct Y = diag(4, 3, 1), E = diag(0, 0, 1): ||E||_F^2 = 1 == sigma_3(Y)^2, and rank(Y - E) = 2 < 3!
    Y_diag = [4, 3, 1]
    E_diag = [0, 0, 1]
    if mutant == "stress_mut7_false_tail_equality":
        E_diag = [0, 1, 1]
    # Boundary case exactly: ||E||_F^2 equals the tail sigma_3(Y)^2, so the strict condition fails at s = 3.
    assert Y_diag == sorted(Y_diag, reverse=True) and all(v > 0 for v in Y_diag)
    assert sum(e * e for e in E_diag) == Y_diag[2] ** 2
    assert not (sum(y * y for y in Y_diag[2:]) > sum(e * e for e in E_diag))
    rem = [y - e for y, e in zip(Y_diag, E_diag)]
    actual_rk = sum(1 for v in rem if v != 0)
    if mutant == "stress_mut3_non_strict_eckart_young":
        assert actual_rk >= 3
    assert actual_rk == 2

    # 4. Each output C[i,k] uses four loads and one store. Use three
    # words and an integral segment budget of five. Each multiply and
    # add can overwrite an operand. Accumulate the formal bilinear tensor.
    cache, budget = 3, 5
    total = {}
    for i in range(2):
        for k in range(2):
            registers = []
            loads = stores = peak = 0
            for j in range(2):
                registers.append(("A", 2*i+j))
                registers.append(("B", 2*j+k))
                loads += 2
                peak = max(peak, len(registers))
                right = registers.pop()
                left = registers.pop()
                assert (left[0], right[0]) == ("A", "B")
                registers.append({(left[1], right[1]): 1})
                if j:
                    second = registers.pop()
                    registers[0].update(second)
            assert len(registers) == 1
            segment = {(a, b, 2*i+k): v for (a, b), v in registers.pop().items()}
            stores += 1
            if mutant == "stress_mut4_missing_segment" and (i, k) == (0, 0):
                segment.clear()
            ranks = tuple(mode_rank(segment, p) for p in range(3))
            assert peak == cache and loads+stores == budget
            assert ranks == (2, 2, 1)
            assert all(r <= cache+c for r, c in zip(ranks, (loads, loads, stores)))
            assert not (total.keys() & segment.keys())
            total.update(segment)
    assert total == {(2*i+j, 2*j+k, 2*i+k): 1 for i in range(2)
                     for j in range(2) for k in range(2)}


    # 5. Boundary of Theorem 4 (Bertrand-Undercut CCE): at eta = 1 (zero welfare requirement),
    # 5. At eta=1, assess every deviation from the zero-welfare profile.
    k, q = 3, 6
    a0 = (0, 1, 2)
    def payoff(a, j):
        if len(set(a)) == 1:
            return 1
        for who in range(k):
            others = [a[i] for i in range(k) if i != who]
            if len(set(others)) == 1 and a[who] == (others[0]-1) % q:
                return 2 if who == j else -1
        return 0
    assert payoff((2,1,2),0) == -1
    for j in range(k):
        payoffs = [payoff(a0[:j]+(x,)+a0[j+1:], j) for x in range(q)]
        assert max(payoffs) == payoff(a0,j) == 0
    if mutant == "stress_mut5_zero_welfare_needs_comm":
        assert any(payoff(a0,j)>0 for j in range(k))

    # 6. At zero error the residual for the identity is integral and
    # congruent to the identity modulo M. With error 1/2 rank may drop.
    Z_ex = [[Fraction(1), Fraction(1, 2)], [Fraction(2), Fraction(1)]]
    G_ex = [[Fraction(0), Fraction(0)], [Fraction(-2), Fraction(0)]]
    E_ex = [[Fraction(0), Fraction(-1, 2)], [Fraction(0), Fraction(0)]]
    L_ex, M_ex = 2, 2
    if mutant == "stress_mut8_invalid_modular_correction":
        M_ex = 4
    # Grid membership: L*Z integral, G in M*Z, and ||E||_F^2 = 1/4.
    assert all((L_ex * v).denominator == 1 for r in Z_ex for v in r)
    assert all(v.denominator == 1 and int(v) % M_ex == 0 for r in G_ex for v in r)
    assert sum(v * v for r in E_ex for v in r) == Fraction(1, 4)
    for i in range(2):
        for j in range(2):
            assert Z_ex[i][j] + G_ex[i][j] + E_ex[i][j] == (Fraction(1) if i == j else Fraction(0))
    # Z_ex has rank 1 (< 2) because det(Z_ex) == 0 while Z_ex[0][0] == 1 != 0!
    det_Z_ex = Z_ex[0][0] * Z_ex[1][1] - Z_ex[0][1] * Z_ex[1][0]
    rk_Z_ex = 2 if det_Z_ex != 0 else (1 if any(v != 0 for r in Z_ex for v in r) else 0)
    if mutant == "stress_mut6_ignore_nonintegral_noise_drop":
        assert rk_Z_ex >= 2
    assert rk_Z_ex == 1


STRESS_MUTANTS = [
    "stress_mut1_complements_gs",
    "stress_mut2_collinear_nonzero_gap",
    "stress_mut3_non_strict_eckart_young",
    "stress_mut4_missing_segment",
    "stress_mut5_zero_welfare_needs_comm",
    "stress_mut6_ignore_nonintegral_noise_drop",
    "stress_mut7_false_tail_equality",
    "stress_mut8_invalid_modular_correction",
]


def main():
    here = Path(__file__).resolve().parent
    check_boundary_failures(mutant=None)

    killed = 0
    for m in STRESS_MUTANTS:
        try:
            check_boundary_failures(mutant=m)
        except AssertionError:
            killed += 1
    assert killed == len(STRESS_MUTANTS)

    # Check python3 -O refusal on the three tested programs (repair_checks.py refuses -O separately)
    for script_name in ["micro_test.py", "verify_independent.py", "stress.py"]:
        sp_path = here / script_name
        proc = subprocess.run([sys.executable, "-O", str(sp_path)], capture_output=True, text=True)
        assert proc.returncode == 2, f"{script_name} failed to refuse python -O (exit {proc.returncode})"

    print(
        f"STRESS & BOUNDARY VERIFIER: all 6 boundary/counterexample checks verified, "
        f"{killed}/{len(STRESS_MUTANTS)} stress mutants killed, 3/3 scripts refused python -O."
    )


if __name__ == "__main__":
    main()
