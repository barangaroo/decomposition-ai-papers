"""Implementation of the eight-update and ten-update schedules of the paper (Sections 3-6).

Use CP slices and factor matrices as in alg_current.py. The ties are functions
of canonical equations of a single affine set, a predetermined tape and
the step index. No hidden factors, prior states or residuals enter choose().
"""
from dataclasses import dataclass

from flint import fmpq_mat as Mat, fmpq as Q
import alg_current as ls
from alg_current import (Draw, Exceptional, basic, chain, cols, component_basis, free,
                     join, kernel, matrix, record, require, solve, stack)

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def schedule(r, short=None):
    if r < 6:
        raise ValueError("need r >= 6")
    p = (2*r-1)//5
    u = r-2*p
    if short is None:
        short = 1 <= u < p
    if short:
        if not 1 <= u < p:
            raise ValueError("eight-update schedule requires 1 <= r-2p < p")
        # Kind, input length, output length, or requested chain lengths.
        return ("open", "pins", ("pins", 2, p+1), (p+1,)+(2,)*u+(1,)*(p-u-1),
                ("extend", p+1, r), (r,), (r,), "last")

    def balanced(s):
        return tuple(r//s+int(i < r%s) for i in range(s))

    q = (r-1)//2
    length = r-q+2
    steps = ["open", "links", balanced(q+1), balanced(q), ("extend", 3, length),
             (length,)+(1,)*(r-length)]
    if length < r:
        steps.extend([("extend", length, r), (r,)])
    return tuple(steps+[(r,), "last"])


@dataclass(frozen=True)
class Start:
    r: int
    W: Mat
    P: Mat
    D: Mat
    pins: tuple
    tape: tuple
    plan: tuple

    @staticmethod
    def from_tape(n, r, tape, short=None):
        """Reserve one block for the repeated constraints in (1) and (2)."""
        plan = schedule(r, short)
        if n < r:
            raise ValueError("need n >= r")
        p, k = (2*r-1)//5, 2*r-1
        a = max(2*p, (r+p+1)//2)
        if len(tape) < 2+len(plan):
            raise ValueError("two start blocks and one per change required")
        W = matrix(n, a, lambda i, j: int(i == j))
        D = matrix(k, k, lambda i, j: Q(i+1, k+1) if i == j else 0)
        P = Draw(tape[0]).block(a, k)
        return Start(r, W, P, D, tuple(tape[1]), tuple(tuple(v) for v in tape[2:]), plan)

    def factors(self):
        Y = self.W*self.P
        Z = matrix(Y.nrows(), Y.ncols(), lambda i, j: int(i == 0)+int(i == 1)*self.D[j, j])
        return Y, Y, Z


def pin_rows(start, Z):
    Zstar = stack(Z, Z*start.D)
    N = kernel(Zstar)
    u = start.r-2*((2*start.r-1)//5)
    return Draw(start.pins).block(u+1, N.nrows())*N


def links(T, F, E, U, draw, start, use_pins):
    P, D, W, r = start.P, start.D, start.W, start.r
    a, p = P.nrows(), (2*r-1)//5
    require(F.nrows() == p, "wrong first kernel")
    pairs = kernel(E*stack(-P*D, P).transpose())
    require(pairs.nrows() == p, "lost pairs")
    v, w = cols(pairs, range(a)), cols(pairs, range(a, 2*a))
    L = stack(v, w)*W.transpose()
    target = stack(v*P, v*P*D)
    first = solve(F.transpose(), (target-L*T).transpose()).transpose()
    A, B = record(L*U, first)
    require(A.nrows() == 2*p, "physical restrictions")
    base = T+U*basic(A, B).transpose()*F
    V = U*free(A).transpose()
    if use_pins:
        R = pin_rows(start, v*P)
        rhs = solve(V, -base*R.transpose())
        J, data = record(R*F.transpose(), rhs.transpose())
        require(J.nrows() == r-2*p+1, "pin rank")
        N = free(J)
        delta = basic(J, data)+draw.block(r-2*p, N.nrows())*N
    else:
        delta = draw.block(r-2*p, p)
    result = base+V*delta*F
    assert L*result == target
    if use_pins:
        assert not any((result*R.transpose()).entries())
    return result


def extension(E, B, T, F, start, draw, kind):
    """Solve (4) with the action of the graph represented in its own basis."""
    D, r = start.D, start.r
    option, d, length = kind
    S = kernel(stack(F, F*D))
    if option == "pins":
        P, p = start.P, (2*r-1)//5
        require(S.nrows() == 2*r-2*p+1, "wrong S+")
        seeds = kernel(kernel(S)*P.transpose())*P
        require(seeds.nrows() == p, "seed reconstruction")
        S = kernel(stack(F, F*D, pin_rows(start, seeds)))
    else:
        seeds = kernel(chain(kernel(S), D, d))
        require(seeds.nrows() > 0, "no initial seed")
    require(S.nrows() == r, "row space recovery")
    w = draw.block(1, seeds.nrows())*seeds
    require(all(w.entries()), "partial support")
    first, second = T*S.transpose(), T*D*S.transpose()
    require(first.rank() == r, "graph rank")
    walk = solve(first, second)
    state = solve(first, T*w.transpose())
    moments = [state]
    for _ in range(length):
        moments.append(walk*moments[-1])
    require(join(*moments[:length]).rank() == length, "dependent moments")
    full = chain(w, D, length+1)
    J, data = record(stack(E, full), stack(B, (first*join(*moments)).transpose()))
    require(J.nrows() == E.nrows()+length-d, "extension rank")
    N = free(J)
    return basic(J, data)+first*draw.block(r, N.nrows())*N


def choose(affine, start, index):
    E, B = affine
    T = basic(E, B)
    F = free(E)
    kind = start.plan[index]
    if kind == "last":
        require(not F.nrows(), "dependent final products")
        return T
    r, W, P, D = start.r, start.W, start.P, start.D
    U = component_basis(T, r)
    a, p = P.nrows(), (2*r-1)//5
    draw = Draw(start.tape[index])
    if kind == "open":
        require(E.nrows() == 2*a, "initial rank")
        G, H = T*P.transpose(), T*D*P.transpose()
        N = kernel(join(H, -G))
        require(N.nrows() == 2*a-r, "paired rank")
        pairs = draw.block(p, N.nrows())*N
        v, w = cols(pairs, range(a)), cols(pairs, range(a, 2*a))
        require(stack(v, w).rank() == 2*p, "independent links")
        J, data = record(stack(E, v*P*D*D), stack(B, w*H.transpose()))
        require(J.nrows() == 2*a+p, "new moment constraints")
        R = free(J)
        result = basic(J, data)+U*draw.block(r, R.nrows())*R
    elif kind in ("pins", "links"):
        result = links(T, F, E, U, draw, start, kind == "pins")
    elif kind[0] in ("pins", "extend"):
        result = extension(E, B, T, F, start, draw, kind)
    else:
        null = kernel(stack(T, F))
        chains = []
        for d in kind:
            allowed = kernel(chain(null, D, d))
            require(allowed.nrows(), "empty seed space")
            w = draw.block(1, allowed.nrows())*allowed
            if d == r:
                require(all(w.entries()), "partial support")
            chains.append(chain(w, D, d))
        Qlist = stack(*chains)
        require((E*Qlist.transpose()).rank() == r, "restricted rank")
        result = solve(E*Qlist.transpose(), B).transpose()*Qlist
    assert E*result.transpose() == B
    return result


def run(tensor, start, callback=None):
    n = len(tensor)
    if n != start.W.nrows() or any(t.nrows() != n or t.ncols() != n for t in tensor):
        raise ValueError("expected n slices of size n by n")
    factors = start.factors()
    history = [factors]
    for index, kind in enumerate(start.plan):
        mode = 2 if kind == "last" else index % 2
        M, data = ls.step_data(tensor, factors, mode)
        eq = ls.affine_equations(M, data)
        E, B = eq
        fallback = 0
        try:
            T = choose(eq, start, index)
        except Exceptional:
            F = free(E)
            T = basic(E, B)
            if F.nrows():
                T -= T*F.transpose()*(F*F.transpose()).inv()*F
            fallback = index+1
        require(E*T.transpose() == B, "normal equations")
        factors = tuple(T if j == mode else b for j, b in enumerate(factors))
        history.append(factors)
        if callback:
            callback(index, kind, mode, T, fallback)
        if fallback:
            return history, fallback
    return history, 0
