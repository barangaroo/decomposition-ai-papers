"""Shared exact-arithmetic routines (affine sets of minimizers, chains, tape draws).

Also contains a logarithmic-length current-minimizer schedule used only as a library here.

Needs python-flint. All arithmetic is rational. Factors and tensor slices are
fmpq_mat objects with factors stored as n by k matrices. The selection functions
receive only the row-reduced equations for the *set* of current minimizers,
the schedule, and the tape. Small fixed test tapes are for examples only.
"""
from dataclasses import dataclass
from flint import fmpq_mat as Mat, fmpq as Q

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


class Exceptional(ValueError):
    """A required rank, kernel or consistency test failed."""


def require(condition, label):
    if not condition:
        raise Exceptional(label)


def matrix(n, k, entry):
    return Mat(n, k, [entry(i, j) for i in range(n) for j in range(k)])


def rows(M, indices):
    ii = tuple(indices)
    return matrix(len(ii), M.ncols(), lambda i, j: M[ii[i], j])


def cols(M, indices):
    return rows(M.transpose(), indices).transpose()


def stack(*arrays):
    k = arrays[0].ncols()
    assert all(x.ncols() == k for x in arrays)
    return Mat(sum(x.nrows() for x in arrays), k, [a for x in arrays for a in x.entries()])


def join(*arrays):
    return stack(*(x.transpose() for x in arrays)).transpose()


def pivots(M):
    # Requires independent reduced nonzero rows.
    return [next(j for j in range(M.ncols()) if M[i, j]) for i in range(M.nrows())]


def reduce(M):
    R, rank = M.rref()
    return rows(R, range(rank))


def free(R):
    # Row basis of the nullspace for independent reduced rows.
    p = pivots(R)
    rest = [j for j in range(R.ncols()) if j not in p]
    F = Mat(len(rest), R.ncols())
    for j, c in enumerate(rest):
        F[j, c] = 1
        for i, b in enumerate(p):
            F[j, b] = -R[i, c]
    return F


def kernel(M):
    return free(reduce(M))


def record(M, data):
    """Canonical equations E Z = B for the same set of solutions."""
    z = reduce(join(M, data))
    k = M.ncols()
    require(z.nrows() <= k and (not z.nrows() or any(z[z.nrows()-1, j] for j in range(k))),
            "inconsistent equations")
    return cols(z, range(k)), cols(z, range(k, z.ncols()))


def basic(E, B):
    # E is row reduced with independent rows. Return X with E X^T = B.
    T = Mat(B.ncols(), E.ncols())
    for j, p in enumerate(pivots(E)):
        for i in range(T.nrows()):
            T[i, p] = B[j, i]
    return T


def solve(E, B):
    return basic(*record(E, B)).transpose()


def chain(z, D, length):
    pieces = [z]
    for _ in range(length-1):
        pieces.append(pieces[-1]*D)
    return stack(*pieces)


def component_basis(T, r):
    space = reduce(T.transpose())
    require(space.nrows() == r, "wrong fitted rank")
    return space.transpose()


def schedule(r):
    """Groups of choices, including the extension and the last two chains."""
    if r < 6:
        raise ValueError("this schedule starts at r = 6")
    count = r-2
    out = ["opening", "links"]
    while count > 2:
        count = next(b for b in range(2, count)
                     if (count-b)*((r+b-1)//b-1) <= r-1-count)
        out.append(count)
    return tuple(out+["extend", 1, 1, "last"])


class Draw:
    def __init__(self, tape):
        self.tape = iter(tape)

    def block(self, n, m):
        return Mat(n, m, [next(self.tape) for _ in range(n*m)])


@dataclass(frozen=True)
class Start:
    r: int
    W: Mat
    P: Mat
    D: Mat
    steps: tuple

    @staticmethod
    def from_tape(n, r, tape):
        """Tape entries are predetermined and independent of the tensor."""
        if n < r:
            raise ValueError("need n >= r")
        a, k = (r+3)//2, 2*r-1
        W = matrix(n, a, lambda i, j: int(i == j))
        D = matrix(k, k, lambda i, j: Q(i+1, k+1) if i == j else 0)
        if len(tape) < len(schedule(r)):
            raise ValueError("one sublist per update required")
        P = Draw(tape[0]).block(a, k)
        return Start(r, W, P, D, tuple(tuple(v) for v in tape))

    def factors(self):
        Y = self.W*self.P
        Z = matrix(Y.nrows(), Y.ncols(), lambda i, j: int(i == 0) + int(i == 1)*self.D[j, j])
        return Y, Y, Z


def choose(kind, affine, start, index):
    """Exactly the data available to a tie decision."""
    E, B = affine
    T = basic(E, B)  # Any basic representative has the same column span as T0.
    F = free(E)
    if kind == "last":
        require(not F.nrows(), "final design lacks rank")
        return T
    r, W, P, D = start.r, start.W, start.P, start.D
    U = component_basis(T, r)
    a, k = P.nrows(), P.ncols()
    draw = Draw(start.steps[index])
    if kind == "opening":
        draw.block(a, k)  # P used these entries.
        require(E.nrows() == 2*a, "initial rank")
        G, H = T*P.transpose(), T*D*P.transpose()
        N = kernel(join(H, -G))
        require(N.nrows() == 2*a-r, "paired rank")
        pairs = draw.block(2, N.nrows())*N
        v, w = cols(pairs, range(a)), cols(pairs, range(a, 2*a))
        require(stack(v, w).rank() == 4, "independent links")
        J, data = record(stack(E, v*P*D*D), stack(B, w*H.transpose()))
        require(J.nrows() == 2*a+2, "new moment constraints")
        R = free(J)
        result = basic(J, data)+U*draw.block(r, R.nrows())*R
    elif kind == "links":
        require(F.nrows() == 2, "expected two kernel rows")
        pairs = kernel(E*stack(-P*D, P).transpose())
        require(pairs.nrows() == 2, "recovered pairs")
        v, w = cols(pairs, range(a)), cols(pairs, range(a, 2*a))
        L = stack(v, w)*W.transpose()
        target = stack(v*P, v*P*D)
        directions = solve(F.transpose(), (target-L*T).transpose()).transpose()
        J, data = record(L*U, directions)
        require(J.nrows() == 4, "link rank")
        delta = basic(J, data).transpose()+free(J).transpose()*draw.block(r-4, 2)
        result = T+U*delta*F
        assert L*result == target
    elif kind == "extend":
        S = kernel(stack(F, F*D))
        length = (r+1)//2
        require(S.nrows() == r and E.nrows() == r+2, "recover chain space")
        seeds = kernel(chain(kernel(S), D, length))
        require(seeds.nrows() == 2-r%2, "long seed space")
        w = draw.block(1, seeds.nrows())*seeds
        require(all(w.entries()), "short support")
        first = T*S.transpose()
        second = T*D*S.transpose()
        require(first.rank() == r, "graph rank")
        # Coordinates of the entire sequence in the basis first.
        walk = solve(first, second)
        state = solve(first, T*w.transpose())
        moments = [state]
        for _ in range(r):
            moments.append(walk*moments[-1])
        require(join(*moments[:r]).rank() == r, "noncyclic seed")
        full = chain(w, D, r+1)
        J, data = record(stack(E, full), stack(B, (first*join(*moments)).transpose()))
        require(J.nrows() == 2*r-length+2, "extended rank")
        R = free(J)
        result = basic(J, data)+U*draw.block(r, R.nrows())*R
    else:
        null = kernel(stack(T, F))
        chains = []
        for i in range(kind):
            length = r//kind + int(i < r%kind)
            allowed = kernel(chain(null, D, length))
            require(allowed.nrows(), "empty chain space")
            w = draw.block(1, allowed.nrows())*allowed
            if kind == 1:
                require(all(w.entries()), "short support")
            chains.append(chain(w, D, length))
        L = stack(*chains)
        require((E*L.transpose()).rank() == r, "chain pairing rank")
        result = solve(E*L.transpose(), B).transpose()*L
    assert E*result.transpose() == B
    return result


def product(X, Y):
    return matrix(X.nrows()*Y.nrows(), X.ncols(),
                  lambda i, j: X[i//Y.nrows(), j]*Y[i%Y.nrows(), j])


def step_data(tensor, factors, mode):
    """Ordinary mode problem, including the final solve."""
    n = len(tensor)
    if mode == 2:
        return product(*factors[:2]), Mat(n, n*n, [v for t in tensor for v in t.entries()]).transpose()
    Z = factors[2]
    V = factors[1-mode]
    # Only two third-mode coordinates can contribute to this design.
    assert not any(Z[i, j] for i in range(2, n) for j in range(Z.ncols()))
    D = stack(*(matrix(n, Z.ncols(), lambda i, j: V[i, j]*Z[k, j]) for k in (0, 1)))
    target = stack(*(t if mode else t.transpose() for t in tensor[:2]))
    return D, target


def affine_equations(M, data):
    # Both branches return the same canonical matrix of normal equations.
    try:
        return record(M, data)
    except Exceptional:
        return record(M.transpose()*M, M.transpose()*data)


def run(tensor, start, callback=None):
    """Stop with a minimum-norm fallback if a required selection fails."""
    n = len(tensor)
    if n != start.W.nrows() or any(t.nrows() != n or t.ncols() != n for t in tensor):
        raise ValueError("expected n slices of size n by n")
    steps = schedule(start.r)
    factors = start.factors()
    history = [factors]
    for index, kind in enumerate(steps):
        mode = 2 if kind == "last" else index % 2
        M, data = step_data(tensor, factors, mode)
        E, B = affine_equations(M, data)
        fallback = 0
        try:
            T = choose(kind, (E, B), start, index)
        except Exceptional:
            F = free(E)
            T = basic(E, B)
            if F.nrows():
                T -= T*F.transpose()*(F*F.transpose()).inv()*F
            fallback = index+1
        require(E*T.transpose() == B, "not a full-mode minimum")
        factors = tuple(T if j == mode else b for j, b in enumerate(factors))
        history.append(factors)
        if callback:
            callback(index, kind, mode, T, fallback)
        if fallback:
            return history, fallback
    return history, 0
