"""Second evaluation of all data entering the 720 x 720 system, by a different program (NumPy integers, evalnp.py),
compared entry by entry with the output of the C++ program used by check_identity.py (out/eval_out.txt).

  [R1] for every one of the 720 points: n2, the 692 multiplier sums, the 28 free Gram sums and the fixed Gram part S0
       agree exactly.
Run after check_identity.py. RECOMPUTE_PROCS (default 4) worker processes.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import multiprocessing as mp
import time

cert = load_certificate()
st = json.load(open(os.path.join(OUT, "structure.json")))
_EV = None


def init():
    global _EV
    from evalnp import Evaluator
    _EV = Evaluator(cert, st, load_U())


def work(s):
    n2, Id, G = _EV.evaluate(cert["points"][s])
    free = cert["free_positions"]
    fs = set(free)
    tri = _EV.tri
    S0 = sum((1 if tri[t][1] == tri[t][2] else 2)*cert["B_round_num"][t]*G[t] for t in range(len(tri)) if t not in fs)
    return s, n2, Id, [G[t] for t in free], S0


if __name__ == "__main__":
    t0 = time.time()
    rows = {int(x[0]): x for x in (l.split() for l in open(os.path.join(OUT, "eval_out.txt")).read().strip().split("\n"))}
    assert sorted(rows) == list(range(720))
    NW, NPIV = len(cert["W"]), len(cert["free_positions"])
    procs = int(os.environ.get("RECOMPUTE_PROCS", "4"))
    ctx = mp.get_context("spawn")
    with ctx.Pool(procs, initializer=init) as pool:
        n = 0
        for s, n2, Id, Gp, S0 in pool.imap_unordered(work, range(720), chunksize=4):
            x = rows[s]
            assert int(x[1]) == n2
            assert [int(v) for v in x[2:2 + NW]] == Id
            assert [int(v) for v in x[2 + NW:2 + NW + NPIV]] == Gp
            assert int(x[-1]) == S0
            n += 1
    assert n == 720
    print(f"[R1] all {n} points: n2, {NW} multiplier sums, {NPIV} free Gram sums and S0 agree exactly with the C++ evaluation")
    print(f"recomputation passed: two independent programs give the same 720 x 720 system ({time.time()-t0:.1f}s, {procs} processes)")
