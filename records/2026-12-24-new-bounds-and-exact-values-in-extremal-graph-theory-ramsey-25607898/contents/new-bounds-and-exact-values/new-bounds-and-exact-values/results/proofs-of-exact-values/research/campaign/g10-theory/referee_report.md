# Referee report (files as on disk 2026-12-23 07:58 UTC; results in out4)

**Verdict.** No false bound and no error affecting any of the 24 cells in out4 at the time of the check. One real soundness gap in `local.py`
(isolated vertices); no checked cell uses it, but the driver can reach it. Everything rests on the earlier ledger (111 cells) and on
`cake_lpr` verdicts that I did not re-run.

## Errors and defects
1. **Degree-0 vertices (gap, must fix).** `Cell.__init__` sets `dr=max(1,nd(1,0))`, `dc=max(1,nd(0,1))`. If e <= U(m-1,n), an isolated row is not excluded, but
   the code silently assumes there is none (README section 2 omits the max). The guard `dr*dc==1` catches it only when both are 1. Counterexample to "the configuration of every row is on the
   list": 16 x 10, e=30=ex(15,10), true U: a (15,10) extremal graph plus an isolated row is lost. The LP happened to stay feasible there, so I have no
   false refutation. The driver can reach the gap: with the ledger and the first five new cells, (22,33) at e=78 has e-U(22,32)=0 and
   e-U(21,33)=2. Fix: raise TooBig when nd(1,0)<1 or nd(0,1)<1. All out4 LP cells were checked to have e>U(m-1,n) and e>U(m,n-1).
2. Latent: `gen` stores type positions as int16; more than 32767 row types would wrap silently. Largest seen: 222. Add an assertion.
3. README: "the code asserts this" overstates it. `nd` only asserts that the deleted set is non-empty (which is enough, given U from chain.bounds).
4. The JSONs hold hashes and verdicts, not proofs; confirming the UNSAT claims means re-running solver and checker.

## Mathematics: correct as far as I can see
Lemmas 1, 2, corollary, iterated filters, min-plus convolution, LP and both Farkas forms, support closure, order of eliminations (`after`),
star bound e <= n + f4(m) (A006856 is the girth >= 5 sequence), deletion bound, no circular use of U, disconnected graphs (far rows), counters,
girth clauses, simultaneous lex-leader orderings, distance-3 column constraint, and joint.py (projection, two-sided closure, joint LP, transposition for m=n).

## Computation: `referee_check.py`
See its docstring for commands. Details and limits are in the hand-back message to the coordinator.
