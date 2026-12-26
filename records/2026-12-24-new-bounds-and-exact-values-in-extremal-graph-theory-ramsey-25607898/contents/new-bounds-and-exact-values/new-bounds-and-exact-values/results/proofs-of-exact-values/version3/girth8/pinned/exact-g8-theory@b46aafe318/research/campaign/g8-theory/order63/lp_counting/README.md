# (27,35), (27,36), (28,35): second proofs by LP alone

Same method and code as `../lp/` (thread zar's; exact integer certificates), no SAT step, no profile enumeration. Bounds: `assumes_*.csv`; `../theorem/check_chain.py` checks that each is available at its place in the chain.

| cell | pairs of degree sequences | without certificate | exact audit here (`audit_*.txt`) |
|---|---|---|---|
| (27,35) at 111 edges | 33 | 0 | PASS |
| (27,36) at 113 edges | 49 | 0 | PASS |
| (28,35) at 113 edges | 43384 | 0 | PASS |

(28,34) at 111 edges: the audit thread's certificates, 30 pairs (`audit/theorem63/lp_28_34/`, 5326bc7c). It had the idea to try the LP on these cells, and counted the same 43384 pairs for (28,35).
To repeat: copy `../lp/*.py` and these files into one folder, G8BOUNDS = `assumes_28_35.csv`, `python3 audit.py 28 35 113`. Outside check: audit thread, `lpcheck2.py` on its own lists, all three PASS (16c495c8); it also closed (28,35) with its own prover.
