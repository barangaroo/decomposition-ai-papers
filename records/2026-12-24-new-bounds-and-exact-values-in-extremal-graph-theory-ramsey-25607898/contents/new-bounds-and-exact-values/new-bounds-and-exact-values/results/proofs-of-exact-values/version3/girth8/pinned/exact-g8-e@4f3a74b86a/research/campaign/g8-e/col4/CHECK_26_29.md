# (26,29) at 94 edges, the four pairs with columns 2x1,3x20,4x8: state of the check, 23 Dec 2026, 19:22 UTC

`check_nodeg2.py run_U_26_29.csv <ledgers of zar 5b9889e, g8-b c2185af, coordinator e405a52, c4star 735445a> v=run_V_26_29.csv`:

    largest score route: 6 cases void by Lemma D8; 13 of 14 patterns closed, 174/189 other cases verified, hashes 174, SAT rows 0
    cases without degree 2 at the root, patterns closed by the other route left out: 4822, verified 4822, hashes 4822; SAT rows 0, hash clashes 0 ALL OK

So every case is refuted once with a proof accepted by `cake_lpr` (hashes: CNFs regenerated; the proofs themselves are not stored). The 14th slow pattern, 02 03 14 15 26 37 46 57 67, is closed by label U.
Uses ex(25,28) <= 89 (Lemma D0). Still open: second runs on another machine, outside reading of D7 (read by g8-b, no error) and D8 (new), and the assembly of the cell with its LP certificates, which is g8-b's.
