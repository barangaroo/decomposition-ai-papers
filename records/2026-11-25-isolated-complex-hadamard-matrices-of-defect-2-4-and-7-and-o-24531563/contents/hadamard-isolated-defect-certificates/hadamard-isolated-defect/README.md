# Isolated complex Hadamard matrices of defect 2, 4 and 7, and of order 12

Verification files for the paper of the same name (A. R. Pullagurla, 2026).

## Data

`data/los_matrices_used.json` holds the eleven Butson Hadamard matrices used, copied verbatim from the dataset of
P. H. J. Lampio, P. R. J. Östergård and F. Szöllősi, "Orderly generation of Butson Hadamard matrices"
(Math. Comp. 2020; dataset doi:10.5281/zenodo.2585765). Each key is `BH-n-q:line`, the line number in that dataset's
`BH-n-q.txt` file; the values use the dataset's own encoding (see its README).

## Verify (run inside `verify/`)

    python3 bh12_exact.py              # order 12 (6 matrices), order 13 (Hall–Nicoara, sanity check), BH(14,4) line 644; ~1 min
    python3 bh14_gradient_check.py     # BH(14,4) lines 647 (d=2) and 656 (d=4): gradient criterion via Macaulay rank
    python3 bh16_d7_gradient_check.py  # BH(16,4) line 1771119 (d=7); needs numpy; ~7 min

All checks use exact arithmetic (rationals, Q(i), Q(ω), Q(i,√3)), except the Macaulay ranks, which are computed modulo a
prime; full rank modulo p implies full rank over Q. The programs were written independently of the search code.
Reference outputs are in `logs/`.

The search and code were produced with substantial AI assistance. License: MIT (code), CC BY 4.0 (paper);
the matrices in `data/` are from the LOS dataset (CC BY 4.0).
