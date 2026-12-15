# Frobenius-invariant symmetric multiplication in F_{7^10} needs 25 products

Verification files for the note of the same name (A. R. Pullagurla, 2026).

## Results

Let σ(z) = z⁷ act on F_{7^10}. A multiplication formula xy = Σ u_r(x) v_r(y) w_r is *Frobenius-invariant* if σ permutes its rank-one terms, and *symmetric* if u_r = v_r.

- **Theorem 1.** The shortest Frobenius-invariant symmetric formula for F_{7^10} over F₇ has length exactly 25. Ordinary symmetric formulas of length 23 exist, so the gap is 25 > 23.
- **Theorem 2.** Every Frobenius-invariant formula of length below 30, symmetric or not, has exactly two Frobenius orbits of size 10. So the general invariant complexity lies in [21, 25].

## Files

| Path | Contents |
|---|---|
| `paper/` | LaTeX source and PDF |
| `data/rank25_invariant_symmetric.json` | Symmetric Frobenius-invariant formula of length 25 (orbit sizes 10, 10, 5) |
| `data/rank23_symmetric.json` | Symmetric formula of length 23 (not invariant) |
| `verify/verify.py` | Main checker. Python 3 standard library only, exact arithmetic in F₇ |
| `verify/scan.c` | Second, independent checker for the finite computation (Proposition 7) |
| `logs/` | Outputs of both checkers, plus the 72 two-orbit decompositions |

Both formulas are in the basis 1, x, …, x⁹ of F₇[x]/(x¹⁰ − 2x − 1). Convention: x·y = Σ_r (U[r]·x)(V[r]·y) W[r].

## Running the checks

From inside `verify/`:

```bash
python3 -I verify.py
```

```bash
cc -O2 -std=c99 -o scan scan.c && ./scan < ../logs/t5.txt
```

`verify.py` takes about two minutes. It checks:
- both formulas;
- that σ permutes the terms of the length-25 formula;
- the field facts used in Section 2;
- Proposition 7: no one-orbit decomposition, 72 two-orbit decompositions, and no gluing under a non-square twist;
- a positive control: the length-25 formula's (+,+,+) block is one of the 72.

`scan.c` repeats Proposition 7 with all 125 equations instead of the 25 that `verify.py` keeps after using Frobenius invariance. It also does its own gluing test. It reads the multiplication table of F_{7^5} that `verify.py` writes.

Code is MIT-licensed (`LICENSE`). The paper is CC BY 4.0.
