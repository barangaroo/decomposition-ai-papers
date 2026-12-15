# Sharp Gaussian-mass maximality of ℤⁿ for integral unimodular lattices of rank n ≤ 51 and even unimodular lattices of rank 56 (computer-assisted)

Preprint, not peer reviewed. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

Paper: `paper/rsd-unimodular-rank51.pdf` (source `.md`). Self-check and referee reports are included.

## Reproduce (from this folder)

```
python3 verify_unimodular_proof.py
python3 referee/independent_verify.py
python3 test_explicit_lattices.py
```

Python 3 standard library only, except that `verify_unimodular_proof.py` and `test_explicit_lattices.py` need SymPy (and mpmath); only `referee/independent_verify.py` is stdlib-only. The certificate generators need NumPy/SciPy and are not part of the proof. Logs of the runs made before packaging are in `logs/`.

## Limits
See the Scope section of the paper. Verifiers check the finite certificates; reductions are paper proofs.

License: CC BY 4.0.
