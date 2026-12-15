# Sharp reverse Minkowski inequality for the Gaussian mass of weakly stable lattices in dimensions n ≤ 12 (computer-assisted)

Preprint, not peer reviewed. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

Paper: `paper/rsd-weak-stability-n12.pdf` (source `.md`). Self-check and referee reports are included.

## Reproduce (from this folder)

```
python3 verify_axisym_proof.py --test-mutations
python3 verify_axisym_independent.py
```

Python 3 standard library only; `generate_certificates.py` needs NumPy/SciPy and is not part of the proof. Logs of the runs made before packaging are in `logs/`.

## Limits
See the Scope section of the paper. Verifiers check the finite certificates; reductions are paper proofs.

License: CC BY 4.0.
