# A univariate radial proof of the sharp Gaussian-mass inequality for weakly stable lattices in dimensions n ≤ 8 (computer-assisted)

Preprint, not peer reviewed. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

Paper: `paper/rsd-radial-sturm-n8.pdf` (source `.md`). Self-check and referee reports are included.

## Reproduce (from this folder)

```
python3 verify_sturm_n5_n8.py
python3 verify_sos_n5_n8.py
python3 verify_sturm.py
python3 verify_sos.py
```

Python 3 standard library only; `referee/independent_check.py` needs NumPy/SciPy. Logs of the runs made before packaging are in `logs/`.

## Limits
See the Scope section of the paper. Verifiers check the finite certificates; reductions are paper proofs.

License: CC BY 4.0.
