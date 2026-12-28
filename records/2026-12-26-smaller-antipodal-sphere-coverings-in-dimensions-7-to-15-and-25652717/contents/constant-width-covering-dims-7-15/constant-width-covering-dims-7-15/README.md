# Smaller antipodal sphere coverings in dimensions 7 to 15, and fewer fixed lines that X-ray every body of constant width (computer-assisted)

*Origin-symmetric point sets on the sphere in $\mathbb{R}^d$ whose caps of angular radius $\arccos\,((d-1)/(2d))^{1/2}$ cover the sphere, with exact rational certificates, improving the nine sizes of Bondarenko, Prymak and Radchenko*

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

$w_d$ is the smallest size of an origin-symmetric finite set on the unit sphere of $\mathbb{R}^d$ with covering radius at most $\arccos\sqrt{(d-1)/(2d)}$. The paper proves $w_7 \le 98$, $w_8 \le 200$, $w_9 \le 330$, $w_{10} \le 524$, $w_{11} \le 990$, $w_{12} \le 2094$, $w_{13} \le 3510$, $w_{14} \le 8556$, $w_{15} \le 14620$ (Theorem 2), improving the bounds $112, 240, 470, 692, 2024, 3832, 7074, 11132, 16442$ of Bondarenko, Prymak and Radchenko (Canad. Math. Bull. 65 (2022), arXiv:2011.06398v3, Theorem 1). Consequently every convex body of constant width in $\mathbb{R}^d$, $d = 7, \dots, 15$, is X-rayed by one fixed set of $49, 100, 165, 262, 495, 1047, 1755, 4278, 7310$ lines and illuminated by $98, 200, 330, 524, 990, 2094, 3510, 8556, 14620$ directions (Corollary 3). For $d = 8, \dots, 13$ these are the smallest upper bounds on the X-ray and illumination numbers of bodies of constant width that we found; for $d = 7, 14, 15$ smaller bounds are known when the directions may depend on the body (doi:10.5281/zenodo.25544766, doi:10.5281/zenodo.24877819). We found no earlier proof of these bounds (search of 26 December 2026, `PRIOR_WORK_SWEEP_2026-12-26.md`); this is not a claim of priority.

| Path | Content |
|---|---|
| `paper/` | The paper (`.md` source and `.pdf`), the Pandoc filter used to build it, and `figures/make_figures.py`, which draws Figure 1 from `verify/certificates_d7_d15.json`. |
| `verify/certificates_d7_d15.json` | For $d = 7, \dots, 15$: generators, scale $S = 2^{14}$, Farkas multipliers, full vertex list of the outer polytope (SHA-256 `b329951e21838928600aebcdd09bc93cf74bef552f47a58e3ecbf163dd0543ad`). |
| `verify/base_cases_bpr.json` | The same data for the Bondarenko–Prymak–Radchenko sets in $d = 7, 8$ (calibration; SHA-256 `609422033ed144de0c4dbc3202d8cf5808a436e49c576625d7c85c1dc475b725`). |
| `verify/verifier_exact.py` | Exact verifier, Python standard library only: orbit counts, norm ceilings, Farkas identities, vertex completeness (Lemmas 4, 5), threshold; 8 corrupted inputs. `--base` for the calibration sets. |
| `verify/verifier_independent.py` | Rebuilds the inequalities from the generators and enumerates vertices with `lrs` and `normaliz`; compares with the certificate. |
| `verify/verify_cleanroom.py` | Separately written exact verifier (integer Bareiss elimination, explicit list of all 30,922 points, `lrs`); 10 corrupted inputs. |
| `verify/stress.py` | Stress file: exact upper bracket for $\cos^2 r(A_d)$, random-direction sanity check, second orbit-count formula, every orbit needed, 4 corrupted inputs, `-O` refusal of all scripts. |
| `verify/micro_test.py` | Quick check (`--base`: calibration sets; `--mutate`: must stop with an AssertionError). |
| `verify/build_certificates.py` | Optional generator of the two JSON files (needs NumPy, SciPy, `lrs`, `normaliz`); reproduces them byte for byte. |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log, the checksum log. |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | The dated prior-work search and what was found. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`); for `verifier_independent.py` and `verify_cleanroom.py` the programs `lrs` (lrslib) and `normaliz` on the `PATH` (or set the environment variables `LRS` and `NORMALIZ`). The logs were produced with Python 3.15.3, lrslib 7.3 (GMP) and Normaliz 3.11.1 on Apple Silicon macOS.

```bash
cd verify
python3 verifier_exact.py --stress
python3 verifier_exact.py --base
python3 verifier_independent.py
python3 verify_cleanroom.py
python3 stress.py
```

Expected key lines:

```
EXACT PURE-PYTHON VERIFICATION COMPLETE: 9 dims, 10705 vertices, 144770 directed 1-skeleton edges verified in <time>.
STRESS MUTATION SUITE COMPLETE: 8/8 lethal mutants killed (including python3 -O refusal).
BPR BASE-CASE VERIFICATION COMPLETE (<time>).
VERTEX ENUMERATION CHECK (lrs + normaliz + direct probes) COMPLETE.
SECOND VERIFIER COMPLETE: 9 dims + 2 bases + 10/10 mutants + r=2 example verified in <time>.
stress checks done: 325 checks passed, 4 mutations rejected, 6/6 -O refusals verified
```

Runtime: under 2 minutes per replay line and under 5 minutes in total on Apple Silicon (Python 3.15, single thread; observed about 1 s for the lrs/normaliz check, 13 s for the second verifier, 24 s for the first verifier with its mutation tests and 37 s for the stress file, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

## What the programs do and do not check

Every success line follows assertions; every script refuses `python3 -O`; 22 deliberately corrupted inputs are rejected. The programs check, in exact integer and rational arithmetic, every finite statement used in the proof of Theorem 2. The random-direction test in `stress.py` uses floating point and is a sanity check only. The programs do not check the prose proofs (Lemmas 1–6, Theorem 1, Corollary 3) or the cited results.

Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text and data under CC BY 4.0; see `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
