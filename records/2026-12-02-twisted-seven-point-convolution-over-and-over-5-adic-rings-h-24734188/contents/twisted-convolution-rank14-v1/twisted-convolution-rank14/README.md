# Twisted seven-point convolution over F_5 and 5-adic rings: bilinear rank exactly 14

Aditya Reddy Pullagurla, Independent Researcher. 2 December 2026. Paper: `paper/twisted-convolution-rank14.pdf`.

## Statements (and how each is supported)

1. **Theorem 1.** For every `lambda` in F_5^x, multiplication in F_5[X]/(X^7 - lambda) has tensor rank and
   symmetric tensor rank exactly 14 over F_5 (cyclic convolution: lambda = 1; negacyclic: lambda = 4).
   - Upper bound: `certificates/algebra/f5_twisted_rank14.json`, 14 symmetric terms for each lambda = 1..4.
   - Lower bound: F_5[X]/(X^7 - lambda) = F_5 x F_{5^6} (ord_7(5) = 6), scalar additivity, and
     mu_5(6) = 13 from our record P-016 (doi:10.5281/zenodo.24553239). mu_5(6) is not reproved here;
     P-016's quick check was re-run (`logs/gate/inherited_f5_6_quick.log`: 25 PASS, 0 FAIL, 1354 s);
     its full exhaustion was not re-run.
2. **Theorem 2.** For R = Z/5^h (every h >= 1), Z_5, or any complete separated local ring with residue
   field F_5, and every unit lambda: R[X]/(X^7 - lambda) has rank and symmetric rank exactly 14, and the
   degree-6 Galois ring R[Z]/(Phi_7) has rank and symmetric rank 13. Lower bounds by reduction mod the
   maximal ideal; upper bound by elliptic interpolation on y^2 = x^3 + 3x, Hensel-lifted (proof in the
   paper). `verify/gate_f5_convolution.py` builds the formulas as explicit matrices and checks all basis
   pairs mod 5^h for h = 1, 2, 3, 4, 6, 12, 20 (all 4 and 20 unit twists at h = 1, 2; 9, 8, 10, 10, 9
   twists at h = 3, 4, 6, 12, 20). The original `replay_precision.py` passes 4+20+100+6+6 = 136 instances.
3. **Theorem 3 (minor).** In a normal basis of F_{2^7}, a one-layer AND circuit for a quadratic almost bent
   map whose set of gate quadratic parts is closed under Frobenius (cyclic shift) needs at least 14 ANDs;
   for x^5 on F_2[z]/(z^7+z+1) the minimum is exactly 14 (`certificates/tensor/gold7.json`,
   key `frobenius_cyclic`). The lower bound is elementary (Boyar-Find code bound 11, rounded up to a
   multiple of 7 because no 2-plane of covectors is shift-invariant).
4. **Theorem 4 (upper bounds only).** rank(F_3[C_3 x C_3]) <= 21 and rank(F_3[C_3^3]) <= 102, by reducing
   the rational certificates of our record P-011 (doi:10.5281/zenodo.24530819) mod 3. No optimality claimed.

## Not claimed here

- The unrestricted 7-bit one-layer minimum **11** for x^5 (the 11-gate circuit in `gold7.json`, key
  `one_layer`) is known: lower bound Boyar & Find, TCS 720 (2018), Corollary 1; upper bound Bolzer, Duval &
  Minier, IEEE TCAS-I 73(1) (2026), arXiv:2601.08368, Table X (11 ANDs for X^3, X^5, X^9, ... over X^7+X+1).
  The "12" that `orbits.py` prints for x^3 and x^9 is where its descent search stopped, not a minimum;
  Bolzer-Duval-Minier report 11 for both.
- Rank 12 over Q_5 is an instance of Winograd's theorem (rank of K[x]/(f) = 2n - k over infinite fields).
- `verify/gate_two_orbit_bound.py` checks the arithmetic of a remark (two Frobenius orbits cannot suffice
  for prime n >= 79); Boyar-Find's asymptotic bound already implies it for large n. Not claimed as new.
- `verify/gate_gold7.py` (check 7) also recounts routing numbers (16,256 targets, 21 triples, cuts 62/63)
  that belong to a separate record; they are not results of this record.
- Novelty of Theorems 1-2 rests on mu_5(6) = 13 (P-016). Morgera 1990 (doi:10.1007/BF01812210) was not
  read in full (paywalled), so worldwide priority for the value 14 is not fully excluded.

## How to verify

Python 3.8+, standard library only. From this folder:

    python3 verify/verify.py --p011 zuiddam-w-state-ranks-certificates.zip

The zip is the certificate file of P-011 (https://doi.org/10.5281/zenodo.24530819). The two certificates
used are `zuiddam-w-state-ranks/data/a32_gf3_R21_p1_EXACT_PURE_Q.json` (sha256 ff623a88...e2350b) and
`.../A33_gf3_R102_p1_EXACT_PURE_Q.json` (sha256 b0e6b55d...0039d1); they are cited, not duplicated here.
Without `--p011` the ternary check is skipped. Expected last line: `ALL CHECKS RUN PASSED`. Runtime about
30 s on an Apple-silicon laptop. All arithmetic is exact (integers, fractions, Z/5^h).

`verify.py` checks the sha256 of the shipped certificates and original scripts, then runs:

| Check | Program | Covers |
|---|---|---|
| clean-room | `verify/gate_f5_convolution.py` | Theorems 1-2: JSON on 49 basis + 2000 random pairs per twist; own Hensel-lifted construction mod 5^h |
| original | `certificates/algebra/replay_f5.py`, `replay_packed.py`, `replay_precision.py` | Theorems 1-2 |
| original | `certificates/algebra/build_f5.py` (in a temp copy) | regenerates the JSON byte for byte |
| clean-room | `verify/gate_gold7.py` | Theorem 3 (and the known 11-gate circuit) |
| original | `certificates/tensor/certificate.py`, `truth_orbits.py`, `orbits.py` | Theorem 3 |
| clean-room | `verify/gate_ternary.py` | Theorem 4 |
| arithmetic | `verify/gate_two_orbit_bound.py` | remark only |

The clean-room checkers were written without reading the original scripts. In this package only their input
path handling was changed (default paths relative to the package; `gate_ternary.py` reads the P-011 zip or
folder and checks sha256). `certificates/algebra/replay_ternary.py` is the original ternary replay; it expects
the lab's folder layout and is not run by `verify.py` (its lab run is in `logs/gate/original_verifiers.log`).

## Layout

- `certificates/algebra/` F_5 certificate JSON and the original builder/replays
- `certificates/tensor/` `gold7.json` (11- and 14-gate circuits) and the original checks
- `verify/` runner and clean-room checkers
- `logs/gate/` gate logs (original verifiers, clean-room checkers, inherited P-016 quick check)
- `logs/verify_scratch_rerun.log` run of `verify.py` from a fresh unzip of this package
- `paper/` LaTeX source and PDF

## Licence

Text, paper and data: CC BY 4.0. Code: MIT. See `LICENSE`.

Programs and text were produced with substantial help from AI assistants, including Claude (Anthropic);
the author directed the work.
