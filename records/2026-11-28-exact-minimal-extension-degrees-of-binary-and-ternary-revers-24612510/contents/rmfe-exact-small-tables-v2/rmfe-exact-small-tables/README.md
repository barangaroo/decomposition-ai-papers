# Exact minimal extension degrees of binary and ternary reverse multiplication-friendly embeddings for small k

Aditya Reddy Pullagurla (Independent Researcher), v2, 28 November 2026.
Paper: `paper/rmfe_exact.pdf` (source `paper/rmfe_exact.tex`, `paper/stats.tex`).

A (k,m)_q RMFE packs k parallel multiplications in F_q into one multiplication in F_{q^m}.
This archive supports the following statements (Theorem 1 of the paper):

- m_min,2(k) = 3, 5, 8, 10, 13 for k = 2..6
- no (7,14)_2 exists and a (7,16)_2 exists, so m_min,2(7) is 15 or 16
- an (8,19)_2 exists, so 16 <= m_min,2(8) <= 19
- m_min,3(k) = 3, 5, 7, 10, 12 for k = 2..6

## Re-run everything

    sh run_all.sh          # about 3 minutes
    sh run_all.sh full     # also repeats the exhaustive (7,14)_2 search (Method B), about 12 minutes on 16 threads

Needs `python3` (standard library only) and a C++20 compiler. Logs of our own run from a fresh
copy of this archive are in `logs/`.

## What is here

| Path | What it is |
|---|---|
| `witnesses/*.json` | All 25 explicit embeddings (u vectors, moduli, psi maps), including (6,13)_2, (7,16)_2, (8,19)_2 |
| `verify/verify_all.py`, `verify/verify_all.cpp` | Two independently written witness verifiers (irreducibility check, exhaustive pair check, alternate-modulus transfer, tamper tests) |
| `search/method_a_cpu/` | Method A (triple enumeration), CPU: `rmfe_6_12_exact.cpp` proves no (6,12)_2 (modulus 0x1053); `rmfe_6_12_second.cpp` is a second, separately written program for the same search (modulus 0x1009) |
| `search/method_a_gpu/rmfe_exact_gpu.cu` | Method A, CUDA: the program that exhausted (7,14)_2 (modulus 0x402b) and re-ran (6,12)_2 |
| `search/method_b_two_chain/` | Method B: `chain_verify.cpp` and its proof `PROOF.md`. Independent of Method A; proves no (6,12)_2 (0x1009) and no (7,14)_2 (0x4053) |
| `search/ternary_and_bilinear/` | Exact searches over F_3 and for the two-embedding variant |
| `constructions/` | Scripts that produced the curve-based witnesses (not needed for verification; the witnesses are verified directly) |
| `logs/original_runs/` | Raw logs and checkpoints of the Colab T4 run of (7,14)_2 (Method A). Not reproducible by `run_all.sh`; needs an NVIDIA GPU |
| `logs/` | Logs of `run_all.sh` on a clean copy of this archive, plus `chain_7_14_poly4053.*`: the full (7,14)_2 Method B run with the identical source file (SHA-256 in `chain_7_14_source.sha256`); that run was done twice with identical output |
| `notes/` | Working notes (see the warning below) |

## What rests on what (read this)

- Witnesses are checked from the definition by two verifiers. Nothing about curves is assumed.
- "No (6,12)_2": Method A (three runs: two CPU programs, one GPU program, two moduli) and Method B.
- "No (7,14)_2": exactly two runs. Method A on a Colab Tesla T4 (52,565,260,933 triples, 0 solutions)
  and Method B on CPU (8,060,351,400 candidate subspaces, 0 solutions). They share no code and no case
  analysis and use different moduli.
- Lower bounds for the other entries follow from the hand proof in the paper (Proposition 5, Corollary 6).
- The formula m_min = 2k + g_q(k) - 1 matches every case where the minimum is determined (ten cases). It is an observation, not a theorem.
  Whether (7,15)_2 exists is open.

## Warning about `notes/`

The files in `notes/` are unedited working notes from the search campaign. They are included for
transparency. Where they go further than the paper, the paper is authoritative. In particular:

- `conditional_note_quadratic_hull.md` argues that no (k,2k)_2 exists for k >= 6 *if* a certain point
  configuration is in linearly general position, using a classification theorem whose validity in
  characteristic 2 has not been checked. This is not claimed as a theorem.
- `bilinear_variant.md` proves its Theorem 2 only when 2k-1 is a prime power.
- Phrases such as "100%" or "new" in the notes are the campaign's own wording, not claims of the paper.

## AI assistance

Search programs, verifiers, notes and the paper draft were produced with substantial help from AI
assistants, including Claude (Anthropic). The author directed the work.

## License

CC BY 4.0 (see LICENSE).

## Changes in v2

Paper only; witnesses, search programs, verifiers, notes and logs are unchanged from v1.

- Added the sections "How to verify" and "What this paper does not show", and shortened the abstract.
- Wording: verbs that overstated a result now say what was done ("determined", "checked by two independent exhaustive searches"), and an unsupported novelty phrase is now "our contributions".
