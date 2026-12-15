# Reproduction and audit of Vorobyev's random 3-SAT upper bounds 4.268 and 4.266785

The note is `verification_note.md` (PDF alongside in the record); the external referee report on the note is `REFEREE_NOTE.md`.

Layout of `verify/`:
- `lean_replay/` — our axiom-audit Lean files (`Audit_v1.lean`, `Audit_v2.lean`), their outputs, and the two build logs.
- `kernel2/` — NanoDa and con-ron logs and configs, tool versions. The 287 MB export is not included; regenerate it with lean4export v4.24.0 (`lake env lean4export SatFinal.Endpoint -- SatFinal.satisfiabilityProbability_tendsto_zero`).
- `lean_fidelity/` — our restatement of the model and sanity theorems (Lean 4.24.0, against the author's oleans).
- `v1_fraction/`, `v1_decimal/` — two verifiers of the v1 certificate (α = 1067/250).
- `v2_fraction/`, `v2_decimal/` — two verifiers of the v2 certificate (α = 853357/200000). `v2_fraction` reads the author's polynomial from the repository: set `SAT_REPO=<clone>/bound-4266785`.
- `referee_math/` — line-by-line referee report on the v1 manuscript.
- `referee_cavity/` — identification of the functional with the survey-propagation complexity (heuristic context).
- `literature/` — prior-work search (`LITERATURE.md`).
- `ksat_extension/` — our k = 4–7 certificates; weaker than Pei's and not claimed.
- each `skeptic/` subfolder — the adversarial re-check of that workstream.

Paths in logs were replaced by `<deposit>`, `<lab>`, `<home>`, `<scratch>`. All Python is standard library only (`python3 -I <script>`).
