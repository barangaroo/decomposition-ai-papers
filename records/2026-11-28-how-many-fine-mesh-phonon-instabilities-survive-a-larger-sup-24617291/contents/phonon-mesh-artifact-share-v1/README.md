# How many fine-mesh phonon instabilities survive a larger supercell?

Data, code and note for a re-test of 240 mesh-only phonon instabilities (169 crystals) drawn from
Crystoria and GNoME, with two machine-learned potentials (Orb-v3, MatterSim).

Headline (threshold -0.10 THz): 51 of 240 mesh-only cases (21.2%, 95% CI 16.5-26.9) are unstable
on the exact q-points of an enlarged supercell; 4 of 83 for oxides, 47 of 157 for non-oxides.
Two-model instability rate, coarse / corrected / mesh: Crystoria subset 9.30% / 10.60% / 15.90%
(N = 1000), GNoME subset 2.02% / 2.82% / 5.34% (N = 992).

Not shown: no DFT calculation was run; EquFlashV2 (the potential behind Crystoria's published
labels) was not run; corrected rates are lower bounds. See section 4 of the note.

## Verify

    python3 verify/verify.py

Standard library only, under one second. Last line `== VERIFY COMPLETE ==`; the output must equal
`logs/verify.log`.

## Contents

- `paper/` the note (tex, pdf)
- `data/crystoria_1k.csv`, `data/gnome_1k.csv` per-crystal minima on the coarse q-points and on
  the 12x12x12 mesh (A = Orb-v3, B = MatterSim), THz
- `data/conv_crystoria.csv`, `data/conv_gnome.csv` enlarged-supercell re-tests (flips and controls)
- `data/crystoria_10k_coarse.csv`, `data/gnome_10k_coarse.csv` coarse minima for the full samples
- `raw/` per-crystal JSONL outputs of the enlarged-supercell runs and of the GNoME mesh runs
- `code/` the phonon pipeline and the re-test runner (`supercell_convergence.py`)
- `verify/verify.py`, `logs/verify.log`

## Sources and licences

- Crystoria (K.-X. Pang et al., arXiv:2610.38195; doi:10.5281/zenodo.23572554), CC BY 4.0. Record
  identifiers and formulas only; no structures are redistributed.
- GNoME (A. Merchant et al., Nature 2023), database CC BY-NC 4.0. Material identifiers and
  formulas only; no structures are redistributed.
- Everything computed here (frequencies, tables, code, note): CC BY 4.0.

Produced with substantial help from AI assistants (Claude, Gemini). Not refereed.
