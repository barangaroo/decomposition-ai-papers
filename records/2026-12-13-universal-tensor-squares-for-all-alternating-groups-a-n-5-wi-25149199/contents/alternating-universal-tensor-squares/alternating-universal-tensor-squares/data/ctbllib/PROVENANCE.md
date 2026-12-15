# Provenance and License: GAP Character Table Library (`CTblLib`) Data

## Upstream Source

The seven `.tbl` files, `GPL`, and `PackageInfo.g` in this directory are copied byte-for-byte (unmodified) from the official release archive of the **GAP Character Table Library**:

- **Package:** `CTblLib` (The GAP Character Table Library)
- **Version:** `1.3.11`
- **Release date:** `2025-05-25` (data timestamp `01-May-2025, 05:40:21 UTC`)
- **Author and maintainer:** Thomas Breuer (Lehrstuhl für Algebra und Zahlentheorie, RWTH Aachen)
- **Official archive URL:** `https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz`
- **Archive SHA-256:** `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`
- **License:** `GPL-3.0-or-later` (full text included verbatim in `GPL`)

## Ownership Boundary

- **Third-party files (`GPL-3.0-or-later`, copyright 2003--2024 Thomas Breuer):** `data/ctbllib/ctomathi.tbl`, `data/ctbllib/ctoconja.tbl`, `data/ctbllib/ctofisc1.tbl`, `data/ctbllib/ctofisc2.tbl`, `data/ctbllib/ctospora.tbl`, `data/ctbllib/ctomonst.tbl`, `data/ctbllib/ctotwis1.tbl`, `data/ctbllib/GPL`, `data/ctbllib/PackageInfo.g`.
- **Original verification code and outputs (`decomposition.ai`):** `verify/verify_sporadics.py`, `verify/sporadic_witnesses.json`, `logs/sporadics.log`, `data/ctbllib/PROVENANCE.md`. Because `verify/verify_sporadics.py` reads the upstream `.tbl` files as input data without linking against GAP, the upstream files remain separated under `data/ctbllib/` together with their verbatim `GPL` license file.

## Byte-for-Byte SHA-256 Manifest

Each file below was verified byte-for-byte (`cmp -s`) against the unpacked official `ctbllib-1.3.11.tar.gz` archive and is covered by the archive `SHA256SUMS`; the seven `.tbl` files are additionally verified by SHA-256 at runtime by `verify/verify_sporadics.py`:

| File | Groups Read | SHA-256 |
|---|---|---|
| `ctomathi.tbl` | `M11`, `M12`, `M22`, `M23`, `M24` | `8a4c1d706cfca4d58975b056c935d83be305fbabfb05b4f147df26b8df8c9a96` |
| `ctoconja.tbl` | `J1`, `J2`, `J3`, `J4`, `Co1`, `Co2`, `Co3` | `949d710a6146064f0c4336cbc61edf70f10ab2ac4cc14df84ce9f2e0e1ea9a7d` |
| `ctofisc1.tbl` | `Fi22` | `60cbbc37c9042af8f9c19b402556ec85ce604d1042f3dab5ece61bf75259086b` |
| `ctofisc2.tbl` | `Fi23`, `F3+` (`Fi24'`) | `db8a850f2870b7ee3a8e40800fc2719aee2761ba8efa63d5a03a7a3887e7b577` |
| `ctospora.tbl` | `HS`, `McL`, `He`, `Ru`, `Suz`, `ON`, `HN`, `Ly`, `Th` | `39854ca05e13eecbb1d2c60872d8de4d77b0a1d26c3da5b64767fdd442289a09` |
| `ctomonst.tbl` | `B`, `M` | `e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f` |
| `ctotwis1.tbl` | `2F4(2)'` (Tits group) | `c98913edec288dfcc671ea20a1beb48099ed63595fd1cc5e871b447db96fc8c2` |
| `GPL` | Upstream license text | `8ceb4b9ee5adedde47b31e975c1d90c73ad27b6b165a1dcd80c7c545eb65b903` |
| `PackageInfo.g` | Upstream package metadata | `373cfe2546b1612c93ddb4d3374368b1afe2a5e2ea1606ef8f6a27728da5d2fe` |

## Official Citation

Per `doc/chap1.txt` of `ctbllib-1.3.11`:

```bibtex
@misc{CTblLib1.3.11,
  author       = {Breuer, T.},
  title        = {The \textsf{GAP} {C}haracter {T}able {L}ibrary, {V}ersion 1.3.11},
  month        = {May},
  year         = {2025},
  note         = {\textsf{GAP} package},
  howpublished = {https://www.math.rwth-aachen.de/\~{}Thomas.Breuer/ctbllib}
}
```

Related character-table verification references documented in `doc/chapBib.txt` of `ctbllib-1.3.11`:
- T. Breuer, K. Magaard, and R. A. Wilson, *Verification of the ordinary character table of the Baby Monster*, *J. Algebra* **561** (2020), 111--130.
- T. Breuer, K. Magaard, and R. A. Wilson, *Verification of the conjugacy classes and ordinary character table of the Monster* (2024), submitted (and `doc/ctblm.pdf` in `CTblLib 1.3.11`).
