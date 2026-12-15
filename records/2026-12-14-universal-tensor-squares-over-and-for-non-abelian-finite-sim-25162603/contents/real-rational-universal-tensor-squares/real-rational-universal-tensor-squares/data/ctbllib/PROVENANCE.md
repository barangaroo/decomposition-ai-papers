# Provenance and License: GAP Character Table Library (`CTblLib`) Data

## Upstream Source

All eleven `.tbl` files, `GPL`, and `PackageInfo.g` in this directory are copied byte-for-byte (unmodified) from the official release archive of the **GAP Character Table Library**:

- **Package:** `CTblLib` (The GAP Character Table Library)
- **Version:** `1.3.11`
- **Release date:** `2025-05-25` (data timestamp `01-May-2025, 05:40:21 UTC`)
- **Author and maintainer:** Thomas Breuer (Lehrstuhl für Algebra und Zahlentheorie, RWTH Aachen)
- **Official archive URL:** `https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbllib-1.3.11.tar.gz`
- **Archive SHA-256:** `f201e9da571c681a7bbfb1e4683bdb2c80a23b005099ed0453521f59cb443434`
- **License:** `GPL-3.0-or-later` (full text included verbatim in `GPL`)

## Ownership Boundary

- **Third-party files (`GPL-3.0-or-later`, copyright Thomas Breuer):** all eleven `.tbl` files below, `GPL`, and `PackageInfo.g`.
- **Original verification code and outputs (`decomposition.ai`):** `verify/verify.py`, `verify/stress.py`, `verify/witnesses.json`, `README.md`, `paper/`, `PRIOR_WORK_SWEEP_2026-12-14.md`, and this `PROVENANCE.md`. The verifiers read the upstream `.tbl` files strictly as input data without linking against GAP.

## Byte-for-Byte SHA-256 Manifest

All 13 upstream files below are covered by `SHA256SUMS` at the archive root; in addition, all eleven `.tbl` files are verified unconditionally by SHA-256 at runtime inside `verify/verify.py`:

| File | Groups Read | SHA-256 |
|---|---|---|
| `ctomathi.tbl` | `M11`, `M12`, `M22`, `M23`, `M24` | `8a4c1d706cfca4d58975b056c935d83be305fbabfb05b4f147df26b8df8c9a96` |
| `ctoconja.tbl` | `J1`, `J2`, `J3`, `J4`, `Co1`, `Co2`, `Co3` | `949d710a6146064f0c4336cbc61edf70f10ab2ac4cc14df84ce9f2e0e1ea9a7d` |
| `ctofisc1.tbl` | `Fi22` | `60cbbc37c9042af8f9c19b402556ec85ce604d1042f3dab5ece61bf75259086b` |
| `ctofisc2.tbl` | `Fi23`, `F3+` (`Fi24'`) | `db8a850f2870b7ee3a8e40800fc2719aee2761ba8efa63d5a03a7a3887e7b577` |
| `ctospora.tbl` | `HS`, `McL`, `He`, `Ru`, `Suz`, `ON`, `HN`, `Ly`, `Th` | `39854ca05e13eecbb1d2c60872d8de4d77b0a1d26c3da5b64767fdd442289a09` |
| `ctomonst.tbl` | `B`, `M` | `e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f` |
| `ctotwis1.tbl` | `2F4(2)'` (Tits group) | `c98913edec288dfcc671ea20a1beb48099ed63595fd1cc5e871b447db96fc8c2` |
| `ctounit2.tbl` | `U3(3)`, `U3(4)`, `U3(5)`, `U3(7)`, `U3(8)`, `U3(9)` | `577a0c1dcfe6d617d8725da0f24e8feac2cc03b1e88530179237fe0760b7a694` |
| `ctounit3.tbl` | `U3(11)`, `U5(2)` | `7f269dcf70f83359a657b67e0c00279c8791f51b8a4a665156b540e9ee64a1cf` |
| `ctounit5.tbl` | `U5(3)`, `U5(4)` | `10993cac030d835624440787bef4d40d03e3ebdecba3b620c1f5b39e0b7158e2` |
| `ctounit6.tbl` | `U7(2)` | `f7123d9a4f3fbd2fe322b31a2aa29bdf2e11b1d3d11125bb3c6858ae091e15aa` |
| `GPL` | Upstream license text | `8ceb4b9ee5adedde47b31e975c1d90c73ad27b6b165a1dcd80c7c545eb65b903` |
| `PackageInfo.g` | Upstream package metadata | `373cfe2546b1612c93ddb4d3374368b1afe2a5e2ea1606ef8f6a27728da5d2fe` |
