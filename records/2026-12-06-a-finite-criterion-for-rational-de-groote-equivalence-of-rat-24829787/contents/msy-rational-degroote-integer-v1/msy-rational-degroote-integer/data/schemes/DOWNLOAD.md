# Third-party scheme files that are not redistributed here

Four source schemes come from the fast matrix multiplication catalogue of A. Sedoglavic,
Universite de Lille (https://fmm.univ-lille.fr). The catalogue states no licence, so the files are
not included in this archive. Download them into this folder (`data/schemes/`) and decompress:

```sh
cd data/schemes
for f in 2x4x5 3x3x6 4x4x4 4x4x9; do
  curl -LO https://fmm.univ-lille.fr/${f}_tensor.mpl.bz2
  bunzip2 ${f}_tensor.mpl.bz2
done
shasum -a 256 *_tensor.mpl
```

Retrieved on 2026-12-04. Both verifiers check these SHA-256 values of the decompressed files before use:

| File (decompressed) | URL | SHA-256 of decompressed file | SHA-256 of the .bz2 as retrieved |
|---|---|---|---|
| `2x4x5_tensor.mpl` | https://fmm.univ-lille.fr/2x4x5_tensor.mpl.bz2 | `e03c7743a60f53ae21a3413af4a5f019600a12befc8ed22ffdf2baa8b0f7dd4b` | `f9cb044f9666ea5e9a27662e4d826bb931ab9eacfccaa4fc8665cc9fbd1707c3` |
| `3x3x6_tensor.mpl` | https://fmm.univ-lille.fr/3x3x6_tensor.mpl.bz2 | `3e79357c5d2540e5c54c2a5f484f17009f70799b10bd45ed8e4bf893b5e223ab` | `d350446d4f726fce92d6a4ba7125dce7a4f4ca4fded66b1d2b9af51469ad3eb8` |
| `4x4x4_tensor.mpl` | https://fmm.univ-lille.fr/4x4x4_tensor.mpl.bz2 | `4aa4f7bc77259ca853bbd1074ae37dcd8b6272d58053b8992392fb4344320068` | `5e6c6488e9982961d8d476dcc09972ce7de7a74a1deb0c913fbd309679ba2c49` |
| `4x4x9_tensor.mpl` | https://fmm.univ-lille.fr/4x4x9_tensor.mpl.bz2 | `53a672c53aff46a8fec76b8f3135e928a26756fb7764b242eccc371e6e737404` | `f5bddac1fa29733af8f6bcdad2c0cc646a1c6821f026e194cbd8f79e3f0fb4e5` |

If a file is absent, the verifiers report the Suite 4 entries that need it as SKIPPED (not passed),
finish the other checks, and exit with status 3. If a file is present but its SHA-256 differs (for
example because the catalogue was updated), verification fails. The certificate entries that use these
files are, in Table 1 of the paper: `ref_2x4x5_R32_Q_alphaevolve`, `ref_3x3x6_R40_Q_smirnov`,
`ref_4x4x4_R48_Q_dps` and `fmm_4x4x9_R104_Q` (six of the ten prime obstructions).

The other files in this folder are included:
- `perminov_4x4x8_m95_Q.json`: byte-identical to `schemes/results/Q/4x4x8_m95_Q.json` in
  https://github.com/dronperminov/FastMatrixMultiplication (commit b9778e84aaeb0e145ad3c873a47235975b3bc52a,
  checked 2026-12-04), MIT License, Copyright (c) 2025 Andrew Perminov; full notice in
  `LICENSE_perminov_FastMatrixMultiplication.txt`.
- `cal_3x3x3_R23_Q.json`, `cal_4x4_R48_Q_from_AE_GF5.json`: produced by the author (MIT, see `LICENSE`).
