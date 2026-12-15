| # | Comparison (A vs. B) | Where in paper | Test | Seeds 0–4: Δ, p | Seeds 5–9: Δ, p | Held-out outcome |
|---:|---|---|:-:|---|---|---|
| 1 | Period-2: resonant ω₇=2π/2 vs StdRoPE at m=16 (2x length) | Abstract, §2.4, §3.3 | W | +19.65 pp, 0.0039 | +15.94 pp, 1.8e-04 | holds |
| 2 | Period-3: resonant ω₇=2π/3 vs StdRoPE at m=16 (2x length) | Abstract, §2.4, §3.3 | W | +38.71 pp, 0.0018 | +37.66 pp, 0.0044 | holds |
| 3 | Period-4: resonant ω₇=2π/4 vs StdRoPE at m=16 (2x length) | Abstract, §2.4, §3.3 | W | +29.88 pp, 0.025 | +41.02 pp, 0.0032 | holds |
| 4 | Period-2: resonant ω₇=2π/2 vs StdRoPE at m=32 (4x length) | §3.3 | W | +15.98 pp, 0.0021 | +13.71 pp, 0.019 | holds |
| 5 | Period-3: resonant ω₇=2π/3 vs StdRoPE at m=32 (4x length) | §3.3 | W | +19.49 pp, 0.012 | +20.66 pp, 0.025 | holds |
| 6 | Period-4: resonant ω₇=2π/4 vs StdRoPE at m=32 (4x length) | §3.3 | W | +13.75 pp, 0.047 | +20.27 pp, 0.016 | holds |
| 7 | Period-4: sub-harmonic ω=π vs StdRoPE, ID accuracy (collapse) | Abstract, §2.4, §5 | W | -64.65 pp, 0.0046 | -65.04 pp, 0.0033 | holds |
| 8 | Period-2 at m=32: off-diagonal ω=π/2 vs resonant ω=π | §2.4 | W | +10.94 pp, 0.11 | +6.37 pp, 0.31 | n.s. on both |
| 9 | `H4_Q4_ord2_NyquistPi_Curr` vs `H4_Q4_ord2_StdRoPE` (s2500), L64 | §3.3 | W | +15.74 pp, 2.2e-04 | +23.24 pp, 0.11 | loses significance |
| 10 | `H4_Q4_ord2_NyquistPi_Curr` vs `H4_Q4_ord2_StdRoPE` (s2500), L128 | §3.3 | W | +15.70 pp, 0.0035 | +19.30 pp, 0.078 | loses significance |
| 11 | `H4_Q4_ord2_NyquistPi_Curr` vs `H4_Q4_ord2_StdRoPE` (s2500), L256 | §3.3 | W | +15.66 pp, 0.0021 | +16.68 pp, 0.0056 | holds |
| 12 | `H4_Q4_ord2_NyquistPi_Curr` vs `Dense_tf64_NyquistPi` (s2500), L64 | Abstract, §2.4, §3.3 | W | +46.76 pp, 7.8e-08 | +42.73 pp, 1.6e-04 | holds |
| 13 | `H4_Q4_ord2_NyquistPi_Curr` vs `Dense_tf64_NyquistPi` (s2500), L128 | Abstract, §2.4, §3.3 | W | +48.67 pp, 2.5e-05 | +45.31 pp, 1.6e-07 | holds |
| 14 | `H4_Q4_ord2_NyquistPi_Curr` vs `Dense_tf64_NyquistPi` (s2500), L256 | Abstract, §2.4, §3.3 | W | +32.81 pp, 1.7e-04 | +27.93 pp, 3.9e-04 | holds |
| 15 | `H4_Q4_ord1_NyquistPi_Curr` vs `H4_Q4_ord1_StdRoPE` (s2500), L16 | §3.3 | W | +8.01 pp, 2.5e-06 | +3.79 pp, 0.11 | loses significance |
| 16 | `H4_Q4_ord1_NyquistPi_Curr` vs `H4_Q4_ord1_StdRoPE` (s2500), L32 | §3.3 | W | +9.80 pp, 9.2e-05 | +6.80 pp, 0.23 | loses significance |
| 17 | `H4_Q4_ord1_NyquistPi_Curr` vs `H4_Q4_ord1_StdRoPE` (s2500), L64 | §3.3 | W | +15.31 pp, 0.0061 | +11.33 pp, 0.19 | loses significance |
| 18 | `H4_Q4_ord1_NyquistPi_Curr` vs `H4_Q4_ord1_StdRoPE` (s2500), L128 | §3.3 | W | +19.38 pp, 0.012 | +9.61 pp, 0.37 | loses significance |
| 19 | `H4_Q4_ord1_NyquistPi_Curr` vs `H4_Q4_ord1_StdRoPE` (s2500), L256 | §3.3 | W | +18.52 pp, 0.021 | +14.88 pp, 0.14 | loses significance |
| 20 | B6 ablation inside `H4_Q4_ord2_StdRoPE` (s2500): NoB6 vs with B6, L16 | §2.3 | U | -6.33 pp, 0.0079 | +10.51 pp, 0.22 | reverses (n.s.) |
| 21 | B6 ablation inside `H4_Q4_ord2_StdRoPE` (s2500): NoB6 vs with B6, L64 | §2.3 | W | -9.65 pp, 0.055 | +0.27 pp, 0.98 | n.s. on both; sign flips |
| 22 | B6 ablation inside `H4_Q4_ord2_StdRoPE` (s2500): NoB6 vs with B6, L128 | §2.3 | W | -8.40 pp, 0.035 | -1.68 pp, 0.85 | loses significance |
| 23 | Pendulum `GSFv2_K1_d128_4b` vs Part I `B1_mlp_tiny8_4bit` (Part I start states) | §3.3 | W | +10.6, 0.81 | -20.7, 0.027 | n.s. on 0–4; significant in the opposite direction on 5–9 |
| 24 | Burgers `GSFv2_K1_d160_4b` vs Part I `B2_fno1d_w8_m6_L2_4bit`, high-freq OOD | §3.3 | W | -0.613, 0.015 | -0.433, 0.0011 | holds |
| 25 | Burgers `GSFv2_K1_d160_4b` vs Part I `B2_fno1d_w8_m6_L2_4bit`, res-128 OOD | §3.3 | W | +0.0187, 0.14 | +0.0086, 0.11 | n.s. on both |
| 26 | MNIST `GSFv2_K1_cnns_d512_3b` vs Part I PRNG `B5_sublora_d768_4bit`, ID | §3.3 | W | +1.59 pp, 0.024 | +2.03 pp, 0.016 | holds |
| 27 | MNIST GSFv2 K2 vs K1 (`cnns_d512_3b`), ID | §3.3, §5 | W | +1.62 pp, 0.023 | +0.87 pp, 0.22 | loses significance |
| 28 | Burgers GSFv2 K2 vs K1 (`d160_4b`), mean rel. L2 error at res 256 | §5 | W | -0.00403, 0.69 | -0.00774, 0.13 | n.s. on both |
| 29 | Pendulum `SCMIO_R2_B5_4b` (H=512 return) vs `GSFv2_K1_d128_4b` | §3.3 | U | +24.8, 0.0079 | +12.9, 0.032 | holds |
| 30 | MNIST `Dyadic2S_B6_4b` (H=512) vs Part I `B1_cnn2d_s_p50_4bit`, ID | §3.3 | W | +0.03 pp, 0.96 | +2.14 pp, 0.099 | n.s. on both |
| 31 | MNIST `Dyadic2S_B6_4b` vs `Disk_Bi5_B6_4b` (81 modes), OOD | Abstract, §3.3, §4 | W | +0.86 pp, 0.023 | +0.76 pp, 0.012 | holds |
| 32 | MNIST `Dyadic2S_B6_4b` vs Part I PRNG `B5_sublora_d768_4bit`, ID | §3.3 | W | +4.01 pp, 7.2e-05 | +4.20 pp, 5.2e-06 | holds |
| 33 | MNIST `Dyadic2S_B6_4b` vs Part I PRNG `B5_sublora_d768_4bit`, OOD | §3.3 | W | +6.38 pp, 3.1e-08 | +7.24 pp, 8.4e-08 | holds |
| 34 | FMNIST `Disk_Bi5_B6_4b` vs Part I `B1_cnn2d_s_p50_4bit`, ID | §3.3 | W | +6.08 pp, 0.004 | +10.87 pp, 0.0086 | holds |
| 35 | FMNIST `Dyadic2S_B6_4b` vs Part I `B1_cnn2d_s_p50_4bit`, ID | §3.3 | W | +5.56 pp, 0.0044 | +10.39 pp, 0.008 | holds |
| 36 | FMNIST `Dyadic2S_B6_4b` vs `Disk_Bi5_B6_4b` (81 modes), OOD | Abstract, §3.3, §4 | W | +1.65 pp, 0.033 | +1.76 pp, 0.023 | holds |
| 37 | MNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P2_FastWeight_Delta_Morph` | §3.4 | W | +3.94 pp, 6.2e-09 | +4.06 pp, 5.5e-09 | holds |
| 38 | MNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P3_PC_Ablat_SmoothSeed` | §3.4 | W | +3.23 pp, 1.7e-09 | +3.56 pp, 5.4e-09 | holds |
| 39 | MNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P3_PC_Ablat_RandomSeed` | §3.4 | W | +0.43 pp, 0.0021 | +0.45 pp, 0.0078 | holds |
| 40 | FMNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P2_FastWeight_Delta_Morph` | §3.4 | W | +3.42 pp, 1.1e-06 | +3.33 pp, 1.1e-08 | holds |
| 41 | FMNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P3_PC_Ablat_SmoothSeed` | §3.4 | W | +8.65 pp, 2.4e-06 | +8.27 pp, 2.7e-06 | holds |
| 42 | FMNIST rot+perm episodes: `P3_PC_Morph_OrthGabor` vs `P3_PC_Ablat_RandomSeed` | §3.4 | W | +0.65 pp, 0.0042 | +0.48 pp, 0.0042 | holds |
| 43 | MNIST PC episodes: `Cauchy_W2m_Full` vs `RegimeI_Smooth` | §3.4 | W | +2.30 pp, 1.7e-04 | +2.49 pp, 4.3e-06 | holds |
| 44 | MNIST PC episodes: `Cauchy_W2m_Full` vs `Walsh_H_Full` (tie claim) | §3.4, §4, §5 | W | -0.08 pp, 0.36 | -0.01 pp, 0.93 | n.s. on both |
| 45 | MNIST PC episodes: `Cauchy_W2m_Full` vs `DCT_Orth_Full` (tie claim) | §3.4, §4, §5 | W | +0.16 pp, 0.11 | +0.12 pp, 0.13 | n.s. on both |
| 46 | MNIST PC episodes: `Cauchy_W2m_Full` vs `Random_Gaussian` (tie claim) | §3.4, §4, §5 | W | -0.21 pp, 0.21 | -0.18 pp, 0.094 | n.s. on both |
| 47 | FMNIST PC episodes: `Cauchy_W2m_Full` vs `RegimeI_Smooth` | §3.4 | W | +7.76 pp, 3.1e-05 | +7.93 pp, 1.9e-05 | holds |
| 48 | FMNIST PC episodes: `Cauchy_W2m_Full` vs `Walsh_H_Full` (tie claim) | §3.4, §4, §5 | W | +0.23 pp, 0.19 | +0.17 pp, 0.46 | n.s. on both |
| 49 | FMNIST PC episodes: `Cauchy_W2m_Full` vs `DCT_Orth_Full` (tie claim) | §3.4, §4, §5 | W | +0.25 pp, 0.13 | +0.25 pp, 0.12 | n.s. on both |
| 50 | FMNIST PC episodes: `Cauchy_W2m_Full` vs `Random_Gaussian` (tie claim) | §3.4, §4, §5 | W | +0.08 pp, 0.7 | +0.05 pp, 0.79 | n.s. on both |
| 51 | 4D regression episodes: `Cauchy_W2m_Full` vs `Random_Gaussian` (R^2) | §3.4, §5 | W | -0.304, 0.083 | -0.168, 0.19 | n.s. on both |
| 52 | 16D regression episodes: `Cauchy_W2m_Full` vs `Random_Gaussian` (R^2) | §3.4, §5 | W | +0.0138, 0.81 | -0.0361, 0.79 | n.s. on both; sign flips |
| 53 | 16D regression episodes: `Cauchy_W2m_Full` vs `RegimeI_Smooth` (R^2) | §3.4 | W | +0.24, 0.0014 | +0.191, 0.12 | loses significance |
| 54 | `group_s4` OrthoOperad k=4 qmax=7 vs unstructured MLP, unseen accuracy (summary-stat Welch) | §3.3 | W | +99.31 pp, 2.8e-09 | +98.16 pp, 2.9e-09 | holds |
| 55 | `group_s5` OrthoOperad k=4 vs k=3 at 50% train, unseen accuracy | Abstract, §2.8, §3.3 | U | +32.72 pp, 0.0097 | +27.12 pp, 0.011 | holds |
| 56 | `group_s5` k=4 ortho vs `no_ortho` at 10% train, unseen accuracy | §2.8, §3.3 | U | +16.09 pp, 0.0079 | +10.66 pp, 0.31 | loses significance |
| 57 | `group_s5` k=4 vs k=5 at 7.5% train, unseen accuracy | §2.8 | U | +14.52 pp, 0.056 | +10.28 pp, 0.15 | n.s. on both |
| 58 | Dyck-1 Stasheff lam=2.0 vs lam=0, `L32_bal` | §2.8, §3.3 | W | +0.221, 0.037 | -0.0484, 0.58 | reverses (n.s.) |
| 59 | Dyck-1 Stasheff lam=2.0 vs lam=0, `L64_bal` | §2.8, §3.3 | W | +0.301, 0.032 | +0.13, 0.27 | loses significance |
| 60 | Dyck-1 Stasheff lam=2.0 vs lam=0, `L128_bal` | §2.8, §3.3 | W | +0.292, 0.02 | +0.188, 0.19 | loses significance |
| 61 | Dyck-1 Stasheff lam=2.0 vs lam=0, `L16_lf` | §2.8, §3.3 | W | +0.386, 0.011 | +0.244, 0.073 | loses significance |
| 62 | Dyck-1 Stasheff lam=2.0 vs lam=0, `L16_rf` | §2.8, §3.3 | W | +0.408, 0.0075 | +0.294, 0.047 | holds |
