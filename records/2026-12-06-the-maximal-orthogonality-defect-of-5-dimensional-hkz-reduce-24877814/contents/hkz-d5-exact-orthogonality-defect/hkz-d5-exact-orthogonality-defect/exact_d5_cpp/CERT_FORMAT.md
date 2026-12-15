# `EXACT_D5_CERT_V1`: Self-Contained Zero-Search Proof-Tree Certificate Specification

This document specifies the complete mathematical and binary format of the replayable proof-tree certificates emitted by `exact_d5_cpp/prove_d5_exact` for proving:
$$\forall B_5 \in \mathrm{HKZ}_5,\qquad \Delta(B_5) \;\le\; \frac{328125}{32768}.$$

A clean-room verifier can replay and check the entire global proof from this specification alone, with **zero search heuristics**, **zero interval constraint propagation (ICP)**, **zero floating-point arithmetic**, and **zero dependence on Novikova completeness** (every projected-SVP vector used is an explicit nonzero integer vector directly justified by HKZ Definition 2.1).

---

## 1. Mathematical Domain, Exact Grid, and Analytic Compactification

### 1.1 Coordinates and Exact Grid
All box coordinates are exact integer multiples of $1/Q$, where:
$$Q \;=\; 15 \cdot 2^{18} \;=\; 3\,932\,160.$$
With scale normalization $d_1 = 1$ and sign-flip gauge $\mu_{2,1}, \mu_{3,2}, \mu_{4,3}, \mu_{5,4} \in [-\frac{1}{2}, 0]$, a 9D prefix box $\mathcal{B}_9 = \prod_{i=0}^{8} [\underline{x}_i/Q,\ \overline{x}_i/Q]$ and a 13D box $\mathcal{B}_{13} = \prod_{i=0}^{12} [\underline{x}_i/Q,\ \overline{x}_i/Q]$ use the fixed coordinate ordering:

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Variable | $d_2$ | $d_3$ | $d_4$ | $\mu_{2,1}$ | $\mu_{3,1}$ | $\mu_{3,2}$ | $\mu_{4,1}$ | $\mu_{4,2}$ | $\mu_{4,3}$ | $\mu_{5,1}$ | $\mu_{5,2}$ | $\mu_{5,3}$ | $\mu_{5,4}$ |

(In lower-triangular $(i, j)$ indexing with $0 \le j < i \le 4$: $\mu_{1,0}\leftrightarrow 3$, $\mu_{2,0}\leftrightarrow 4$, $\mu_{2,1}\leftrightarrow 5$, $\mu_{3,0}\leftrightarrow 6$, $\mu_{3,1}\leftrightarrow 7$, $\mu_{3,2}\leftrightarrow 8$, $\mu_{4,0}\leftrightarrow 9$, $\mu_{4,1}\leftrightarrow 10$, $\mu_{4,2}\leftrightarrow 11$, $\mu_{4,3}\leftrightarrow 12$.)

### 1.2 Analytic Unbounded Tails Gate (Stage 0)
Outside $(d_2, d_3, d_4) \in [\frac{3}{4}, 2] \times [\frac{2}{3}, 2] \times [\frac{1}{2}, 2]$, the three exhaustive unbounded tails satisfy:
$$\Delta(B_5) \le \frac{9381}{1024} \quad (d_2 \ge 2),\qquad \Delta(B_5) \le \frac{63547}{6912} \quad (d_2 < 2 \le d_3),\qquad \Delta(B_5) \le \frac{4225}{576} \quad (d_2, d_3 < 2 \le d_4).$$
The verifier must check all three strict inequalities against the target $T = T_{\text{num}} / T_{\text{den}}$:
$$9381\, T_{\text{den}} < 1024\, T_{\text{num}},\qquad 63547\, T_{\text{den}} < 6912\, T_{\text{num}},\qquad 4225\, T_{\text{den}} < 576\, T_{\text{num}}.$$

### 1.3 Eight Exact Root 9D Orthants (`s = 0..7`)
Let $s_1 = ((s \mathbin{\&} 4) \ne 0)$, $s_2 = ((s \mathbin{\&} 2) \ne 0)$, $s_3 = ((s \mathbin{\&} 1) \ne 0)$, and $H = Q/2 = 1\,966\,080$. Root orthant `s` is the exact integer-endpoint 9D box:
- $d_2 \in [\frac{3}{4}Q,\, 2Q] = [2\,949\,120,\ 7\,864\,320]$
- $d_3 \in [\frac{2}{3}Q,\, 2Q] = [2\,621\,440,\ 7\,864\,320]$
- $d_4 \in [\frac{1}{2}Q,\, 2Q] = [1\,966\,080,\ 7\,864\,320]$
- $\mu_{2,1}, \mu_{3,2}, \mu_{4,3} \in [-H,\ 0]$
- $\mu_{3,1} \in (s_1 ? [0, H] : [-H, 0])$
- $\mu_{4,1} \in (s_2 ? [0, H] : [-H, 0])$
- $\mu_{4,2} \in (s_3 ? [0, H] : [-H, 0])$

Together with the three unbounded tails and sign-flip invariance ($\mathbf{b}_i \mapsto \pm \mathbf{b}_i$), these 8 closed boxes cover 100% of normalized 5D HKZ-reduced bases.

### 1.4 Uniform Midpoint Bisection & 9D$\to$13D Lift
- **Bisection (`SPLIT_9D` / `SPLIT_13D` on coordinate `c`):** Requires $\overline{x}_c - \underline{x}_c \ge 2$. Define exact integer midpoint:
  $$m = \underline{x}_c + \left\lfloor \frac{\overline{x}_c - \underline{x}_c}{2} \right\rfloor.$$
  Notice $\underline{x}_c < m < \overline{x}_c$ and $[\underline{x}_c, m] \cup [m, \overline{x}_c] = [\underline{x}_c, \overline{x}_c]$ identically with zero gap. The **left** child sets $\overline{x}_c \leftarrow m$; the **right** child sets $\underline{x}_c \leftarrow m$. Preorder stream order is **left child first, then right child**.
- **9D$\to$13D Lift (`LIFT_9D_TO_13D`):** Appends coordinates $9..12$ with exact bounds:
  $$\mu_{5,1}, \mu_{5,2}, \mu_{5,3} \in [-H, +H],\qquad \mu_{5,4} \in [-H, 0].$$
  (Note that bisecting $[-H, +H]$ once yields exact midpoint $m = 0$, splitting into $[-H, 0]$ and $[0, +H]$.)

---

## 2. Directory and Binary File Layout

A certificate directory `<dir>` contains:
1. `manifest.txt` — ASCII metadata:
   - Line 1: `EXACT_D5_CERT_V1`
   - Key-value lines: `Q 3932160`, `P_SHIFT 30`, `TARGET 328125/32768`, `LOCAL_AMP 1`, `PRE_SPLIT_DEPTH <d>`, `ROOT_TREE_BYTES <n>`, `SHARDS <S>`.
   - Informational `SHARD <id> ORTH <0..7> DEP <d> <lo0 hi0 ... lo8 hi8>` lines (the verifier MUST derive each shard's starting 9D box by replaying `root_tree.bin` from the 8 exact root orthants, never trusting the manifest box coordinates alone!).
2. `root_tree.bin` — Binary stream containing **8 consecutive preorder trees** for root orthants `s = 0, 1, ..., 7`.
   - Must contain only opcodes `0x01`, `0x04`, `0x10`, `0x11`, `0x18`.
   - Every shard id `0 .. S-1` must appear in `0x04` **exactly once**.
   - Stream must be consumed to exact EOF (`pos == size`).
3. `shard_00000.bin` .. `shard_<S-1>.bin` (`%05u`) — Each file is a single preorder binary tree starting in **9D mode** at the exact 9D box yielded by `root_tree.bin` for that `shard_id`.
   - Stream must be consumed to exact EOF (`pos == size`).

All multi-byte integers are little-endian (`u32_le`). Signed 8-bit integers (`i8`) are standard two's complement (`-128..127`). A 6-byte `vec5` encoding is:
```
u8 k        // 1-indexed projection level in {1, 2, 3, 4}
i8 z[5]     // integer vector (z_1, z_2, z_3, z_4, z_5) with z[0..k-2] == 0 and z[4] >= 1
```

---

## 3. Complete Opcode Table (4 Internal + 10 Leaf Opcodes)

### 3.1 Internal Nodes

| Byte | Payload | Mode | Semantics |
|---|---|---|---|
| `0x01` | `u8 coord` (`0..8`) | 9D | `SPLIT_9D`: bisect 9D box on `coord`; replay Left then Right in 9D mode. |
| `0x02` | *(none)* | 9D | `LIFT_9D_TO_13D`: lift 9D box to 13D (`mu51..53 in [-H,H], mu54 in [-H,0]`); replay single child in 13D mode. |
| `0x03` | `u8 coord` (`0..12`) | 13D | `SPLIT_13D`: bisect 13D box on `coord`; replay Left then Right in 13D mode. |
| `0x04` | `u32_le shard_id` | 9D (`root_tree.bin` only) | `SHARD_REF`: bind current exact 9D box to `shard_<shard_id>.bin`. |

### 3.2 Leaf Nodes (All 1-Shot Algebraic Checks, Zero Search)

All upper-bound arithmetic in the producer uses exact outward-rounded dyadic scale $P = 2^{30}$ (every strict inequality `< T` verified at outward-rounded $P = 2^{30}$ is strictly implied at any higher dyadic precision $P \ge 2^{30}$ and in exact rational arithmetic $\mathbb{Q}$). Let $\overline{s}_{ij} = \max_{x \in [\underline{\mu}_{ij}, \overline{\mu}_{ij}]} x^2$ and $\underline{s}_{ij} = \min_{x \in [\underline{\mu}_{ij}, \overline{\mu}_{ij}]} x^2$, and let $\Delta_{\overline{s}}(d_2, d_3, d_4) = \bigl(1 + \frac{\overline{s}_{21}}{d_2}\bigr)\bigl(1 + \frac{\overline{s}_{31}+d_2\overline{s}_{32}}{d_3}\bigr)\bigl(1 + \frac{\overline{s}_{41}+d_2\overline{s}_{42}+d_3\overline{s}_{43}}{d_4}\bigr)$, with $\overline{\Delta}_4 = \min\!\bigl(\frac{4375}{1024},\ \max_{d_2 \in \{\underline{d}_2,\overline{d}_2\},\, d_3 \in \{\underline{d}_3,\overline{d}_3\}} \Delta_{\overline{s}}(d_2, d_3, \underline{d}_4)\bigr)$.

#### `0x10 + i8 w` — `LEAF_INFEAS_4D` (9D or 13D)
Proves every point in the box violates a necessary 4D HKZ condition:
- If `w == -1`: at least one of the 6 classical KZ inequalities fails strictly across the box:
  $$4\overline{d}_2 < 3,\quad 3\overline{d}_3 < 2,\quad 2\overline{d}_4 < 1,\quad 4\overline{d}_3 < 3\underline{d}_2,\quad 4\overline{d}_4 < 3\underline{d}_3,\quad 3\overline{d}_4 < 2\underline{d}_2.$$
- If `w in 0..20`: let $(f, (z_1, z_2, z_3, z_4))$ be `HKZ4_CONSTRAINTS[w]` (table below, $f \in \{1,2,3\}$). For each $j \in \{f, \dots, 4\}$, compute the exact interval $[\underline{c}_j, \overline{c}_j]$ of $c_j = z_j + \sum_{k=j+1}^4 z_k \mu_{k,j}$ and $\overline{c_j^2} = \max(\underline{c}_j^2, \overline{c}_j^2)$. Verify:
  $$\bigl(\text{if } \overline{c_f^2} \ge 1 \text{ then } \overline{d}_f \text{ else } \underline{d}_f\bigr)(\overline{c_f^2} - 1) + \sum_{j=f+1}^4 \overline{d}_j \overline{c_j^2} \;<\; 0.$$

**Table of `HKZ4_CONSTRAINTS[0..20]`** (Li `arXiv:2608.22943v2`, Eq. (4.2)):

| `w` | `first` | `(z1,z2,z3,z4)` | `w` | `first` | `(z1,z2,z3,z4)` | `w` | `first` | `(z1,z2,z3,z4)` |
|---:|---:|---|---:|---:|---|---:|---:|---|
| 0 | 3 | `(0,0,0,1)` | 7 | 1 | `(0,1,1,0)` | 14 | 1 | `(-1,-1,1,1)` |
| 1 | 2 | `(0,0,1,0)` | 8 | 1 | `(1,1,1,0)` | 15 | 1 | `(0,-1,1,1)` |
| 2 | 2 | `(0,0,0,1)` | 9 | 1 | `(-1,-1,0,1)` | 16 | 1 | `(-1,0,1,1)` |
| 3 | 2 | `(0,0,1,1)` | 10 | 1 | `(0,-1,0,1)` | 17 | 1 | `(0,0,1,1)` |
| 4 | 2 | `(0,1,1,1)` | 11 | 1 | `(0,0,0,1)` | 18 | 1 | `(1,0,1,1)` |
| 5 | 1 | `(0,1,0,0)` | 12 | 1 | `(0,1,0,1)` | 19 | 1 | `(0,1,1,1)` |
| 6 | 1 | `(0,0,1,0)` | 13 | 1 | `(1,1,0,1)` | 20 | 1 | `(1,1,1,1)` |

#### `0x11` — `LEAF_PSI9PLUS` (9D only)
Evaluates the generalized coupled upper bound $\overline{\Psi}(\mathcal{B}_9;\, \overline{s}_{5j} = \frac{1}{4},\, d_5^{\text{extra}} = 0) < T$, defined below.

#### `0x12` — `LEAF_PSI13_FAST` (13D only)
Evaluates the generalized coupled upper bound $\overline{\Psi}(\mathcal{B}_{13};\, \overline{s}_{51},\overline{s}_{52},\overline{s}_{53},\overline{s}_{54},\, d_5^{\text{extra}} = 0) < T$.

**Definition of $\overline{\Psi}(\mathcal{B};\, \overline{s}_{51},\overline{s}_{52},\overline{s}_{53},\overline{s}_{54},\, d_5^{\text{extra}})$:**
1. **Base lower bound $M_{\text{lo}} \le d_5$:**
   $$M_{\text{lo}} = \max\!\Bigl(\frac{1}{2}\underline{d}_2,\ \frac{2}{3}\underline{d}_3,\ \frac{3}{4}\underline{d}_4,\ M_3^{\text{lb}}(\underline{d}_3, \underline{d}_4, \overline{d}_4, \underline{a}),\ (1 - \overline{s}_{54})\underline{d}_4,\ d_5^{\text{extra}}\Bigr),$$
   where $\underline{a} = \min_{x \in [\underline{\mu}_{4,3}, \overline{\mu}_{4,3}]} |x|$ and $M_3^{\text{lb}} = \min(A, B, C)$ is the exact 3D HKZ suffix lower bound (requiring $4\overline{d}_4 \ge 3\underline{d}_3$; if $4\overline{d}_4 < 3\underline{d}_3$ the box is already KZ-infeasible):
   $$A = h\!\left(\underline{d}_4,\ \underline{d}_3\!\left(1 - \left(\frac{1}{2}-\underline{a}\right)^2\right)\right),\quad B = \max\!\left(0,\ \underline{d}_3\!\left(1 - \frac{(1-\underline{a})^2}{4}\right) - \frac{1}{4}\overline{d}_4\right),\quad C = h\!\left(\underline{d}_4,\ \underline{d}_3\!\left(1 - \max(0, 1-\underline{a}-u_2^{\min})^2\right)\right),$$
   with $u_2^{\min} = \sqrt{\max(0, 1 - \overline{d}_4/\underline{d}_3)}$ (floor-rounded) and $h(d_4, R) = \frac{3}{4} d_4$ ($R \le d_4$), $d_4$ ($R \ge 2d_4$), $R - R^2/(4d_4)$ otherwise.
2. **Branch 1 ($U_1$, separate convexity in $(d_2, d_3, d_4)$):** Let $N_5(d_2,d_3,d_4) = \overline{s}_{51} + d_2 \overline{s}_{52} + d_3 \overline{s}_{53} + d_4 \overline{s}_{54}$. Take the minimum of:
   - $\max_{(d_2,d_3,d_4)\in\{\underline{d}_2,\overline{d}_2\}\times\{\underline{d}_3,\overline{d}_3\}\times\{\underline{d}_4,\overline{d}_4\}} \Delta_{\overline{s}}(d_2,d_3,d_4)\bigl(1 + \frac{N_5(d_2,d_3,d_4)}{D}\bigr)$ for $D \in \{\frac{1}{2}d_2,\ \frac{2}{3}d_3,\ M_{\text{lo}}\}$,
   - $\max_{(d_2,d_3)\in\{\underline{d}_2,\overline{d}_2\}\times\{\underline{d}_3,\overline{d}_3\}} \Delta_{\overline{s}}(d_2,d_3,\underline{d}_4)\bigl(1 + \frac{N_5(d_2,d_3,\underline{d}_4)}{(1-\overline{s}_{54})\underline{d}_4}\bigr)$,
   - $\overline{\Delta}_4 \cdot \bigl(1 + \frac{N_5(\overline{d}_2,\overline{d}_3,\overline{d}_4)}{M_{\text{lo}}}\bigr)$.
3. **Branch 2 ($U_2$, 3D suffix $D_3 = \frac{25}{12}$, separate convexity in $(d_2, d_3, s_{43})$):** Let $A_2(d_2, d_3, s_{43}) = \frac{25}{12} F_2(d_2) F_3(d_2, d_3)\bigl(1 + \frac{\overline{s}_{41} + d_2 \overline{s}_{42}}{\underline{d}_4 + d_3 s_{43}}\bigr)$. Take the minimum of:
   - $\max_{(d_2,d_3,s_{43})\in\{\underline{d}_2,\overline{d}_2\}\times\{\underline{d}_3,\overline{d}_3\}\times\{\underline{s}_{43},\overline{s}_{43}\}} \bigl(A_2(d_2,d_3,s_{43}) + \Delta_{\overline{s}|s_{43}}(d_2,d_3,\underline{d}_4)\frac{\overline{s}_{51}+d_2\overline{s}_{52}}{D}\bigr)$ for $D \in \{\frac{1}{2}d_2,\ \frac{2}{3}d_3,\ (1-\overline{s}_{54})\underline{d}_4,\ M_{\text{lo}}\}$,
   - $\min\!\bigl(\max_{d_2\in\{\underline{d}_2,\overline{d}_2\}} A_2(d_2,\underline{d}_3,\underline{s}_{43}),\ \frac{625}{144}(1+\frac{\overline{s}_{41}+\overline{d}_2\overline{s}_{42}}{\underline{d}_4+\underline{d}_3\underline{s}_{43}})\bigr) + \overline{\Delta}_4\frac{\overline{s}_{51}+\overline{d}_2\overline{s}_{52}}{M_{\text{lo}}}$.
4. **Branch 3 ($U_3$, 4D suffix $D_4 = \frac{4375}{1024}$):**
   $$\frac{4375}{1024}\left(1+\frac{\overline{s}_{21}}{\underline{d}_2}\right)\left(1+\frac{\overline{s}_{31}}{\underline{d}_3+\underline{d}_2\underline{s}_{32}}\right)\left(1+\frac{\overline{s}_{41}}{\underline{d}_4+\underline{d}_2\underline{s}_{42}+\underline{d}_3\underline{s}_{43}}\right) + \overline{\Delta}_4 \frac{\overline{s}_{51}}{M_{\text{lo}}}.$$
$\overline{\Psi}$ is the minimum of Branches 1, 2, 3.

#### `0x13 + vec5(k, z)` — `LEAF_OBJ_13D_UNWRAPPED` (13D only, requires `z[4] == 1`)
Compute $\overline{\Delta}_4$ (verify $\overline{\Delta}_4 < T$) and lower-rounded $T_{\text{eff}} \le T/\overline{\Delta}_4 - 1$ ($T_{\text{eff}} > 0$). Compute $\overline{c_m^2}$ for $m = k..4$ ($c_m = z_m + \sum_{i=m+1}^5 z_i \mu_{i,m}$). Let $C_m = \overline{s}_{5m} + T_{\text{eff}}(\overline{c_k^2}-1)\mathbf{1}_{m=k} + T_{\text{eff}}\overline{c_m^2}\mathbf{1}_{m>k}$ for $m \in \{1,2,3,4\}$ (with $d_1 = 1$). Verify:
$$C_1 + \sum_{m=2}^4 C_m \cdot (\text{if } C_m \ge 0 \text{ then } \overline{d}_m \text{ else } \underline{d}_m) \;<\; 0.$$

#### `0x14 + vec5(k, z)` — `LEAF_OBJ_13D_VEC_U` (13D only, requires `z[4] >= 1`)
Compute $\overline{c_m^2}$ for $m = k..4$. Verify $\overline{c_k^2} < 1$ and $D_{\min} := \underline{d}_k(1 - \overline{c_k^2}) - \sum_{m=k+1}^4 \overline{d}_m \overline{c_m^2} > 0$. Set $d_5^{\text{lb}} = D_{\min} / z_5^2$ (floor-rounded) and verify $\overline{\Psi}(\mathcal{B}_{13};\, \overline{s}_{51..54},\, d_5^{\text{lb}}) < T$.

#### `0x15 + vec5(k, z)` — `LEAF_OBJ_13D_CONVEX` (13D only, requires `z[4] >= 1`)
Compute $\overline{c_m^2}$ for $m = k..4$. Verify $\overline{c_k^2} < 1$ and $D_{\min} > 0$. By separate convexity of $\Phi_{k,\mathbf{z}}(d_2, d_3, d_4)$ in each of $d_2, d_3, d_4$, verify at all 8 corners $(d_2, d_3, d_4) \in \{\underline{d}_2, \overline{d}_2\} \times \{\underline{d}_3, \overline{d}_3\} \times \{\underline{d}_4, \overline{d}_4\}$:
$$\Delta_{\overline{s}}(d_2, d_3, d_4)\left(1 + \frac{z_5^2\bigl(\overline{s}_{51} + d_2\overline{s}_{52} + d_3\overline{s}_{53} + d_4\overline{s}_{54}\bigr)}{d_k(1 - \overline{c_k^2}) - \sum_{m=k+1}^4 d_m \overline{c_m^2}}\right) \;<\; T.$$

#### `0x16 + vec5(vP) + vec5(vR)` — `LEAF_OBJ_13D_PR` (13D only)
Requires `vP.z[4] == 1, vP.z[3] == 0` and `vR.z[4] == 1, vR.z[3] == 1, vR.k in {1, 2, 3}`.
Let $b = -\mu_{5,4} \in [\underline{b}, \overline{b}] = [-\overline{\mu}_{5,4}, -\underline{\mu}_{5,4}] \subseteq [0, \frac{1}{2}]$.
1. Compute $P_{\text{vec}} = \max\!\bigl(0,\ \underline{d}_{k_P}(1 - \overline{c_{k_P}^2}) - \sum_{m=k_P+1}^3 \overline{d}_m \overline{c_m^2}\bigr)$ if $k_P \le 3$ (else $0$), and set $P = \max\!\bigl(\underline{d}_4 + \underline{b}^2(\overline{d}_4 - \underline{d}_4),\ P_{\text{vec}}\bigr)$ (floor-rounded).
2. Compute $R = \underline{d}_{k_R}(1 - \overline{c_{k_R}^2}) - \sum_{m=k_R+1}^3 \overline{d}_m \overline{c_m^2}$ (floor-rounded); require $R > 0$.
3. With $D_4 = \overline{d}_4$ (ceil-rounded), define the rational crossing point $b^* = \frac{D_4 + P - R}{2 D_4}$ and clamped $b_{\text{mid}} = \operatorname{clamp}(b^*, \underline{b}, \overline{b})$. Let $d_5^{\text{PR}}(b) = \max(P - D_4 b^2,\ R - D_4(1-b)^2)$. Its exact minimum over $[\underline{b}, \overline{b}]$ is $d_5^{\text{mid}} = d_5^{\text{PR}}(b_{\text{mid}})$ (at an interior crossing, $d_5^{\text{mid}} = \frac{4 D_4 P - (D_4 + P - R)^2}{4 D_4}$); require $d_5^{\text{mid}} > 0$.
4. Verify EITHER:
   - **(a) Quasiconvex $\mu_{5,4}$-eliminated bound** at all 4 corners $(d_2, d_3) \in \{\underline{d}_2, \overline{d}_2\} \times \{\underline{d}_3, \overline{d}_3\}$ with $S(d_2, d_3) = \overline{s}_{51} + d_2 \overline{s}_{52} + d_3 \overline{s}_{53}$:
     $$\Delta_{\overline{s}}(d_2, d_3, \underline{d}_4) \cdot \left(1 + \max\!\left(\frac{S(d_2,d_3) + D_4 b_{\text{mid}}^2}{d_5^{\text{PR}}(b_{\text{mid}})},\ \frac{S(d_2,d_3) + D_4 \overline{b}^2}{d_5^{\text{PR}}(\overline{b})}\right)\right) \;<\; T,$$
     (where at an interior crossing $\underline{b} < b^* < \overline{b}$, $\frac{S + D_4 (b^*)^2}{d_5^{\text{PR}}(b^*)} = \frac{4 D_4 S + (D_4+P-R)^2}{4 D_4 P - (D_4+P-R)^2}$), **OR**
   - **(b) Coupled bound with $d_5^{\text{mid}}$:** $\overline{\Psi}(\mathcal{B}_{13};\, \overline{s}_{51..54},\, d_5^{\text{mid}}) < T$.

#### `0x17 + u8 eta` — `LEAF_LAGRANGIAN_13D` (13D only, `eta in 0..7`)
Let $\eta_3 = ((\eta \mathbin{\&} 4) ? +1 : -1)$, $\eta_5 = ((\eta \mathbin{\&} 1) ? +1 : -1)$, $z_1^{(5)} = (1 - \eta_5)/2$, $z_1^{(3)} = (1 - \eta_3)/2$.
First verify $\overline{\Delta}_4 < T$ (ensuring $T - \Delta_4 > 0$ pointwise on $\mathcal{B}_{13}$). Define the exact fixed KKT Lagrangian:
$$H_\eta(\mathbf{x}) \;=\; \Delta_4(\mathbf{x})\bigl(N_5(\mathbf{x}) + A_\eta(\mathbf{x})\bigr) - T \cdot A_\eta(\mathbf{x}) + \frac{4375}{1024}\, g_{1,\eta}(\mathbf{x}) + \frac{39375}{16384}\, g_{2,\eta}(\mathbf{x}),$$
where (all weights nonnegative, $\frac{32}{903} + \frac{52}{903} + \frac{14}{43} + \frac{25}{43} = 1$ identically):
- $A_\eta = \frac{32}{903} D_{1,(z_1^{(5)},1,0,0,1)} + \frac{52}{903} D_{2,(0,1,1,0,1)} + \frac{14}{43} D_{3,(0,0,0,0,1)} + \frac{25}{43} D_{3,(0,0,1,1,1)}$ (with $D_{k,\mathbf{z}} = d_k(1-c_k^2) - \sum_{m=k+1}^4 d_m c_m^2 \le d_5$),
- $g_{1,\eta} = Q_1(z_1^{(3)},1,1,0,0) - 1 \ge 0$, $g_{2,\eta} = Q_2(0,1,1,1,0) - d_2 \ge 0$.

Evaluate exact outward-rounded interval enclosures $[\underline{g}_i, \overline{g}_i] \supseteq \frac{\partial H_\eta}{\partial x_i}(\mathcal{B}_{13})$ ($i = 0..12$), choose Baumann's expansion point $x_{0,i} = \overline{x}_i$ if $\underline{g}_i \ge 0$, $\underline{x}_i$ if $\overline{g}_i \le 0$, else $\underline{x}_i + \lfloor(\overline{x}_i - \underline{x}_i)/2\rfloor$, and verify:
$$\overline{H}_\eta(\mathbf{x}_0) + \sum_{i=0}^{12} \max\!\Bigl(0,\ \overline{g}_i(\overline{x}_i - x_{0,i}),\ (-\underline{g}_i)(x_{0,i} - \underline{x}_i)\Bigr) \;<\; 0.$$
*(Soundness: since $T - \Delta_4 > 0$, $d_5 \ge A_\eta$, and $g_{1,\eta}, g_{2,\eta} \ge 0$, $\Delta_4 N_5 - (T - \Delta_4) d_5 \le H_\eta(\mathbf{x}) < 0 \implies \Delta(B_5) < T$.)*

#### `0x18 + u8 copy4` — `LEAF_LOCAL_B9_ABS` (9D or 13D, `copy4 in 0..3`)
**Mandatory target gate:** Reject immediately unless $T \ge \frac{328125}{32768}$ (i.e. $32768\, T_{\text{num}} \ge 328125\, T_{\text{den}}$) and `LOCAL_AMP == 1`.
Let $e_3 = ((\text{copy4} \mathbin{\&} 2) \ne 0)$, $e_4 = ((\text{copy4} \mathbin{\&} 1) \ne 0)$. Verify containment of the box's 9D coordinates in the certified 9D Full-$\boldsymbol{\mu}_5$ Absorption Box `B9_full_mu5_absorption` (`exact_d5_theory/certified_boxes.json`, independently proved in pure `Fraction` by `exact_d5_theory/certify_wide_local_box.py`):
- $d_2, d_3 \in [\frac{187}{240}, \frac{197}{240}]$, $d_4 \in [\frac{139}{240}, \frac{149}{240}]$,
- $\mu_{2,1} \in [-\frac{1}{2}, -\frac{1}{4}]$, $\mu_{3,2}, \mu_{4,2}, \mu_{4,3} \in [-\frac{1}{2}, -\frac{7}{16}]$,
- $\mu_{3,1} \in (e_3 ? [\frac{1}{4}, \frac{1}{2}] : [-\frac{1}{2}, -\frac{1}{4}])$, $\mu_{4,1} \in (e_4 ? [\frac{1}{4}, \frac{1}{2}] : [-\frac{1}{2}, -\frac{1}{4}])$.

#### `0x19 + u8 box_id` — `LEAF_LOCAL_B13_AMP` (13D only, `box_id in 0..23`)
**Mandatory target gate:** Reject immediately unless $T \ge \frac{328125}{32768}$ and `LOCAL_AMP == 1`.
Let `bi = box_id / 8` (`0` = `B13_WideD`, `1` = `B13_WideC`, `2` = `B13_Isotropic_1_20`), `e3 = (box_id & 4) != 0`, `e4 = (box_id & 2) != 0`, `s53 = (box_id & 1) != 0`. Verify containment of the 13D box in the certified wide 13D landing box from `exact_d5_theory/certified_boxes.json` (where $\mu_{5,1}, \mu_{5,2} \in [-\frac{1}{2}, \frac{1}{2}]$ are unconstrained):

| `bi` | Name | $d_2, d_3$ | $d_4$ | Inward $\mu_{21},\mu_{31},\mu_{41}$ | Inward $\mu_{32},\mu_{42}$ | Inward $\mu_{43}$ | Inward $\mu_{53}$ from $\pm\frac{1}{2}$ | $\mu_{5,4}$ |
|---:|---|---|---|---|---|---|---|---|
| 0 | `B13_WideD` | $[\frac{91}{120}, \frac{101}{120}]$ | $[\frac{67}{120}, \frac{77}{120}]$ | $\frac{1}{4}$ | $\frac{1}{16}$ | $\frac{1}{8}$ | $\frac{1}{8}$ | $[-\frac{19}{48}, -\frac{13}{48}]$ |
| 1 | `B13_WideC` | $[\frac{123}{160}, \frac{133}{160}]$ | $[\frac{91}{160}, \frac{101}{160}]$ | $\frac{1}{4}$ | $\frac{1}{16}$ | $\frac{1}{8}$ | $\frac{1}{4}$ | $[-\frac{19}{48}, -\frac{13}{48}]$ |
| 2 | `B13_Isotropic_1_20` | $[\frac{3}{4}, \frac{17}{20}]$ | $[\frac{11}{20}, \frac{13}{20}]$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $\frac{1}{20}$ | $[-\frac{23}{60}, -\frac{17}{60}]$ |

(Here "inward $r$" means $[-\frac{1}{2}, -\frac{1}{2}+r]$ for negative faces and $[\frac{1}{2}-r, \frac{1}{2}]$ for positive faces determined by `e3`, `e4`, `s53`.)
