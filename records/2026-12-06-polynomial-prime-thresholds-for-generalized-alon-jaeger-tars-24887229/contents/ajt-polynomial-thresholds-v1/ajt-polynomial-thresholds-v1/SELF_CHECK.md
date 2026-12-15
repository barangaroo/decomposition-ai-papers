# Release Self-Check & Audit Record

Date: 2026-12-06  
Target package: `ajt_release/` (*Polynomial Prime Thresholds for Generalized Alon–Jaeger–Tarsi Matrix Choosability via Elimination of $N_k$-Type Sets*)  
Final Independent Referee Verdict: **PUBLISHABLE** (see `REFEREE.md`, Rounds 1–3)

---

## 1. Referee Findings & Resolution Log

### Round 1 (5 Required Changes + 4 Minor Tightening Items)
1. **Dropped old Theorem 3(b) & cited prior art:** Removed the flawed Hadamard/connectivity bound $1 + 2\log p / \log 6$ and cited Z. Nedev (*Math. Comp.* 78(268), 2009, DOI: `10.1090/S0025-5718-09-02237-6`) in Section 1 and References for $S_k(p) \ge S_1(p) \ge 1 + \lfloor \log_2 p \rfloor$ (with unread-source disclosure in Section 5). Renumbered old Theorem 3(c) to Theorem 3(b).
2. **Fixed Theorem 2(b) endpoint inequality (`paper.md:223-225`):** Replaced the false $k \le 2^{b-4}$ step with $k < 2^{b-3}$ and $\log_2 b \le b/2$ for $b \ge 5$, giving $\log_2 p_0(k) < 3b + 4 \le 3.8b < \sqrt{1000/36}\, b$.
3. **Fixed Theorem 4(a) scope (`paper.md:82-84, 237`):** Restricted $d_{\min}(K^\perp) \ge p$ to minimal-dimension counterexamples to `(P4)` and stated $n \ge p - 1$ as the transferred consequence for any counterexample to $(p-1, p-1)$-choosability or the Alon–Jaeger–Tarsi conjecture.
4. **Fixed Nagy–Pach citations and minor proof steps:**
   - Changed `§3.1` to `§4.1` against `ajt/paper.tex`.
   - Removed leaked `\label{properties}`.
   - Added explicit $p \ge 2\max(k_1, k_2) + 1$ in Theorem 1.
   - Changed `10/9` to `9/8` in Theorem 2(a) (`2(9/8)^3 = 2.8477 < 2.85`, `2.85^4 < 66`).
   - Added explicit right-collar margin $0 \le i \le k$ for $r \ge 2$ and explicit $A_*/p \le B^{-4}$ replacing `<< p` in Theorem 3(b).
   - Fixed Scope Section 5 item 1 to cite Nagy–Pach Appendix $S_1(79) \ge 9$ and exhaustive checks on $\{5, 17, 37\}$.
5. **Synced both independent verifiers with Section 4:** Added full Theorem 4 checks (tetracode $d_{\min} = 3$, 8 nonempty multiplicities all equal to $2$, $\mathbb{F}_3$ and $\mathbb{F}_5$ parity, MacWilliams exact `41/32`) and square-plus-one prime checks to both `verify/verify_python.py` and `verify/verify_cpp.cpp`, eliminating all C++ compiler warnings (`-Wall -Wextra`).

### Round 2 (1 Required Change + 1 Optional Polish)
1. **Fixed `paper.md:204` inequality:** Replaced `$k \le (p / 340{,}000)^{1/9}$` (false for $k \ge 2$) with `$k < (p / 85{,}000)^{1/9}$ (from $p \ge 85{,}000\, k^7 (k + 1)^2 > 85{,}000\, k^9$)`.
2. **Self-contained square-plus-one verifier loop:** Updated `verify/verify_python.py` and `verify/verify_cpp.cpp` to exhaustively verify every subset size $1 \le s \le m$ for $(p, m) \in \{(5, 2), (17, 4), (37, 6)\}$.

### Round 3
- Independent referee verified both Round 2 fixes, re-ran both verifiers and `claim_check.py`, and issued verdict **PUBLISHABLE**.

---

## 2. Automated Claim Check (`claim_check.py`)

- `paper.md`: `0 BANNED, 13 REVIEW` (every review item is either the named Alon–Jaeger–Tarsi conjecture from Nagy–Pach's title or a verified proposition/theorem/section citation from `arXiv:2107.03956v1` or Nedev 2009).
- `README.md`: verified with `claim_check.py` (target `0 BANNED`).

---

## 3. Citation & Prior-Work Verification

- **Automated `cite_check.py` environment limitation:** Local Python `urllib` fails on HTTPS endpoints with `SSL: CERTIFICATE_VERIFY_FAILED (unable to get local issuer certificate)` in this macOS environment (even outside sandbox and with `SSL_CERT_FILE=/etc/ssl/cert.pem`).
- **Live manual + referee verification (2026-12-06):** All 6 references were verified directly via live web search and independently checked by the referee:
  1. Alon & Tarsi (1989), *Combinatorica* 9(4), 393–395, DOI `10.1007/BF02125351`.
  2. DeVos (2000), *J. Combin. Theory Ser. A* 90(1), 197–209, DOI `10.1006/jcta.1999.3026`.
  3. Jaeger (1982), *Finite and Infinite Sets*, Vol. II, p. 879 (cited via Nagy–Pach `arXiv:2107.03956v1`, §1; unread-source disclosed).
  4. Nagy & Pach, *J. Eur. Math. Soc.*, DOI `10.4171/JEMS/1640`, `arXiv:2107.03956v1` (LaTeX source inspected directly in `ajt/paper.tex`; JEMS PDF not separately diffed, disclosed in Section 5).
  5. Nagy & Pach (April 2026), `arXiv:2604.26320` (abstract inspected; disclosed in Section 5).
  6. Nedev (2009), *Math. Comp.* 78(268), 2259–2267, DOI `10.1090/S0025-5718-09-02237-6` (summary/bibliographic entry inspected; disclosed in Section 5).

---

## 4. Dual Independent Exact Verifiers

Both verifiers were re-run after the final edits on Apple M5 Max (Python 3.9.6, Apple clang 21.0.0):
- `logs/verify_python.log`: exit 0 (`0.06s`), all assertions succeeded.
- `logs/verify_cpp.log`: compiled with `clang++ -O3 -std=c++17 -Wall -Wextra` (0 warnings), exit 0 (`0.00s`), all assertions succeeded.
- Zero external release side effects executed (no Zenodo upload, no git push, no emails sent).
