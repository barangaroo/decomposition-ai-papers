# CHANGES_V2: numeric constants that changed between the v1 paper and the v2 paper

Method. All numeric tokens of the v1 paper (`paper/klein-quartic-lambda1-local-max.md`, 39,500 bytes) were listed by script. Each token was looked up in the v1 log (`fresh_unzip_run.log`, run of the v1 archive) and in the new log (`logs/run_klein.log`, run of this archive; `logs/run_klein_second.log` is identical apart from timings). Tokens that appear in a log with the same value were kept. Tokens whose printed value changed were replaced by the new printed value (table A). Tokens not found in either log are listed in table C with the reason they are unchanged or how they were re-derived by hand. "v1 line" and "v2 line" are line numbers in the v1 and v2 paper sources; log line numbers refer to `logs/run_klein.log`.

## A. Replaced constants (12 distinct old tokens, 27 occurrences)

| old token | new token | quantity | v1 lines | v2 lines | source in new log |
|---|---|---|---|---|---|
| 0.1144279 | 0.1144151 | slope | 14, 55, 58, 135 | 14, 18, 57, 60, 141 | logs/run_klein.log:44 and 55 (Theorem 4/5 slope; printed 0.11441512) |
| 2.67742388 | 2.67742387 | lambda_1 lower end | 14, 45, 95 | 14, 18, 47, 101 | logs/run_klein.log:34 and 50 (lam1 lower end) |
| 0.856299965 | 0.856204336 | |c_+| lower | 14, 54 | 14, 56 | logs/run_klein.log:42 |
| 0.882165003 | 0.88226065 | |c_+| upper | 14, 54 | 14, 56 | logs/run_klein.log:42 |
| 1.95789447 | 1.95774703 | |c_-| lower | 14, 54 | 14, 56 | logs/run_klein.log:43 |
| 1.98219865 | 1.98234612 | |c_-| upper | 14, 54 | 14, 56 | logs/run_klein.log:43 |
| 6.62078448 | 6.62078445 | lambda_2 (7+) lower end | 46, 95 | 48, 101 | logs/run_klein.log:34 |
| 6.62424151 | 6.62424154 | lambda_2 (7+) upper end | 46, 95 | 48, 101 | logs/run_klein.log:34 |
| 0.490748 | 0.490753 | sup |mu| bound | 51, 113, 130 | 53, 119, 136 | logs/run_klein.log:38 |
| 0.00050903 | 0.00050904 | eps_1 residual | 95 | 101 | logs/run_klein.log:32 |
| 0.0037882 | 0.0037883 | E_entry | 124 | 130 | logs/run_klein.log:41 |
| 0.0003587 | 0.00035871 | L2 quasimode distance | 47, 103 | 49, 109 | logs/run_klein.log:34 (Delta0_phi; v1 log printed 0.0003587, new log prints 0.00035871) |

Total occurrences replaced: 27. (Tokens inside the new text of the Version 2 correction paragraph and of the new sections are not counted here; they are listed in table D.)

The v1 value 0.1144279 was the 7-digit truncation of the slope printed in the v1 log; the new log prints 0.11441512, truncated to 0.1144151 as before. The v1 log printed the L2 quasimode distance as 0.0003587 and the new log prints 0.00035871; the new printed value is used.

## B. Tokens matched in both logs with the same value (unchanged)

2.67844194 (lambda_1 upper end), 4.686011, 1.967973 (r_inj), 0.14937 and 0.16961 (||W||_F), 0.00056066, 0.00037119, 0.0017285 (eps_2), 0.7865165, 1.732203, 1.725668, 1.573033, 0.09129812, 0.1786578, 22.497, 829.904, 2.6779329066 (witness lambda_1), 1.0537e-8, 9.2259e-7, 9.8562e-9, 9.2182e-7, 3.7253e-9, 2.1007e-7, 2.9709e-7, 0.7706717, 3.8734415, 3.7520464, 3.8702067 and 4.746029 (clean-room heat trace), 2.69, 6.64, 1.35 (mutation-test inputs), 80x80, 36x36, 12,053 boxes, 6,400 boxes, 693, 1,008, 336. (The mutation tests are 8 in v1 and 9 in v2, see section 4 of the paper.)

## C. Tokens not found in a log, and how each was handled

| token | where | handling |
|---|---|---|
| 0.0572 | v1 line 135 (Theorem 5 proof) | Re-derived by hand: new slope/2 = 0.1144151/2 = 0.05720755 >= 0.0572, so "lambda_1 <= lambda_1(X_3) - 0.0572 ||(v,w)||" still holds. Unchanged. |
| 0.1213951 | v1 line 101 | 3.8734415 - 3.7520464 = 0.1213951; both operands unchanged (`logs/run_klein.log` line 33). Unchanged. |
| 2.007 | v1 lines 103, 132 | 4.686011 - 2.67844194 = 2.00756906 > 2.007; both operands unchanged. Unchanged. |
| 6.6225129946 | v1 line 92 | Candidate lambda_2 in `data/klein_certificates.json`, which is byte-identical to v1. Unchanged. |
| 0.001 and 0.002 | v1 line 95 | Gaps between the finite-element values 2.6767 and 6.61848 (literature) and the lower ends of the enclosures: 2.67742387 - 2.6767 = 0.00072 and 6.62078445 - 6.61848 = 0.0023; "about 0.001 and 0.002" still correct. Unchanged. |
| 2.6767, 6.61848, 2.6784823893, 2.678483, 2.7085, 2.6779, 2.575, 5.5 | literature (v1 lines 14, 20, 95, 161) | Taken from cited sources, not from the logs. Unchanged. |
| arXiv ids, DOIs, years, theorem and table numbers | v1 lines 4, 14-22, 164-185 | Not computed quantities. Unchanged except that the own-DOI string of the v1 date line was removed (the Zenodo version DOI will be assigned at upload). |
| 3.12 (Python 3.12.13) | v1 line 145 | Changed by hand to the interpreter of the v2 replay (Python 3.9.6, run as python3 -I). Not a mathematical constant. |
| 104 s, 1 s, 11 s, 174 s, 30 s, load average 25 | v1 line 147 | Replaced by the ranges of the two v2 replays (see table D). |
| 9.6 kB | v1 line 149 | File data/klein_certificates.json is unchanged (9,568 bytes). |

**UNMATCHED tokens:** none remain. Every token of the v1 paper is either matched in a log (tables A and B) or listed in table C with the way it was handled.

## D. Numbers that are new in v2 (not in the v1 paper)

| token | where in v2 | source |
|---|---|---|
| delta_e <= 1.12e-29, 8.84e-30, 4.12e-30; B <= 2.52e-27, 1.98e-27, 9.25e-28; closed-form distances 3.60e-15, 1.97e-15, 1.47e-15; L = 16; omega = 1e-13 | section 3.6 and section 4 | `logs/run_klein.log` lines 10-12 |
| |c_+| = 0.8692317, |c_-| = 1.9700450 (Gauss-Legendre) | section 4 | `logs/run_klein.log` line 100 |
| 0.4 to 0.6 s, 149 to 155 s, 1 s, 13 s, 166 to 172 s | section 4 (Runtime) | `logs/run_klein.log` and `logs/run_klein_second.log` (EXIT lines and wall-time lines) |
| 7206 * 2^-56 >= 1e-13; 1e-6 threshold; constants 4, 14, 9 | section 3.6 | C source `REP_WIDEN_UNITS`; lemma statements (same constants as the refereed manuscript) |
