#!/usr/bin/env python3
"""The best upper bounds for T_n = F_3[x]/(x^n), n = 6..11, that follow from published F_3
values by the two-block split a = a0 + x^m a1:
    T_n <= P_m + 2 T_{n-m} + T_{n-2m}      (T_k = 0 for k <= 0),
where P_m is the rank of the full product of two polynomials with m coefficients.
Inputs: P_1..P_5 = 1,3,6,9,12 and P_6 <= 15 (Barbulescu-Detrey-Estibals-Zimmermann 2012, Table 2);
P_7..P_11 <= 19,23,27,31,35 (Cenk-Ozbudak, AFRICACRYPT 2008, Table 2); T_1..T_5 = 1,3,5,8,10
(BDEZ 2012 Table 4; Wang arXiv:2603.07280 Table 6). 'listed' is the upper bound in Wang's Table 6 (attributed to Cenk-Ozbudak 2011): over F_3
for n = 6..10 (27 for n = 9, and 26 by Wang's integer scheme, used here); for n = 11 the table
has no F_3 entry and 36 is the value listed over F_2."""
P = {1:1,2:3,3:6,4:9,5:12,6:15,7:19,8:23,9:27,10:31,11:35}
T = {0:0,1:1,2:3,3:5,4:8,5:10}
listed = {6:14,7:18,8:22,9:26,10:31,11:36}
ours = {6:13,7:16,8:19,9:23,10:28,11:31}
for n in range(6, 12):
    best = min(P[m] + 2*T[max(n-m,0)] + T[max(n-2*m,0)] for m in range(1, n))
    prior = min(best, listed[n]); T[n] = prior
    print(f"n={n}: listed {listed[n]}, best split {best}, prior best {prior}, this work {ours[n]}, gain {prior-ours[n]}")
