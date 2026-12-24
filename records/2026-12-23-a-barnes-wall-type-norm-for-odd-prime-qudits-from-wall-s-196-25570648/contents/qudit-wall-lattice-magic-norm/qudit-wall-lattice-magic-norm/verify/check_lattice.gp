/* Independent lattice computation (PARI/gp, exact integer arithmetic).
 *
 * Builds B_n^(p) = Z[zeta_p]-span of the Gauss-normalised n-qudit stabilizer states as the smallest lattice that
 * contains Z[zeta_p]^(p^n) and is invariant under the Fourier gates F = g^{-1}(zeta^{ab}), the phase gates
 * P = diag(zeta^{x^2}) and the SUM gates (the Weil representation of Sp(2n,p)); together with the basis states this
 * generates every stabilizer state. Coordinates: Q(zeta_p)^(p^n) = Q^{(p-1)p^n}, basis 1, zeta, ..., zeta^{p-2}.
 * The lattice is scaled by sc = p^ceil(n/2), which makes it integral, and put in Hermite normal form.
 *
 * Checks (each one stops with an error if it fails):
 *   L1  minimum 1 and kissing number 2p * p^n prod (p^j+1) for (p,n) = (3,1), (5,1), (7,1), (3,2), and no nonzero
 *       vector of squared norm < 1 for (3,3)  [Wall's minimum-vector theorem in the normalisation of the paper].
 *   L2  p = 3: for u in {u_N^{(x)n}, u_S^{(x)n} (n = 1,2,3), sum omega^{xyz}|xyz>}, the largest k with theta^{-k} u in B;
 *       hence N^(3)(u) = ||u||^2 / 3^k (the ideal {lambda : lambda u in B} is theta^{-k} Z[omega]).
 *   L3  p = 5: v = 2|0> + (zeta+zeta^{-1})|1>: v in B_1, theta^{-1} v not in B_1; v (x) v in B_2, theta^{-1}(v (x) v)
 *       not in B_2; then the minimum of lambda -> ||Phi(lambda v)||^2 over Z[zeta_5] \ {0} by qfminim.
 * It does not check the proofs on paper.
 */

assert_eq(a, b, msg) = if(a != b, error(Str("ASSERTION FAILED: ", msg, " (got ", a, ", expected ", b, ")")));

zeta_mat(p, e) =
{
  my(m = p - 1, M = matrix(m, m));
  e = e % p;
  for(j = 0, m - 1,
    my(r = (j + e) % p);
    if(r < m, M[r + 1, j + 1] = 1, for(i = 1, m, M[i, j + 1] = -1)));
  M;
}

/* multiplication by an element a (polmod) as an m x m integer matrix */
elt_mat(p, a) =
{
  my(m = p - 1, M = matrix(m, m), c = Vecrev(lift(a), m));
  for(j = 0, m - 1, M += c[j + 1] * zeta_mat(p, j));
  M;
}

to_dig(p, n, idx) = my(v = vector(n)); for(k = 1, n, v[k] = idx % p; idx \= p); v;
from_dig(p, n, v) = my(s = 0, pw = 1); for(k = 1, n, s += v[k] * pw; pw *= p); s;

/* integer coordinates of a vector of polmods */
coords(p, vec) =
{
  my(m = p - 1, out = vector(m * #vec));
  for(i = 1, #vec, my(c = Vecrev(lift(vec[i]), m)); for(r = 1, m, out[(i - 1) * m + r] = c[r]));
  out~;
}

build_lattice(p, n) =
{
  my(N = p^n, m = p - 1, D = m * N, sc = p^ceil(n / 2), z = Mod(x, polcyclo(p, x)));
  my(gb = sum(t = 0, p - 1, z^(-t^2)));         /* conj(g_p);  g^{-1} = (-1/p) conj(g) / p */
  my(Gb = elt_mat(p, gb));
  my(gens = List(), Fs = List());
  for(w = 1, n,
    my(M = matrix(D, D));
    for(idx = 0, N - 1, my(d = to_dig(p, n, idx), Z = zeta_mat(p, d[w]^2));
      for(r = 1, m, for(c = 1, m, M[idx * m + r, idx * m + c] = Z[r, c])));
    listput(gens, M);
    if(n >= 2,
      my(S = matrix(D, D), w2 = (w % n) + 1);
      for(idx = 0, N - 1, my(d = to_dig(p, n, idx)); d[w2] = (d[w2] + d[w]) % p; my(i2 = from_dig(p, n, d));
        for(r = 1, m, S[i2 * m + r, idx * m + r] = 1));
      listput(gens, S));
    my(F = matrix(D, D));
    for(idx = 0, N - 1, my(d = to_dig(p, n, idx), a = d[w]);
      for(b = 0, p - 1, my(d2 = d); d2[w] = b; my(i2 = from_dig(p, n, d2), Z = Gb * zeta_mat(p, a * b));
        for(r = 1, m, for(c = 1, m, F[i2 * m + r, idx * m + c] = Z[r, c]))));
    listput(Fs, F));
  my(H = sc * matid(D), conv = 0);
  for(iter = 1, 40,
    my(old = prod(i = 1, D, H[i, i]), cols = H);
    for(k = 1, #Fs, my(T = Fs[k] * H); assert_eq(denominator(T / p), 1, "Fourier integrality"); cols = matconcat([cols, T / p]));
    for(k = 1, #gens, cols = matconcat([cols, gens[k] * H]));
    H = mathnfmodid(cols, sc);
    if(prod(i = 1, D, H[i, i]) == old, conv = 1; break));
  /* the new lattice contains the old one, so equal determinants mean the lattice is closed under the gates */
  assert_eq(conv, 1, Str("closure converged within 40 rounds for (p,n)=(", p, ",", n, ")"));
  [H, sc];
}

in_lattice(L, p, vec) =
{
  my(H = L[1], sc = L[2], y = matsolve(H, sc * coords(p, vec)));
  for(i = 1, #y, if(denominator(y[i]) != 1, return(0)));
  1;
}

/* Gram matrix of the trace form (p-1)||Phi(.)||^2 on the coordinates */
gram_base(p, N) =
{
  my(m = p - 1, G0 = matrix(m, m, i, j, if(i == j, m, -1)), G = matrix(m * N, m * N));
  for(k = 0, N - 1, for(r = 1, m, for(c = 1, m, G[k * m + r, k * m + c] = G0[r, c])));
  G;
}

check_min(p, n, kiss) =
{
  my(L = build_lattice(p, n), H = L[1], sc = L[2], N = p^n);
  my(G = H~ * gram_base(p, N) * H, U = qflllgram(G), GL = U~ * G * U, target = (p - 1) * sc^2);
  my(sh = qfminim(GL, target - 1, 2));
  assert_eq(sh[1], 0, Str("(p,n)=(", p, ",", n, ") vectors shorter than 1"));
  if(kiss > 0,
    my(ex = qfminim(GL, target, kiss + 2));
    assert_eq(ex[1], kiss, Str("(p,n)=(", p, ",", n, ") kissing number"));
    print("  L1 (p,n)=(", p, ",", n, "): minimum 1, kissing number ", kiss, " = 2p|S_n^(p)|"),
    print("  L1 (p,n)=(", p, ",", n, "): no nonzero vector of squared norm < 1"));
}

nstab(p, n) = p^n * prod(j = 1, n, p^j + 1);

/* largest k <= kmax with theta^{-k} u in B */
max_k(L, p, u, kmax) =
{
  my(z = Mod(x, polcyclo(p, x)), th = 1 - z, k = 0);
  assert_eq(in_lattice(L, p, u), 1, "u in B");
  while(k < kmax && in_lattice(L, p, u / th^(k + 1)), k++);
  k;
}

tensor(a, b) = my(v = vector(#a * #b)); for(i = 1, #a, for(j = 1, #b, v[(j - 1) * #a + i] = a[i] * b[j])); v;
tpow(a, n) = my(v = a); for(i = 2, n, v = tensor(v, a)); v;
sqnorm3(u) = sum(i = 1, #u, norm(u[i]));   /* p = 3: |a|^2 = N_{Q(omega)/Q}(a) */

run_all() =
{
  print("CHECK_LATTICE_START");
  check_min(3, 1, 2 * 3 * nstab(3, 1));
  check_min(5, 1, 2 * 5 * nstab(5, 1));
  check_min(7, 1, 2 * 7 * nstab(7, 1));
  check_min(3, 2, 2 * 3 * nstab(3, 2));
  check_min(3, 3, 0);

  my(z = Mod(x, polcyclo(3, x)), one = Mod(1, polcyclo(3, x)));
  my(uN1 = [0, 1, 1] * one, uS1 = [0, 1, -1] * one);
  for(n = 1, 3,
    my(L = build_lattice(3, n), uN = tpow(uN1, n), uS = tpow(uS1, n));
    my(kN = max_k(L, 3, uN, n), kS = max_k(L, 3, uS, n));
    assert_eq(kN, 0, Str("k for u_N, n=", n));
    assert_eq(kS, n \ 2, Str("k for u_S, n=", n));
    assert_eq(sqnorm3(uN) / 3^kN, 2^n, "N(N^n)");
    assert_eq(sqnorm3(uS) / 3^kS, 2^n / 3^(n \ 2), "N(S^n)");
    print("  L2 n=", n, ": N^(3)(|N>^n) = ", sqnorm3(uN) / 3^kN, ", N^(3)(|S>^n) = ", sqnorm3(uS) / 3^kS);
    if(n == 3,
      my(w = vector(27, i, my(d = to_dig(3, 3, i - 1)); z^(d[1] * d[2] * d[3])));
      my(kC = max_k(L, 3, w, 3));
      assert_eq(kC, 2, "k for CCZ_3");
      assert_eq(sqnorm3(w) / 3^kC, 3, "N(CCZ_3)");
      print("  L2 n=3: N^(3)(|CCZ_3>) = ", sqnorm3(w) / 3^kC)));

  my(z5 = Mod(x, polcyclo(5, x)), al = z5 + z5^4, th5 = 1 - z5);
  my(v = [2, al, 0, 0, 0] * Mod(1, polcyclo(5, x)), vv = tensor(v, v));
  my(L1 = build_lattice(5, 1), L2 = build_lattice(5, 2));
  assert_eq(in_lattice(L1, 5, v), 1, "v in B_1");
  assert_eq(in_lattice(L1, 5, v / th5), 0, "theta^{-1} v not in B_1");
  assert_eq(in_lattice(L2, 5, vv), 1, "v(x)v in B_2");
  assert_eq(in_lattice(L2, 5, vv / th5), 0, "theta^{-1} v(x)v not in B_2");
  for(t = 1, 2,
    my(u = if(t == 1, v, vv), s = sum(i = 1, #u, u[i] * subst(lift(u[i]), x, x^4)));   /* sum |u_x|^2 */
    my(G = matrix(4, 4, i, j, trace(z5^(i - 1) * z5^(-(j - 1)) * Mod(lift(s), polcyclo(5, x)))));
    assert_eq(denominator(G), 1, "integral Gram"); my(mn = qfminim(G, , 0)[2] / 4);
    if(t == 1, assert_eq(mn, 11/2, "N^(5)(v)"), assert_eq(mn, 63/2, "N^(5)(v(x)v)"));
    print("  L3 p=5: ", if(t == 1, "N^(5)(v) = ", "N^(5)(v (x) v) = "), mn));
  assert_eq(63/2 > (11/2)^2, 1, "super-multiplicativity");
  print("CHECK_LATTICE_OK: all lattice assertions held (L1-L3)");
}

run_all();
quit;
