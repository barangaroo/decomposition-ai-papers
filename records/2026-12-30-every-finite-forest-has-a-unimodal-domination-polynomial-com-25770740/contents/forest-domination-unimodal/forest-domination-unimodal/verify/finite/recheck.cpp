/* Independent check via completion of squares, monotone halves of each binomial
 * mass and bisection. */
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using Z = mpz_class;
using Rat = mpq_class;
using Word = unsigned long;
using Twice = unsigned __int128;
static_assert(sizeof(Word) == 8);
constexpr long ONE = 1000000000L, STEP = 1L << 24, U = 1000000L * STEP;
constexpr Word BASE = 1UL << 62;
static const Z den = Z(4) * ONE * ONE * U * U, dc = den / ONE;
long long checks = 0, refinements = 0;
Z power(Word s, int n) {
  Z p;
  mpz_ui_pow_ui(p.get_mpz_t(), s, n);
  return p;
}
Rat fraction(Z a, Z b) {
  Rat t(a, b);
  t.canonicalize();
  return t;
}
Z lower(const Rat &x) {
  Z f;
  mpz_fdiv_q(f.get_mpz_t(), x.get_num_mpz_t(), x.get_den_mpz_t());
  return f;
}
Word exact_mass(int n, int j, Word b, Word d) {
  Z a;
  mpz_bin_uiui(a.get_mpz_t(), n, j);
  a *= power(b, j) * power(d - b, n - j);
  a = (a * BASE) / power(d, n);
  assert(a >= 0 && a <= BASE);
  return a.get_ui();
}
// At a mode start with its exact downward truncation. Move outwards
// using ratios at most one. Errors are at most n+1 units.
std::vector<Word> masses(int n, long b) {
  assert(0 < b && b < U && n <= 801);
  int j = (n + 1) * b / U;
  std::vector<Word> a(n + 1);
  a[j] = exact_mass(n, j, b, U);
  for (int i = j; i > 0; --i) {
    Word x = i * (U - b), y = (n - i + 1) * b;
    assert(x <= y);
    a[i - 1] = Twice(a[i]) * x / y;
  }
  for (int i = j; i < n; i++) {
    Word x = (n - i) * b, y = (i + 1) * (U - b);
    assert(x <= y);
    a[i + 1] = Twice(a[i]) * x / y;
  }
  return a;
}
struct Interval {
  long theta, D, h, start, end, nlo, nhi, l, r, P, Q, xi, ga, z, beta;
  long M, N;
  Z phi, th, sh, cost;
  long J, j;
  Z gain;
  Word middle;
  std::map<long, std::vector<Word>> memo;

  bool prove(long a, long b, Word left, Word right, int depth = 0) {
    checks++;
    Z near = sh - cost * b;
    if (near < 0) {
      near = cost * a - sh;
      if (near < 0)
        near = 0;
    }
    Z test = phi + near * near - th * b * (U - b);
    if (gain == 0)
      return test > 0 || split(a, b, left, right, depth);
    Word prob;
    if (gain > 0) {
      if (test > 0)
        return true;
      prob = std::min(left, right);
    } else {
      if (test <= 0)
        return split(a, b, left, right, depth);
      if (J * U > N * a && J * U < N * b) {
        if (!middle)
          middle = exact_mass(N, J, J, N) + 1;
        prob = middle;
      } else
        prob = std::max(left, right) + N + 1;
    }
    test *= N * (N - 1);
    test *= BASE;
    test += gain * prob;
    if (test > 0)
      return true;
    return split(a, b, left, right, depth);
  }
  bool split(long a, long b, Word x, Word y, int depth) {
    if (depth >= 24)
      return false;
    refinements++;
    long m = a + (b - a) / 2;
    Word p = 0;
    if (J >= 0 && J <= N) {
      auto it = memo.find(m);
      if (it == memo.end())
        it = memo.emplace(m, masses(N, m)).first;
      p = it->second.at(J);
    }
    return prove(a, m, x, p, depth + 1) && prove(m, b, p, y, depth + 1);
  }

  bool verify() {
    assert(start >= 250000 && end <= 500000 && start < end && nlo >= 2 &&
           nlo <= nhi && nhi <= 799);
    assert(l >= 0 && l < r && r <= 800000 && D >= 0 && D <= 1000 && h > 0 &&
           h < 1000 && theta > 0 && theta <= 2000);
    assert(P >= 0 && Q <= P && Q >= -P && ga >= 0 && (D > 0 || ga == 0) &&
           z >= 0 && xi >= -4 * ONE && xi <= 4 * ONE);
    start *= STEP;
    end *= STEP;
    const Rat center = fraction(l + r, 2000), radius = fraction(r - l, 2000);
    Rat high = 0;
    for (long n = nlo; n <= nhi; n++) {
      Rat p = Rat(ga) * D * n / 1000 +
              Rat(z) * fraction(power(h, n - nlo), power(1000, n - nlo));
      if (p > high)
        high = p;
    }
    Rat charge = Rat(z) * fraction(power(1000, nlo), power(h, nlo));
    for (M = 0; M <= nhi; M++, charge /= 3) {
      N = M + 2;
      Rat d = M - center;
      Rat tax = ga * (d * d - radius * radius) - beta * d -
                abs(Z(beta)) * radius - high + charge;
      phi = lower(tax * dc) - Z(xi) * xi * U * U;
      th = Z(4) * ONE * ONE * theta * M / 1000;
      cost = Z(2) * ONE * M;
      memo.clear();
      auto x = masses(N, start), y = masses(N, end);
      for (j = -2; j <= M + 2; j++) {
        J = j + 1;
        sh = (Z(2) * ONE * j + xi) * U;
        // Compute the kernel by the two separate neighbour ratios.
        gain = 0;
        Word left = 0, right = 0;
        if (J >= 0 && J <= N) {
          gain = ((Z(P) + Q) * (M + 1 - 2 * j) * (j + 1) +
                  (Z(P) - Q) * (2 * j + 1 - M) * (M + 1 - j)) *
                 dc;
          left = x[J];
          right = y[J];
        }
        middle = 0;
        if (!prove(start, end, left, right)) {
          std::cerr << "Failed at M=" << M << ", j=" << j << "\n";
          return false;
        }
      }
    }
    return true;
  }
};
int main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  long id = 0, i;
  while (std::cin >> i) {
    Interval c;
    std::cin >> c.theta >> c.D >> c.h >> c.start >> c.end >> c.nlo >> c.nhi >>
        c.l >> c.r >> c.P >> c.Q >> c.xi >> c.ga >> c.z >> c.beta;
    assert(std::cin && id == i);
    if (!c.verify()) {
      std::cerr << "Failed at row " << id << std::endl;
      return 1;
    }
    ++id;
  }
  assert(std::cin.eof() && id > 0);
  std::cout << id << " boxes, " << checks << " tests, " << refinements
            << " bisections\n";
}
