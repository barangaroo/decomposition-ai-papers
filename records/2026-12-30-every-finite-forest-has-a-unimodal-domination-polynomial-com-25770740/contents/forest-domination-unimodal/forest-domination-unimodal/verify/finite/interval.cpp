/* Exact integer lower bounds for the valley dual. Compile with -ftrapv. */
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using wide = __int128;
using S = long;
static_assert(sizeof(S)>=8);
using Z = mpz_class;
using Q = mpq_class;
constexpr S U = 1000000, W = 1000000000, T = 1000000000000000L;
constexpr S JUMP = 2000;
constexpr wide bigT = (wide)W * T;
wide floorDiv(wide x, wide d) {
  assert(d > 0);
  return x / d - (x % d < 0);
}
wide ceilDiv(wide x, wide d) { return -floorDiv(-x, d); }
Z pw(S x, int n) {
  Z r;
  mpz_ui_pow_ui(r.get_mpz_t(), x, n);
  return r;
}
wide clamp_floor(const Q &v) {
  assert(v >= 0);
  Z z = v.get_num() / v.get_den();
  Z max = pw(10, 34);
  if (z > max)
    z = max;
  const S m = 1000000000000000000L;
  Z a = z / m, b = z % m;
  assert(mpz_fits_slong_p(a.get_mpz_t()) && mpz_fits_slong_p(b.get_mpz_t()));
  return wide(a.get_si()) * m + b.get_si();
}
// Pascal recurrence rounded down to multiples of 1/T. Error <= N units.
struct Row {
  S q;
  vector<S> p;
  Row(S x) : q(x), p{T} {}
  void advance(int n) {
    while ((int)p.size() <= n) {
      p.push_back(0);
      for (int i = p.size() - 1; i >= 0; --i) {
        wide w = wide(U - q) * p[i];
        if (i)
          w += wide(q) * p[i - 1];
        p[i] = S(w / U);
      }
    }
    assert((int)p.size() == n + 1);
  }
};
long long calls = 0, cut = 0;
struct Box {
  S theta, D, h, q0, q1, n0, n1, l, u, R, S0, xi, g, Z0, beta;
  map<S, Row> cache;
  S n, N;
  wide base;
  Row &row(S q) {
    auto &z = cache.try_emplace(q, q).first->second;
    z.advance(N);
    return z;
  }
  wide levels(S j, S x) const {
    wide delta = wide(U) * j - n * x;
    return 1000 * delta * (W * delta + U * wide(xi)) -
           wide(theta) * x * (U - x) * W * n;
  }
  // C rounded down, p endpoints rounded down. For an outer atom C=0.
  bool interval(S j, S J, wide C, S a, S b, S p, S t) {
    calls++;
    S gap = b - a;
    wide e1 = levels(j, a), e2 = levels(j, b);
    wide loss = wide(n) * (n + 2) * gap * gap * (1000 * W / 4);
    wide low = base + min(e1, e2) - loss;
    wide pa = C < 0 ? p + N : p;
    wide pb = C < 0 ? t + N : t;
    assert(min(p, t) >= 0);
    {
      wide pm = max(p, t) + N;
      // Peak inside, use the nearer endpoint, a relative entropy upper
      // bound for this Bernoulli pair, and exp(-x)>=1-x.
      if (C && N * a < J * U && J * U < N * b) {
        S d = 4 * a * (U - b);
        S L = d - N * gap * gap;
        pm = L > 0 ? min(wide(T), ceilDiv(pm * d, L)) : wide(T);
      }
      if (low + C * (C < 0 ? pm : min(p, t)) > 0)
        return true;
      // Bound the second derivative from above, multiplied by gap^2/8.
      wide end = min(e1 + C * pa, e2 + C * pb) + base - loss;
      if (end > 0) {
        S y = (max(abs(J * U - N * a), abs(J * U - N * b)) + U - 1) / U;
        S hess = C >= 0 ? 36 * y * y : 16 * N;
        wide penalty = ceilDiv(pm * hess * gap * gap, wide(8) * U * U);
        if (end > (C < 0 ? -C : C) * penalty)
          return true;
      }
    }
    if (gap <= 1 || e1 + C * pa + base <= 0 || e2 + C * pb + base <= 0) {
      cerr << "unresolved M=" << n << " j=" << j << " q=" << a << "," << b
           << endl;
      return false;
    }
    cut++;
    S mid = (a + b) / 2;
    S pm = C ? row(mid).p.at(J) : 0;
    return interval(j, J, C, a, mid, p, pm) && interval(j, J, C, mid, b, pm, t);
  }
  bool prove() {
    assert(0 < theta && theta <= 2000 && 0 <= D && D <= 1000 && 0 < h &&
           h < 1000);
    assert(250000 <= q0 && q0 < q1 && q1 <= 500000 && q1 - q0 <= 50000);
    assert(2 <= n0 && n0 <= n1 && n1 < 800 && 0 <= l && l < u && u <= 800000);
    assert(0 <= R && -R <= S0 && S0 <= R && R <= 1000000000000000000L);
    assert(-4 * W <= xi && xi <= 4 * W && 0 <= g && g <= 3 * W);
    assert(-6 * W <= beta && beta <= 6 * W && 0 <= Z0 && Z0 <= 20000 * W);
    if (!D)
      assert(g == 0);
    wide center = l + u, rad = u - l;
    // Charge the larger of the two endpoint expectation costs.
    auto ratio = [](Z a, Z b) {
      Q r(a, b);
      r.canonicalize();
      return r;
    };
    Q z1 = Q(Z0) * T * ratio(pw(h, n1 - n0), pw(1000, n1 - n0));
    wide pen = max(wide(g) * D * n0 * (T / 1000) + wide(Z0) * T,
                   wide(g) * D * n1 * (T / 1000) + clamp_floor(z1) + 1);
    pen += g * rad * rad * (T / (JUMP * JUMP)) +
           wide(abs(beta)) * rad * (T / JUMP);
    Q spike = Q(Z0) * T * ratio(pw(1000, n0), pw(h, n0));
    for (n = 0; n <= n1; n++) {
      N = n + 2;
      wide d = JUMP * n - center;
      base = g * d * d * (T / (JUMP * JUMP)) - beta * d * (T / JUMP) +
             clamp_floor(spike) - pen;
      spike /= 3;
      Row &left = row(q0);
      Row &right = row(q1);
      for (S J = -1; J <= N + 1; J++) {
        S j = J - 1;
        if (J < 0 || J > N) {
          if (!interval(j, J, 0, q0, q1, 0, 0))
            return false;
        } else {
          S x = 2 * J - N;
          wide C = floorDiv(wide(R) * (N - x * x) - wide(S0) * x * (N - 1),
                            N * (N - 1));
          if (!interval(j, J, C, q0, q1, left.p[J], right.p[J]))
            return false;
        }
      }
    }
    return true;
  }
};
int main() {
  ios::sync_with_stdio(false);
  S id;
  int total = 0, errors = 0;
  while (cin >> id) {
    Box b;
    cin >> b.theta >> b.D >> b.h >> b.q0 >> b.q1 >> b.n0 >> b.n1 >> b.l >>
        b.u >> b.R >> b.S0 >> b.xi >> b.g >> b.Z0 >> b.beta;
    assert(cin && id == total);
    if (!b.prove()) {
      errors++;
      cout << "fail " << id << endl;
    }
    total++;
  }
  assert(cin.eof() && total > 0);
  cout << total << " boxes " << errors << " failures " << calls << " intervals "
       << cut << " splits" << endl;
  return errors ? 1 : 0;
}
