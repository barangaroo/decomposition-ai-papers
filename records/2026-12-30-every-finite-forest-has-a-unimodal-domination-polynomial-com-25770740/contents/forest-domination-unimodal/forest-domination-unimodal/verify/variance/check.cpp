/* Exact Bernstein cover. Build with -O3 -std=c++17 -lgmpxx -lgmp. */
#ifdef NDEBUG
#error Compile with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <ctime>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Z = mpz_class;
using Q = mpq_class;
using Vec = vector<Z>;
using Mat = vector<Vec>;
Z power(const Z &a, int n) {
  assert(n >= 0);
  Z u;
  mpz_pow_ui(u.get_mpz_t(), a.get_mpz_t(), n);
  return u;
}
Q pw(const Q &a, int n) {
  return Q(power(a.get_num(), n), power(a.get_den(), n));
}
Q decimal(string s) {
  auto i = s.find('.');
  if (i == string::npos)
    return Q(s);
  int e = s.size() - i - 1;
  s.erase(i, 1);
  Q r(Z(s, 10), power(Z(10), e));
  r.canonicalize();
  return r;
}
Z choose(int n, int i) {
  if (i < 0 || i > n)
    return 0;
  Z x;
  mpz_bin_uiui(x.get_mpz_t(), n, i);
  return x;
}
Z lcmz(const Z &a, const Z &b) {
  Z x;
  mpz_lcm(x.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return x;
}
// Conversion of x^i to degree n Bernstein coefficients on [l,h], scaled by a
// common integer.
Mat bern(int n, const Q &l, const Q &h, bool bernstein_input = false) {
  assert(l >= 0 && h >= l && h <= 1);
  Z d = lcmz(l.get_den(), h.get_den()), b = d * l.get_num() / l.get_den(),
    c = d * h.get_num() / h.get_den();
  Z g = 1;
  for (int i = 0; i <= n; i++)
    g = lcmz(g, choose(n, i));
  Mat M(n + 1, Vec(n + 1));
  for (int k = 0; k <= n; k++) {
    Vec v{1};
    for (int it = 0; it < n; it++) {
      Z x = it < k ? b : bernstein_input ? Z(d - b) : d;
      Z y = it < k ? c : bernstein_input ? Z(d - c) : d;
      v.push_back(0);
      for (int j = it + 1; j > 0; j--)
        v[j] = v[j] * x + v[j - 1] * y;
      v[0] *= x;
    }
    Z u = bernstein_input ? choose(n, k) : Z(1);
    for (int i = 0; i <= n; i++)
      M[i][k] = v[i] * u * (g / choose(n, i));
  }
  return M;
}
Mat split(int n, const vector<Q> &cuts) {
  Mat M;
  for (size_t z = 1; z < cuts.size(); z++) {
    Mat W = bern(n, cuts[z - 1], cuts[z], true);
    M.insert(M.end(), W.begin(), W.end());
  }
  return M;
}
// A is [prefix, input, stride]. Apply a rectangular map on the middle index.
Vec change(const Vec &A, size_t stride, const Mat &B) {
  assert(B.size() > 0 && stride > 0);
  size_t m = B[0].size(), b = B.size();
  assert(m && A.size() % (m * stride) == 0);
  Vec R(A.size() / m * b);
  for (size_t i = 0; i < b; i++)
    for (size_t k = 0; k < m; k++) {
      const Z &x = B[i][k];
      if (!x)
        continue;
      bool tiny = mpz_fits_ulong_p(x.get_mpz_t());
      unsigned long v = x.get_ui();
      for (size_t j = 0; j < A.size() / m / stride; j++) {
        const Z *u = A.data() + (j * m + k) * stride;
        Z *w = R.data() + (j * b + i) * stride;
        if (tiny) {
          for (size_t r = 0; r < stride; r++)
            if (u[r] != 0)
              mpz_addmul_ui(w[r].get_mpz_t(), u[r].get_mpz_t(), v);
        } else {
          for (size_t r = 0; r < stride; r++)
            if (u[r] != 0)
              mpz_addmul(w[r].get_mpz_t(), u[r].get_mpz_t(), x.get_mpz_t());
        }
      }
    }
  return R;
}
long long done = 0, retries = 0, negative = 0;
bool psd(const Z *p, int d) {
  static Z f[7][7];
  assert(1 <= d && d <= 7);
  done++;
  for (int i = 0; i < d; i++)
    for (int j = i; j < d; j++)
      f[i][j] = *p++;
  static Z prev, tmp;
  prev = 1;
  for (int i = 0; i < d; i++) {
    if (f[i][i] < 0)
      return false;
    if (!f[i][i]) {
      for (int j = i + 1; j < d; j++)
        if (f[i][j])
          return false;
      continue;
    }
    for (int j = i + 1; j < d; j++)
      for (int k = j; k < d; k++) {
        Z &x = f[j][k];
        if (!x && (!f[i][j] || !f[i][k]))
          continue;
        x *= f[i][i];
        mpz_submul(x.get_mpz_t(), f[i][j].get_mpz_t(), f[i][k].get_mpz_t());
        if (prev != 1)
          mpz_divexact(x.get_mpz_t(), x.get_mpz_t(), prev.get_mpz_t());
      }
    prev = f[i][i];
  }
  return true;
}
struct Entry {
  int i, t, v, s, V, j, r, k;
  Z w;
};
struct Proof {
  int mode, sup, L, R, d, cells, num, limit;
  int deg[4]; // t,v,s,V
  Q lo, hi;
  int qd, rhod, ld, rows;
  size_t stride;
  Vec table;
  int test_id = 0;
  bool spatial(const Z *p) {
    for (size_t i = 0; i < stride; i += cells)
      if (!psd(p + i, d))
        return false;
    return true;
  }
  bool verify(const Vec &v, int stage, int stage2 = 0) {
    assert(v.size() % stride == 0);
    for (size_t j = 0; j < v.size(); j += stride) {
      if (spatial(v.data() + j))
        continue;
      retries++;
      Vec t(v.begin() + j, v.begin() + j + stride);
      size_t st = cells;
      for (int i = 3; i >= 0; i--) {
        if (!deg[i])
          continue;
        Mat W = split(deg[i], i == 1 ? vector<Q>{0, Q(3, 5), Q(9, 10), 1}
                                     : vector<Q>{0, Q(1, 2), 1});
        t = change(t, st, W);
        st *= W.size();
      }
      assert(st == t.size());
      for (size_t i = 0; i < st; i += cells)
        if (!psd(t.data() + i, d)) {
          if (negative++ < 20)
            cerr << "bad " << mode << " " << sup << L << R << " context "
                 << test_id << " stage " << stage << " " << stage2 << " param "
                 << (j / stride) << " spatial " << (i / cells) << endl;
          return false;
        }
    }
    return true;
  }
  void init(vector<Entry> &terms, bool altL = false, bool altR = false,
            bool cut = false) {
    qd = 0;
    rhod = 0;
    ld = 0;
    fill(deg, deg + 4, 0);
    Q cap = 1 - lo;
    Q k = lo >= Q(1, 2) ? cap : Q(1) / (4 * lo);
    Q cross = cap / k;
    for (auto &e : terms) {
      qd = max(qd, e.i);
      rhod = max(rhod, e.j);
      ld = max(ld, e.r);
      deg[0] = max(deg[0], e.t);
      deg[1] = max(deg[1], e.v + (altL ? 0 : e.t));
      deg[2] = max(deg[2], e.s);
      deg[3] = max(deg[3], e.V + ((altR || sup) ? 0 : e.s));
    }
    assert(qd <= 15 && rhod <= 6 && ld <= 2);
    assert(sup || (!rhod && !ld));
    rows = (qd + 1) * (rhod + 1) * (ld + 1);
    stride = cells;
    for (int i : deg)
      stride *= i + 1;
    table = Vec(rows * stride);
    for (auto &e : terms) {
      size_t h = (e.r * (rhod + 1) + e.j) * (qd + 1) + e.i;
      h = h * (deg[0] + 1) + e.t;
      h = h * (deg[1] + 1) + e.v + (altL ? 0 : e.t);
      h = h * (deg[2] + 1) + e.s;
      h = h * (deg[3] + 1) + e.V + ((altR || sup) ? 0 : e.s);
      h = h * cells + e.k;
      assert(h < table.size());
      table[h] += e.w;
    }
    Q bottom[4] = {0, altL ? cross : Q(0), 0, altR ? cross : Q(0)};
    Q top[4] = {altL ? cap : k, cut && !altL ? cross : Q(1),
                sup    ? Q(cap / (2 - lo))
                : altR ? cap
                       : k,
                cut && !altR ? cross : Q(1)};
    size_t st = cells;
    for (int i = 3; i >= 0; i--) {
      if (!deg[i])
        continue;
      table = change(table, st, bern(deg[i], bottom[i], top[i]));
      st *= deg[i] + 1;
    }
    assert(st == stride);
  }

  bool finite(int ell) {
    // Exact rho=(1-q)q^(ell-1).
    int n = qd + ell * rhod;
    Mat b = bern(n, lo, hi);
    if (!ell)
      return verify(change(table, stride, b), 0);
    Mat m(n + 1, Vec((qd + 1) * (rhod + 1)));
    for (int j = 0; j <= rhod; j++)
      for (int i = 0; i <= qd; i++) {
        for (int k = 0; k <= j; k++) {
          Z c = choose(j, k) * (k % 2 ? -1 : 1);
          for (int h = 0; h <= n; h++)
            m[h][j * (qd + 1) + i] += c * b[h][i + j * (ell - 1) + k];
        }
      }
    Vec l(ld + 1);
    for (int r = 0; r <= ld; r++)
      l[r] = power(ell, r);
    Vec x = change(table, stride * (qd + 1) * (rhod + 1), {l});
    return verify(change(x, stride, m), ell);
  }
  bool suffix() {
    assert(limit > 0 && hi * limit <= limit - 1 &&
           hi * (limit + 1) * (limit + 1) <= limit * limit);
    // z=limit/ell; rho=y*alpha*z^2. After multiplication by z,
    // the monomials y^j z^(1+2j-r) run down from 1 in the loop order.
    Q alpha = (1 - hi) * pw(hi, limit - 1);
    Vec polys = change(table, stride, bern(qd, lo, hi));
    size_t len = stride * (qd + 1);
    Vec accum(len);
    for (int j = 0; j <= rhod; j++)
      for (int r = ld; r >= 0; r--) {
        const Z *start = polys.data() + (r * (rhod + 1) + j) * len;
        Z c = power(alpha.get_num(), j) * power(alpha.get_den(), rhod - j) *
              power(limit, r);
        bool nz = false;
        for (size_t i = 0; i < len; i++)
          if (start[i]) {
            nz = true;
            mpz_addmul(accum[i].get_mpz_t(), c.get_mpz_t(),
                       start[i].get_mpz_t());
          }
        if (!nz)
          continue;
        assert(1 + 2 * j >= r);
        if (!verify(accum, -(j + 1), r))
          return false;
      }
    return true;
  }
  bool test(vector<Entry> &terms, int splits) {
    bool ok = true;
    for (int dl = 0; dl <= (splits && L); dl++)
      for (int dr = 0; dr <= (splits && R && !sup); dr++) {
        init(terms, dl, dr, splits);
        if (!sup) {
          if (!finite(0))
            ok = false;
        } else {
          if (!suffix())
            ok = false;
          for (int ell = 1; ell < limit; ell++)
            if (!finite(ell))
              ok = false;
        }
      }
    return ok;
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int cases = 0;
  while (true) {
    Proof x;
    string a, b;
    if (!(cin >> x.mode))
      break;
    cin >> x.sup >> x.L >> x.R >> a >> b >> x.num;
    assert(cin && x.num == 5 + (x.sup && !x.R));
    x.lo = decimal(a);
    x.hi = decimal(b);
    assert(x.lo >= Q(1, 4) && x.lo < x.hi && x.hi <= Q(3, 4));
    x.limit = argc >= 2 ? stoi(argv[1]) : 12;
    x.d = 1 + x.L * (3 - x.mode) + x.R * (x.sup ? 1 : 3 - x.mode);
    x.cells = x.d * (x.d + 1) / 2;
    bool good = true;
    for (int i = 0; i < x.num; i++) {
      int n;
      cin >> n;
      assert(cin && n > 0 && n < 2000000);
      vector<Entry> entries(n);
      for (auto &e : entries) {
        cin >> e.i >> e.t >> e.v >> e.s >> e.V >> e.j >> e.r >> e.k >> e.w;
        assert(cin && e.k >= 0 && e.k < x.cells);
      }
      x.test_id = i;
      if (!x.test(entries, argc >= 3 ? stoi(argv[2]) : 0))
        good = false;
    }
    cases++;
    cout << a << " " << b << " " << x.mode << " " << x.sup << x.L << x.R << " "
         << (good ? "ok" : "fail") << " tested " << done << " retries "
         << retries << " faults " << negative << " sec "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  assert(cin.eof() && cases > 0);
  return negative ? 1 : 0;
}
