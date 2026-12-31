/* An independent Bernstein test. Uses power shifts, Pascal additions and
   recursive bisection. Data supplied by second.py. */
#ifdef NDEBUG
#error Do not disable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Big = mpz_class;
using Rat = mpq_class;
using Row = vector<Big>;
using Shape = array<int, 4>;
Big bin(int n, int k) {
  Big r;
  mpz_bin_uiui(r.get_mpz_t(), n, k);
  return r;
}
Big raise(Big t, int e) {
  Big r = 1;
  for (int i = 0; i < e; i++)
    r *= t;
  return r;
}
Rat power(Rat t, int e) {
  Rat r = 1;
  for (int i = 0; i < e; i++)
    r *= t;
  return r;
}
// A power basis row on [lo,hi]. Shift the indeterminate to lo,
// stretch by (hi-lo), then accumulate the binomial transform by Pascal.
struct Axis {
  int n;
  Big base;
  Row prep, post;
  Axis(int N, Rat lo, Rat hi, bool normalize) : n(N), prep(n + 1), post(n + 1) {
    assert(0 <= lo && lo < hi && hi <= 1);
    Big D = lcm(lo.get_den(), hi.get_den());
    base = lo.get_num() * (D / lo.get_den());
    Big width = hi.get_num() * (D / hi.get_den()) - base;
    Big C = 1;
    if (normalize)
      for (int i = 1; i < n; i++)
        C = lcm(C, bin(n, i));
    for (int i = 0; i <= n; i++) {
      prep[i] = raise(D, n - i);
      post[i] = normalize ? Big(C / bin(n, i)) : Big(1);
    }
    // Store scaling for powers after the substitution.
    for (int i = 0; i <= n; i++)
      stretch.push_back(raise(width, i));
  }
  Row stretch;
  void apply(Big *p, size_t stride = 1) const {
    bool any = false;
    for (int i = 0; i <= n; i++) {
      Big &v = p[i * stride];
      if (v) {
        any = true;
        v *= prep[i];
      }
    }
    if (!any)
      return;
    if (base)
      for (int k = 0; k < n; k++)
        for (int i = n; i > k; i--)
          p[(i - 1) * stride] += base * p[i * stride];
    for (int i = 1; i <= n; i++)
      p[i * stride] *= stretch[i];
    for (int h = n; h > 0; --h)
      for (int i = 1; i <= h; i++)
        p[i * stride] += p[(i - 1) * stride];
    for (int i = 0; i <= n; i++)
      p[i * stride] *= post[i];
  }
};
long long calls = 0, exact = 0, splits = 0;
// Positive definite test on nonzero rows using a conservative integer
// Schur complement. On each truncation, subtract d from the diagonal to
// majorize the entrywise errors of magnitude <=1 in quadratic form.
// If inconclusive, recompute by exact rational elimination.
using W = __int128;
constexpr long CAP = 1L << 58;
bool coarse(Big const *m, int d, int bits) {
  long q[7][7] = {};
  static Big tmp;
  for (int i = 0; i < d; i++)
    for (int j = 0; j <= i; j++) {
      const Big &a = m[i * (i + 1) / 2 + j];
      if (!a)
        continue;
      if (bits > 57)
        mpz_tdiv_q_2exp(tmp.get_mpz_t(), a.get_mpz_t(), bits - 57);
      else
        mpz_mul_2exp(tmp.get_mpz_t(), a.get_mpz_t(), 57 - bits);
      q[i][j] = tmp.get_si();
      if (i == j)
        q[i][j] -= d;
    }
  for (int i = d - 1; i >= 0; i--) {
    if (!q[i][i])
      return false;
    if (q[i][i] < 0)
      return false;
    for (int j = 0; j < i; j++)
      for (int k = 0; k <= j; k++) {
        W a = (W)q[j][k] - (W)q[i][j] * q[i][k] / q[i][i] - (k == j ? d : 0);
        if (a < -CAP || a > CAP)
          return false;
        q[j][k] = long(a);
      }
  }
  return true;
}
bool positive(Big const *m, int d) {
  calls++;
  static Big packed[28];
  int live[7], n = 0, bits = 0;
  auto at = [&](int i, int j) -> const Big & {
    if (j > i)
      swap(i, j);
    return m[i * (i + 1) / 2 + j];
  };
  for (int i = 0; i < d; i++) {
    if (at(i, i) < 0)
      return false;
    if (at(i, i))
      live[n++] = i;
    else
      for (int j = 0; j < d; j++)
        if (at(i, j))
          return false;
  }
  if (n <= 1)
    return true;
  for (int i = 0, k = 0; i < n; i++)
    for (int j = 0; j <= i; j++, k++) {
      packed[k] = at(live[i], live[j]);
      bits = max(bits, int(mpz_sizeinbase(packed[k].get_mpz_t(), 2)));
    }
  if (coarse(packed, n, bits))
    return true;
  exact++;
  Rat a[7][7];
  for (int i = 0; i < n; i++)
    for (int j = 0; j <= i; j++)
      a[i][j] = at(live[i], live[j]);
  for (int i = n - 1; i >= 0; i--) {
    if (a[i][i] < 0)
      return false;
    if (!a[i][i]) {
      for (int k = 0; k < i; k++)
        if (a[i][k])
          return false;
    } else
      for (int j = 0; j < i; j++) {
        Rat f = a[i][j] / a[i][i];
        for (int k = 0; k <= j; k++)
          a[j][k] -= f * a[i][k];
      }
  }
  return true;
}
struct Checker {
  int d, cell;
  Rat l, r;
  Shape degree; // v,t,V,s
  size_t sz;
  int qmax, jmax, hmax;
  int slot(int i, int j, int h) const { return (j * 3 + h) * (qmax + 1) + i; }
  // Subdivide a control net on a single parameter slice by de Casteljau.
  bool certify(const Big *p, int depth = 0) {
    bool ok = true;
    for (size_t pos = 0; pos < sz; pos += cell)
      if (!positive(p + pos, d)) {
        ok = false;
        break;
      }
    if (ok)
      return true;
    if (depth >= 15)
      return false;
    splits++;
    int i = depth % 4;
    while (!degree[i]) {
      if (all_of(degree.begin(), degree.end(), [](int n) { return !n; }))
        return false;
      i = (i + 1) % 4;
    }
    size_t stride = cell;
    for (int k = 0; k < i; k++)
      stride *= degree[k] + 1;
    int n = degree[i];
    Row a(sz), b(sz), v(n + 1);
    for (size_t off = 0; off < sz; off += stride * (n + 1))
      for (size_t j = off; j < off + stride; j++) {
        for (int t = 0; t <= n; t++)
          v[t] = p[j + t * stride];
        for (int t = n; t >= 0; t--) {
          a[j + (n - t) * stride] = v[0] << t;
          b[j + t * stride] = v[t] << t;
          for (int s = 0; s < t; s++)
            v[s] += v[s + 1];
        }
      }
    return certify(a.data(), depth + 1) && certify(b.data(), depth + 1);
  }
  struct Term {
    int i, j, h;
    Shape x;
    int diag;
    Big v;
  };
  Row grid;
  void prepare(const vector<Term> &terms, bool support, int leftType,
               int rightType) {
    // Types: 0 unrestricted product, 1 cap sloped, 2 cap flat.
    Rat a = 1 - l;
    Rat slope = l < Rat(1, 2) ? Rat(1 / (4 * l)) : a;
    Rat cut = a / slope;
    array<Rat, 4> start{leftType == 2 ? cut : Rat(0), 0,
                        rightType == 2 ? cut : Rat(0), 0};
    array<Rat, 4> end{leftType == 1 ? cut : Rat(1), leftType == 2 ? a : slope,
                      rightType == 1 ? cut : Rat(1),
                      support          ? Rat(a / (1 + a))
                      : rightType == 2 ? a
                                       : slope};
    auto exponents = [&](Shape e) {
      if (leftType != 2)
        e[0] += e[1];
      if (!support && rightType != 2)
        e[2] += e[3];
      return e;
    };
    qmax = jmax = hmax = 0;
    degree.fill(0);
    for (const auto &u : terms) {
      auto e = exponents(u.x);
      for (int i = 0; i < 4; i++)
        degree[i] = max(degree[i], e[i]);
      qmax = max(qmax, u.i);
      jmax = max(jmax, u.j);
      hmax = max(hmax, u.h);
    }
    assert(hmax <= 2 && jmax <= 6 && qmax <= 12);
    sz = cell;
    for (auto n : degree)
      sz *= n + 1;
    grid = Row(sz * (slot(qmax, jmax, hmax) + 1));
    for (const auto &u : terms) {
      auto e = exponents(u.x);
      size_t idx = slot(u.i, u.j, u.h);
      for (int i = 3; i >= 0; i--)
        idx = idx * (degree[i] + 1) + e[i];
      grid.at(idx * cell + u.diag) += u.v;
    }
    size_t stride = cell;
    for (int i = 0; i < 4; i++) {
      Axis axis(degree[i], start[i], end[i], true);
      size_t next = stride * (degree[i] + 1);
      if (degree[i])
        for (size_t j = 0; j < grid.size(); j += next)
          for (size_t k = j; k < j + stride; k++)
            axis.apply(&grid[k], stride);
      stride = next;
    }
    assert(stride == sz);
  }
  void add(Row &dest, const Big *source, const Big &factor) {
    if (!factor)
      return;
    for (size_t k = 0; k < sz; k++)
      if (source[k])
        mpz_addmul(dest[k].get_mpz_t(), factor.get_mpz_t(),
                   source[k].get_mpz_t());
  }
  void ordinary() {
    assert(jmax == 0 && hmax == 0);
    Axis q(qmax, l, r, false);
    for (size_t i = 0; i < sz; i++)
      q.apply(&grid[i], sz);
    for (int i = 0; i <= qmax; i++)
      assert(certify(&grid[i * sz]));
  }
  void leaves(int el) {
    // The monomials q^i rho^j map to q^(i+(el-1)j) (1-q)^j.
    int n = qmax + el * jmax;
    Axis q(n, l, r, false);
    vector<Row> weights;
    vector<Row> evaluated;
    for (int i = 0; i <= qmax; i++)
      for (int j = 0; j <= jmax; j++) {
        Row data(sz);
        for (int h = 0; h <= hmax; h++)
          add(data, &grid[sz * slot(i, j, h)], raise(el, h));
        if (none_of(data.begin(), data.end(),
                    [](const Big &x) { return x != 0; }))
          continue;
        Row poly(n + 1);
        poly[i + (el - 1) * j] = 1;
        for (int k = 0; k < j; k++)
          for (int s = n; s > 0; s--)
            poly[s] -= poly[s - 1];
        q.apply(poly.data());
        weights.push_back(std::move(poly));
        evaluated.push_back(std::move(data));
      }
    for (int k = 0; k <= n; k++) {
      Row slice(sz);
      for (size_t i = 0; i < weights.size(); i++)
        add(slice, evaluated[i].data(), weights[i][k]);
      assert(certify(slice.data()));
    }
  }
  void tail(int L) {
    assert(rat_limit(L));
    Rat cap = (1 - r) * power(r, L - 1);
    Axis q(qmax, l, r, false);
    for (size_t j = 0; j < grid.size(); j += sz * (qmax + 1))
      for (size_t p = j; p < j + sz; p++)
        q.apply(&grid[p], sz);
    for (int i = 0; i <= qmax; i++) {
      Row cumul(sz);
      for (int j = 0; j <= jmax; j++)
        for (int h = hmax; h >= 0; --h) {
          Big w = raise(cap.get_num(), j) * raise(cap.get_den(), jmax - j) *
                  raise(L, h);
          const Big *z = &grid[slot(i, j, h) * sz];
          if (none_of(z, z + sz, [](const Big &x) { return x != 0; }))
            continue;
          assert(1 + 2 * j >= h);
          add(cumul, z, w);
          assert(certify(cumul.data()));
        }
    }
  }
  bool rat_limit(int L) {
    Rat f = Rat(L, L + 1);
    return L > 0 && r <= Rat(L - 1, L) && r <= f * f;
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  int a, b, cap, cut;
  cin >> a >> b >> cap >> cut;
  assert(cin && a >= 250 && a < b && b <= 750 && cap > 0 &&
         (cut == 1 || cut == 0));
  Checker c;
  c.l = Rat(a) / 1000;
  c.r = Rat(b) / 1000;
  for (int scenario = 0; scenario < 6; scenario++) {
    int L, R, isLeaf, contexts;
    cin >> isLeaf >> L >> R >> c.d >> contexts;
    assert(cin && 0 < c.d && c.d <= 7 && contexts == 5 + (isLeaf && !R));
    c.cell = c.d * (c.d + 1) / 2;
    for (int test = 0; test < contexts; test++) {
      int nt;
      cin >> nt;
      assert(cin && nt > 0);
      vector<Checker::Term> data(nt);
      for (auto &v : data) {
        int x, y;
        cin >> v.v >> x >> y >> v.h >> v.j >> v.i;
        for (int &k : v.x)
          cin >> k;
        assert(cin && 0 <= x && x <= y && y < c.d);
        v.diag = y * (y + 1) / 2 + x;
        if (x == y)
          v.v *= 2;
      }
      int ls = cut && L, rs = cut && R && !isLeaf;
      for (int x = ls; x <= 2 * ls; x++)
        for (int y = rs; y <= 2 * rs; y++) {
          c.prepare(data, isLeaf, x, y);
          if (!isLeaf)
            c.ordinary();
          else {
            for (int j = 1; j < cap; j++)
              c.leaves(j);
            c.tail(cap);
          }
        }
    }
    cout << scenario << " " << calls << " " << exact << " " << splits << endl;
  }
  string s;
  assert(!(cin >> s) && cin.eof());
}
