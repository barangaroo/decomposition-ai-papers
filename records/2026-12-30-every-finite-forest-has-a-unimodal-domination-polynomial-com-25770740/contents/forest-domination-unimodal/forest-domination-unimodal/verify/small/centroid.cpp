/* Independent enumeration by sizes at the centroid. All products are
   ordinary convolutions of polynomials with nonnegative integer coefficients. */
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
constexpr int N = 24;
using Poly = array<unsigned, N+1>;
static_assert(sizeof(unsigned) >= 4);
struct Branch { Poly R, P, C; };
vector<Branch> rooted[N/2+1];
uint64_t count_by_size[N+1], total[N+1][N+1];
bool mutate = false;
uint64_t weak = 0, flat = 0;

void test(int n, Poly p) {
  if (mutate && n == 3) p[2] = 0;
  assert(p[0] == 0 && p[n] == 1);
  if (n >= 2) assert(p[n-1] == unsigned(n));
  bool decreasing = false;
  ++count_by_size[n];
  for (int i = 1; i <= n; ++i) {
    if (decreasing) assert(p[i] <= p[i-1]);
    if (i < n) assert(uint64_t(p[i])*p[i] >= uint64_t(p[i-1])*p[i+1]);
    if (p[i] < p[i-1]) decreasing = true;
    if (i < n && p[i] && uint64_t(p[i])*p[i] == uint64_t(p[i-1])*p[i+1]) {
      ++weak;
      if (p[i] == p[i-1]) ++flat;
    }
    total[n][i] += p[i];
  }
}

// For a forest, the slots are the three independent products of tree slots.
Branch product(const Branch &f, int a, const Branch &g, int b) {
  Branch t{};
  for (int i = 0; i <= a; ++i)
    for (int j = 0; j <= b; ++j) {
      t.R[i+j] += f.R[i]*g.R[j];
      t.P[i+j] += f.P[i]*g.P[j];
      t.C[i+j] += f.C[i]*g.C[j];
    }
  return t;
}

Branch parent(const Branch &f, int n) {
  Branch t{};
  for (int i = 0; i <= n; ++i) {
    unsigned chosen = i ? f.R[i-1] : 0;
    assert(f.P[i] >= f.C[i]);
    t.R[i] = chosen + f.P[i];
    t.C[i] = f.P[i] - f.C[i];
    t.P[i] = chosen + t.C[i];
  }
  return t;
}

void lists(const Branch &f, int n, int rem, int bound, int index, bool save) {
  if (rem == 0) {
    Branch t = parent(f, n);
    if (save) rooted[n].push_back(t);
    else test(n, t.P);
    return;
  }
  int used = n - rem - 1;
  for (int s = min(rem, bound); s > 0; --s) {
    const auto &pool = rooted[s];
    int high = int(pool.size()) - 1;
    if (s == bound) high = min(index, high);
    for (int i = high; i >= 0; --i) {
      Branch g = product(f, used, pool[i], s);
      lists(g, n, rem-s, s, i, save);
    }
  }
}

void pairs(int m) {
  const auto &pool = rooted[m];
  for (int u = 0; u < int(pool.size()); ++u)
    for (int v = 0; v <= u; ++v) {
      const Branch &f = pool[u], &g = pool[v];
      Poly out{};
      for (int i = 0; i <= m; ++i)
        for (int j = 0; j <= m; ++j)
          out[i+j] += f.P[i]*g.P[j]
                      + (f.R[i]-f.P[i])*(g.P[j]-g.C[j])
                      + (g.R[j]-g.P[j])*(f.P[i]-f.C[i]);
      test(2*m, out);
    }
}

int main(int argc, char **argv) {
  int limit = N;
  if (argc == 2 && string(argv[1]) == "--base") limit = 10;
  if (argc == 2 && string(argv[1]) == "--mutate") mutate = true;
  Branch unit{};
  unit.R[0] = unit.P[0] = unit.C[0] = 1;
  for (int s = 1; s <= limit/2; ++s)
    lists(unit, s, s-1, s-1, 1000000000, true);
  for (int n = 1; n <= limit; ++n) {
    lists(unit, n, n-1, (n-1)/2, 1000000000, false);
    if (n % 2 == 0) pairs(n/2);
    cout << n << " " << count_by_size[n];
    for (int i = 0; i <= n; ++i) cout << " " << total[n][i];
    cout << endl;
  }
  cerr << weak << " positive ties in log-concavity, " << flat << " flat triples" << endl;
  assert(weak == 0 && flat == 0);
}
