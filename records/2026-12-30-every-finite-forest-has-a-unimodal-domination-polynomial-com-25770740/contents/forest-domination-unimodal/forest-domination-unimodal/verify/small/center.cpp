/* Enumerate by the middle of a longest path. Inclusion-exclusion over the
   undominated vertices, evaluated at x = 2^64 with no coefficient carry. */
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>

using Integer = mpz_class;
constexpr int MAX = 24;
static_assert(GMP_NUMB_BITS == 64);
const Integer base = Integer(1) << 64;
struct Data {
  Integer d;  // inclusion-exclusion sum
  Integer e;  // sum restricted to root outside the marked set
  Integer f;  // sum given a marked parent
};
std::vector<Data> pool[MAX][MAX+1];
long counts[MAX+1];
Integer totals[MAX+1];
int limit = MAX;
bool mutate = false;
uint64_t weak = 0, flat = 0;

void inspect(int n, const Integer &value) {
  assert(value > 0 && mpz_size(value.get_mpz_t()) == size_t(n + 1));
  uint64_t p[MAX+1];
  for (int i = 0; i <= n; ++i)
    p[i] = mpz_getlimbn(value.get_mpz_t(), i);
  if (mutate && n == 4) p[2] = 0;
  assert(p[0] == 0 && p[n] == 1);
  auto top = std::max_element(p, p+n+1);
  assert(std::is_sorted(p, top+1));
  assert(std::is_sorted(top, p+n+1, std::greater<uint64_t>()));
  for (int k = n-1; k > 0; --k)
    assert(static_cast<unsigned __int128>(p[k+1])*p[k-1] <= static_cast<unsigned __int128>(p[k])*p[k]);
  for (int j = 1; j < n; ++j)
    if (p[j] != 0 && p[j]*p[j] == p[j+1]*p[j-1]) {
      ++weak;
      flat += p[j] == p[j+1];
    }
  ++counts[n];
  totals[n] += value;
}

// The first subtree has height h. Select all further subtrees in
// nonincreasing lexicographic order of (height, order, index).
void finish(int h, int n, int last, int size, int id, bool tied,
            const Integer &d, const Integer &e, const Integer &f) {
  const int budget = limit - (h + 1) - 1;
  if (tied || n <= budget) {
    Integer out = d + (e << 64);
    Integer ans = out - f;
    if (tied) inspect(n, ans);
    if (n <= budget) pool[h+1][n].push_back({ans, out, d-f});
  }
  if (n == limit) return;
  for (int k = last; k >= 0; --k) {
    bool both = tied || k == h;
    int maxsize = (both ? limit : budget) - n;
    if (k == last) maxsize = std::min(maxsize, size);
    for (int m = k+1; m <= maxsize; ++m) {
      const auto &group = pool[k][m];
      int u = int(group.size());
      if (k == last && m == size) u = id+1;
      for (int j = 0; j < u; ++j) {
        const Data &v = group[j];
        finish(h, n+m, k, m, j, both, d*v.d, e*v.e, f*v.f);
      }
    }
  }
}

void edge(int h, int m, int idx, const Data &a) {
  for (int s = h+1; s <= std::min(limit-m, m); ++s) {
    const auto &group = pool[h][s];
    int end = (s == m) ? idx+1 : int(group.size());
    for (int i = 0; i < end; ++i) {
      const Data &b = group[i];
      Integer u = a.d - a.e, v = b.d - b.e;
      // The four choices for membership of the two roots in the marked set.
      inspect(m+s, a.e*b.e + u*(b.f-v) + (a.f-u)*v + u*v);
    }
  }
}

int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "--base") limit = 10;
  if (argc == 2 && std::string(argv[1]) == "--mutate") mutate = true;
  pool[0][1].push_back({base, base+1, 0});
  inspect(1, base);
  for (int h = 0; 2*h+2 <= limit; ++h)
    for (int n = h+1; n <= limit-h-1; ++n) {
      const auto &group = pool[h][n];
      for (int i = 0; i < int(group.size()); ++i) {
        const Data &a = group[i];
        edge(h, n, i, a);
        finish(h, n+1, h, n, i, false, a.d, a.e, a.f);
      }
    }
  for (int n = 1; n <= limit; ++n) {
    assert(counts[n] > 0 && counts[n] < (1L << 30));
    std::cout << n << " " << counts[n];
    for (int i = 0; i <= n; ++i)
      std::cout << " " << mpz_getlimbn(totals[n].get_mpz_t(), i);
    std::cout << std::endl;
  }
  std::cerr << weak << " positive ties in log-concavity, " << flat << " flat triples" << std::endl;
  assert(weak == 0 && flat == 0);
}
