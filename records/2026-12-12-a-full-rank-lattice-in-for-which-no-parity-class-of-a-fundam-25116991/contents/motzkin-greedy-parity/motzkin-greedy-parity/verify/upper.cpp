#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct B {
  uint64_t w[4] = {};
  B operator^(const B &b) const {
    B c;
    for (int i = 0; i < 4; i++)
      c.w[i] = w[i] ^ b.w[i];
    return c;
  }
  B operator&(const B &b) const {
    B c;
    for (int i = 0; i < 4; i++)
      c.w[i] = w[i] & b.w[i];
    return c;
  }
  int size() const {
    int n = 0;
    for (auto x : w)
      n += __builtin_popcountll(x);
    return n;
  }
  int first() const {
    for (int i = 0; i < 4; i++)
      if (w[i])
        return i * 64 + __builtin_ctzll(w[i]);
    return -1;
  }
  void add(int v) { w[v / 64] |= 1ULL << (v % 64); }
  void del(int v) { w[v / 64] &= ~(1ULL << (v % 64)); }
};
B adj[216], all, par;
int idx(int x, int y, int z) { return (x % 24) + 24 * (y % 3) + 72 * (z % 3); }
struct R {
  int a, b, c, t;
  B w;
};
vector<R> rows[8];
long long ct[4];
bool possible(B p, int need) {
  if (need <= 0)
    return true;
  int upper = p.size();
  if (upper < need)
    return false;
  B q = p;
  int split = -1;
  for (int i; (i = q.first()) >= 0;) {
    q.del(i);
    int j = (adj[i] & q).first();
    if (j >= 0) {
      if (--upper < need)
        return false;
      q.del(j);
      split = i;
    }
  }
  if (split < 0)
    return true;
  // Split on a maximum-degree vertex, after bounding by disjoint edges.
  int degree = 0;
  q = p;
  for (int i; (i = q.first()) >= 0;) {
    q.del(i);
    int d = (adj[i] & p).size();
    if (d > degree) {
      degree = d;
      split = i;
    }
  }
  if (degree <= 1)
    return true;
  p.del(split);
  return possible(p ^ (p & adj[split]), need - 1) || possible(p, need);
}
void test(int l, B p) {
  ct[l]++;
  if (possible(p, 85) || possible(all ^ p, 85)) {
    fprintf(stderr, "Parity upper check failed at %d %lld\n", l, ct[l]);
    std::exit(1);
  }
}
int main() {
  for (int x = 0; x < 24; x++)
    for (int y = 0; y < 3; y++)
      for (int z = 0; z < 3; z++) {
        int i = idx(x, y, z);
        all.add(i);
        if ((x + z) % 2)
          par.add(i);
        for (auto j :
             {idx(x + 1, y, z), idx(x + 3, y + 1, z), idx(x + 4, y, z + 1)}) {
          adj[i].add(j);
          adj[j].add(i);
        }
      }
  for (int a = 0; a < 48; a++)
    for (int b = 0; b < 6; b++)
      for (int c = 0; c < 6; c++) {
        int t = 4 * (a % 2) + 2 * (b % 2) + c % 2;
        if (!t || !(a % 3 || b % 3 || c % 3))
          continue;
        R r{a, b, c, t, {}};
        for (int x = 0; x < 24; x++)
          for (int y = 0; y < 3; y++)
            for (int z = 0; z < 3; z++)
              if ((a * x + 8 * b * y + 8 * c * z) % 48 >= 24)
                r.w.add(idx(x, y, z));
        rows[t].push_back(r);
      }
  for (auto a : rows[1])
    test(1, par ^ a.w);
  for (int i = 2; i < 8; i += 2)
    for (auto a : rows[i])
      for (auto b : rows[i + 1])
        if ((a.a * b.b - a.b * b.a) % 3 || (a.b * b.c - a.c * b.b) % 3 ||
            (a.c * b.a - a.a * b.c) % 3)
          test(2, par ^ a.w ^ b.w);
  for (int i = 2; i < 8; i++)
    for (int j = i + 1; j < 8; j++) {
      int k = i ^ j ^ 1;
      if (k <= j)
        continue;
      for (auto a : rows[i])
        for (auto b : rows[j])
          for (auto c : rows[k]) {
            int det = a.a * (b.b * c.c - b.c * c.b) -
                      a.b * (b.a * c.c - b.c * c.a) +
                      a.c * (b.a * c.b - b.b * c.a);
            if (det % 3)
              test(3, par ^ a.w ^ b.w ^ c.w);
          }
    }
  if (ct[1] != 208 || ct[2] != 119808 || ct[3] != 23003136)
    return 2;
  printf("Upper 84 on both classes for %lld row sets\n", ct[1] + ct[2] + ct[3]);
  // An unrestricted set can be translated to contain vertex zero.
  B rest = all;
  rest.del(0);
  if (possible(rest ^ adj[0], 86))
    return 3;
  puts("Unrestricted upper 86");
}
