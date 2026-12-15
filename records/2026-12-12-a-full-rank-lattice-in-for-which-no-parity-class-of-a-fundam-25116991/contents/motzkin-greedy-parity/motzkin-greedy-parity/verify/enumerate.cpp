// List every independent 85-set through vertex 0. Use X + 24Y + 72Z labels.
#include <cstdint>
#include <cstdio>
#include <initializer_list>
struct Mask {
  uint64_t w[4] = {};
  Mask operator&(const Mask &b) const {
    Mask c;
    for (int i = 0; i < 4; i++)
      c.w[i] = w[i] & b.w[i];
    return c;
  }
  Mask without(const Mask &b) const {
    Mask c;
    for (int i = 0; i < 4; i++)
      c.w[i] = w[i] & ~b.w[i];
    return c;
  }
  int count() const {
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
Mask adj[216];
void collect(Mask p, int need, Mask keep) {
  if (!need) {
    for (int i; (i = keep.first()) >= 0; keep.del(i))
      printf("%d ", i);
    puts("");
    return;
  }
  int upper = p.count();
  if (upper < need)
    return;
  Mask q = p;
  for (int i; (i = q.first()) >= 0;) {
    q.del(i);
    int j = (adj[i] & q).first();
    if (j >= 0) {
      if (--upper < need)
        return;
      q.del(j);
    }
  }
  int degree = -1, split = -1;
  q = p;
  for (int i; (i = q.first()) >= 0; q.del(i)) {
    int d = (adj[i] & p).count();
    if (d > degree) {
      degree = d;
      split = i;
    }
  }
  p.del(split);
  collect(p, need, keep);
  keep.add(split);
  collect(p.without(adj[split]), need - 1, keep);
}
int id(int x, int y, int z) { return x % 24 + 24 * (y % 3) + 72 * (z % 3); }
int main() {
  Mask rest, start;
  for (int x = 0; x < 24; x++)
    for (int y = 0; y < 3; y++)
      for (int z = 0; z < 3; z++) {
        int i = id(x, y, z);
        rest.add(i);
        for (int j :
             {id(x + 1, y, z), id(x + 3, y + 1, z), id(x + 4, y, z + 1)}) {
          adj[i].add(j);
          adj[j].add(i);
        }
      }
  start.add(0);
  rest.del(0);
  collect(rest.without(adj[0]), 84, start);
}
