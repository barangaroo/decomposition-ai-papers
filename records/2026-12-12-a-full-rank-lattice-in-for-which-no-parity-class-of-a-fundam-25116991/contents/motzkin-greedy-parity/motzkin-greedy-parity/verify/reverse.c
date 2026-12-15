#include <stdint.h>
#include <stdio.h>
// Independent enumeration in the original coordinates, output in K coordinates.
typedef struct {
  uint64_t a[4];
} Set;
Set adj[216];
#define add(s, i) ((s).a[(i) >> 6] |= 1ULL << ((i) % 64))
#define removebit(s, i) ((s).a[(i) >> 6] &= ~(1ULL << ((i) % 64)))
#define each(i, s)                                                             \
  for (int r_##i = 3; r_##i >= 0; r_##i--)                                     \
    for (uint64_t w_##i = (s).a[r_##i]; w_##i; w_##i &= w_##i - 1)             \
      for (int i = r_##i * 64 + __builtin_ctzll(w_##i); i >= 0; i = -1)
int trans(int v) {
  int y = v / 24 % 3, z = v / 72;
  return (v % 24 + 3 * y + 4 * z) % 24 + 24 * y + 72 * z;
}
int card(Set v) {
  int c = 0;
  for (int i = 0; i < 4; i++)
    c += __builtin_popcountll(v.a[i]);
  return c;
}
Set diff(Set v, Set w) {
  for (int i = 0; i < 4; i++)
    v.a[i] &= ~w.a[i];
  return v;
}
Set cap(Set v, Set w) {
  for (int i = 0; i < 4; i++)
    v.a[i] &= w.a[i];
  return v;
}
int n85;
void rec(Set v, Set t, int left) {
  int u = card(v);
  if (u < left)
    return;
  if (left == 0) {
    n85++;
    each(j, t) printf("%d ", trans(j));
    puts("");
    return;
  }
  // bound by disjoint edges in original-coordinate order
  Set q = v;
  each(i, v) {
    if ((q.a[i >> 6] >> (i % 64)) & 1) {
      Set b = cap(adj[i], q);
      removebit(q, i);
      int j = -1;
      for (int a = 0; a < 4; a++)
        if (b.a[a]) {
          j = 64 * a + __builtin_ctzll(b.a[a]);
          break;
        }
      if (j >= 0) {
        removebit(q, j);
        if (--u < left)
          return;
      }
    }
  }
  int d = -1, w = -1;
  each(i, v) {
    int a = card(cap(v, adj[i]));
    if (a > d) {
      d = a;
      w = i;
    }
  }
  removebit(v, w);
  add(t, w);
  rec(diff(v, adj[w]), t, left - 1);
  removebit(t, w);
  rec(v, t, left);
}
int main() {
  Set v = {0}, t = {0};
  for (int i = 0; i < 216; i++) {
    int x = i % 24, y = i / 24 % 3, z = i / 72;
    int next[3] = {(x + 1) % 24 + 24 * y + 72 * z,
                   (x + (y == 2 ? 9 : 0)) % 24 + 24 * ((y + 1) % 3) + 72 * z,
                   (x + (z == 2 ? 12 : 0)) % 24 + 24 * y + 72 * ((z + 1) % 3)};
    for (int k = 0; k < 3; k++) {
      int j = next[k];
      add(adj[i], j);
      add(adj[j], i);
    }
    if (i)
      add(v, i);
  }
  add(t, 0);
  rec(diff(v, adj[0]), t, 84);
  fprintf(stderr, "rooted sets: %d\n", n85);
}
