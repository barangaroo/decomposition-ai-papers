// Independent enumeration in the original coordinates. Link the lab MIS
// routine.
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
extern "C" int mis(int, const uint64_t *, int, int, int, long long,
                   unsigned char *);
using Mask = bitset<216>;
using Row = array<int, 3>;
struct Family {
  Row r;
  array<Mask, 8> masks;
};
vector<Family> families;
bool edge[216][216];
vector<pair<int, Mask>> batches;
long long counts[4], fallback;

void graph() {
  // x,y,z in [0,24) x [0,3) x [0,3), y wraps by +9, z by +12.
  map<int, Mask> grouped;
  for (int i = 0; i < 216; i++) {
    int x = i % 24, y = i / 24 % 3, z = i / 72;
    for (int j : {(x + 1) % 24 + 24 * y + 72 * z,
                  (x + (y == 2 ? 9 : 0)) % 24 + 24 * ((y + 1) % 3) + 72 * z,
                  (x + (z == 2 ? 12 : 0)) % 24 + 24 * y + 72 * ((z + 1) % 3)}) {
      edge[i][j] = edge[j][i] = true;
      grouped[abs(i - j)].set(min(i, j));
    }
  }
  for (auto x : grouped)
    batches.push_back(x);
}

int exact(Mask m, bool full) {
  vector<int> ids;
  for (int i = 0; i < 216; i++)
    if (m[i])
      ids.push_back(i);
  uint64_t adj[216][4] = {};
  unsigned char witness[216];
  for (unsigned i = 0; i < ids.size(); i++)
    for (unsigned j = 0; j < ids.size(); j++)
      if (edge[ids[i]][ids[j]])
        adj[i][j / 64] |= 1ULL << (j % 64);
  // With lower=0 and target=n this computes the exact maximum.
  return mis(ids.size(), &adj[0][0], full, ids.size(), 0, 0, witness);
}

void bound(Mask m) {
  Mask original = m;
  int left = m.count();
  for (auto &batch : batches) {
    if (left < 85)
      return;
    int d = batch.first;
    Mask matched = m & (m >> d) & batch.second;
    // Drop every edge with another chosen start immediately before it.
    matched &= ~(matched << d);
    m &= ~(matched | (matched << d));
    left -= matched.count();
  }
  // All removed edges were disjoint. Keep at most one vertex per edge.
  if (left >= 85) {
    ++fallback;
    if (exact(original, false) >= 85)
      exit(2);
  }
}
void check(Mask start, int length) {
  ++counts[length];
  bound(start);
  bound(~start);
}
int main() {
  graph();
  Mask parity;
  for (int id = 0; id < 216; id++)
    parity[id] = (id % 24 + id / 24 % 3 + id / 72) % 2;
  for (int a = 0; a < 6; a++)
    for (int b = 0; b < 6; b++)
      for (int c = 0; c < 6; c++) {
        if (gcd(gcd(a, b), gcd(c, 6)) != 1)
          continue;
        Family f{{a, b, c}, {}};
        for (int l = 0; l < 8; l++)
          for (int id = 0; id < 216; id++) {
            int x = id % 24, y = id / 24 % 3, z = id / 72;
            int numerator =
                (a + 6 * l) * (x + 3 * y + 4 * z) + 8 * (b * y + c * z);
            f.masks[l][id] = (numerator / 24) & 1;
          }
        families.push_back(f);
      }
  // Unordered subsets of primitive rows modulo six. Require independence
  // over both prime fields and the row sum to reduce to (0,0,1) mod 2.
  for (unsigned i = 0; i < families.size(); i++) {
    auto &f = families[i];
    auto [a, b, c] = f.r;
    if (!(a % 2 || b % 2) && c % 2)
      for (auto u : f.masks)
        check(parity ^ u, 1);
    for (unsigned j = 0; j < i; j++) {
      auto &g = families[j];
      auto [d, e, h] = g.r;
      int A = b * h - c * e, B = c * d - a * h, C = a * e - b * d;
      if (gcd(gcd(A, B), gcd(C, 6)) != 1)
        continue;
      if ((a + d) % 2 == 0 && (b + e) % 2 == 0 && (c + h) % 2 == 1)
        for (auto u : f.masks)
          for (auto v : g.masks)
            check(parity ^ u ^ v, 2);
      for (unsigned k = 0; k < j; k++) {
        auto &z = families[k];
        auto [p, q, r] = z.r;
        if ((a + d + p) % 2 || (b + e + q) % 2 || (c + h + r) % 2 == 0)
          continue;
        if (gcd(A * p + B * q + C * r, 6) != 1)
          continue;
        for (auto u : f.masks)
          for (auto v : g.masks)
            for (auto w : z.masks)
              check(parity ^ u ^ v ^ w, 3);
      }
    }
  }
  printf("masks %lld %lld %lld fallback %lld\n", counts[1], counts[2],
         counts[3], fallback);
  if (counts[1] != 208 || counts[2] != 119808 || counts[3] != 23003136)
    return 3;
  if (exact(Mask().set(), true) != 86)
    return 4;
  puts("independent bounds 84 and 86");
}
