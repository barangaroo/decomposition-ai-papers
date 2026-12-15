// chain_verify.cpp -- clean-room second verifier for (k,2k)_2 RMFE (non)existence.
//
// Shares no code and no search decomposition with gpu/rmfe_exact_gpu.cu.
// Method ("two-chain" decomposition, proof in PROOF.md):
//   A (k,m)_2-RMFE is u_1..u_k in F = F_{2^m} such that the squares u_i^2 are
//   linearly independent modulo W = span{u_i u_j : i<j}.  For m = 2k this forces
//   dim W <= k.  Normalise u_1 = 1, u_2 = a (deg a > k-2, a up to Frobenius) and
//   let X = span(u_3..u_k).  Then <a> + X + aX is inside W, so dim(X n aX) >= k-4,
//   and X must be a sum of two "a-chains":
//        X = z<1,a,..,a^s> + y<1,a,..,a^t>,   s + t = k-4.
//   We enumerate every (a, z), derive the finitely many admissible y from a rank
//   condition, and for each resulting X test exhaustively whether some basis of X
//   completes (1, a) to an RMFE (exact definitional test).
//
// Build: c++ -O3 -std=c++17 -pthread chain_verify.cpp -o chain_verify
// Usage: chain_verify selftest
//        chain_verify run K M POLYHEX [threads] [logfile]
//        chain_verify polys M

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <set>
#include <thread>
#include <vector>

typedef uint16_t fe;

// ---------------------------------------------------------------- field
struct Field {
  int m = 0;
  uint32_t poly = 0;
  int n = 0;  // 2^m
  std::vector<fe> ex;
  std::vector<int> lg;

  static int pdeg(uint32_t p) { return 31 - __builtin_clz(p); }
  static uint32_t pmod(uint32_t a, uint32_t b) {
    int db = pdeg(b);
    while (a && pdeg(a) >= db) a ^= b << (pdeg(a) - db);
    return a;
  }
  static bool irreducible(uint32_t p) {
    int d = pdeg(p);
    for (uint32_t q = 2; q < (1u << (d / 2 + 1)); q++)
      if (pmod(p, q) == 0) return false;
    return true;
  }
  fe slowmul(fe a, fe b) const {
    uint32_t r = 0, x = a;
    for (int i = 0; i < m; i++) {
      if ((b >> i) & 1) r ^= x;
      x <<= 1;
      if (x & (1u << m)) x ^= poly;
    }
    return (fe)r;
  }
  bool init(int m_, uint32_t poly_) {
    m = m_;
    poly = poly_;
    n = 1 << m;
    if (pdeg(poly) != m || !irreducible(poly)) return false;
    ex.assign(2 * n, 0);
    lg.assign(n, 0);
    for (fe g = 2; g < n; g++) {  // find a generator
      fe x = 1;
      int ord = 0;
      do {
        x = slowmul(x, g);
        ord++;
      } while (x != 1);
      if (ord != n - 1) continue;
      x = 1;
      for (int i = 0; i < n - 1; i++) {
        ex[i] = x;
        lg[x] = i;
        x = slowmul(x, g);
      }
      for (int i = n - 1; i < 2 * n; i++) ex[i] = ex[i - (n - 1)];
      return true;
    }
    return false;
  }
  inline fe mul(fe a, fe b) const { return (a && b) ? ex[lg[a] + lg[b]] : 0; }
  inline fe inv(fe a) const { return ex[(n - 1) - lg[a]]; }
  inline fe sq(fe a) const { return mul(a, a); }
  int orbit(fe a, fe* rep) const {  // Frobenius orbit size and minimal element
    fe x = a, best = a;
    int sz = 0;
    do {
      x = sq(x);
      sz++;
      if (x < best) best = x;
    } while (x != a);
    if (rep) *rep = best;
    return sz;
  }
};

// ---------------------------------------------------------------- F_2 linear algebra
struct Ech {
  fe p[16];
  int dim;
  Ech() { clear(); }
  void clear() {
    memset(p, 0, sizeof p);
    dim = 0;
  }
  inline fe red(fe v) const {
    while (v) {
      int b = 31 - __builtin_clz((uint32_t)v);
      if (!p[b]) return v;
      v ^= p[b];
    }
    return 0;
  }
  // Linear normal form: the unique representative of v + span with all pivot bits clear.
  // (red() stops at the first non-pivot leading bit, so it is a membership test only.)
  inline fe nf(fe v) const {
    for (int b = 15; b >= 0; b--)
      if (((v >> b) & 1) && p[b]) v ^= p[b];
    return v;
  }
  inline bool add(fe v) {
    v = red(v);
    if (!v) return false;
    p[31 - __builtin_clz((uint32_t)v)] = v;
    dim++;
    return true;
  }
  std::vector<fe> canon() const {  // reduced row echelon form, unique per subspace
    std::vector<fe> r;
    for (int b = 15; b >= 0; b--)
      if (p[b]) r.push_back(p[b]);
    for (size_t i = 0; i < r.size(); i++)
      for (size_t j = i + 1; j < r.size(); j++) {
        int bj = 31 - __builtin_clz((uint32_t)r[j]);
        if ((r[i] >> bj) & 1) r[i] ^= r[j];
      }
    // second pass (reduction above may need the already-reduced lower rows)
    for (int i = (int)r.size() - 1; i >= 0; i--)
      for (size_t j = i + 1; j < r.size(); j++) {
        int bj = 31 - __builtin_clz((uint32_t)r[j]);
        if ((r[i] >> bj) & 1) r[i] ^= r[j];
      }
    return r;
  }
};

// Exact definitional test: squares independent modulo span of cross products.
static bool is_rmfe(const Field& F, const fe* u, int k) {
  Ech W;
  for (int i = 0; i < k; i++)
    for (int j = i + 1; j < k; j++) W.add(F.mul(u[i], u[j]));
  for (int i = 0; i < k; i++)
    if (!W.add(F.sq(u[i]))) return false;
  return true;
}

// Independent brute-force check straight from the definition: build psi by
// augmented elimination and test psi(phi(x)phi(y)) = x*y on all 4^k pairs.
static bool full_check(const Field& F, const fe* u, int k) {
  fe piv[16];
  uint32_t val[16];
  memset(piv, 0, sizeof piv);
  memset(val, 0, sizeof val);
  auto reduce = [&](fe& v, uint32_t& w) {
    while (v) {
      int b = 31 - __builtin_clz((uint32_t)v);
      if (!piv[b]) return;
      v ^= piv[b];
      w ^= val[b];
    }
  };
  for (int i = 0; i < k; i++)
    for (int j = i; j < k; j++) {
      fe v = F.mul(u[i], u[j]);
      uint32_t w = (i == j) ? (1u << i) : 0;
      reduce(v, w);
      if (!v) {
        if (w) return false;
        continue;
      }
      int b = 31 - __builtin_clz((uint32_t)v);
      piv[b] = v;
      val[b] = w;
    }
  std::vector<fe> phi(1u << k, 0);
  for (uint32_t x = 1; x < (1u << k); x++) {
    int b = __builtin_ctz(x);
    phi[x] = phi[x & (x - 1)] ^ u[b];
  }
  for (uint32_t x = 0; x < (1u << k); x++)
    for (uint32_t y = 0; y < (1u << k); y++) {
      fe v = F.mul(phi[x], phi[y]);
      uint32_t w = 0;
      reduce(v, w);
      if (v || w != (x & y)) return false;
    }
  return true;
}

// ---------------------------------------------------------------- search
struct Stats {
  uint64_t pairs = 0, cand = 0, passU = 0, passW = 0, passSq = 0, passF1 = 0, sols = 0, brute = 0;
  void operator+=(const Stats& o) {
    pairs += o.pairs;
    cand += o.cand;
    passU += o.passU;
    passW += o.passW;
    passSq += o.passSq;
    passF1 += o.passF1;
    sols += o.sols;
    brute += o.brute;
  }
};

struct Sink {
  std::mutex mu;
  bool keepX = false;                            // record every solution subspace
  std::set<std::pair<fe, std::vector<fe>>> xs;   // (a, canonical X)
  std::vector<std::vector<fe>> witnesses;        // first few explicit tuples
};

static inline bool rank_le(const fe* v, int cnt, int lim) {
  Ech e;
  for (int i = 0; i < cnt; i++)
    if (e.add(v[i]) && e.dim > lim) return false;
  return true;
}

// Filter F1.  Lists the nonzero x in X = span(b[0..n-1]) (as coefficient masks) with
// rank(x * X mod W) <= lim, and returns the dimension of their span.
static int f1_good(const Field& F, const fe* b, int n, const Ech& W, int lim, std::vector<int>& good) {
  fe R[8][8];
  for (int i = 0; i < n; i++)
    for (int j = i; j < n; j++) R[i][j] = R[j][i] = W.nf(F.mul(b[i], b[j]));
  Ech gs;
  for (int c = 1; c < (1 << n); c++) {
    fe v[8];
    for (int j = 0; j < n; j++) {
      fe acc = 0;
      for (int i = 0; i < n; i++)
        if ((c >> i) & 1) acc ^= R[i][j];
      v[j] = acc;
    }
    if (rank_le(v, n, lim)) {
      good.push_back(c);
      gs.add((fe)c);
    }
  }
  return gs.dim;
}

struct Searcher {
  const Field& F;
  int k;
  Sink* sink;
  bool useF1 = true;
  Searcher(const Field& f, int k_, Sink* s) : F(f), k(k_), sink(s) {}

  // Test one candidate X = span(za[0..s]) + span(y a^0..a^t).
  void process(fe a, int s, int t, const fe* za, const Ech& U0, const Ech& W0, fe y, Stats& st) {
    st.cand++;
    fe ya[8];
    ya[0] = y;
    for (int j = 1; j <= t + 1; j++) ya[j] = F.mul(ya[j - 1], a);
    Ech U = U0;
    for (int j = 0; j <= t; j++) U.add(ya[j]);
    if (U.dim != k) return;  // 1, a, X must be independent
    st.passU++;
    Ech W = W0;
    for (int j = 0; j <= t + 1; j++) W.add(ya[j]);
    if (W.dim > k) return;  // <a> + X + aX inside W, dim W <= k
    st.passW++;
    {  // 1 and a^2 independent modulo W
      Ech W2 = W;
      if (!W2.add(1)) return;
      if (!W2.add(F.sq(a))) return;
    }
    st.passSq++;
    int n = k - 2;
    fe b[8];
    for (int i = 0; i <= s; i++) b[i] = za[i];
    for (int j = 0; j <= t; j++) b[s + 1 + j] = ya[j];
    // Necessary filter F1: a basis element x of X needs rank(x*X mod W') <= k+1-dim W'.
    std::vector<int> good;
    if (useF1) {
      if (f1_good(F, b, n, W, k + 1 - W.dim, good) < n) return;
    } else {
      for (int c = 1; c < (1 << n); c++) good.push_back(c);
    }
    st.passF1++;
    // Exact stage: every basis of X drawn from the good elements.
    fe u[10];
    u[0] = 1;
    u[1] = a;
    bool any = false;
    std::vector<fe> firstw;
    int idx[8];
    Ech stack[9];
    Ech wst[9];  // wst[d] = W' + cross products among the first d chosen x's (inside the true W)
    std::vector<fe> xval(1 << n, 0);
    for (int c = 1; c < (1 << n); c++) xval[c] = xval[c & (c - 1)] ^ b[__builtin_ctz(c)];
    // Combination enumeration.  Pruning uses necessary conditions only (the partial
    // product space stays inside W, so dim <= k and the chosen squares stay independent
    // modulo it); every surviving leaf is decided by the exact test is_rmfe.
    int depth = 0;
    idx[0] = -1;
    stack[0].clear();
    wst[0] = W;
    while (depth >= 0) {
      idx[depth]++;
      if (idx[depth] >= (int)good.size()) {
        depth--;
        continue;
      }
      Ech e = stack[depth];
      if (!e.add((fe)good[idx[depth]])) continue;
      fe xn = xval[good[idx[depth]]];
      u[2 + depth] = xn;
      Ech wp = wst[depth];
      for (int q = 0; q < depth; q++) wp.add(F.mul(xn, u[2 + q]));
      if (wp.dim > k) continue;
      {
        Ech sqc = wp;
        bool okq = true;
        for (int q = 0; q <= depth + 2 && okq; q++) okq = sqc.add(F.sq(u[q]));
        if (!okq) continue;
      }
      if (depth == n - 1) {
        if (is_rmfe(F, u, k)) {
          st.sols++;
          if (!any) {
            any = true;
            firstw.assign(u, u + k);
          }
        }
      } else {
        depth++;
        stack[depth] = e;
        wst[depth] = wp;
        idx[depth] = idx[depth - 1];
      }
    }
    if (any && sink) {
      std::lock_guard<std::mutex> g(sink->mu);
      if (sink->witnesses.size() < 8) sink->witnesses.push_back(firstw);
      if (sink->keepX) {
        Ech ex;
        for (int i = 0; i < n; i++) ex.add(b[i]);
        sink->xs.insert({a, ex.canon()});
      }
    }
  }

  // Enumerate all admissible y for chain pair (s,t) given (a,z); call fn(y).
  template <class Fn>
  void candidates(fe a, int t, const Ech& W0, bool forceBrute, Stats& st, Fn fn) {
    int allowed = k - W0.dim;
    if (forceBrute || allowed >= t + 2) {
      st.brute++;
      for (int y = 1; y < F.n; y++) fn((fe)y);
      return;
    }
    // rank(y, ay, .., a^{t+1} y mod W0) <= allowed < t+2  =>  f(a) y in W0, f != 0, deg f <= t+1
    fe ap[8];
    ap[0] = 1;
    for (int i = 1; i <= t + 1; i++) ap[i] = F.mul(ap[i - 1], a);
    fe wb[16];
    int d = 0;
    for (int bb = 0; bb < 16; bb++)
      if (W0.p[bb]) wb[d++] = W0.p[bb];
    for (int f = 1; f < (1 << (t + 2)); f++) {
      fe fa = 0;
      for (int i = 0; i <= t + 1; i++)
        if ((f >> i) & 1) fa ^= ap[i];
      fe finv = F.inv(fa);  // fa != 0 because deg a > t+1
      fe w = 0;
      for (uint32_t c = 1; c < (1u << d); c++) {
        w ^= wb[__builtin_ctz(c)];  // Gray-code walk over W0 \ {0}
        fn(F.mul(w, finv));
      }
    }
  }

  void run_a(fe a, Stats& st) {
    for (int t = 0; 2 * t <= k - 4; t++) {
      int s = k - 4 - t;
      for (int z = 1; z < F.n; z++) {
        st.pairs++;
        fe za[10];
        za[0] = (fe)z;
        for (int i = 1; i <= s + 1; i++) za[i] = F.mul(za[i - 1], a);
        Ech U0;
        U0.add(1);
        U0.add(a);
        for (int i = 0; i <= s; i++) U0.add(za[i]);
        if (U0.dim != s + 3) continue;  // zC_s meets <1,a>: no valid X contains it
        Ech W0;
        W0.add(a);
        for (int i = 0; i <= s + 1; i++) W0.add(za[i]);
        candidates(a, t, W0, false, st, [&](fe y) { process(a, s, t, za, U0, W0, y, st); });
      }
    }
  }
};

static std::vector<fe> reps_for(const Field& F, int k) {
  std::vector<fe> r;
  for (int a = 2; a < F.n; a++) {
    fe rep;
    int sz = F.orbit((fe)a, &rep);
    if (rep == a && sz > k - 2) r.push_back((fe)a);
  }
  return r;
}

static Stats run_all(const Field& F, int k, int threads, Sink* sink, bool useF1, FILE* log,
                     std::vector<fe>* repsOut = nullptr) {
  std::vector<fe> reps = reps_for(F, k);
  if (repsOut) *repsOut = reps;
  std::vector<Stats> per(reps.size());
  std::atomic<size_t> next(0), done(0);
  std::vector<std::thread> th;
  for (int i = 0; i < threads; i++)
    th.emplace_back([&]() {
      Searcher S(F, k, sink);
      S.useF1 = useF1;
      for (;;) {
        size_t j = next.fetch_add(1);
        if (j >= reps.size()) break;
        S.run_a(reps[j], per[j]);
        if (log) {
          size_t d = ++done;
          if (d % 20 == 0 || d == reps.size()) {
            fprintf(stderr, "progress: %zu/%zu a-classes done\n", d, reps.size());
            fflush(stderr);
          }
        }
      }
    });
  for (auto& t : th) t.join();
  Stats tot;
  for (size_t j = 0; j < reps.size(); j++) {
    tot += per[j];
    if (log)
      fprintf(log, "a=%u pairs=%llu cand=%llu passU=%llu passW=%llu passSq=%llu passF1=%llu sols=%llu brute=%llu\n",
              reps[j], (unsigned long long)per[j].pairs, (unsigned long long)per[j].cand,
              (unsigned long long)per[j].passU, (unsigned long long)per[j].passW,
              (unsigned long long)per[j].passSq, (unsigned long long)per[j].passF1,
              (unsigned long long)per[j].sols, (unsigned long long)per[j].brute);
  }
  return tot;
}

static void print_stats(const char* tag, const Stats& s, size_t nreps) {
  printf("%s: reps=%zu (a,z,family)=%llu candidates=%llu passU=%llu passW=%llu passSq=%llu passF1=%llu "
         "brute_branches=%llu SOLUTIONS=%llu\n",
         tag, nreps, (unsigned long long)s.pairs, (unsigned long long)s.cand, (unsigned long long)s.passU,
         (unsigned long long)s.passW, (unsigned long long)s.passSq, (unsigned long long)s.passF1,
         (unsigned long long)s.brute, (unsigned long long)s.sols);
}

// ---------------------------------------------------------------- self tests
static int fails = 0;
#define CHECK(c, ...)                 \
  do {                                \
    if (!(c)) {                       \
      fails++;                        \
      printf("  FAIL: " __VA_ARGS__); \
      printf("\n");                   \
    }                                 \
  } while (0)

// T1: definitional checker against brute force on tiny cases.
static void test_checker() {
  printf("[T1] checker vs brute force\n");
  struct C {
    int k, m;
    uint32_t poly;
    bool exists;
  } cs[] = {{2, 2, 0x7, false}, {2, 3, 0xb, true}, {3, 4, 0x13, false}, {3, 5, 0x25, true},
            {4, 7, 0x83, false}, {4, 8, 0x11b, true}};
  for (auto& c : cs) {
    Field F;
    CHECK(F.init(c.m, c.poly), "field init");
    uint64_t cnt = 0, bad = 0;
    fe u[8];
    u[0] = 1;
    std::vector<int> ix(c.k, 0);
    // all strictly increasing tuples (u_2 < .. < u_k) in F \ {0,1}
    std::vector<int> cur(c.k - 1);
    for (int i = 0; i < c.k - 1; i++) cur[i] = 2 + i;
    for (;;) {
      for (int i = 0; i < c.k - 1; i++) u[i + 1] = (fe)cur[i];
      bool r = is_rmfe(F, u, c.k);
      bool f = full_check(F, u, c.k);
      if (r != f) bad++;
      if (r) cnt++;
      int i = c.k - 2;
      while (i >= 0 && cur[i] == F.n - (c.k - 1 - i)) i--;
      if (i < 0) break;
      cur[i]++;
      for (int j = i + 1; j < c.k - 1; j++) cur[j] = cur[j - 1] + 1;
    }
    printf("  (%d,%d)_2: %llu solutions with u1=1 (expected %s), checker mismatches=%llu\n", c.k, c.m,
           (unsigned long long)cnt, c.exists ? "some" : "none", (unsigned long long)bad);
    CHECK(bad == 0, "is_rmfe and full_check disagree");
    CHECK((cnt > 0) == c.exists, "existence mismatch for (%d,%d)", c.k, c.m);
  }
}

// T2: chain lemma, exhaustively in F_128: every 5-dim X (dim(X n aX) >= 3 automatically)
// is zC_3 + <w> or zC_2 + yC_1, for every a outside F_2.  Same for 4-dim X with
// dim(X n aX) >= 2, and 3-dim with >= 1 (the k=6 and k=5 shapes).
static void test_chain_lemma() {
  printf("[T2] chain lemma, exhaustive in F_2^7\n");
  Field F;
  CHECK(F.init(7, 0x83), "field init");
  typedef std::array<uint64_t, 2> Mask;
  auto maskOf = [&](const std::vector<fe>& gens, int* dim) {
    Ech e;
    for (fe g : gens) e.add(g);
    *dim = e.dim;
    Mask mk = {0, 0};
    for (int v = 0; v < 128; v++)
      if (e.red((fe)v) == 0) mk[v >> 6] |= 1ull << (v & 63);
    return mk;
  };
  for (int n = 3; n <= 5; n++) {
    int k = n + 2;
    // all n-dim subspaces
    std::set<Mask> all;
    std::vector<fe> stackg;
    std::vector<std::vector<fe>> frontier = {{}};
    for (int d = 0; d < n; d++) {
      std::set<Mask> seen;
      std::vector<std::vector<fe>> nxt;
      for (auto& g : frontier)
        for (int v = 1; v < 128; v++) {
          auto h = g;
          h.push_back((fe)v);
          int dim;
          Mask mk = maskOf(h, &dim);
          if (dim != d + 1) continue;
          if (seen.insert(mk).second) nxt.push_back(h);
        }
      frontier.swap(nxt);
      if (d == n - 1) all = seen;
    }
    uint64_t tested = 0, missing = 0;
    for (int a = 2; a < 128; a++) {
      std::set<Mask> chain;
      for (int t = 0; 2 * t <= k - 4; t++) {
        int s = k - 4 - t;
        for (int z = 1; z < 128; z++)
          for (int y = 1; y < 128; y++) {
            std::vector<fe> g;
            fe x = (fe)z;
            for (int i = 0; i <= s; i++) {
              g.push_back(x);
              x = F.mul(x, (fe)a);
            }
            x = (fe)y;
            for (int j = 0; j <= t; j++) {
              g.push_back(x);
              x = F.mul(x, (fe)a);
            }
            int dim;
            Mask mk = maskOf(g, &dim);
            if (dim == n) chain.insert(mk);
          }
      }
      for (auto& mk : all) {
        // dim(X n aX)
        std::vector<fe> xs, both;
        for (int v = 1; v < 128; v++)
          if ((mk[v >> 6] >> (v & 63)) & 1) xs.push_back((fe)v);
        Ech sum;
        for (fe v : xs) {
          sum.add(v);
          sum.add(F.mul(v, (fe)a));
        }
        int inter = 2 * n - sum.dim;
        if (inter < k - 4) continue;
        tested++;
        if (!chain.count(mk)) missing++;
      }
    }
    printf("  dim X=%d (k=%d shape): subspaces=%zu, (a,X) pairs with dim(X n aX)>=%d: %llu, not chain-form: %llu\n",
           n, k, all.size(), k - 4, (unsigned long long)tested, (unsigned long long)missing);
    CHECK(missing == 0, "chain lemma violated");
    CHECK(tested > 0, "nothing tested");
  }
}

// T3: candidate generator vs brute force over all y, on sampled and degenerate (a,z).
static void test_candidates(int k, int m, uint32_t poly) {
  printf("[T3] candidate generator vs brute force over y, (%d,%d)\n", k, m);
  Field F;
  CHECK(F.init(m, poly), "field init");
  std::vector<fe> reps = reps_for(F, k);
  Searcher S(F, k, nullptr);
  uint64_t seed = 0x9e3779b97f4a7c15ull, cases = 0, mism = 0, nonempty = 0, total = 0;
  auto rnd = [&]() {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
  };
  for (int t = 0; 2 * t <= k - 4; t++) {
    int s = k - 4 - t;
    std::vector<std::pair<fe, fe>> az;
    for (int i = 0; i < 40; i++) az.push_back({reps[rnd() % reps.size()], (fe)(1 + rnd() % (F.n - 1))});
    // degenerate z with a inside zC_{s+1}: z = a / g(a)
    for (int i = 0; i < 6; i++) {
      fe a = reps[rnd() % reps.size()];
      for (int g = 1; g < (1 << (s + 2)); g++) {
        fe ga = 0, p = 1;
        for (int j = 0; j <= s + 1; j++) {
          if ((g >> j) & 1) ga ^= p;
          p = F.mul(p, a);
        }
        az.push_back({a, F.mul(a, F.inv(ga))});
      }
    }
    for (auto& pr : az) {
      fe a = pr.first, z = pr.second;
      fe za[10];
      za[0] = z;
      for (int i = 1; i <= s + 1; i++) za[i] = F.mul(za[i - 1], a);
      Ech U0;
      U0.add(1);
      U0.add(a);
      for (int i = 0; i <= s; i++) U0.add(za[i]);
      if (U0.dim != s + 3) continue;
      Ech W0;
      W0.add(a);
      for (int i = 0; i <= s + 1; i++) W0.add(za[i]);
      auto ok = [&](fe y) {
        fe ya[8];
        ya[0] = y;
        for (int j = 1; j <= t + 1; j++) ya[j] = F.mul(ya[j - 1], a);
        Ech U = U0, W = W0;
        for (int j = 0; j <= t; j++) U.add(ya[j]);
        for (int j = 0; j <= t + 1; j++) W.add(ya[j]);
        return U.dim == k && W.dim <= k;
      };
      std::set<fe> A, B;
      Stats st;
      S.candidates(a, t, W0, false, st, [&](fe y) {
        if (ok(y)) A.insert(y);
      });
      S.candidates(a, t, W0, true, st, [&](fe y) {
        if (ok(y)) B.insert(y);
      });
      cases++;
      total += B.size();
      if (!B.empty()) nonempty++;
      if (A != B) mism++;
    }
  }
  printf("  cases=%llu (with survivors: %llu, total surviving y: %llu), mismatches=%llu\n",
         (unsigned long long)cases, (unsigned long long)nonempty, (unsigned long long)total,
         (unsigned long long)mism);
  CHECK(mism == 0, "candidate generator misses admissible y");
  CHECK(nonempty > 0, "test vacuous");
}

// T4: whole pipeline vs plain brute force at (4,8) and (4,7).
static void test_pipeline_k4(int m, uint32_t poly, bool exists) {
  printf("[T4] full pipeline vs brute force, (4,%d)\n", m);
  Field F;
  CHECK(F.init(m, poly), "field init");
  int k = 4;
  Sink sink;
  sink.keepX = true;
  std::vector<fe> reps;
  Stats st = run_all(F, k, 4, &sink, true, nullptr, &reps);
  Sink sink2;
  sink2.keepX = true;
  Stats st2 = run_all(F, k, 4, &sink2, false, nullptr, nullptr);
  CHECK(sink.xs == sink2.xs, "F1 filter changes the solution set");
  // brute force: all (1,a,b,c), a of admissible degree, normalised by Frobenius
  std::set<std::pair<fe, std::vector<fe>>> B;
  fe u[4];
  u[0] = 1;
  for (int a = 2; a < F.n; a++) {
    fe rep;
    int sz = F.orbit((fe)a, &rep);
    if (sz <= k - 2) continue;
    for (int b = 2; b < F.n; b++)
      for (int c = b + 1; c < F.n; c++) {
        u[1] = (fe)a;
        u[2] = (fe)b;
        u[3] = (fe)c;
        if (!is_rmfe(F, u, 4)) continue;
        fe aa = (fe)a, bb = (fe)b, cc = (fe)c;
        while (aa != rep) {
          aa = F.sq(aa);
          bb = F.sq(bb);
          cc = F.sq(cc);
        }
        Ech e;
        e.add(bb);
        e.add(cc);
        B.insert({rep, e.canon()});
        // a in a proper subfield: X is only defined up to the stabiliser of a
        fe b2 = bb, c2 = cc;
        for (int r = sz; r < m; r += sz) {
          for (int q = 0; q < sz; q++) {
            b2 = F.sq(b2);
            c2 = F.sq(c2);
          }
          Ech e2;
          e2.add(b2);
          e2.add(c2);
          B.insert({rep, e2.canon()});
        }
      }
  }
  printf("  chain method: %zu solution subspaces (a,X); brute force: %zu; stats sols=%llu / noF1 sols=%llu\n",
         sink.xs.size(), B.size(), (unsigned long long)st.sols, (unsigned long long)st2.sols);
  CHECK(sink.xs == B, "chain method and brute force disagree");
  CHECK((B.size() > 0) == exists, "existence mismatch");
  CHECK(st.sols == st2.sols, "F1 changes solution count");
}

// T5: controls (5,10) exists, (6,12) impossible; symmetry closure of the (5,10) solution set.
static void test_controls() {
  printf("[T5] controls\n");
  {
    Field F;
    CHECK(F.init(10, 0x409), "field init");
    int k = 5;
    Sink sink;
    sink.keepX = true;
    std::vector<fe> reps;
    Stats st = run_all(F, k, 16, &sink, true, nullptr, &reps);
    print_stats("  (5,10)_2 poly 0x409", st, reps.size());
    CHECK(st.sols > 0, "(5,10) positive control found nothing");
    for (auto& w : sink.witnesses) CHECK(full_check(F, w.data(), k), "witness fails definitional check");
    if (!sink.witnesses.empty()) {
      printf("  witness u = [");
      for (fe x : sink.witnesses[0]) printf(" %u", x);
      printf(" ] full 4^k check: %s\n", full_check(F, sink.witnesses[0].data(), k) ? "PASS" : "FAIL");
    }
    Sink sink2;
    sink2.keepX = true;
    Stats st2 = run_all(F, k, 16, &sink2, false, nullptr, nullptr);
    CHECK(sink.xs == sink2.xs && st.sols == st2.sols, "F1 filter changes the (5,10) solution set");
    printf("  F1 on/off: %zu / %zu solution subspaces\n", sink.xs.size(), sink2.xs.size());
    // Symmetry closure: rescale each solution by every u_i, take every admissible u_j/u_i as a,
    // normalise by Frobenius; the result must again be in the enumerated set.
    uint64_t checked = 0, missing = 0;
    size_t lim = 0;
    for (auto& rec : sink.xs) {
      if (++lim > 400) break;
      // recover a basis tuple for this X by exact search
      fe a = rec.first;
      const std::vector<fe>& xb = rec.second;
      int n = k - 2;
      fe u[8];
      u[0] = 1;
      u[1] = a;
      bool found = false;
      for (int c1 = 1; c1 < 8 && !found; c1++)
        for (int c2 = c1 + 1; c2 < 8 && !found; c2++)
          for (int c3 = c2 + 1; c3 < 8 && !found; c3++) {
            int cs[3] = {c1, c2, c3};
            for (int i = 0; i < 3; i++) {
              fe x = 0;
              for (int j = 0; j < n; j++)
                if ((cs[i] >> j) & 1) x ^= xb[j];
              u[2 + i] = x;
            }
            if (is_rmfe(F, u, k)) found = true;
          }
      CHECK(found, "stored X has no valid basis");
      if (!found) continue;
      for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++) {
          if (i == j) continue;
          fe ui = F.inv(u[i]);
          fe aa = F.mul(u[j], ui), rep;
          int sz = F.orbit(aa, &rep);
          if (sz <= k - 2) continue;
          std::vector<fe> rest;
          for (int l = 0; l < k; l++)
            if (l != i && l != j) rest.push_back(F.mul(u[l], ui));
          while (aa != rep) {
            aa = F.sq(aa);
            for (auto& x : rest) x = F.sq(x);
          }
          Ech e;
          for (fe x : rest) e.add(x);
          checked++;
          if (!sink.xs.count({rep, e.canon()})) missing++;
        }
    }
    printf("  symmetry closure: %llu transformed solutions checked, %llu missing\n",
           (unsigned long long)checked, (unsigned long long)missing);
    CHECK(missing == 0, "solution set not closed under the symmetry group");
    CHECK(checked > 0, "closure test vacuous");
  }
  {
    Field F;
    CHECK(F.init(12, 0x1009), "field init");
    std::vector<fe> reps;
    Stats st = run_all(F, 6, 16, nullptr, true, nullptr, &reps);
    print_stats("  (6,12)_2 poly 0x1009", st, reps.size());
    CHECK(st.sols == 0, "(6,12) negative control found a solution");
  }
}

// T6: filter F1 on a genuine 7-element RMFE.  The (7,16)_2 witness has dim W <= 9, so
// every basis element x of X must satisfy rank(x*X mod W') <= 9 + 1 - dim W' and the
// good elements must span X (same code path, n = 5, as the (7,14) search).
static void test_f1_on_7_16() {
  printf("[T6] filter F1 on the (7,16)_2 witness\n");
  Field F;
  CHECK(F.init(16, 0x1002d), "field init");
  const fe w[7] = {1, 12612, 15341, 45665, 44336, 36634, 50881};
  CHECK(is_rmfe(F, w, 7) && full_check(F, w, 7), "witness invalid");
  int tested = 0, bad = 0;
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 7; j++) {
      if (i == j) continue;
      fe ui = F.inv(w[i]), a = F.mul(w[j], ui), b[5];
      int n = 0;
      for (int l = 0; l < 7; l++)
        if (l != i && l != j) b[n++] = F.mul(w[l], ui);
      Ech W;
      W.add(a);
      for (int l = 0; l < 5; l++) {
        W.add(b[l]);
        W.add(F.mul(a, b[l]));
      }
      std::vector<int> good;
      int sp = f1_good(F, b, 5, W, 9 + 1 - W.dim, good);
      bool basisGood = true;
      for (int l = 0; l < 5; l++)
        if (std::find(good.begin(), good.end(), 1 << l) == good.end()) basisGood = false;
      tested++;
      if (sp < 5 || !basisGood || W.dim > 9) bad++;
    }
  printf("  %d normalisations tested, %d violate the filter\n", tested, bad);
  CHECK(bad == 0, "F1 rejects a genuine RMFE");
  // and the filter must be able to reject: with lim = 0 nothing should span
  {
    fe b[5];
    for (int l = 0; l < 5; l++) b[l] = w[l + 2];
    Ech W;
    W.add(w[1]);
    for (int l = 0; l < 5; l++) {
      W.add(b[l]);
      W.add(F.mul(w[1], b[l]));
    }
    std::vector<int> good;
    CHECK(f1_good(F, b, 5, W, 0, good) < 5, "F1 with lim 0 should reject");
  }
}

int main(int argc, char** argv) {
  if (argc >= 2 && !strcmp(argv[1], "polys")) {
    int m = atoi(argv[2]);
    int c = 0;
    for (uint32_t p = (1u << m) + 1; p < (2u << m) && c < 12; p += 2)
      if (Field::irreducible(p)) {
        printf("0x%x\n", p);
        c++;
      }
    return 0;
  }
  if (argc >= 2 && !strcmp(argv[1], "selftest")) {
    test_checker();
    test_chain_lemma();
    test_candidates(7, 14, 0x4053);
    test_candidates(6, 12, 0x1009);
    test_candidates(5, 10, 0x409);
    test_pipeline_k4(8, 0x11b, true);
    test_pipeline_k4(7, 0x83, false);
    test_controls();
    test_f1_on_7_16();
    printf(fails ? "SELFTEST: %d FAILURE(S)\n" : "SELFTEST: ALL PASS\n", fails);
    return fails ? 1 : 0;
  }
  if (argc >= 5 && !strcmp(argv[1], "run")) {
    int k = atoi(argv[2]), m = atoi(argv[3]);
    uint32_t poly = (uint32_t)strtoul(argv[4], nullptr, 16);
    int threads = argc >= 6 ? atoi(argv[5]) : 8;
    FILE* log = argc >= 7 ? fopen(argv[6], "w") : nullptr;
    if (m != 2 * k || k < 4 || k > 8) {
      printf("this verifier covers m = 2k, 4 <= k <= 8 only\n");
      return 2;
    }
    Field F;
    if (!F.init(m, poly)) {
      printf("polynomial 0x%x is not irreducible of degree %d\n", poly, m);
      return 2;
    }
    Sink sink;
    std::vector<fe> reps;
    Stats st = run_all(F, k, threads, &sink, true, log, &reps);
    if (log) fclose(log);
    char tag[64];
    snprintf(tag, sizeof tag, "(%d,%d)_2 poly 0x%x", k, m, poly);
    print_stats(tag, st, reps.size());
    for (auto& w : sink.witnesses) {
      printf("witness u = [");
      for (fe x : w) printf(" %u", x);
      printf(" ] full check: %s\n", full_check(F, w.data(), k) ? "PASS" : "FAIL");
    }
    printf("VERDICT: %s\n", st.sols ? "EXISTS" : "EXHAUSTIVELY IMPOSSIBLE");
    return 0;
  }
  printf("usage: chain_verify selftest | run K M POLYHEX [threads] [logfile] | polys M\n");
  return 2;
}
