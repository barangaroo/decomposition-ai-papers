// Second verifier for the gradient-norm theorem (two to five steps). Exact arithmetic only (GMP); written separately from the Python programs.
//   clang++ -O2 -std=c++20 -DSTEPS=5 -I/opt/homebrew/include -L/opt/homebrew/lib verify.cpp -lgmpxx -lgmp -o verify5        (STEPS = 2, 3, 4, 5)
//   ./verify5 upper FIELDS.json            identity of Lemma 2 for every schedule of this length
//   ./verify5 cover FIELDS.json FILE...    every stored box at its 2^N corners; exterior; subdivision tree of [0,4096]^N
//   ./verify5 signed                       exterior; every schedule in the cube with a step <= 0
//   ./verify5 cones FIELDS.json FILE...    stored cones at tau = 0, 1/2, 1 and the vertices of the face cube; each face must be filled
//   ./verify5 allcones FIELDS.json FILE... the same, and every face of every schedule of this length must be present
// Doubles are used only to choose which exact test to try first.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef mpz_class Z; typedef mpq_class Q;
#ifndef STEPS
#define STEPS 5
#endif
const int N = STEPS, V = N+1; const long SC = 1024;          // points x_0..x_N; box corners over 1024
const long QN = N == 5 ? 481422 : N == 4 ? 623404 : N == 3 ? 857872 : 1318928; const Q QSTAR = [] { Q q(QN, 10000000); q.canonicalize(); return q; }(), RHO(5, 64);
const vector<string> KEYS = N == 5 ? vector<string>{"N5"} : N == 4 ? vector<string>{"N4_A", "N4_B"} : N == 3 ? vector<string>{"N3"} : vector<string>{"N2"};
#define REQUIRE(c, msg) do { if (!(c)) { cout << "REJECTED: " << msg << " [" << #c << "]\n"; exit(1); } } while (0)

// ---------- JSON (integers, strings, arrays, objects) ----------
struct J { int t = 0; Z n; string s; vector<J> a; map<string, J> o;
  const J& operator[](const string& k) const { auto it = o.find(k); REQUIRE(it != o.end(), "missing key " + k); return it->second; }
  const J& operator[](size_t i) const { REQUIRE(i < a.size(), "short array"); return a[i]; }
  long l() const { REQUIRE(t == 1 && n.fits_slong_p(), "integer"); return n.get_si(); } };
struct P_ { const string& s; size_t i = 0;
  void ws() { while (i < s.size() && isspace((unsigned char)s[i])) i++; }
  J val() { ws(); REQUIRE(i < s.size(), "json"); J r; char c = s[i];
    if (c == '[') { r.t = 3; i++; ws(); if (s[i] == ']') { i++; return r; } while (true) { r.a.push_back(val()); ws(); if (s[i] == ',') { i++; continue; } REQUIRE(s[i] == ']', "json ]"); i++; return r; } }
    if (c == '{') { r.t = 4; i++; ws(); if (s[i] == '}') { i++; return r; } while (true) { ws(); J k = val(); ws(); REQUIRE(k.t == 2 && s[i] == ':', "json key"); i++; r.o[k.s] = val(); ws(); if (s[i] == ',') { i++; continue; } REQUIRE(s[i] == '}', "json }"); i++; return r; } }
    if (c == '"') { r.t = 2; i++; while (s[i] != '"') r.s += s[i++]; i++; return r; }
    size_t b = i; if (s[i] == '-') i++; while (i < s.size() && isdigit((unsigned char)s[i])) i++;
    if (i < s.size() && (s[i] == '.' || s[i] == 'e')) { while (i < s.size() && (isalnum((unsigned char)s[i]) || strchr("+-.", s[i]))) i++; r.t = 5; return r; }
    if (i > b && isdigit((unsigned char)s[i-1])) { r.t = 1; r.n = Z(s.substr(b, i-b)); return r; }
    while (i < s.size() && isalpha((unsigned char)s[i])) i++; REQUIRE(i > b, "json value"); r.t = 6; return r; } };
J load(const string& f) { ifstream in(f); REQUIRE(in.good(), "open " + f); stringstream ss; ss << in.rdbuf(); string s = ss.str(); P_ p{s}; return p.val(); }
Q rat(const J& j) { REQUIRE(j.t == 3 && j.a.size() == 2 && j[0].t == 1 && j[1].t == 1, "rational"); Q q(j[0].n, j[1].n); REQUIRE(j[1].n != 0, "denominator"); q.canonicalize(); return q; }

// ---------- the field Q[t]/(modulus) at one real root ----------
int DEG = 0; vector<Q> MOD, TL, TH;                      // monic modulus; enclosures of the powers of the root (0 < root)
struct K { vector<Q> c; K(Q a = 0) : c(max(DEG, 1)) { c[0] = a; } };
K operator+(const K& a, const K& b) { K r; for (int i = 0; i < DEG; i++) r.c[i] = a.c[i]+b.c[i]; return r; }
K operator-(const K& a, const K& b) { K r; for (int i = 0; i < DEG; i++) r.c[i] = a.c[i]-b.c[i]; return r; }
K operator*(const K& a, const Q& b) { K r; for (int i = 0; i < DEG; i++) r.c[i] = a.c[i]*b; return r; }
K operator*(const K& a, const K& b) { vector<Q> p(2*DEG-1); for (int i = 0; i < DEG; i++) if (a.c[i] != 0) for (int j = 0; j < DEG; j++) if (b.c[j] != 0) p[i+j] += a.c[i]*b.c[j];
  for (int d = 2*DEG-2; d >= DEG; d--) if (p[d] != 0) for (int i = 0; i < DEG; i++) if (MOD[i] != 0) p[d-DEG+i] -= p[d]*MOD[i]; K r; for (int i = 0; i < DEG; i++) r.c[i] = p[i]; return r; }
bool zero(const K& a) { for (auto& x : a.c) if (x != 0) return false; return true; }
Q poly(const Q& t) { Q r = 0; for (int i = DEG; i >= 0; i--) r = r*t+MOD[i]; return r; }
Q dpoly_low(const Q& lo, const Q& hi) { Q r = 0, a = 1, b = 1; for (int i = 1; i <= DEG; i++) { r += i*MOD[i]*(MOD[i] > 0 ? a : b); a *= lo; b *= hi; } return r; }   // lower bound of modulus' on [lo, hi]
void init_field(const J& m, const J& iv) { DEG = m.a.size()-1; REQUIRE(DEG >= 2, "degree"); MOD.clear(); for (auto& c : m.a) MOD.push_back(rat(c)); REQUIRE(MOD[DEG] == 1, "monic");
  Q lo = rat(iv[0]), hi = rat(iv[1]); REQUIRE(lo > 0 && lo < hi, "interval"); int s = sgn(poly(lo)); REQUIRE(s != 0 && sgn(poly(hi)) == -s, "root bracket");
  // one root only: the derivative keeps its sign on the interval
  bool up = dpoly_low(lo, hi) > 0; for (auto& c : MOD) c = -c; bool down = dpoly_low(lo, hi) > 0; for (auto& c : MOD) c = -c; REQUIRE(up || down, "root not isolated");
  for (int i = 0; i < 260; i++) { Q x = (lo+hi)/2; (sgn(poly(x)) == s ? lo : hi) = x; } TL.assign(DEG, 1); TH = TL; for (int k = 1; k < DEG; k++) { TL[k] = TL[k-1]*lo; TH[k] = TH[k-1]*hi; } }
int sgn_(const K& a) { if (zero(a)) return 0; Q l = 0, h = 0; for (int k = 0; k < DEG; k++) { int s = sgn(a.c[k]); if (s > 0) { l += a.c[k]*TL[k]; h += a.c[k]*TH[k]; } else if (s < 0) { l += a.c[k]*TH[k]; h += a.c[k]*TL[k]; } }
  REQUIRE(l > 0 || h < 0, "sign not decided"); return l > 0 ? 1 : -1; }
K inv(const K& a) {                                      // solve a x = 1 by linear algebra over Q
  vector<vector<Q>> m(DEG, vector<Q>(DEG+1)); for (int j = 0; j < DEG; j++) { K t; t.c[j] = 1; K p = a*t; for (int i = 0; i < DEG; i++) m[i][j] = p.c[i]; } m[0][DEG] = 1;
  for (int c = 0; c < DEG; c++) { int p = c; while (p < DEG && m[p][c] == 0) p++; REQUIRE(p < DEG, "not invertible"); swap(m[c], m[p]); Q f = 1/m[c][c]; for (auto& x : m[c]) x *= f;
    for (int i = 0; i < DEG; i++) if (i != c && m[i][c] != 0) { Q g = m[i][c]; for (int j = 0; j <= DEG; j++) m[i][j] -= g*m[c][j]; } }
  K r; for (int i = 0; i < DEG; i++) r.c[i] = m[i][DEG]; return r; }
K kj(const J& j) { REQUIRE((int)j.a.size() == DEG, "degree"); K r; for (int i = 0; i < DEG; i++) r.c[i] = rat(j[i]); return r; }

vector<K> HS; K DS; vector<pair<int, int>> ACT;          // h*, D, active pairs (j = -1: the minimizer)
void init_star(const J& all, const string& key) { const J& s = all[key]; REQUIRE(s["N"].l() == N && (int)s["h"].a.size() == N, "length"); init_field(s["modulus"], s["interval"]); HS.clear(); for (auto& j : s["h"].a) HS.push_back(kj(j)); DS = kj(s["D"]);
  K t(1); for (auto& h : HS) { REQUIRE(sgn_(h) > 0, "positive steps"); t = t+h*Q(2); } REQUIRE(zero(DS*t-K(1)) && sgn_(DS) > 0, "D (1 + 2 sum h) = 1"); REQUIRE(sgn_(K(QSTAR)-DS) > 0, "q > D");
  ACT.clear(); for (auto& p : s["active"].a) { long i = p[0].l(), j = p[1].l(); REQUIRE(i >= 0 && i < V && j >= -1 && j < V && i != j, "pair"); ACT.push_back({i, j}); } }

// All slacks from the definition: x_i = x_0 - sum_{m<i} h_m g_m. Pairs (i, j), j != i, then (i, -1): f_i - |g_i|^2/2.
template <class T> void slacks(const vector<vector<T>>& P, const vector<T>& f, const vector<T>& h, const T& half, vector<T>& out) {
  vector<vector<T>> X(V, vector<T>(V, T(0))); for (int j = 0; j < V; j++) for (int i = 1; i < V; i++) X[j][i] = X[j][i-1]-h[i-1]*P[j][i-1];                 // <g_j, x_i - x_0>
  out.clear(); for (int i = 0; i < V; i++) for (int j = 0; j < V; j++) if (i != j) out.push_back(f[i]-f[j]-(X[j][i]-X[j][j])-(P[i][i]+P[j][j]-P[i][j]-P[i][j])*half);
  for (int i = 0; i < V; i++) out.push_back(f[i]-P[i][i]*half); }
int pix(int i, int j) { return j < 0 ? V*(V-1)+i : i*(V-1)+(j > i ? j-1 : j); }

// ---------- closed forms of Section 2 (all steps are positive: init_star) ----------
bool closed(const string& key) { auto& h = HS; auto eq = [](const K& a, const K& b) { return zero(a-b); }; const K o(1), two(2), t(Q(3, 2)); K r = key == "N4_A" ? h[2] : h.back(); if (!eq(r*r, two)) return false;
  if (N == 2) { K x = h[0]*Q(4)-K(3); return sgn_(x) > 0 && eq(x*x, K(9)+r*Q(8)); } if (!eq(h[0], t)) return false; if (N == 3) return eq(h[1], o+r); if (N == 5) return eq(h[2], r) && eq(h[3], two) && eq(h[1]*h[1], K(7)+r*Q(4));
  K b = key == "N4_A" ? h[3] : h[2], y = b-o, z = h[1]-o, al = r-o; return sgn_(y) > 0 && eq(al*y*y+r*y, o) && sgn_(z) > 0 && eq(z*z*Q(1, 2)+z, o+r+b); }
// ---------- joins of arXiv:2410.16249v2 (Definitions 5, 6): y = mu-1 is the positive root of al be y^2 + (al+be) y = 1 (s) or 2 al be y^2 + al y = 1 (g) ----------
K rate(const vector<K>& v, int t) { K s(1); for (auto& x : v) s = s+x*Q(t); return inv(s); }
bool basic(const vector<K>& v, bool g) { if (v.empty()) return true; for (size_t k = 0; k < v.size(); k++) { vector<K> l(v.begin(), v.begin()+k), r(v.begin()+k+1, v.end()); K y = v[k]-K(1); if (sgn_(y) <= 0) continue;
    K L = rate(l, g ? 2 : 1), R = rate(r, 1), t = g ? L*R*y*y*Q(2)+R*y : L*R*y*y+(L+R)*y; if (zero(t-K(1)) && basic(l, g) && basic(r, false)) return true; } return false; }
// ---------- upper bound: D f_0 - P_NN/2 = sum lam_p s_p as linear forms in (f, P) ----------
void upper(const J& all) { for (auto& key : KEYS) { init_star(all, key); const J& L = all[key]["lambda"]; const set<pair<int, int>> once(ACT.begin(), ACT.end()); REQUIRE(L.a.size() == ACT.size() && once.size() == ACT.size(), "pairs"); vector<K> lam, sl;
    for (auto& j : L.a) { lam.push_back(kj(j)); REQUIRE(sgn_(lam.back()) > 0, "multiplier"); }
    auto form = [&](const vector<vector<K>>& P, const vector<K>& f) { slacks(P, f, HS, K(Q(1, 2)), sl); K t(0); for (size_t p = 0; p < ACT.size(); p++) t = t+lam[p]*sl[pix(ACT[p].first, ACT[p].second)]; return t-DS*f[0]+P[N][N]*Q(1, 2); };
    vector<vector<K>> O(V, vector<K>(V, K(0))); vector<K> z(V, K(0)); for (int i = 0; i < V; i++) { auto f = z; f[i] = K(1); REQUIRE(zero(form(O, f)), "value identity"); }
    for (int a = 0; a < V; a++) for (int b = a; b < V; b++) { auto P = O; P[a][b] = P[b][a] = K(1); REQUIRE(zero(form(P, z)), "Gram identity"); } REQUIRE(basic(HS, true), "not basic g-composable"); REQUIRE(closed(key), "closed form"); cout << "upper: " << key << " identity with " << ACT.size() << " positive multipliers OK, basic and g-composable\n"; } }

template <class T> bool posdef(vector<vector<T>> M, int (*sg)(const T&), T (*iv)(const T&)) { int n = M.size();                                              // LDL^T pivots
  for (int k = 0; k < n; k++) { if (sg(M[k][k]) <= 0) return false; T f = iv(M[k][k]); for (int i = k+1; i < n; i++) { T g = M[i][k]*f; for (int j = k+1; j < n; j++) M[i][j] = M[i][j]-g*M[k][j]; } } return true; }
int sq(const Q& a) { return sgn(a); } Q iq(const Q& a) { return 1/a; }

// ---------- boxes ----------
typedef array<long, 2*N> B10; map<B10, bool> STORED; vector<B10> BALL;
void boxes(const vector<string>& fs) { size_t ng = 0; for (auto& fn : fs) { J d = load(fn); REQUIRE(d["N"].l() == N && d["scale"].l() == SC && rat(d["q"]) == QSTAR && rat(d["rho"]) == RHO, "header");
    for (auto& c : d["boxes"].a) { B10 B; REQUIRE((int)c["lo"].a.size() == N && (int)c["hi"].a.size() == N, "sizes"); for (int m = 0; m < N; m++) { B[m] = c["lo"][m].l(); B[N+m] = c["hi"][m].l(); REQUIRE(0 <= B[m] && B[m] < B[N+m], "box"); } STORED[B] = true; ng++;
      Z den = c["den"].n; REQUIRE(den > 0 && (int)c["P"].a.size() == V*(V+1)/2 && (int)c["f"].a.size() == N && (int)c["G"].a.size() == N, "sizes"); vector<vector<Z>> P(V, vector<Z>(V)); vector<vector<Q>> PQ(V, vector<Q>(V)); size_t it = 0;
      for (int r = 0; r < V; r++) for (int s = r; s < V; s++) { const J& e = c["P"][it++]; REQUIRE(e.t == 1, "integer"); P[r][s] = P[s][r] = e.n; PQ[r][s] = PQ[s][r] = e.n; } REQUIRE(posdef<Q>(PQ, sq, iq), "P not positive definite");
      REQUIRE(P[N][N]*QSTAR.get_den() >= 2*QSTAR.get_num()*den, "value below q"); for (auto& g : c["G"].a) { REQUIRE((int)g.a.size() == N, "sizes"); for (auto& e : g.a) REQUIRE(e.t == 1, "integer"); }
      vector<vector<Z>> P2(V, vector<Z>(V)); for (int a = 0; a < V; a++) for (int b = 0; b < V; b++) P2[a][b] = P[a][b]*(2*SC);
      for (int e = 0; e < 1<<N; e++) { vector<Z> f(V), X(V); long x[N]; f[0] = den*(2*SC); for (int m = 0; m < N; m++) x[m] = e>>m&1 ? B[N+m] : B[m];                                            // everything over 2048 den
        for (int i = 1; i < V; i++) { REQUIRE(c["f"][i-1].t == 1, "integer"); f[i] = c["f"][i-1].n*(2*SC); for (int m = 0; m < N; m++) f[i] += c["G"][i-1][m].n*(2*x[m]-B[m]-B[N+m]); }
        for (int j = 0; j < V; j++) { X[0] = 0; for (int i = 1; i < V; i++) X[i] = X[i-1]-2*x[i-1]*P[j][i-1]; for (int i = 0; i < V; i++) if (i != j) { Z t = f[i]-f[j]-(X[i]-X[j])-(P[i][i]+P[j][j]-2*P[i][j])*SC; REQUIRE(t >= 0, "interpolation inequality"); } REQUIRE(f[j]-P[j][j]*SC >= 0, "minimum inequality"); } } }
    for (auto& c : d["ball"].a) { B10 B; for (int m = 0; m < N; m++) { B[m] = c[0][m].l(); B[N+m] = c[1][m].l(); REQUIRE(0 <= B[m] && B[m] < B[N+m], "box"); } STORED[B] = false; BALL.push_back(B); } }
  cout << "boxes: " << ng << " Gram boxes at " << (1<<N) << " corners each OK\n"; }
void balls(const J& all) { vector<bool> ok(BALL.size(), false); for (auto& key : KEYS) { init_star(all, key); for (size_t b = 0; b < BALL.size(); b++) { bool in = true; for (int m = 0; m < N; m++) in = in && sgn_(K(Q(BALL[b][m])/SC+RHO)-HS[m]) >= 0 && sgn_(HS[m]-K(Q(BALL[b][N+m])/SC-RHO)) >= 0; if (in) ok[b] = true; } }
  for (bool b : ok) REQUIRE(b, "ball box outside the balls"); cout << "boxes: " << BALL.size() << " boxes inside the balls OK\n"; }

// ---------- cones ----------
void cones(const J& all, const vector<string>& fs, bool every) { set<tuple<string, int, int>> faces; const int up = V*(V+1)/2, nv = N+up-1, M = N-1; const Q half(1, 2); string cur; vector<vector<K>> A; vector<int> fr, pc; vector<K> sl; long total = 0;
  for (auto& fn : fs) { J d = load(fn); string key = d["key"].s; int r = d["coord"].l(), sg = d["sign"].l(); REQUIRE(find(KEYS.begin(), KEYS.end(), key) != KEYS.end() && r >= 0 && r < N && abs(sg) == 1 && d["scale"].l() == 64 && rat(d["rho"]) == RHO, "header"); faces.insert({key, r, sg});
    vector<int> f2; for (auto& j : d["free"].a) f2.push_back(j.l());
    auto split = [&](const vector<K>& x, bool hom, vector<vector<K>>& P, vector<K>& f) { P.assign(V, vector<K>(V, K(0))); f.assign(V, K(0)); if (!hom) f[0] = K(1); for (int i = 0; i < N; i++) f[i+1] = x[i]; int k = N; for (int a = 0; a < V; a++) for (int b = a; b < V; b++) if (a < N) { P[a][b] = P[b][a] = x[k++]; } if (!hom) P[N][N] = DS*Q(2); };
    if (key != cur) { cur = key; init_star(all, key); fr = f2; pc.clear(); vector<vector<K>> P; vector<K> f, x(nv, K(0)); A.assign(ACT.size(), vector<K>(nv+1, K(0)));   // s_p = 0 on the active pairs, solved for the unknowns that are not free
      split(x, false, P, f); slacks(P, f, HS, K(half), sl); for (size_t p = 0; p < ACT.size(); p++) A[p][nv] = K(0)-sl[pix(ACT[p].first, ACT[p].second)];
      for (int k = 0; k < nv; k++) { x[k] = K(1); split(x, true, P, f); x[k] = K(0); slacks(P, f, HS, K(half), sl); for (size_t p = 0; p < ACT.size(); p++) A[p][k] = sl[pix(ACT[p].first, ACT[p].second)]; }
      for (size_t k = 0; k < fr.size(); k++) REQUIRE(fr[k] >= 0 && fr[k] < nv && (k == 0 || fr[k-1] < fr[k]), "free set"); size_t row = 0;
      for (int k = 0; k < nv; k++) if (find(fr.begin(), fr.end(), k) == fr.end()) { size_t p = row; while (p < A.size() && zero(A[p][k])) p++; REQUIRE(p < A.size(), "free set"); swap(A[p], A[row]); K iv = inv(A[row][k]); for (auto& y : A[row]) y = y*iv;
        for (size_t q = 0; q < A.size(); q++) if (q != row && !zero(A[q][k])) { K m = A[q][k]; for (int c = 0; c <= nv; c++) A[q][c] = A[q][c]-m*A[row][c]; } pc.push_back(k); row++; }
      for (size_t q = row; q < A.size(); q++) for (auto& y : A[q]) REQUIRE(zero(y), "dependent rows"); } else REQUIRE(f2 == fr, "free set");
    vector<int> o; for (int m = 0; m < N; m++) if (m != r) o.push_back(m); vector<vector<long>> cubes; Z vol = 0, face = 1; for (int k = 0; k < M; k++) face *= 128;
    for (auto& c : d["cones"].a) { REQUIRE(c["den"].t == 1 && c["den"].n > 0, "den"); Q dn(1, c["den"].n); auto R = [&](const J& j) -> Q { REQUIRE(j.t == 1, "integer"); return Q(j.n)*dn; }; long al = c["alpha"].l(); REQUIRE(al > 0 && al <= 64 && (int)c["u"].a.size() == N && c["u"][r].l() == 64*sg, "cube");
      vector<long> cb(M+1); cb[M] = al; vector<Q> u(N); for (int m = 0; m < N; m++) { u[m] = Q(c["u"][m].l(), 64); u[m].canonicalize(); } for (int k = 0; k < M; k++) { cb[k] = c["u"][o[k]].l(); REQUIRE(labs(cb[k]) <= 64 && cb[k]-al >= -64 && cb[k]+al <= 64, "cube in face"); }
      for (auto& e : cubes) { bool sep = false; for (int k = 0; k < M; k++) sep |= labs(e[k]-cb[k]) >= e[M]+al; REQUIRE(sep, "cubes overlap"); } cubes.push_back(cb); Z w = 1; for (int k = 0; k < M; k++) w *= 2*al; vol += w;
      REQUIRE(c["beta"].a.size() == fr.size() && (int)c["P1"].a.size() == up && (int)c["f1"].a.size() == N && (int)c["phi"].a.size() == N && (int)c["G"].a.size() == N, "sizes"); for (auto& g : c["G"].a) REQUIRE((int)g.a.size() == M, "sizes");
      vector<K> x(nv, K(0)), f0, s0, sh, s1; for (size_t k = 0; k < fr.size(); k++) x[fr[k]] = K(R(c["beta"][k])); for (size_t q = 0; q < pc.size(); q++) { K s = A[q][nv]; for (size_t k = 0; k < fr.size(); k++) if (!zero(A[q][fr[k]])) s = s-A[q][fr[k]]*R(c["beta"][k]); x[pc[q]] = s; }
      vector<vector<K>> P0, P1(V, vector<K>(V, K(0))), PH = P1; split(x, false, P0, f0); vector<vector<Q>> PQ(V, vector<Q>(V)); size_t it = 0; for (int a = 0; a < V; a++) for (int b = a; b < V; b++) { PQ[a][b] = PQ[b][a] = R(c["P1"][it++]); P1[a][b] = P1[b][a] = K(PQ[a][b]); }
      REQUIRE(posdef<K>(P0, sgn_, inv) && posdef<Q>(PQ, sq, iq), "P0 or P1 not positive definite"); for (int a = 0; a < V; a++) for (int b = 0; b < V; b++) PH[a][b] = (P0[a][b]+P1[a][b])*half;
      REQUIRE(zero(P0[N][N]-DS*Q(2)) && sgn_(P1[N][N]-DS*Q(2)) > 0, "value"); slacks(P0, f0, HS, K(half), s0); for (auto& y : s0) REQUIRE(sgn_(y) >= 0, "tau = 0");
      for (int e = 0; e < 1<<M; e++) { vector<Q> eta(N); for (int k = 0; k < M; k++) { eta[o[k]] = Q(e>>k&1 ? al : -al, 64); eta[o[k]].canonicalize(); } vector<K> h1 = HS, hh = HS, F1(V, K(1)), FH(V, K(1)); for (int m = 0; m < N; m++) { Q t = RHO*(u[m]+eta[m]); h1[m] = h1[m]+K(t); hh[m] = hh[m]+K(t/2); }
        for (int i = 1; i < V; i++) { Q t = R(c["f1"][i-1]); for (int k = 0; k < M; k++) t += R(c["G"][i-1][k])*eta[o[k]]; F1[i] = K(t); FH[i] = (f0[i]+F1[i])*half+K(R(c["phi"][i-1])/4); }
        slacks(P1, F1, h1, K(half), s1); slacks(PH, FH, hh, K(half), sh);                                         // p(tau) = B0 (1-tau)^2 + B1 tau(1-tau) + B2 tau^2
        for (size_t k = 0; k < s0.size(); k++) { REQUIRE(sgn_(s1[k]) >= 0, "tau = 1"); REQUIRE(sgn_(sh[k]*Q(4)-s0[k]-s1[k]) >= 0, "middle coefficient"); } } }
    REQUIRE(vol == face, "cubes do not fill the face"); total += cubes.size(); }
  if (every) REQUIRE(faces.size() == 2*N*KEYS.size(), "not all faces given"); cout << "cones: " << total << " cones on " << faces.size() << " faces OK" << (every ? ", all faces present" : "") << "\n"; }

// ---------- one-dimensional tests and covers ----------
map<string, long> CNT; vector<Q> RAD; vector<pair<long, long>> TH2;
bool huber(const B10& b) { Q s = 0; for (int m = 0; m < N; m++) s += Q(b[N+m])/SC; return 1/(1+2*s) >= QSTAR; }
bool over(const B10& b, int m) { if (b[m] <= SC) return false; Q l = Q(b[m])/SC-1, s = 1, t = 1; for (int k = 0; k < N; k++) { if (k > m) s += Q(b[N+k])/SC; if (k < m) t += 2*Q(b[N+k])/SC; } return l*l/(s*s*t) >= QSTAR; }
bool quad(const B10& b, const Q& mu) { Q p = 1; for (int m = 0; m < N; m++) { Q x = 1-mu*Q(b[m])/SC, y = 1-mu*Q(b[N+m])/SC; if (sgn(x)*sgn(y) <= 0) return false; p *= min(abs(x), abs(y)); } return mu*p*p >= QSTAR; }
bool two(const B10& b, const Q& A, const Q& B) { REQUIRE(A > 0 && A <= 1 && B > 0, "thresholds"); Q lo = 1, hi = 1; for (int k = 0; k < N; k++) { vector<Q> E = {lo, hi}; if (lo <= A && A <= hi) E.push_back(A); if (lo <= -B && -B <= hi) E.push_back(-B); bool first = true; Q nl, nh;
    for (auto& x : E) for (int s = 0; s < 2; s++) { Q g = x > A ? A : x < -B ? Q(-B) : x, y = x-Q(b[k+s*N])/SC*g; if (first || y < nl) nl = y; if (first || y > nh) nh = y; first = false; } lo = nl; hi = nh; }
  if (lo <= 0 && hi >= 0) return false; Q g = lo > 0 ? min(lo, A) : min(Q(-hi), B); return g*g/2 >= QSTAR*(A-A*A/2); }
const double QD = QN*1e-7*(1+1e-9);
bool exclude(const B10& b) { double l[N], u[N], S = 0; for (int m = 0; m < N; m++) { l[m] = b[m]/1024.; u[m] = b[N+m]/1024.; S += u[m]; } bool pos = *min_element(l, l+N) >= 0;                             // Huber and overshoot need h >= 0
  if (pos && 1/(1+2*S) >= QD && huber(b)) { CNT["Huber"]++; return true; }
  for (int m = 0; pos && m < N; m++) { double s = 1, t = 1; for (int k = 0; k < N; k++) { if (k > m) s += u[k]; if (k < m) t += 2*u[k]; } if (l[m] > 1 && (l[m]-1)*(l[m]-1)/(s*s*t) >= QD && over(b, m)) { CNT["overshoot"]++; return true; } }
  for (auto& r : RAD) { double mu = 1/r.get_d(), p = 1; for (int m = 0; m < N; m++) { double x = 1-mu*l[m], y = 1-mu*u[m]; p *= x*y > 0 ? min(fabs(x), fabs(y)) : 0; } if (mu*p*p >= QD && quad(b, 1/r)) { CNT["quadratic"]++; return true; } }
  for (auto [ia, ib] : TH2) { double A = ia/256., B = ib/256., lo = 1, hi = 1; for (int k = 0; k < N; k++) { double nl = 1e300, nh = -1e300; for (double x : {lo, hi, clamp(A, lo, hi), clamp(-B, lo, hi)}) for (double t : {l[k], u[k]}) { double y = x-t*clamp(x, -B, A); nl = min(nl, y); nh = max(nh, y); } lo = nl; hi = nh; }
    double g = lo > 0 ? min(lo, A) : hi < 0 ? min(-hi, B) : 0; if (g*g/(2*A-A*A) >= QD && two(b, Q(ia)/256, Q(ib)/256)) { CNT["two-threshold"]++; return true; } }
  return false; }
void exterior_and_tests() { Q r = 1; for (int k = 0; k <= N; k++, r *= Q(5, 3)) { if (k < N) REQUIRE(r*Q(5, 4) <= r*Q(5, 3)*Q(3, 4), "windows"); REQUIRE(r*Q(5, 4) < 4096, "windows"); Q e = Q(4096)/r-1, p = 1; for (int m = 0; m < N-1; m++) p /= 16; REQUIRE(e*e*p/r > QSTAR, "exterior"); }
  for (int k = 0; k <= 80; k++) { Q q(16+k, 16); q.canonicalize(); RAD.push_back(q); } for (double x = 6.2; x < 5200; x *= 1.12) { Q q(lround(64*x), 64); q.canonicalize(); RAD.push_back(q); }
  for (int i = 0; i < 26; i++) for (int j = 0; j < 26; j++) TH2.push_back({lround(256*0.03*pow(1/0.03, i/25.)), lround(256*0.02*pow(75., j/25.))}); for (int i = 0; i <= 40; i++) TH2.push_back({lround(256*0.02*pow(50., i/40.)), 2048}); 
  for (int i = 0; i < 45; i++) for (int j = 0; j < 45; j++) TH2.push_back({lround(256*0.05*pow(20., i/44.)), lround(256*0.05*pow(40., j/44.))}); for (int i = 0; i <= 90; i++) TH2.push_back({lround(256*0.05*pow(20., i/90.)), 2048}); }   // finer list, tried last
Z volume(const B10& b) { Z v = 1; for (int m = 0; m < N; m++) v *= b[N+m]-b[m]; return v; }
void signed_cover() { exterior_and_tests(); vector<B10> st; Z vol = 0, tot = (1<<N)-1; for (int m = 0; m < N; m++) tot *= 4096*SC;
  for (int o = 1; o < 1<<N; o++) { B10 b; for (int m = 0; m < N; m++) { b[m] = o>>m&1 ? -4096*SC : 0; b[N+m] = o>>m&1 ? 0 : 4096*SC; } st.push_back(b); }
  while (!st.empty()) { REQUIRE(st.size() < 100000, "too many open boxes"); B10 b = st.back(); st.pop_back(); if (exclude(b)) { vol += volume(b); continue; }
    int d = 0; double best = -1; for (int m = 0; m < N; m++) { double x = min(labs(b[m]), labs(b[N+m]))/1024., y = max(labs(b[m]), labs(b[N+m]))/1024., t = log2(1+y)-log2(1+x); if (t > best) { best = t; d = m; } }
    long x = min(labs(b[d]), labs(b[N+d])), y = max(labs(b[d]), labs(b[N+d])); REQUIRE(y-x >= 2, "uncovered box"); long g = lround(1024*(sqrt((1+x/1024.)*(1+y/1024.))-1)); if (y-x > 2048) g = g/256*256; if (g <= x || g >= y) g = (x+y)/2;
    if (b[d] < 0) g = -g; B10 e = b; b[N+d] = g; e[d] = g; st.push_back(b); st.push_back(e); }
  REQUIRE(vol == tot, "volume"); cout << "signed: exterior OK; [-4096,4096]^" << N << " with some step <= 0 covered by"; for (auto& [k, n] : CNT) cout << " " << n << " " << k << ","; cout << " no stored data\n"; }
void cover(const J& all, const vector<string>& fs) { boxes(fs); balls(all); exterior_and_tests(); B10 root; for (int m = 0; m < N; m++) { root[m] = 0; root[N+m] = 4096*SC; } vector<B10> st{root}; long g = 0, c = 0; Z vol = 0, tot = 1; for (int m = 0; m < N; m++) tot *= 4096*SC;
  while (!st.empty()) { B10 b = st.back(); st.pop_back(); auto it = STORED.find(b); if (it != STORED.end() && !it->second) { vol += volume(b); c++; continue; } if (exclude(b)) { vol += volume(b); continue; } if (it != STORED.end()) { vol += volume(b); g++; continue; }
    int d = 0; for (int m = 1; m < N; m++) if (b[N+m]-b[m] > b[N+d]-b[d]) d = m; REQUIRE(b[N+d]-b[d] > 1, "uncovered box"); long mid = (b[d]+b[N+d])/2; B10 e = b; b[N+d] = mid; e[d] = mid; st.push_back(b); st.push_back(e); }
  REQUIRE(vol == tot, "volume"); cout << "cover: exterior OK; [0,4096]^" << N << " covered by"; for (auto& [k, n] : CNT) cout << " " << n << " " << k << ","; cout << " " << g << " Gram boxes, " << c << " ball boxes\n"; }

int main(int n, char** v) { REQUIRE(n >= 2 && N >= 2 && N <= 5, "usage"); string m = v[1]; if (m == "signed") { signed_cover(); return 0; } REQUIRE(n >= 3, "usage"); J all = load(v[2]); vector<string> fs(v+3, v+n);
  if (m == "upper") { upper(all); return 0; } REQUIRE(!fs.empty(), "no files"); if (m == "cones" || m == "allcones") cones(all, fs, m == "allcones"); else if (m == "cover") cover(all, fs); else REQUIRE(false, "mode"); return 0; }
