// Second verifier for the five-step theorem. Exact arithmetic only (GMP). Written separately from the Python builder.
//   clang++ -O2 -std=c++20 -I/opt/homebrew/include -L/opt/homebrew/lib verify.cpp -lgmpxx -lgmp -o verify
//   ./verify upper GRAM.json            dual certificate: the worst case at h* is at most C
//   ./verify boxes FILE...              every stored box, inequalities (2.1) at its 32 corners from points and gradients
//   ./verify cones FILE...              every stored cone, (2.1) at 16 corners and tau = 0, 1/2, 1; partition of the face
//   ./verify signed                     exterior, and every schedule in the cube with a step <= 0
//   ./verify allcones FILE...           the same, and all ten faces must be among the files
//   ./verify cover FILE...              all box checks, exterior, and the subdivision tree of [0,4096]^5 down to the stored boxes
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
#define STEPS 5                                          // -DSTEPS=4: only the mode "signed" is meaningful
#endif
const int N = STEPS, V = N+2; const long SC = 1024;           // nodes 0..6: x*, x_0..x_5; box corners over 1024
const Q QSTAR = N == 5 ? Q(2407109, 100000000) : Q(155851, 5000000), RHO(5, 64);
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
Q rat(const J& j) { Q q(j[0].n, j[1].n); REQUIRE(j[1].n != 0, "denominator"); q.canonicalize(); return q; }

// ---------- K = Q[t]/(t^4 - 46 t^2 + 17), evaluated at the root theta in (0.61039577, 0.61039578) ----------
struct K { array<Q, 4> c; K(Q a = 0) { c[0] = a; } K(Q a, Q b, Q d, Q e) : c{a, b, d, e} {} };
K operator+(const K& a, const K& b) { K r; for (int i = 0; i < 4; i++) r.c[i] = a.c[i]+b.c[i]; return r; }
K operator-(const K& a, const K& b) { K r; for (int i = 0; i < 4; i++) r.c[i] = a.c[i]-b.c[i]; return r; }
K operator*(const K& a, const Q& b) { K r; for (int i = 0; i < 4; i++) r.c[i] = a.c[i]*b; return r; }
K operator*(const K& a, const K& b) { Q p[7]; for (int i = 0; i < 4; i++) if (a.c[i] != 0) for (int j = 0; j < 4; j++) if (b.c[j] != 0) p[i+j] += a.c[i]*b.c[j];
  for (int d = 6; d >= 4; d--) { p[d-2] += 46*p[d]; p[d-4] -= 17*p[d]; } return K(p[0], p[1], p[2], p[3]); }
bool zero(const K& a) { return a.c[0] == 0 && a.c[1] == 0 && a.c[2] == 0 && a.c[3] == 0; }
Q TL[4], TH[4];                                          // enclosures of theta^k
Q poly(const Q& t) { return ((t*t-46)*t*t+17); }
void init_root() { Q lo(61039577, 100000000), hi(61039578, 100000000); lo.canonicalize(); hi.canonicalize();
  // poly is decreasing on (0, sqrt 23), so a sign change isolates the only root there
  REQUIRE(poly(lo) > 0 && poly(hi) < 0, "root bracket"); for (int i = 0; i < 230; i++) { Q m = (lo+hi)/2; (poly(m) > 0 ? lo : hi) = m; }
  TL[0] = TH[0] = 1; for (int k = 1; k < 4; k++) { TL[k] = TL[k-1]*lo; TH[k] = TH[k-1]*hi; } }
int sgn_(const K& a) { if (zero(a)) return 0; Q l = 0, h = 0; for (int k = 0; k < 4; k++) { int s = sgn(a.c[k]); if (s > 0) { l += a.c[k]*TL[k]; h += a.c[k]*TH[k]; } else if (s < 0) { l += a.c[k]*TH[k]; h += a.c[k]*TL[k]; } }
  REQUIRE(l > 0 || h < 0, "sign not decided at 2^-256"); return l > 0 ? 1 : -1; }
K inv(const K& a) {                                      // solve a x = 1 by linear algebra over Q
  Q m[4][5]; K t[4] = {K(1), K(0, 1, 0, 0), K(0, 0, 1, 0), K(0, 0, 0, 1)}; for (int j = 0; j < 4; j++) { K p = a*t[j]; for (int i = 0; i < 4; i++) m[i][j] = p.c[i]; } m[0][4] = 1;
  for (int c = 0; c < 4; c++) { int p = c; while (p < 4 && m[p][c] == 0) p++; REQUIRE(p < 4, "not invertible"); for (int j = 0; j < 5; j++) swap(m[c][j], m[p][j]);
    Q f = 1/m[c][c]; for (int j = 0; j < 5; j++) m[c][j] *= f; for (int i = 0; i < 4; i++) if (i != c && m[i][c] != 0) { Q g = m[i][c]; for (int j = 0; j < 5; j++) m[i][j] -= g*m[c][j]; } }
  return K(m[0][4], m[1][4], m[2][4], m[3][4]); }

K HS[5], CS, W[6];                                     // h*, C, and w with w_6 = -1
void init_star() { init_root(); K r2(Q(23, 16), 0, Q(-1, 16), 0); REQUIRE(zero(r2*r2-K(2)) && sgn_(r2) > 0, "sqrt 2");
  HS[0] = HS[2] = r2; HS[1] = K(2); HS[3] = K(0, Q(47, 8), 0, Q(-1, 8)); HS[4] = K(Q(3, 2)); CS = K(Q(-1, 32), Q(-1, 32), Q(7, 32), Q(-1, 32));
  K s(0); for (auto& h : HS) s = s+h; REQUIRE(zero(CS*(K(2)+s*Q(4))-K(1)), "C (2 + 4 sum h) = 1"); REQUIRE(sgn_(K(QSTAR)-CS) > 0, "q* > C");
  REQUIRE(zero(HS[3]*HS[3]-K(7)-r2*Q(4)) && sgn_(HS[3]) > 0, "h_3 = sqrt(7 + 4 sqrt 2)"); }

// Slacks of (2.1) from the definition: z_0 = 0, z_{k+1} = b_0 - sum_{m<k} h_m b_{m+1}, g_i = b_i, g_0 = 0, P the Gram matrix of b.
template <class T> void slacks(const vector<vector<T>>& P, const vector<T>& f, const vector<T>& h, const T& half, vector<T>& out) {
  static thread_local vector<vector<T>> G; G.assign(V, vector<T>(V, T(0)));                      // G[j][i] = <g_j, z_i>
  for (int j = 1; j < V; j++) { T s = P[j][0]; G[j][1] = s; for (int k = 1; k <= N; k++) { s = s-h[k-1]*P[j][k]; G[j][k+1] = s; } }
  out.clear(); for (int i = 0; i < V; i++) for (int j = 0; j < V; j++) if (i != j) {
    T n2 = T(0); if (i) n2 = n2+P[i][i]; if (j) n2 = n2+P[j][j]; if (i && j) n2 = n2-P[i][j]-P[i][j];
    out.push_back(f[i]-f[j]-(j ? G[j][i]-G[j][j] : T(0))-n2*half); } }

// ---------- upper bound ----------
void upper(const string& fn) { J s = load(fn)["schedules"]["N5"]; auto k = [&](const J& j) { REQUIRE(j.a.size() == 4, "degree"); return K(rat(j[0]), rat(j[1]), rat(j[2]), rat(j[3])); };
  for (int m = 0; m < N; m++) REQUIRE(zero(k(s["stepsizes"][m])-HS[m]), "h*"); REQUIRE(zero(k(s["rate_C_star"])-CS), "C");
  // C |b_0|^2 + sum lam_p <M_p, P> - |sum w_a b_a|^2 / 2 = 0 for every symmetric P: test on the basis E_ab + E_ba
  size_t np = s["active_pairs"].a.size(); REQUIRE(np == s["multipliers_lambda"].a.size(), "lengths"); vector<K> lam; vector<K> flow(V, K(0)), w;
  for (int a = 0; a < V; a++) w.push_back(k(s["rank1_vector_w"][a])); for (size_t p = 0; p < np; p++) lam.push_back(k(s["multipliers_lambda"][p]));
  vector<K> h(HS, HS+N), f0(V, K(0)), sl; set<pair<long, long>> seen;
  for (size_t p = 0; p < np; p++) { long i = s["active_pairs"][p][0].l(), j = s["active_pairs"][p][1].l(); REQUIRE(i >= 0 && j >= 0 && i < V && j < V && i != j && seen.insert({i, j}).second, "pair");
    REQUIRE(sgn_(lam[p]) > 0, "multiplier"); flow[i] = flow[i]+lam[p]; flow[j] = flow[j]-lam[p]; }
  for (int v = 0; v < V; v++) REQUIRE(zero(flow[v]-K(v == 0 ? 1 : v == V-1 ? -1 : 0)), "flow");
  for (int a = 0; a < V; a++) for (int b = a; b < V; b++) { vector<vector<K>> P(V, vector<K>(V, K(0))); P[a][b] = P[b][a] = K(1); slacks(P, f0, h, K(Q(1, 2)), sl);
    K t(0); size_t ix = 0; for (int i = 0; i < V; i++) for (int j = 0; j < V; j++) if (i != j) { for (size_t p = 0; p < np; p++) if (s["active_pairs"][p][0].l() == i && s["active_pairs"][p][1].l() == j) t = t-lam[p]*sl[ix]; ix++; }
    if (a == 0 && b == 0) t = t+CS; t = t-w[a]*w[b]*(a == b ? Q(1, 2) : Q(1)); REQUIRE(zero(t), "Gram identity"); }
  cout << "upper: dual certificate with " << np << " multipliers OK\n"; }

// ---------- boxes ----------
struct Box { array<long, 2*N> c; bool gram; };
vector<Box> BOXES;
template <class T> bool posdef(vector<vector<T>> M, int (*sg)(const T&), T (*iv)(const T&)) { int n = M.size(); // LDL^T pivots
  for (int k = 0; k < n; k++) { if (sg(M[k][k]) <= 0) return false; T f = iv(M[k][k]); for (int i = k+1; i < n; i++) { T g = M[i][k]*f; for (int j = k+1; j < n; j++) M[i][j] = M[i][j]-g*M[k][j]; } } return true; }
int sq(const Q& a) { return sgn(a); } Q iq(const Q& a) { return 1/a; }
bool in_ball(const array<long, 2*N>& c) { for (int m = 0; m < N; m++) { K a(Q(c[m])/SC), b(Q(c[N+m])/SC); if (sgn_(a-HS[m]+K(RHO)) < 0 || sgn_(HS[m]+K(RHO)-b) < 0) return false; } return true; }
void boxes(const vector<string>& fs, bool check) { size_t ng = 0, nc = 0; for (auto& fn : fs) { J d = load(fn); REQUIRE(d["N"].l() == N && d["scale"].l() == SC && Q(d["q"][0].n, d["q"][1].n) == QSTAR, "header");
    for (auto& c : d["boxes"].a) { Box B; B.gram = true; for (int m = 0; m < N; m++) { B.c[m] = c["lo"][m].l(); B.c[N+m] = c["hi"][m].l(); REQUIRE(0 <= B.c[m] && B.c[m] < B.c[N+m], "box"); } BOXES.push_back(B); ng++; if (!check) continue;
      long piv = c["piv"].l(); Z vd = c["vden"].n, den = c["den"].n; REQUIRE(1 <= piv && piv <= N+1 && vd > 0 && den > 0, "ranges");
      // Q positive definite with Q_00 = 1, P = U Q U^T: node vector b_piv = -sum v_c b_c over the other six
      vector<vector<Z>> q(V-1, vector<Z>(V-1)), P(V, vector<Z>(V)); size_t it = 0; REQUIRE(c["Q"].a.size() == 21 && c["v"].a.size() == 6 && c["f"].a.size() == 6 && c["G"].a.size() == 6, "sizes");
      for (int r = 0; r < V-1; r++) for (int s = r; s < V-1; s++) q[r][s] = q[s][r] = c["Q"][it++].n; REQUIRE(q[0][0] == den, "Q00");
      vector<vector<Q>> qq(V-1, vector<Q>(V-1)); for (int r = 0; r < V-1; r++) for (int s = 0; s < V-1; s++) qq[r][s] = q[r][s]; REQUIRE(posdef<Q>(qq, sq, iq), "Q not positive definite");
      vector<int> keep; for (int a = 0; a < V; a++) if (a != piv) keep.push_back(a); Z all = 0; vector<Z> pv(V-1);
      for (int s = 0; s < V-1; s++) { for (int r = 0; r < V-1; r++) pv[s] -= c["v"][r].n*q[r][s]; all -= pv[s]*c["v"][s].n; }
      for (int r = 0; r < V-1; r++) { for (int s = 0; s < V-1; s++) P[keep[r]][keep[s]] = q[r][s]*vd*vd; P[keep[r]][piv] = P[piv][keep[r]] = pv[r]*vd; } P[piv][piv] = all;   // over D = vd^2 den
      // at a corner h: 2048 D * slack in integers; f = f0 + G (h - centre)
      Z D = vd*vd; vector<Z> f(V), hh(N), sl; vector<vector<Z>> PS(V, vector<Z>(V)); for (int a = 0; a < V; a++) for (int b = 0; b < V; b++) PS[a][b] = P[a][b]*(b ? Z(2) : Z(2*SC));
      for (int e = 0; e < 1<<N; e++) { long x[N], y[N]; for (int m = 0; m < N; m++) { x[m] = e>>m&1 ? B.c[N+m] : B.c[m]; y[m] = 2*x[m]-B.c[m]-B.c[N+m]; }                       // h = x/1024, h - centre = y/2048
        f[0] = 0; for (int i = 1; i < V; i++) { f[i] = c["f"][i-1].n*(2*SC); for (int m = 0; m < N; m++) f[i] += c["G"][i-1][m].n*y[m]; }
        REQUIRE(f[V-1]*QSTAR.get_den() >= QSTAR.get_num()*den*(2*SC), "value below q*");
        vector<vector<Z>> G(V, vector<Z>(V)); for (int j = 1; j < V; j++) { Z s = P[j][0]*(2*SC); G[j][1] = s; for (int k = 1; k <= N; k++) { s -= 2*x[k-1]*P[j][k]; G[j][k+1] = s; } }
        for (int i = 0; i < V; i++) for (int j = 0; j < V; j++) if (i != j) { Z n2 = 0; if (i) n2 += P[i][i]; if (j) n2 += P[j][j]; if (i && j) n2 -= 2*P[i][j]; Z t = (f[i]-f[j])*D-n2*SC; if (j) t -= G[j][i]-G[j][j]; REQUIRE(t >= 0, "interpolation inequality"); } } }
    for (auto& c : d["collar"].a) { Box B; B.gram = false; for (int m = 0; m < N; m++) { B.c[m] = c[0][m].l(); B.c[N+m] = c[1][m].l(); } if (check) REQUIRE(in_ball(B.c), "ball box outside the ball"); BOXES.push_back(B); nc++; } }
  if (check) cout << "boxes: " << ng << " Gram boxes at 32 corners each, " << nc << " boxes inside the ball OK\n"; }

// ---------- cones ----------
void cones(const vector<string>& fs, bool all) { vector<K> hs(HS, HS+N); const K HALF(Q(1, 2));
  J g = load("../certificates/obsf_exact_gram_certificates.json")["schedules"]["N5"]; for (int a = 0; a < V-1; a++) { auto& j = g["rank1_vector_w"][a]; W[a] = K(rat(j[0]), rat(j[1]), rat(j[2]), rat(j[3])); }
  vector<pair<int, int>> qp; for (int r = 0; r < V-1; r++) for (int s = r; s < V-1; s++) if (s) qp.push_back({r, s});
  auto lift = [&](const vector<vector<K>>& q) { vector<vector<K>> P(V, vector<K>(V, K(0))); for (int a = 0; a < V-1; a++) for (int b = 0; b < V-1; b++) P[a][b] = q[a][b];   // b_6 = sum w_a b_a
    for (int b = 0; b < V-1; b++) { for (int a = 0; a < V-1; a++) P[V-1][b] = P[V-1][b]+W[a]*q[a][b]; P[b][V-1] = P[V-1][b]; } for (int b = 0; b < V-1; b++) P[V-1][V-1] = P[V-1][V-1]+W[b]*P[V-1][b]; return P; };
  const int nv = N+20; vector<K> sl; auto at0 = [&](const vector<K>& x, bool hom) { vector<vector<K>> q(V-1, vector<K>(V-1, K(0))); if (!hom) q[0][0] = K(1); for (int k = 0; k < 20; k++) q[qp[k].first][qp[k].second] = q[qp[k].second][qp[k].first] = x[N+k];
    vector<K> f(V, K(0)); for (int i = 0; i < N; i++) f[i+1] = x[i]; if (!hom) f[V-1] = CS; slacks(lift(q), f, hs, HALF, sl); return sl; };
  auto pix = [](int i, int j) { return i*(V-1)+(j > i ? j-1 : j); };
  vector<int> act; for (auto& p : g["active_pairs"].a) act.push_back(pix(p[0].l(), p[1].l()));
  vector<vector<K>> A(act.size(), vector<K>(nv+1, K(0))); { vector<K> x(nv, K(0)); auto c = at0(x, false); for (size_t r = 0; r < act.size(); r++) A[r][nv] = K(0)-c[act[r]]; for (int k = 0; k < nv; k++) { x[k] = K(1); c = at0(x, true); x[k] = K(0); for (size_t r = 0; r < act.size(); r++) A[r][k] = c[act[r]]; } }
  set<pair<int, int>> faces; bool ready = false; vector<int> fr, pc;                 // solve for the other unknowns in terms of the stored free ones
  for (auto& fn : fs) { J d = load(fn); int r = d["coord"].l(), sg = d["sign"].l(); REQUIRE(d["key"].s == "N5" && r >= 0 && r < N && abs(sg) == 1 && d["scale"].l() == 64 && Q(d["rho"][0].n, d["rho"][1].n) == RHO, "header");
    faces.insert({r, sg}); vector<int> f2; for (auto& j : d["free"].a) f2.push_back(j.l());
    REQUIRE(f2.size() == 10, "free set"); for (size_t k = 0; k < f2.size(); k++) REQUIRE(f2[k] >= 0 && f2[k] < nv && (k == 0 || f2[k-1] < f2[k]), "free set");
    if (!ready) { ready = true; fr = f2; vector<int> ord; for (int k = 0; k < nv; k++) if (find(fr.begin(), fr.end(), k) == fr.end()) ord.push_back(k); size_t row = 0;
      for (int k : ord) { size_t p = row; while (p < A.size() && zero(A[p][k])) p++; REQUIRE(p < A.size(), "free set"); swap(A[p], A[row]); K iv = inv(A[row][k]); for (auto& y : A[row]) y = y*iv; for (size_t q = 0; q < A.size(); q++) if (q != row && !zero(A[q][k])) { K m = A[q][k]; for (int c = 0; c <= nv; c++) A[q][c] = A[q][c]-m*A[row][c]; } pc.push_back(k); row++; }
      for (size_t q = row; q < A.size(); q++) for (auto& y : A[q]) REQUIRE(zero(y), "dependent rows"); } else REQUIRE(f2 == fr, "free set");
    vector<int> o; for (int m = 0; m < N; m++) if (m != r) o.push_back(m); vector<array<long, 5>> cubes; Z vol = 0; long most = 0;
    for (auto& c : d["cones"].a) { Q dn(1, c["den"].n); dn.canonicalize(); REQUIRE(c["den"].n > 0, "den"); auto R = [&](const J& j) -> Q { return Q(j.n)*dn; }; long al = c["alpha"].l(); REQUIRE(al > 0 && al <= 64, "alpha"); array<long, 5> cb; cb[4] = al; vector<Q> u(N);
      REQUIRE(c["u"][r].l() == 64*sg, "face"); for (int m = 0; m < N; m++) u[m] = Q(c["u"][m].l())/64; for (int k = 0; k < 4; k++) { cb[k] = c["u"][o[k]].l(); REQUIRE(cb[k] >= -64 && cb[k] <= 64 && cb[k]-al >= -64 && cb[k]+al <= 64, "cube in face"); }
      for (auto& e : cubes) { bool sep = false; for (int k = 0; k < 4; k++) sep |= labs(e[k]-cb[k]) >= e[4]+al; REQUIRE(sep, "cubes overlap"); } cubes.push_back(cb); vol += Z(2*al)*(2*al)*(2*al)*(2*al); most = max(most, al);
      REQUIRE(c["beta"].a.size() == fr.size() && c["Q1"].a.size() == 20 && c["f1"].a.size() == 6 && c["phi"].a.size() == 6 && c["G"].a.size() == 6, "sizes");
      vector<K> x(nv, K(0)); for (size_t k = 0; k < fr.size(); k++) x[fr[k]] = K(R(c["beta"][k])); for (size_t q = 0; q < pc.size(); q++) { K s = A[q][nv]; for (size_t k = 0; k < fr.size(); k++) s = s-A[q][fr[k]]*x[fr[k]]; x[pc[q]] = s; }
      vector<vector<K>> q0(V-1, vector<K>(V-1, K(0))), q1 = q0, qh = q0; q0[0][0] = q1[0][0] = K(1); for (int k = 0; k < 20; k++) { auto [a, b] = qp[k]; q0[a][b] = q0[b][a] = x[N+k]; q1[a][b] = q1[b][a] = K(R(c["Q1"][k])); }
      REQUIRE(posdef<K>(q0, sgn_, inv) && posdef<K>(q1, sgn_, inv), "Q0 or Q1 not positive definite"); for (int a = 0; a < V-1; a++) for (int b = 0; b < V-1; b++) qh[a][b] = (q0[a][b]+q1[a][b])*Q(1, 2);
      auto P0 = lift(q0), P1 = lift(q1), PH = lift(qh); vector<K> f0(V, K(0)); for (int i = 0; i < N; i++) f0[i+1] = x[i]; f0[V-1] = CS; vector<K> s0, sh, s1; slacks(P0, f0, hs, HALF, s0); for (auto& y : s0) REQUIRE(sgn_(y) >= 0, "tau = 0");
      for (int e = 0; e < 16; e++) { vector<Q> eta(N); for (int k = 0; k < 4; k++) eta[o[k]] = Q(e>>k&1 ? al : -al)/64; vector<K> h1 = hs, hh = hs, F1(V, K(0)), FH(V, K(0)); for (int m = 0; m < N; m++) { Q t = RHO*(u[m]+eta[m]); h1[m] = h1[m]+K(t); hh[m] = hh[m]+K(t/2); }
        for (int i = 1; i < V; i++) { Q t = R(c["f1"][i-1]); for (int k = 0; k < 4; k++) t += R(c["G"][i-1][k])*eta[o[k]]; F1[i] = K(t); FH[i] = (f0[i]+F1[i])*Q(1, 2)+K(R(c["phi"][i-1])/4); }
        slacks(P1, F1, h1, HALF, s1); slacks(PH, FH, hh, HALF, sh);
        // p(tau) = B0 (1-tau)^2 + B1 tau(1-tau) + B2 tau^2 with B0 = p(0), B2 = p(1), B1 = 4 p(1/2) - p(0) - p(1)
        for (size_t k = 0; k < s0.size(); k++) { REQUIRE(sgn_(s1[k]) >= 0, "tau = 1"); REQUIRE(sgn_(sh[k]*Q(4)-s0[k]-s1[k]) >= 0, "middle coefficient"); }
        K v1 = F1[V-1]-CS, vh = FH[V-1]-CS; REQUIRE(sgn_(v1) > 0 && sgn_(vh*Q(4)-v1) > 0, "value"); } }            // (f - C)/tau is affine: values v1 at 1 and 4 vh - v1 at 0
    REQUIRE(vol == Z(128)*128*128*128, "cubes do not fill the face"); cout << "cones: " << fn.substr(fn.rfind('/')+1) << ": " << cubes.size() << " cones OK, face filled, largest half-width " << most << "/64\n" << flush; }
  if (all) { REQUIRE(faces.size() == 2*N, "not all ten faces given"); cout << "cones: all ten faces complete\n"; } }

// ---------- cover ----------
typedef array<long, 2*N> B10; map<B10, bool> STORED; map<string, long> CNT; vector<Q> RAD; vector<pair<long, long>> TH2;
bool huber(const B10& b) { Q s = 0; for (int m = 0; m < N; m++) s += Q(b[N+m])/SC; return 1/(2*(1+2*s)) >= QSTAR; }
bool over(const B10& b, int m) { if (b[m] <= SC) return false; Q l = Q(b[m])/SC-1, s = 1, t = 1; for (int k = 0; k < N; k++) { if (k < m) s += Q(b[N+k])/SC; if (k > m) t += 2*Q(b[N+k])/SC; } return l*l/(2*s*s*t) >= QSTAR; }
bool quad(const B10& b, const Q& mu) { Q p = 1; for (int m = 0; m < N; m++) { Q x = 1-mu*Q(b[m])/SC, y = 1-mu*Q(b[N+m])/SC; if (sgn(x)*sgn(y) <= 0) return false; p *= min(abs(x), abs(y)); } return mu/2*p*p >= QSTAR; }
bool two(const B10& b, const Q& A, const Q& B) { Q lo = 1, hi = 1; for (int k = 0; k < N; k++) { vector<Q> E = {lo, hi}; if (lo <= A && A <= hi) E.push_back(A); if (lo <= -B && -B <= hi) E.push_back(-B); bool first = true; Q nl, nh;
    for (auto& x : E) for (int s = 0; s < 2; s++) { Q g = x > A ? A : x < -B ? Q(-B) : x, y = x-Q(b[k+s*N])/SC*g; if (first || y < nl) nl = y; if (first || y > nh) nh = y; first = false; } lo = nl; hi = nh; }
  Q x = lo > 0 ? lo : hi < 0 ? hi : Q(0), v = x > A ? Q(A*x-A*A/2) : x < -B ? Q(-B*x-B*B/2) : Q(x*x/2); return v >= QSTAR; }
const double QD = (N == 5 ? 2407109e-8 : 155851./5000000)*(1+1e-9);
bool exclude(const B10& b) { double l[N], u[N], S = 0; for (int m = 0; m < N; m++) { l[m] = b[m]/1024.; u[m] = b[N+m]/1024.; S += u[m]; }
  bool pos = *min_element(l, l+N) >= 0;                  // Huber and overshoot formulas need h >= 0
  if (pos && 1/(2*(1+2*S)) >= QD && huber(b)) { CNT["Huber"]++; return true; }
  for (int m = 0; pos && m < N; m++) { double s = 1, t = 1; for (int k = 0; k < N; k++) (k < m ? s : t) += k < m ? u[k] : k > m ? 2*u[k] : 0; if (l[m] > 1 && (l[m]-1)*(l[m]-1)/(2*s*s*t) >= QD && over(b, m)) { CNT["overshoot"]++; return true; } }
  for (auto& r : RAD) { double mu = 1/r.get_d(), p = 1; for (int m = 0; m < N; m++) { double x = 1-mu*l[m], y = 1-mu*u[m]; p *= x*y > 0 ? min(fabs(x), fabs(y)) : 0; } if (mu/2*p*p >= QD && quad(b, 1/r)) { CNT["quadratic"]++; return true; } }
  for (auto [ia, ib] : TH2) { double A = ia/256., B = ib/256., lo = 1, hi = 1; for (int k = 0; k < N; k++) { double nl = 1e300, nh = -1e300; for (double x : {lo, hi, clamp(A, lo, hi), clamp(-B, lo, hi)}) for (double t : {l[k], u[k]}) { double y = x-t*clamp(x, -B, A); nl = min(nl, y); nh = max(nh, y); } lo = nl; hi = nh; }
    double x = clamp(0., lo, hi), v = x > A ? A*x-A*A/2 : x < -B ? -B*x-B*B/2 : x*x/2; if (v >= QD && two(b, Q(ia)/256, Q(ib)/256)) { CNT["two-threshold"]++; return true; } }
  return false; }
void exterior_and_tests() {                               // some |step| >= 4096
  Q r = 1; for (int k = 0; k <= N; k++, r *= Q(5, 3)) { if (k < N) REQUIRE(r*Q(5, 4) <= r*Q(5, 3)*Q(3, 4), "windows"); REQUIRE(r*Q(5, 4) < 4096, "windows"); Q e = Q(4096)/r-1, p = 1; for (int m = 0; m < N-1; m++) p /= 16; REQUIRE(e*e*p/(2*r) > QSTAR, "exterior"); }
  for (int k = 0; k <= 80; k++) RAD.push_back(Q(16+k)/16); for (double x = 6.2; x < 5200; x *= 1.12) { Q q(lround(64*x), 64); q.canonicalize(); RAD.push_back(q); }
  for (int i = 0; i < 26; i++) for (int j = 0; j < 26; j++) TH2.push_back({lround(256*0.03*pow(1/0.03, i/25.)), lround(256*0.02*pow(75., j/25.))});
  for (int i = 0; i <= 40; i++) TH2.push_back({lround(256*0.02*pow(50., i/40.)), 2048}); }
// every h in [-4096,4096]^5 with some h_m <= 0: orthant by orthant, no stored data, longest side in log2(1+|h|) cut near its middle
void signed_cover() { exterior_and_tests(); vector<B10> st; Z vol = 0, tot = (1<<N)-1; for (int m = 0; m < N; m++) tot *= 4096*SC;
  for (int o = 1; o < 1<<N; o++) { B10 b; for (int m = 0; m < N; m++) { b[m] = o>>m&1 ? -4096*SC : 0; b[N+m] = o>>m&1 ? 0 : 4096*SC; } st.push_back(b); }
  while (!st.empty()) { B10 b = st.back(); st.pop_back(); if (exclude(b)) { Z v = 1; for (int m = 0; m < N; m++) v *= b[N+m]-b[m]; vol += v; continue; }
    int d = 0; double best = -1; for (int m = 0; m < N; m++) { double x = min(labs(b[m]), labs(b[N+m]))/1024., y = max(labs(b[m]), labs(b[N+m]))/1024., t = log2(1+y)-log2(1+x); if (t > best) { best = t; d = m; } }
    long x = min(labs(b[d]), labs(b[N+d])), y = max(labs(b[d]), labs(b[N+d])); REQUIRE(y-x >= 2, "uncovered box"); long g = lround(1024*(sqrt((1+x/1024.)*(1+y/1024.))-1)); if (y-x > 2048) g = g/256*256; if (g <= x || g >= y) g = (x+y)/2;
    if (b[d] < 0) g = -g; B10 e = b; b[N+d] = g; e[d] = g; st.push_back(b); st.push_back(e); }
  REQUIRE(vol == tot, "volume"); cout << "signed: exterior OK; [-4096,4096]^" << N << " with some step <= 0 covered by"; for (auto& [k, n] : CNT) cout << " " << n << " " << k << ","; cout << " no stored data\n"; }
void cover(const vector<string>& fs) { boxes(fs, true);  // the boxes used below are checked in this same process
  for (auto& b : BOXES) STORED[b.c] = b.gram; exterior_and_tests();
  B10 root; for (int m = 0; m < N; m++) { root[m] = 0; root[N+m] = 4096*SC; } vector<B10> st{root}; long g = 0, c = 0; Z vol = 0, tot = 1; for (int m = 0; m < N; m++) tot *= 4096*SC;
  auto V5 = [](const B10& b) -> Z { Z v = 1; for (int m = 0; m < N; m++) v *= b[N+m]-b[m]; return v; };
  while (!st.empty()) { B10 b = st.back(); st.pop_back(); if (exclude(b)) { vol += V5(b); continue; } auto it = STORED.find(b); if (it != STORED.end()) { vol += V5(b); (it->second ? g : c)++; continue; }
    int d = 0; for (int m = 1; m < N; m++) if (b[N+m]-b[m] > b[N+d]-b[d]) d = m; REQUIRE(b[N+d]-b[d] > 1, "uncovered box"); long mid = (b[d]+b[N+d])/2; B10 e = b; b[N+d] = mid; e[d] = mid; st.push_back(b); st.push_back(e); }
  REQUIRE(vol == tot, "volume"); cout << "cover: exterior OK; [0,4096]^5 covered by"; for (auto& [k, n] : CNT) cout << " " << n << " " << k << ","; cout << " " << g << " Gram boxes, " << c << " ball boxes\n"; }

int main(int n, char** v) { REQUIRE(n >= 2, "usage"); string m = v[1]; if (m == "signed") { signed_cover(); return 0; } REQUIRE(n >= 3 && N == 5, "usage"); init_star(); vector<string> fs(v+2, v+n);
  if (m == "upper") upper(fs[0]); else if (m == "boxes") boxes(fs, true); else if (m == "cones" || m == "allcones") cones(fs, m == "allcones"); else if (m == "cover") cover(fs); else REQUIRE(false, "mode"); return 0; }
