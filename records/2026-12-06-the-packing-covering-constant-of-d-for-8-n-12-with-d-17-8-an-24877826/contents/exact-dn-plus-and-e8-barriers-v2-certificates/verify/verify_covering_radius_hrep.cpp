// Exact covering radius of D_n^+ for n = 8..12 (Theorem 1 of the paper): second, independent check of the vertex step (Lemma 5).
//
// Shares no code with verify_covering_radius_vrep.py and uses a different vertex enumeration:
// the polytopes P+ and P- of the paper (Section 3) are given by their n+2 linear inequalities
// (H-description), and every vertex is found by solving each n x n subsystem of tight
// constraints exactly (rational Gaussian elimination, 128-bit integers) and keeping the feasible
// solutions. Coordinates are scaled: w = 4u, so P = {-1 <= w_1 <= ... <= w_n <= 1}.
// In these units, 16*A = sum w^2 + 2 sum w - 8 w_n + n + 8 and 16*B = sum w^2 - 2 sum w + 8 w_1 + n + 8,
// and the polytopes are P+ = P n {H >= 0}, P- = P n {H <= 0} with H = sum w - 2 w_1 - 2 w_n.
// The program asserts max over vertices of P+ of 16B, and over vertices of P- of 16A, equals 16 R_n^2
// with R_n^2 = n/8 (n even) or (2n-1)/16 (n odd). It also recomputes, by exhaustive integer
// enumeration, the exact squared distance from the witness point h_n to D_n^+.
// It does not check Lemma 4 or the convexity step of the paper; those are proved in the paper.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>

typedef __int128 i128;

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}

struct Rat {
    i128 p, q;  // q > 0, gcd(p,q) = 1
    Rat(i128 a = 0, i128 b = 1) {
        if (b == 0) { std::fprintf(stderr, "zero denominator\n"); std::exit(2); }
        if (b < 0) { a = -a; b = -b; }
        i128 g = gcd128(a, b);
        if (g == 0) g = 1;
        p = a / g; q = b / g;
    }
};
static Rat operator+(Rat a, Rat b) { return Rat(a.p * b.q + b.p * a.q, a.q * b.q); }
static Rat operator-(Rat a, Rat b) { return Rat(a.p * b.q - b.p * a.q, a.q * b.q); }
static Rat operator*(Rat a, Rat b) { return Rat(a.p * b.p, a.q * b.q); }
static Rat operator/(Rat a, Rat b) { return Rat(a.p * b.q, a.q * b.p); }
static bool operator<(Rat a, Rat b) { return a.p * b.q < b.p * a.q; }
static bool operator==(Rat a, Rat b) { return a.p == b.p && a.q == b.q; }
static bool isZero(Rat a) { return a.p == 0; }

#define CHECK(cond, msg) do { if (!(cond)) { std::fprintf(stderr, "ASSERTION FAILED: %s\n", msg); std::exit(1); } } while (0)

// constraint: sum a_i w_i >= b
struct Ineq { std::vector<Rat> a; Rat b; };

static bool solve(std::vector<std::vector<Rat>> M, std::vector<Rat> rhs, std::vector<Rat>& x) {
    int n = (int)rhs.size();
    for (int c = 0; c < n; ++c) {
        int piv = -1;
        for (int r = c; r < n; ++r) if (!isZero(M[r][c])) { piv = r; break; }
        if (piv < 0) return false;  // singular
        std::swap(M[c], M[piv]); std::swap(rhs[c], rhs[piv]);
        for (int r = 0; r < n; ++r) {
            if (r == c || isZero(M[r][c])) continue;
            Rat f = M[r][c] / M[c][c];
            for (int k = c; k < n; ++k) M[r][k] = M[r][k] - f * M[c][k];
            rhs[r] = rhs[r] - f * rhs[c];
        }
    }
    x.assign(n, Rat(0));
    for (int i = 0; i < n; ++i) x[i] = rhs[i] / M[i][i];
    return true;
}

static Rat value16(const std::vector<Rat>& w, bool plusSide) {
    int n = (int)w.size();
    Rat s2(0), s(0);
    for (auto& t : w) { s2 = s2 + t * t; s = s + t; }
    Rat base(n + 8);
    if (plusSide) return s2 - Rat(2) * s + Rat(8) * w[0] + base;   // 16 B
    return s2 + Rat(2) * s - Rat(8) * w[n - 1] + base;               // 16 A
}

// exact squared distance (times 16) from h (given as 4h in Z^n) to D_n^+, exhaustive in a box
static long long witness_dist16(const std::vector<long long>& h4) {
    int n = (int)h4.size();
    long long best = -1;
    for (int coset = 0; coset < 2; ++coset) {
        // points 4z + 2*coset, z in {-1,0,1,2}^n, sum z even (box contains every nearest point since 0 <= h <= 1/2)
        std::vector<int> z(n, -1);
        while (true) {
            long long par = 0, d = 0;
            for (int i = 0; i < n; ++i) { par += z[i]; long long e = h4[i] - (4LL * z[i] + 2 * coset); d += e * e; }
            if (((par % 2) + 2) % 2 == 0 && (best < 0 || d < best)) best = d;
            int i = 0;
            while (i < n && z[i] == 2) { z[i] = -1; ++i; }
            if (i == n) break;
            ++z[i];
        }
    }
    return best;
}

int main() {
    for (int n = 8; n <= 12; ++n) {
        Rat target = (n % 2 == 0) ? Rat(2 * n) : Rat(2 * n - 1);  // 16 R_n^2
        // witness h_n
        std::vector<long long> h4;
        int m = n / 2;
        if (n % 2) h4.push_back(1);
        for (int i = 0; i < m; ++i) h4.push_back(2);
        for (int i = 0; i < m; ++i) h4.push_back(0);
        long long wd = witness_dist16(h4);
        CHECK(Rat(wd) == target, "witness distance differs from R_n^2");

        std::vector<Ineq> base;
        { Ineq c; c.a.assign(n, Rat(0)); c.a[0] = Rat(1); c.b = Rat(-1); base.push_back(c); }           // w_1 >= -1
        for (int k = 0; k + 1 < n; ++k) { Ineq c; c.a.assign(n, Rat(0)); c.a[k + 1] = Rat(1); c.a[k] = Rat(-1); c.b = Rat(0); base.push_back(c); }
        { Ineq c; c.a.assign(n, Rat(0)); c.a[n - 1] = Rat(-1); c.b = Rat(-1); base.push_back(c); }      // w_n <= 1
        Rat overall(-1000);
        int nv[2] = {0, 0};
        for (int side = 0; side < 2; ++side) {
            bool plusSide = (side == 0);
            std::vector<Ineq> cons = base;
            Ineq h; h.a.assign(n, Rat(plusSide ? 1 : -1));
            h.a[0] = h.a[0] - Rat(plusSide ? 2 : -2);
            h.a[n - 1] = h.a[n - 1] - Rat(plusSide ? 2 : -2);
            h.b = Rat(0);
            cons.push_back(h);
            int K = (int)cons.size();  // n + 2
            std::set<std::vector<std::pair<long long, long long>>> seen;
            // choose the 2 constraints that are NOT forced tight
            for (int s1 = 0; s1 < K; ++s1) for (int s2 = s1 + 1; s2 < K; ++s2) {
                std::vector<std::vector<Rat>> M; std::vector<Rat> rhs;
                for (int i = 0; i < K; ++i) if (i != s1 && i != s2) { M.push_back(cons[i].a); rhs.push_back(cons[i].b); }
                std::vector<Rat> x;
                if (!solve(M, rhs, x)) continue;
                bool feas = true;
                for (auto& c : cons) {
                    Rat lhs(0);
                    for (int i = 0; i < n; ++i) lhs = lhs + c.a[i] * x[i];
                    if (lhs < c.b) { feas = false; break; }
                }
                if (!feas) continue;
                std::vector<std::pair<long long, long long>> key;
                for (auto& t : x) key.push_back({(long long)t.p, (long long)t.q});
                if (!seen.insert(key).second) continue;
                Rat v = value16(x, plusSide);
                CHECK(!(target < v), "vertex value exceeds 16 R_n^2");
                if (overall < v) overall = v;
            }
            nv[side] = (int)seen.size();
            CHECK(nv[side] > 0, "no vertices found");
        }
        CHECK(overall == target, "maximum over vertices differs from 16 R_n^2");
        std::printf("n=%2d: witness 16*dist^2=%lld; vertices P+=%d P-=%d; max 16*bound=%lld/%lld = 16*R^2 [asserted]\n",
                    n, wd, nv[0], nv[1], (long long)overall.p, (long long)overall.q);
    }
    std::printf("ALL ASSERTIONS HELD (verify_covering_radius_hrep.cpp)\n");
    return 0;
}
