// Additional audit of all point words. Work in homogeneous
// barycentric coordinates and differentiate one primitive operation at a time.
// Compare against the coefficients used by the forward program in the proof.
#define EXACT
#include "../cover/motion.hpp"
#define INTERVAL_TEST_ONLY
#include "arcs.cpp"
#include <unordered_set>
#include <algorithm>
#include <array>
#include <vector>
#include <memory>
namespace {
using Int = boost::multiprecision::cpp_int;
using PlaneRow = array<Int, 9>;
using Forms = array<PlaneRow, 3>;
using Center = array<array<int, 9>, 3>;
struct Rotation {
    I a = 1, b = 0, d = 1; // complex multiplier (a + b exp(i pi/3))/d
    bool flip = false;
    Int h = 0, base = 1;
    void set(const Arc &angle) {
        I path = angle.node, bucket = 1;
        while (path >= 2 * bucket)
            bucket *= 2;
        constexpr int knot[] = {0, 107, 227, 367, 533, 738, 1000};
        int j = angle.id % 6;
        I step = knot[j + 1] - knot[j], e = 1000 * bucket;
        I left = bucket * knot[j] + (path - bucket) * step;
        I n = 2 * left + step, m = 2 * e;
        a = m * m - n * n;
        b = n * n + 2 * n * m;
        d = m * m + m * n + n * n;
        for (int s = (angle.id / 6) % 6; s > 0; --s) {
            I old = a;
            a = -b;
            b += old;
        }
        flip = angle.id >= 36;
        I dl = e * e + left * (e + left);
        h = Int(step) * e * (d + 4 * dl);
        base = 4 * Int(dl) * d;
    }
};
struct Params {
    int f;
    Rotation rot[5];
    Center c[5]{};
    Int hd = 1;
    Int h[5]{};
    int start;
    Params(int family, const Box &q) : f(family), start(f ? 2 : 3) {
        rot[1] = {-1, 1, 1, f == 3};
        if (!f)
            rot[2] = {0, -1, 1, false};
        for (int i = start; i < 5; i++) {
            rot[i].set(q[i]);
            hd *= rot[i].base;
        }
        for (int i = start; i < 5; i++)
            h[i] = (hd / rot[i].base) * rot[i].h;
        // Each centroid is stored in thirds of a barycentric coordinate.
        for (int i : {0, 3, 2}) {
            int x = i == 0 ? 3 : i == 3 ? 5 : 7;
            c[i][0][2] = 3;
            c[i][0][x] = c[i][0][x + 1] = -3;
            c[i][1][x] = c[i][2][x + 1] = 3;
        }
        c[1] = c[0];
        if (f == 3)
            swap(c[1][0], c[1][1]);
        else
            rotate(c[1].begin(), c[1].begin() + 2, c[1].end());
        if (!f) {
            c[2] = c[0];
            rotate(c[2].begin(), c[2].begin() + 1, c[2].end());
        }
        for (int i = 0; i < 3; i++) {
            c[4][i][2] = 5;
            for (int a = 0; a < 4; a++)
                for (int k = 0; k < 9; k++)
                    c[4][i][k] -= c[a][i][k];
        }
    }
};
// d is a common denominator apart from the fixed factor three.
// u[0] gives positions. u[1..3] give the derivatives of all nine coefficients.
struct Location {
    Int d = 1;
    Forms u[4]{};
    vector<int> tape;
    explicit Location(int anchor) {
        if (anchor < 0) {
            u[0][0][2] = 3;
            u[0][0][0] = u[0][0][1] = -3;
            u[0][1][0] = u[0][2][1] = 3;
        } else
            u[0][anchor][2] = 3;
    }
    void shift(const Center &v, int sign) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 9; j++)
                if (v[i][j])
                    u[0][i][j] += d * (sign * v[i][j]);
    }
    void flip(int i, int j) {
        for (auto &t : u)
            swap(t[i], t[j]);
        tape.push_back(6);
    }
    void turn(const Params &p, int code) {
        int index = abs(code);
        if (!index)
            return;
        auto &r = p.rot[index];
        I v = code > 0 ? r.a + r.b : r.a, w = code > 0 ? r.b : -r.b;
        // On zero-sum triples multiplication by exp(i*pi/3) is I+R.
        for (auto &t : u)
            for (int j = 0; j < 9; j++) {
                Int prev = t[2][j];
                for (int i = 0; i < 3; i++) {
                    Int temp = t[i][j] * v + prev * w;
                    prev.swap(t[i][j]);
                    t[i][j].swap(temp);
                }
            }
        d *= r.d;
        if (index < p.start)
            return;
        tape.push_back(code);
        // d/d(theta/sqrt(3)) is R-R^2, with the opposite sign for inverse rotation.
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 9; j++) {
                int a = (i + (code > 0 ? 2 : 1)) % 3, b = 3 - i - a;
                u[index - 1][i][j] += u[0][a][j] - u[0][b][j];
            }
    }
    void move(const Params &p, int i, int j) {
        if (i == j)
            return;
        tape.push_back(0);
        shift(p.c[i], -1);
        turn(p, -i);
        if (p.rot[i].flip)
            flip(1, 2);
        if (p.rot[j].flip)
            flip(1, 2);
        turn(p, j);
        shift(p.c[j], 1);
    }
    void symmetry(int f, int s) {
        if (f == 3) {
            flip(0, 1);
            return;
        }
        for (auto &t : u)
            rotate(t.begin(), t.begin() + (s ? 1 : 2), t.end());
    }
    Int charge(const Params &p) const {
        // Read back from the scalar. Each relative motion contributes one difference.
        int sign = 1;
        array<int, 5> count{};
        Int sum = 0;
        for (auto t = tape.rbegin(); t != tape.rend(); ++t) {
            if (*t == 6)
                sign = -sign;
            else if (*t)
                count[abs(*t)] += (*t > 0 ? sign : -sign);
            else {
                Int a = 0;
                for (int i = p.start; i < 5; i++)
                    a += p.h[i] * abs(count[i]);
                sum += a * a;
            }
        }
        return sum;
    }
};
I occurrences = 0, words = 0, rows = 0;
I hist[9]{};
bool mutant = false;
void inside(const tri::Scalar &a, const Int &n, const Int &d) {
    Int target = n * tri::UNIT;
    assert(d > 0 && d * a.l <= target && target <= d * a.h);
}
struct Audit {
    const Params &p;
    const Box &q;
    int axis, sign;
    const vector<tri::Jet> &jets;
    string_view rest;
    size_t seen = 0;
    // Compare a barycentric coordinate, a difference of coordinates of one point,
    // or a difference of the same coordinate on two points.
    void check(const Location &z, int index, int factor = 1, const Location *other = nullptr) {
        assert(seen < jets.size());
        auto &j = jets[seen++];
        int divisor = other ? 2 : index == 3 ? 7 : 1;
        Int d = 3 * divisor * z.d;
        Int charge = z.charge(p);
        if (other) {
            d *= other->d;
            charge += other->charge(p);
        }
        for (int r = 0; r < 4; r++) {
            Int den = d, scale = factor;
            if (r) {
                den *= p.rot[r + 1].base;
                scale *= p.rot[r + 1].h;
            }
            for (int a = 0; a < 9; a++) {
                Int n;
                if (other)
                    n = z.u[r][index][a] * other->d - other->u[r][index][a] * z.d;
                else if (index == 3)
                    n = 4 * (z.u[r][1][a] - z.u[r][0][a]);
                else
                    n = z.u[r][index][a];
                inside(r ? j.d[r - 1][a] : j.v[a], n * scale, den);
            }
        }
        assert(Int(1733) * charge * tri::UNIT <=
               Int(1000) * p.hd * p.hd * (other ? 2 : 1) * j.rem.h);
        ++rows;
    }
    int digit(int top = 4) {
        assert(!rest.empty());
        int i = rest.front() - '0';
        rest.remove_prefix(1);
        assert(0 <= i && i <= top);
        return i;
    }
    void exclude(const Location &parent, int i) {
        assert(!rest.empty());
        char c = rest.front();
        rest.remove_prefix(1);
        auto z = parent;
        if (c == 'X' || c == 'P') {
            int n = c == 'P' ? digit(8) : 1;
            int h = digit(), k = digit(), s = digit();
            assert(n >= 1 && h != k);
            if (c == 'P') {
                ++hist[n];
                ++occurrences;
                if (n > 1)
                    chord(q, h, k, 1, 6);
                if (mutant && n > 1)
                    --n;
            }
            z.move(p, i, h);
            for (int m = 1; m < n; ++m)
                z.move(p, k, h);
            z.move(p, k, s);
            for (int j : {0, 1, 2})
                check(z, j);
            for (int j = 0; j < 5; j++)
                if (j != s)
                    exclude(z, j);
        } else if (c == 'M') {
            int s = digit(p.f == 3 ? 0 : 1), t = digit();
            auto matched = [&](int j, bool after) {
                if (p.f == 0)
                    return j >= 3;
                if (p.f == 3)
                    return j >= 2;
                return j != (after ? 1 - s : s);
            };
            assert(matched(t, false));
            z.move(p, i, t);
            z.symmetry(p.f, s);
            for (int j = 0; j < 5; j++)
                if (matched(j, true))
                    exclude(z, j);
        } else {
            int n = c - 'a';
            if (!p.f && n == 9) {
                assert(sign != 0);
                auto b = parent;
                z.move(p, i, 4);
                b.move(p, i, 3);
                check(z, axis, sign, &b);
            } else if (n == 12) {
                assert(p.f == 3);
                z.move(p, i, 0);
                check(z, 3);
            } else {
                assert(n >= 0 && n < (p.f ? 12 : 9));
                int j = n < 3 ? 0 : n / 3 + (p.f ? 1 : 2);
                z.move(p, i, j);
                check(z, n % 3, -1);
            }
        }
    }
    void run() {
        char start = rest.front();
        rest.remove_prefix(1);
        if (start == 'W') {
            Location z(-1);
            for (int j : {0, 1, 2})
                check(z, j);
            for (int j = 0; j < 5; j++)
                exclude(z, j);
        } else {
            assert(start == 'T');
            int i = digit();
            assert(i == 0 || (p.f && i == 2));
            exclude(Location(i), i);
        }
        assert(rest.empty() && seen == jets.size());
        ++words;
    }
};
struct Context {
    unique_ptr<Params> params;
    unique_ptr<tri::Geo> program;
    unordered_set<string> seen;
};
I repeats = 0, allpowers = 0;
void inspect(int f, const Box &q, int mode, Context &ctx) {
    auto &params = ctx.params;
    auto &program = ctx.program;
    for (;;) {
        auto row = line();
        char c = row[0];
        assert(c >= 'A' && c <= 'Z');
        ++tally[int(c)];
        if (c == 'S') {
            int i = row.at(1) - '0' + 2;
            assert(i >= (f ? 2 : 3) && i <= 4);
            for (int b : {0, 1}) {
                auto next = q;
                next[i] = Arc(q[i].id, 2 * q[i].node + b);
                Context fresh;
                inspect(f, next, mode, fresh);
            }
            return;
        }
        if (c == 'Z') {
            int a = row.at(1) - '0';
            assert(f == 0 && mode == 0 && 0 <= a && a < 3);
            for (int z : {1, 2 + 2 * a, 3 + 2 * a}) {
                Context fresh;
                inspect(f, q, z, fresh);
            }
            return;
        }
        if (c == 'H') {
            inspect(f, q, mode, ctx);
            continue;
        }
        if (c == 'A' || c == 'D' || c == 'Q' || c == 'J')
            continue;
        ++leaves;
        if (c == 'W' || c == 'T') {
            allpowers += count(row.begin(), row.end(), 'P');
            if (!ctx.seen.emplace(row).second) {
                ++repeats;
                return;
            }
            if (!params) {
                params = make_unique<Params>(f, q);
                tri::Config config{
                    f,
                    {{q[2].id, q[2].node}, {q[3].id, q[3].node}, {q[4].id, q[4].node}},
                    mode};
                program = make_unique<tri::Geo>(config);
            }
            auto jets = program->word(string(row));
            Audit a{*params, q, mode / 2 - 1, mode < 2 ? 0 : mode % 2 ? -1 : 1, jets, row};
            a.run();
        }
        return;
    }
}
void begin_group(int f, int a, int b, int c) {
    string s = "P " + to_string(f) + " ";
    if (f)
        s += to_string(a) + " 1 ";
    assert(line() == s + to_string(b) + " 1 " + to_string(c) + " 1");
    Box q = {Arc(0), Arc(f == 3 ? 48 : 12), Arc(f ? a : 24), Arc(b), Arc(c)};
    for (int i = 0; i < (f ? 2 : 3); i++)
        q[i].v[1] = q[i].v[0];
    ++roots;
    Context first;
    inspect(f, q, 0, first);
}
} // namespace
int main(int argc, char **argv) {
    assert(argc == 3 || argc == 5 || argc == 6);
    mutant = argc == 6;
    int f = number(argv[1]), a = number(argv[2]);
    assert(f == 0 || f == 2 || f == 3);
    if (argc >= 5)
        begin_group(f, a, number(argv[3]), number(argv[4]));
    else {
        for (int r = 0; r < 72; r++) {
            if (f == 0 ? r != 0 : f == 2 ? r != a : r % 36 >= 6)
                continue;
            for (int j = 0; j < 72; j++)
                for (int k = j; k < 72; k++)
                    begin_group(f, r, j, k);
        }
        assert(roots == (f == 3 ? 31536 : 2628));
    }
    assert(fgetc(stdin) == EOF && feof(stdin) && !ferror(stdin));
    assert(leaves == roots + tally['H'] + tally['S'] + 2 * tally['Z']);
    assert(nchord + hist[1] == occurrences);
    assert(words + repeats == tally['W'] + tally['T']);
    cout << "roots " << roots << " leaves " << leaves << " hits " << repeats << " P "
         << allpowers << " words " << words << " powers " << occurrences << " rows " << rows;
    for (int c : string("HSZAJQDYGBLWTCEVF"))
        cout << " " << char(c) << " " << tally[c];
    for (int i = 1; i <= 8; i++)
        cout << " power" << i << " " << hist[i];
    cout << endl;
}
