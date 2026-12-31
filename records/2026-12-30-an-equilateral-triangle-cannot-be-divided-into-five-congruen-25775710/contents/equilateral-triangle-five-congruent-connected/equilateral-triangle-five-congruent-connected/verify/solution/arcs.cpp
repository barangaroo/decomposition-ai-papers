// Auxiliary audit of the angle hypotheses only, by integer endpoint comparisons.
// This does not read the parameter vertices. Both full verifiers are still required.
#ifdef NDEBUG
#error Run with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <boost/multiprecision/cpp_int.hpp>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <string_view>

namespace {
using namespace std;
using I = long long;
using Z = __int128_t;
using W = boost::multiprecision::int256_t;
using H = boost::multiprecision::int512_t;
struct Direction {
    I a, b, d;
    void step() {
        I x = a;
        a = -b;
        b += x;
    }
};
struct Arc {
    int id = 0, node = 1;
    array<Direction, 2> v;
    bool flip() const { return id >= 36; }
    Arc(int id = 0, int node = 1) : id(id), node(node) {
        assert(0 <= id && id < 72 && 1 <= node && node < 65536);
        constexpr int knot[] = {0, 107, 227, 367, 533, 738, 1000};
        int j = id % 6, depth = bit_floor((unsigned)node);
        I den = 1000 * depth;
        for (int h = 0; h < 2; h++) {
            I k = (2 * depth - node - h) * knot[j] + (node + h - depth) * knot[j + 1];
            Direction t{den * den - k * k, 2 * den * k + k * k, den * den + den * k + k * k};
            for (int l = 0; l < (id / 6) % 6; l++)
                t.step();
            assert(Z(t.a) * t.a + Z(t.a) * t.b + Z(t.b) * t.b == Z(t.d) * t.d);
            v[h] = t;
        }
    }
    // The parent symmetries correspond to sectors 0,2,4 with both parities.
    void near(int code, int sign, int millionths) const {
        assert(flip() == (code >= 3));
        assert(id == 36 * (code / 3) + 12 * (code % 3) - (sign < 0));
        for (auto t : v) {
            for (int n = 2 * (code % 3); n % 6 != 0; ++n)
                t.step();
            assert(t.b * sign >= 0);
            H p = t.b * sign, q = 2 * t.d + 2 * t.a + t.b;
            assert(q > 0 && 3 * p * p < q * q);
            H p2 = p * p, q2 = q * q;
            H num = p * (10 * q2 * q2 - 10 * p2 * q2 + 18 * p2 * p2);
            assert(1000000 * num <= H(millionths) * 5 * q * q2 * q2);
        }
    }
};
Z twice_dot(Direction a, Direction b) {
    return Z(2 * a.a + a.b) * b.a + Z(a.a + 2 * a.b) * b.b;
}
using Box = array<Arc, 5>;
array<I, 256> tally{};
I roots = 0, leaves = 0, nchord = 0;
void chord(const Box &q, int i, int j, int num, int den = 1000000) {
    assert(0 <= i && i <= 4 && 0 <= j && j <= 4 && i != j && num > 0 && num <= den / 2);
    assert(q[i].flip() == q[j].flip());
    nchord++;
    for (auto a : q[i].v)
        for (auto b : q[j].v) {
            Z prod = Z(a.d) * b.d, norm = 2 * prod - twice_dot(a, b);
            assert(norm >= 0 && W(norm) * den * den <= W(prod) * num * num);
        }
}
void obtuse(const Box &q) {
    assert(q[3].flip() == q[4].flip());
    int sign = 0;
    for (auto a : q[3].v)
        for (auto b : q[4].v) {
            assert(twice_dot(a, b) < 0);
            Z det = Z(a.a) * b.b - Z(a.b) * b.a;
            assert(det != 0);
            if (!sign)
                sign = det > 0 ? 1 : -1;
            assert(sign * det > 0);
        }
}
int number(string_view w) {
    int n;
    auto v = from_chars(w.data(), w.data() + w.size(), n);
    assert(v.ec == errc{} && n >= 0 && (v.ptr == w.data() + w.size() || *v.ptr == ' '));
    return n;
}
void word(string_view &w, int family, const Box &q) {
    assert(!w.empty());
    char c = w.front();
    w.remove_prefix(1);
    if (c >= 'a' && c <= 'm')
        return;
    if (c == 'M') {
        assert(w.size() >= 2);
        w.remove_prefix(2);
        int n = family == 0 ? 2 : family == 3 ? 3 : 4;
        while (n--)
            word(w, family, q);
        return;
    }
    assert((c == 'X' || c == 'P') && w.size() >= 3u + (c == 'P'));
    if (c == 'P') {
        int n = w[0] - '0';
        assert(1 <= n && n <= 8);
        if (n > 1) {
            chord(q, w[1] - '0', w[2] - '0', 1, 6);
            ++tally['P'];
        }
        w.remove_prefix(1);
    }
    w.remove_prefix(3);
    for (int i = 0; i < 4; i++)
        word(w, family, q);
}
// Consume a row completely before reading a child.
string_view line() {
    static char row[4096];
    assert(fgets(row, sizeof(row), stdin));
    auto *last = strchr(row, '\n');
    assert(last && last != row);
    return {row, size_t(last - row)};
}
void tree(const Box &q, int family, int branch = 0) {
    for (;;) {
        auto w = line();
        char c = w[0];
        assert(c >= 'A' && c <= 'Z' && c != 'P');
        ++tally[int(c)];
        if (c == 'H') {
            tree(q, family, branch);
            continue;
        }
        if (c == 'S') {
            assert(w.size() == 2);
            int i = w[1] - '0' + 2;
            assert((family == 0 ? 3 : 2) <= i && i < 5);
            Box v = q;
            for (int s : {0, 1}) {
                v[i] = Arc(q[i].id, 2 * q[i].node + s);
                tree(v, family, branch);
            }
            return;
        }
        if (c == 'Z') {
            assert(!family && !branch && q[3].flip() != q[4].flip());
            for (int b : {1, 2, 3})
                tree(q, family, b);
            return;
        }
        if (c == 'A' || c == 'Q' || c == 'J')
            continue;
        if (c == 'D' || c == 'Y' || c == 'G') {
            size_t offset = c == 'G' ? 5 : 4;
            assert(w.size() > offset && w[offset - 1] == ' ');
            int d = number(w.substr(offset));
            assert(d <= (c == 'D' ? 166666 : c == 'G' ? 39000 : 500000));
            chord(q, w[1] - '0', w[2] - '0', d);
            if (c == 'D')
                continue;
        } else if (c == 'B') {
            assert(family == 0);
            obtuse(q);
        } else if (c == 'F') {
            assert(family == 0 && w.size() >= 9 && w[2] >= '0' && w[2] <= '5');
            int t = w[2] - '0';
            if (t >= 3) {
                assert(branch == 1);
                constexpr int limit[] = {15, 30, 50};
                chord(q, w[4] - '0', 3, limit[t - 3], 1000);
                ++tally['f'];
            }
        } else if (c == 'L') {
            assert(family == 2 && q[2].id == 36);
            int high = q[3].id == 23 && q[4].id == 60 ? 14000 : 13500;
            q[2].near(3, 1, high);
            int last = 0;
            for (int i : {3, 4}) {
                int h = (q[i].id + 1) / 12;
                assert((h == 2 || h == 4 || h == 5) && h > last);
                q[i].near(h, q[i].id % 12 == 0 ? 1 : -1, high);
                last = h;
            }
        } else if (c == 'W' || c == 'T') {
            assert(w.size() >= 2);
            w.remove_prefix(c == 'T' ? 2 : 1);
            for (int n = c == 'T' ? 1 : 5; n; n--)
                word(w, family, q);
            assert(w.empty());
        } else
            assert(c == 'E' || c == 'C' || c == 'V');
        ++leaves;
        return;
    }
}
void root(int family, int a, int b, int c) {
    string expected = "P " + to_string(family) + " ";
    if (family)
        expected += to_string(a) + " 1 ";
    expected += to_string(b) + " 1 " + to_string(c) + " 1";
    assert(line() == expected);
    Box q = {Arc(0), Arc(family == 3 ? 48 : 12), Arc(family ? a : 24), Arc(b), Arc(c)};
    q[1].v.fill(q[1].v[0]);
    q[0].v.fill(q[0].v[0]);
    if (!family)
        q[2].v.fill(q[2].v[0]);
    ++roots;
    tree(q, family);
}
} // namespace
#ifndef INTERVAL_TEST_ONLY
int main(int argc, char **argv) {
    assert(argc == 3 || argc == 5);
    int f = number(argv[1]), k = number(argv[2]);
    assert(f == 0 || f == 2 || f == 3);
    if (argc == 5)
        root(f, k, number(argv[3]), number(argv[4]));
    else {
        for (int a = 0; a < 72; ++a) {
            if (f == 0 ? a != 0 : f == 2 ? a != k : a % 36 >= 6)
                continue;
            for (int b = 0; b < 72; b++)
                for (int c = b; c < 72; c++)
                    root(f, a, b, c);
        }
        assert(roots == (f == 3 ? 31536 : 2628));
    }
    assert(fgetc(stdin) == EOF && feof(stdin) && !ferror(stdin));
    assert(leaves == roots + tally['H'] + tally['S'] + 2 * tally['Z']);
    assert(nchord == tally['D'] + tally['Y'] + tally['G'] + tally['P'] + tally['f']);
    cout << "roots " << roots << " leaves " << leaves << " chords " << nchord;
    for (int c : string("HSZAJQDYGfPBLWTCEVF"))
        cout << " " << char(c) << " " << tally[c];
    cout << endl;
}
#endif
