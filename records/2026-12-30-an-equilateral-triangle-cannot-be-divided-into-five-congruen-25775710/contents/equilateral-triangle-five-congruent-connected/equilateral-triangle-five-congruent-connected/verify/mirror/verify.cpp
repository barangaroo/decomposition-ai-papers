
#include "cone.hpp"
#include <iostream>
#include <string>

using namespace tiling;
using std::cin;
using std::cout;

int integer() {
    int n = 0;
    cin >> n;
    if (!cin)
        throw std::runtime_error("missing number");
    return n;
}
std::string token() {
    std::string s;
    cin >> s;
    if (!cin)
        throw std::runtime_error("missing instruction");
    return s;
}
Rule parse(const std::string &t) {
    Rule w;
    size_t z = 1;
    auto read = [&](char low, char high) {
        char a = t.at(z++);
        assert(a >= low && a <= high);
        return int(a - low);
    };
    if (t.at(0) == 'M') {
        w.sym = read('0', '1');
        w.i = read('0', '4');
        for (int j : {1 - w.sym, 3, 4})
            w.tests[j].k = read('a', 'k');
    } else {
        assert(t.at(0) == 'W');
        for (auto &u : w.tests) {
            if (t.at(z) == 'X') {
                ++z;
                u.h = read('0', '4');
                u.k = read('0', '4');
                u.s = read('0', '4');
                for (int j = 0; j < 5; ++j)
                    if (j != u.s)
                        u.dig[j] = read('a', 'k');
            } else
                u.k = read('a', 'k');
        }
    }
    assert(z == t.size());
    return w;
}

bool mutate = false;
int halves = 0, boxes = 0, roots = 0, nodes = 0, marks = 0, direct = 0, propagated = 0,
    depth = 0;
i64 forms = 0, vertex_checks = 0;
void tree(const Geometry &h, const Poly &p) {
    auto s = token();
    if (s == "H") {
        Small c;
        for (int &v : c)
            v = integer();
        auto [a, b] = p.split(c);
        ++nodes;
        tree(h, b);
        tree(h, a);
        return;
    }
    if (mutate && s[0] == 'W')
        s = "Waaaaa";
    Rule w = parse(s);
    if (w.sym >= 0)
        ++marks;
    else if (std::any_of(w.tests.begin(), w.tests.end(), [](auto t) { return t.h >= 0; }))
        ++propagated;
    else
        ++direct;
    depth = std::max(depth, p.n - 6);
    auto rows = h.rows(w);
    bool pass = circuits(rows, [&](const Big &f) {
        ++forms;
        for (auto &a : p.v) {
            ++vertex_checks;
            if (dot(f, a.x) <= 0)
                return false;
        }
        return true;
    });
    if (!pass)
        throw std::runtime_error("failed strict witness: " + s);
}
void angles(Cell a, Cell b) {
    std::string s = token();
    if (s == "P") {
        int i = integer(), j = integer(), k = integer(), l = integer();
        assert(i == a.index && j == a.path && k == b.index && l == b.path);
        ++boxes;
        tree(Geometry(a, b), Poly::base());
    } else {
        ++halves;
        assert(s == "L" || s == "R");
        Cell *t = s == "L" ? &a : &b;
        assert(t->path < 512);
        t->path *= 2;
        angles(a, b);
        ++t->path;
        angles(a, b);
    }
}
void checks() {
    // Sorted intervals cover [0,30 degrees]. The last endpoint has b >= a.
    assert(L[0] == 0 && 2 * L[5] * (L[5] + 1000) >= 1000 * 1000);
    for (int k = 0; k < 5; ++k)
        assert(0 <= L[k] && L[k] < L[k + 1] && L[k + 1] <= 1000);
    for (int i = 0; i < 120; ++i) {
        Cell a{i, 1}, b{a.mirror(), 1};
        assert(a.index == b.mirror());
        assert(a.j() == b.j() && a.reflect() == b.reflect() && a.other() != b.other());
        assert((a.sector() + b.sector() + 1) % 6 == 2);
        assert(a.radius() <= 19);
    }
    // Three barycentric coordinates above 1/4, then strictly above 1/3.
    for (int d : {4, 3}) {
        auto h = point.tri();
        std::vector<Row> rows;
        for (auto f : h)
            rows.push_back((f * d - E).lower());
        bool ok = circuits(rows, [](const Big &f) { return f[0] > 0; });
        assert(ok == (d == 4));
    }
    auto [a, b] = Poly::base().split(Small{0, 1, 0, -1, 0});
    assert(a.v.size() == 7 && b.v.size() == 7);
    auto [c, d] = Poly::base().split(Small{-1, 2, 0, 0, 0});
    assert(c.v.size() == 9 && d.v.size() == 12);
    for (auto &w : c.v)
        assert(2 * w.x[1] >= w.x[0]);
    for (auto &w : d.v)
        assert(2 * w.x[1] <= w.x[0]);
}
int main(int argc, char **argv) {
    std::ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {
        checks();
        if (argc == 2 && std::string(argv[1]) == "--base") {
            cout << "Angular, simplex and clipping controls passed\n";
            return 0;
        }
        mutate = argc == 2 && std::string(argv[1]) == "--mutate";
        assert(argc == 1 || mutate);
        for (int i = 0; i < 120; ++i)
            for (int j = i; j < 120; ++j) {
                Cell a{i, 1}, b{j, 1};
                int x = a.mirror(), y = b.mirror();
                if (std::pair(i, j) > std::pair(std::min(x, y), std::max(x, y)))
                    continue;
                ++roots;
                angles(a, b);
            }
        std::string end;
        cin >> end;
        assert(cin.eof() && end.empty() && !cin.bad());
        assert(roots == 3660 && boxes == roots + halves &&
               nodes + boxes == marks + direct + propagated);
        assert(propagated > 0 && marks > 0 && direct > 0);
        cout << "Covered " << roots << " pairs in " << boxes << " boxes. Translation cuts "
             << nodes << ", maximum tree depth " << depth << ".\nMarks " << marks << ", gaps "
             << direct << ", forced contacts " << propagated << ".\nStrict conditions " << forms
             << ", vertex comparisons " << vertex_checks << ".\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
