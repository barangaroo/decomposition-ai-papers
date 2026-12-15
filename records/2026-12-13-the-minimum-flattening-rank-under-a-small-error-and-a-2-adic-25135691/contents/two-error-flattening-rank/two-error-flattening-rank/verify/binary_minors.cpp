// Independent exhaustive lower bound for the 2 x 2 x 2 example, b=q=3.
// Coordinates are indexed by three bits. All products fit in an int.
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>

namespace {
using Cube = std::array<int, 8>;
std::array<int, 8> patterns{};
int visited = 0;
int minimum = 65;
int endpoints = 0;

bool permits_one_cut(const Cube& a, int bit, int divisor, int pivot) {
    // Divide by the common power of two. The pivot becomes a unit.
    // Every column must be a multiple of the pivot column.
    for (int j = 0; j < 8; ++j) {
        if ((pivot & bit) != (j & bit)) continue;
        int minor = a[pivot] * a[j ^ bit] - a[j] * a[pivot ^ bit];
        if (minor % (64 * divisor) != 0) return false;
    }
    return true;
}

void test(const Cube& a, int cost) {
    ++visited;
    int divisor = 64;
    for (int x : a) divisor = std::gcd(divisor, x);
    // Reaching the zero residue would require squared cost at least 128.
    if (divisor == 64) throw std::logic_error("unexpected zero residue");
    int pivot = 0;
    while (pivot < 8 && (a[pivot] / divisor) % 2 == 0) ++pivot;
    if (pivot == 8) throw std::logic_error("missing pivot");
    int mask = 0;
    for (int bit : {1, 2, 4}) {
        if (permits_one_cut(a, bit, divisor, pivot)) mask |= bit;
        else if (cost > 8) return; // Only triple matches matter above 8.
    }
    if (cost <= 8) ++patterns[mask];
    if (mask != 7) return;
    if (cost < minimum) minimum = cost;
    if (a == Cube{8,0,0,0,0,0,0,0}) endpoints |= 1;
    else if (a == Cube{0,0,0,0,0,0,0,8}) endpoints |= 2;
    else throw std::logic_error("unexpected simultaneous candidate");
}

void enumerate(Cube& a, int i, int cost) {
    if (i == 8) {
        test(a, cost);
        return;
    }
    for (int e = -8; e <= 8; ++e) {
        if (cost + e*e > 64) continue;
        a[i] = (i == 0 || i == 7 ? 8 : 0) - e;
        enumerate(a, i+1, cost + e*e);
    }
}
} // namespace

int main() {
    Cube a{};
    enumerate(a, 0, 0);
    const std::array<int, 8> expected{21673, 8, 8, 0, 8, 0, 0, 0};
    if (visited != 70554353 || patterns != expected || minimum != 64 || endpoints != 3) {
        std::cerr << "Unexpected enumeration result\n";
        return 1;
    }
    std::cout << visited << " arrays, minimum cost passing all three cuts "
              << minimum << ", only the two single-entry residues\n";
}
