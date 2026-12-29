// Complete plane separation. Row and column reductions follow verify/planar/plane_states.cpp.
// Costs now depend on both lines
// through every binary square, so a pair histogram alone no longer suffices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <vector>

using Z = long long;
using Cost = std::array<Z, 2>;
using Hist = unsigned char __attribute__((vector_size(16)));
constexpr int N = 76;
int mask[N], index_of[512], cells[9], image[N][18], kind[N], pid[5][5];
int rotated[512][9];
std::vector<int> next_row[N];
Hist self[N], between[5][N][N];
Cost plane[13], flag[N][N], least[2], best, empty;
long long count, priced, bad;
bool separate;

int rot(int x, int s) { return ((x << s) | (x >> (9 - s))) & 511; }
int dist(int i, int j) { return std::min(std::abs(i-j), 9-std::abs(i-j)); }
int reflect(int x) {
    int v = 0;
    for (int j = 0; j < 9; ++j) if ((x >> j) & 1) v |= 1 << ((10-j)%9);
    return v;
}
void init() {
    std::fill_n(index_of, 512, -1);
    int k = 0;
    for (int a = 0; a < 512; ++a) if (!(a & rot(a,1))) {
        mask[k] = a; index_of[a] = k++;
    }
    if (k != N) std::abort();
    int id = 0;
    for (int a = 0; a < 5; ++a) for (int b = a; b < 5; ++b)
        if (b >= 2) pid[a][b] = pid[b][a] = ++id;
    for (int v = 0; v < N; ++v) {
        int a = mask[v];
        for (int s = 0; s < 9; ++s) {
            image[v][s] = index_of[rot(a,s)];
            image[v][s+9] = index_of[rot(reflect(a),s)];
            rotated[a][s] = index_of[rot(a,9-s)];
        }
        kind[v] = *std::min_element(image[v],image[v]+18) + 100*__builtin_popcount(a);
        self[v][0] = __builtin_popcount(a);
        for (int i = 0; i < 9; ++i) if ((a>>i)&1)
            for (int j = 0; j < i; ++j) if ((a>>j)&1)
                ++self[v][pid[0][dist(i,j)]];
        for (int u = 0; u < N; ++u) {
            int b = mask[u];
            if (!(b & (a | rot(a,1) | rot(a,8)))) next_row[v].push_back(u);
            for (int i = 0; i < 9; ++i) if ((a>>i)&1)
                for (int j = 0; j < 9; ++j) if ((b>>j)&1)
                    for (int d = 1; d <= 4; ++d)
                        if (d >= 2 || dist(i,j) >= 2) ++between[d][v][u][pid[d][dist(i,j)]];
        }
    }
}
void read_cost(Cost &c) {
    // Each score has at most 18 + 153 + 81 summands.
    for (Z &x : c) if (!(std::cin >> x) || x < -1000000000000000LL || x > 1000000000000000LL)
        std::exit(2);
}
void read_input() {
    for (auto &c : plane) read_cost(c);
    for (auto &row : flag) for (auto &c : row) read_cost(c);
    std::string excess;
    if (std::cin >> excess) std::exit(2);
    for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
        const Cost &c = flag[i][j];
        if (c != flag[j][i] || c != flag[index_of[reflect(mask[i])]][j]) std::exit(2);
        if (bool(mask[i]&3) != bool(mask[j]&3) && c != Cost{}) std::exit(2);
        for (int k : {0,1}) {
            auto &l = least[bool(mask[i]&3)][k];
            l = std::min(l,c[k]);
        }
    }
    best.fill(std::numeric_limits<Z>::max());
}
void score(Hist h) {
    ++count;
    Cost v{};
    for (int u = 0; u < 13; ++u) for (int k : {0,1}) v[k] += h[u]*plane[u][k];
    // Each point is in four squares and no two points share a square.
    bool skip = true;
    for (int k : {0,1}) {
        Z bound = v[k] + 4*h[0]*least[1][k] + (81-4*h[0])*least[0][k];
        if (bound < (separate ? 0 : best[k])) skip = false;
    }
    if (h[0] && skip) return;
    ++priced;
    int col[9]{}, row[9];
    for (int i = 0; i < 9; ++i) {
        row[i] = mask[cells[i]];
        for (int bits = row[i]; bits; bits &= bits-1) col[__builtin_ctz(bits)] |= 1 << i;
    }
    for (int i = 0; i < 9; ++i) {
        const auto &r = rotated[row[i] | row[(i+1)%9]];
        for (int j = 0; j < 9; ++j) {
            const auto &z = flag[r[j]][rotated[col[j]|col[(j+1)%9]][i]];
            v[0] += z[0]; v[1] += z[1];
        }
    }
    if (h[0]) for (int k : {0,1}) best[k] = std::min(best[k], v[k]);
    else empty = v;
    if (v[0] < 0 || v[1] < 0) {
        ++bad;
        if (separate) {
            unsigned char ids[9];
            for (int i = 0; i < 9; ++i) ids[i] = cells[i];
            if (std::fwrite(&h,16,1,stdout)!=1 || std::fwrite(ids,9,1,stdout)!=1) std::exit(3);
        } else {
            std::cerr << "negative plane score " << v[0] << " " << v[1] << "\n";
            std::exit(1);
        }
    }
}
void visit(int k, int stab, Hist h) {
    if (k == 9) {
        for (int s = 0; s < 9; ++s) for (int d : {1,8}) {
            if (s==0 && d==1) continue;
            for (int i = 0; i < 9; ++i) {
                int a = kind[cells[(s+d*i)%9]], b = kind[cells[i]];
                if (a > b) return;
                if (a < b) break;
            }
        }
        score(h); return;
    }
    for (int v : next_row[cells[k-1]]) {
        if (kind[v] > kind[cells[0]]) continue;
        if (k==8 && !std::binary_search(next_row[cells[0]].begin(),next_row[cells[0]].end(),v)) continue;
        int sub = 0; bool ok = true;
        for (int bits = stab; bits; bits &= bits-1) {
            int s = __builtin_ctz(bits);
            if (image[v][s] < v) { ok = false; break; }
            if (image[v][s] == v) sub |= 1 << s;
        }
        if (!ok) continue;
        Hist z = h + self[v];
        for (int i = 0; i < k; ++i) z += between[dist(k,i)][cells[i]][v];
        cells[k] = v;
        visit(k+1,sub,z);
    }
}
int main(int argc, char **argv) {
    separate = argc==2 && std::strcmp(argv[1],"--separate")==0;
    if (argc!=1 && !separate) return 2;
    init(); read_input();
    for (int v = 0; v < N; ++v) {
        if (*std::min_element(image[v],image[v]+18)!=v) continue;
        int stab = 0;
        for (int s = 0; s < 18; ++s) if (image[v][s]==v) stab |= 1 << s;
        cells[0] = v;
        visit(1,stab,self[v]);
    }
    if (count!=73913875) return 1;
    std::cerr << "planes " << count << " priced " << priced << " negative " << bad << "\n";
    if (!separate) std::cout << count << " " << empty[0] << " " << empty[1] << " "
                             << best[0] << " " << best[1] << "\n";
}
