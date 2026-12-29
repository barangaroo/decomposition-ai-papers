// Second replay. Use the size-orbit counting argument of the earlier
// ../planar/replay_planes.cpp, without its profile table.
// Compute pair charges by cyclic correlations and labels by directed scans.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <vector>

using Z = long long;
using Value = std::array<Z,2>;
using Vec = std::array<int,9>;
Value coeff[13], B[42][42], self[512], both[5][512][512], lower[512], best;
Value plane_credit, point_debit;
int label[512][9], place[5][5];
Vec size_seq, row;
std::vector<int> choices[5], follows[512][5];
long long hit, traversed, labeled, exact;
int rotate(int r, int d) { return (r * (1 << d)) % 511; }  // r is never 511
int pop(int r) { return __builtin_popcount(r); }
Value operator+(Value a, Value b) { return {a[0]+b[0], a[1]+b[1]}; }
Value operator*(int c, Value a) { return {c*a[0], c*a[1]}; }

void take(Z &z) {
    if (!(std::cin >> z) || z < -1000000000000000LL || z > 1000000000000000LL) std::exit(2);
}
int directed(int a, int start, int step) {
    int r = 0;
    for (int p = 8; p >= 0; --p) r = r*2 + ((a >> ((start+p*step+9)%9)) & 1);
    return r;
}
void setup() {
    int idx = 0;
    for (int i = 0; i <= 4; ++i)
        for (int j = std::max(i,2); j <= 4; ++j) place[j][i] = place[i][j] = ++idx;
    for (int k = 0; k < 2; ++k) {
        for (auto &v : coeff) take(v[k]);
        for (int t : {0,21}) for (int i = t; i < t+21; ++i)
            for (int j = i; j < t+21; ++j) {
                take(B[i][j][k]);
                B[j][i][k] = B[i][j][k];
            }
        take(plane_credit[k]);
        take(point_debit[k]);
        if (plane_credit[k] < 0 || point_debit[k] < 0) std::exit(2);
        coeff[0][k] -= point_debit[k];
    }
    std::string extra;
    if (std::cin >> extra) std::exit(2);
    std::map<int,int> ids[2];
    std::vector<int> all;
    for (int a = 0; a < 511; ++a) if (!(a & rotate(a,1))) {
        all.push_back(a);
        choices[pop(a)].push_back(a);
        int m = std::min(a,directed(a,1,-1));
        ids[bool(m&3)][m] = 0;
    }
    if (all.size()!=76 || ids[0].size()!=21 || ids[1].size()!=21) std::exit(2);
    int rank = 0;
    for (auto &block : ids) for (auto &p : block) p.second = rank++;
    for (int a : all) {
        for (int j = 0; j < 9; ++j) {
            int m = std::min(directed(a,j,1), directed(a,j+1,-1));
            int u = label[a][j] = ids[bool(m&3)].at(m);
            // Lower bound if the other line through this square is unknown.
            for (int k : {0,1}) {
                Z v = 0;
                for (int l = 0; l < 42; ++l) v = std::min(v,B[u][l][k]);
                lower[a][k] += v;
            }
        }
        self[a] = pop(a)*coeff[0];
        for (int j = 2; j <= 4; ++j)
            self[a] = self[a] + pop(a & rotate(a,j))*coeff[place[0][j]];
        for (int b : all) {
            if (!(b & (a | rotate(a,1) | rotate(a,8)))) follows[a][pop(b)].push_back(b);
            for (int d = 1; d <= 4; ++d) for (int j = 0; j < 9; ++j) {
                int x = std::min(j,9-j);
                if (x < 2 && d < 2) continue;
                both[d][a][b] = both[d][a][b] + pop(b & rotate(a,j))*coeff[place[d][x]];
            }
        }
    }
}

void check_stars(int k, int base, int depth, int start, Value score, Vec &x, Z &total) {
    if (depth == k+5) {
        if (score[k] > 0) { std::cerr << "positive star\n"; std::exit(1); }
        ++total; return;
    }
    for (int j = start; j < base+21; ++j) {
        x[depth] = j;
        auto next = score;
        for (int i = 0; i < depth; ++i) next = next + B[x[i]][j];
        check_stars(k,base,depth+1,j,next,x,total);
    }
}

void complete(Value cost, Value bound) {
    ++hit;
    auto floor = cost + bound + lower[row[8]|row[0]];
    if (floor[0] >= best[0] && floor[1] >= best[1]) return;
    ++exact;
    // Gather the rows meeting each consecutive column pair.
    int v[9]{};
    for (int i = 0; i < 9; ++i)
        for (int s = row[i] | rotate(row[i],8); s; s &= s-1)
            v[__builtin_ctz(s)] |= 1 << i;
    for (int j = 0; j < 9; ++j) {
        auto &ids = label[v[j]];
        for (int i = 0; i < 9; ++i) {
            int y = label[row[i]|row[(i+1)%9]][j];
            if ((ids[i] < 21) != (y < 21)) std::abort();
            cost = cost + B[ids[i]][y];
        }
    }
    for (int k : {0,1}) {
        if (cost[k] < 0) { std::cerr << "negative plane\n"; std::exit(1); }
        best[k] = std::min(best[k], cost[k]);
    }
}
void assign(int k, Value score, Value bound) {
    if (k == 9) { complete(score, bound); return; }
    for (int a : follows[row[k-1]][size_seq[k]]) {
        if (k==8 && (row[0] & (a | rotate(a,8) | rotate(a,1)))) continue;
        auto extra = self[a];
        for (int i = 0; i < k; ++i)
            extra = extra + both[std::min(k-i,9-k+i)][a][row[i]];
        row[k] = a;
        assign(k+1,score+extra,bound+lower[a|row[k-1]]);
    }
}
void sizes(int k) {
    if (k < 9) {
        for (int t = 0; t <= 4; ++t) {
            if (k && (t > size_seq[0] || t+size_seq[k-1] > 4)) continue;
            size_seq[k] = t; sizes(k+1);
        }
        return;
    }
    if (size_seq[0]==0 || size_seq[0]+size_seq[8]>4) return;
    std::set<Vec> orbit;
    for (int j = 0; j < 9; ++j) for (int dir : {-1,1}) {
        Vec z{};
        for (int i = 0; i < 9; ++i) z[i] = size_seq[(j+i*dir+9)%9];
        if (z > size_seq) return;
        orbit.insert(z);
    }
    hit = 0;
    for (int a : choices[size_seq[0]]) if (a&1) {
        row[0] = a;
        assign(1,self[a]+plane_credit,{});
    }
    traversed += hit;
    Z w = hit * 9 * orbit.size();
    if (w % size_seq[0]) std::abort();
    labeled += w / size_seq[0];
}
int main() {
    setup();
    auto empty = plane_credit + 81*B[0][0];
    for (int k : {0,1}) {
        if (empty[k] < 0) return 1;
        for (int base : {0,21}) {
            Z total = 0;
            Vec x{};
            check_stars(k,base,0,base,{},x,total);
            if (total != (k ? 230230 : 53130)) return 1;
        }
    }
    best.fill(std::numeric_limits<Z>::max());
    sizes(0);
    if (labeled+1 != 22909432780LL || traversed != 411346408LL) return 1;
    std::cout << labeled+1 << " " << traversed << " " << exact << " " << best[0] << " " << best[1]
              << " " << empty[0] << " " << empty[1] << "\n";
}
