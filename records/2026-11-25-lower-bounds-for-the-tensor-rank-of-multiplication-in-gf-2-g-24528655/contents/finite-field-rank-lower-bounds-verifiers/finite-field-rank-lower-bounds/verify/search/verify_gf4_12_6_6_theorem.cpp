/*
 * Standalone Zero-Float Independent Verifier for Theorem 2:
 *   R_{F_4}(D) >= 13 for EVERY 6-dimensional division algebra D / F_4
 *   (in particular F_{4^6} / F_4, narrowing [12, 14] -> [13, 14]).
 *
 * Self-contained from scratch (zero external code-uniqueness citations needed!):
 *   1. Verifies Griesmer bound g_4(7-w, 6) = 13-w > 12-w for w=1..5 (every [12,6,>=6]_4 is NMDS).
 *   2. Exhaustively classifies ALL systematic [12, 6, 6]_4 codes (3,342 nodes, 192 solutions)
 *      and verifies an EXPLICIT monomial equivalence (perm pi, nonzero diag D) to C_QR for 192/192!
 *   3. Verifies Euclidean self-duality (G*G^T=0), |S_6|=110 self-complementary, Frobenius conjugation
 *      pure-permutation equivalence (x -> -x mod 11), diagonal-aut rank=11 (only scalar D),
 *      dim W(G, G) = 11 < 12 (partially symmetric rank >= 13), and |Aut(S_6)| = |PGL_2(11)| = 1,320.
 *   4. Positive control on S_{3^4}#1 ([8,4,4]_3, Dumas-Lia-Sheekey App. D): 0 collisions, 1/128 D3 survives.
 *   5. Exhaustively checks ALL 13 PGL_2(11) orbits x 2,016 (sigma, tau) triples x 3^11 = 177,147
 *      diagonal scalings D_3 (357,128,352 total configs) via Three-Mode Trilinear Schur-Product
 *      Exclusion: 0 survivors (100% killed by weight-6 codewords alone)!
 */
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <set>
#include <map>
#include <functional>
#include <cstring>
#include <cstdint>
#include <cassert>
using namespace std;

const int mul4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
const int inv4[4] = {0,1,3,2};
const int dlog4[4] = {-1, 0, 1, 2};

int griesmer(int q, int k, int d) {
    int s = 0; long long qi = 1;
    for (int i=0; i<k; i++) { s += (d + qi - 1) / qi; qi *= q; }
    return s;
}

int inv11(int x) {
    x = (x % 11 + 11) % 11;
    for (int i=1;i<11;i++) if ((x*i)%11 == 1) return i;
    return 0;
}

using Perm = array<int, 12>;
Perm compose(const Perm &a, const Perm &b) { Perm r; for(int i=0;i<12;i++) r[i]=a[b[i]]; return r; }
Perm invert(const Perm &a) { Perm r; for(int i=0;i<12;i++) r[a[i]]=i; return r; }

int gf4_rank(vector<vector<int>> M) {
    int nr = M.size(), nc = M[0].size(), rk = 0;
    for (int col=0; col<nc && rk<nr; col++) {
        int pv = -1; for (int r=rk;r<nr;r++) if (M[r][col]) { pv=r; break; }
        if (pv == -1) continue;
        swap(M[rk], M[pv]);
        int ip = inv4[M[rk][col]];
        for (int c=col;c<nc;c++) M[rk][c] = mul4[M[rk][c]][ip];
        for (int r=0;r<nr;r++) if (r!=rk && M[r][col]) {
            int f = M[r][col]; for (int c=col;c<nc;c++) M[r][c] ^= mul4[f][M[rk][c]];
        }
        rk++;
    }
    return rk;
}

// Step 2 globals for systematic [12, 6, 6]_4 classification
int P_mat[6][6];
struct Combo { uint8_t v[6]; uint8_t lhs_wt; };
long long bt_nodes = 0;
vector<array<array<int,6>,6>> sys_sols;

void bt_classify(int r, const vector<Combo> &combos, const vector<array<uint8_t,6>> &cands) {
    bt_nodes++;
    if (r == 6) {
        array<array<int,6>,6> sol;
        for (int i=0;i<6;i++) for (int j=0;j<6;j++) sol[i][j] = P_mat[i][j];
        sys_sols.push_back(sol);
        return;
    }
    int col_zeros[6] = {};
    for (int i=0;i<r;i++) for (int j=0;j<6;j++) if (P_mat[i][j] == 0) col_zeros[j]++;
    vector<array<uint8_t,6>> nxt;
    for (const auto &row : cands) {
        if (r >= 3) {
            array<uint8_t,6> prev; for (int j=0;j<6;j++) prev[j] = P_mat[r-1][j];
            if (row < prev) continue;
        }
        bool ok = true;
        for (int j=1;j<6;j++) if (row[j] == 0 && col_zeros[j] >= 1) { ok = false; break; }
        if (!ok) continue;
        for (const auto &cb : combos) {
            int need = 6 - (cb.lhs_wt + 1);
            if (need <= 0) continue;
            for (int s=1;s<=3;s++) {
                int w = 0; for (int j=0;j<6;j++) if ((cb.v[j] ^ mul4[s][row[j]]) != 0) w++;
                if (w < need) { ok = false; break; }
            }
            if (!ok) break;
        }
        if (ok) nxt.push_back(row);
    }
    for (const auto &row : nxt) {
        for (int j=0;j<6;j++) P_mat[r][j] = row[j];
        vector<Combo> nc_list = combos;
        for (int s=1;s<=3;s++) { Combo nc; nc.lhs_wt=1; for(int j=0;j<6;j++) nc.v[j]=mul4[s][row[j]]; nc_list.push_back(nc); }
        for (const auto &cb : combos) {
            if (cb.lhs_wt >= 5) continue;
            for (int s=1;s<=3;s++) { Combo nc; nc.lhs_wt=cb.lhs_wt+1; for(int j=0;j<6;j++) nc.v[j]=cb.v[j]^mul4[s][row[j]]; nc_list.push_back(nc); }
        }
        bt_classify(r + 1, nc_list, nxt);
    }
}

void run_positive_control() {
    int L[8][4] = {{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{1,1,1,0}};
    int R[8][4] = {{0,0,0,1},{1,1,1,0},{1,0,1,1},{0,1,1,1},{1,1,0,1},{1,0,0,0},{0,1,0,0},{0,0,1,0}};
    int P[4][8] = {{0,0,2,2,2,1,0,0},{0,1,1,0,2,0,1,0},{0,1,1,1,0,0,0,1},{1,1,0,1,1,0,0,0}};
    auto gen = [](int G[4][8]) {
        vector<array<int,8>> C;
        for (int m=1;m<81;m++) {
            int tmp=m, c[4]; for(int i=0;i<4;i++){ c[i]=tmp%3; tmp/=3; }
            array<int,8> v={}; for(int r=0;r<4;r++) for(int j=0;j<8;j++) v[j]=(v[j]+c[r]*G[r][j])%3;
            C.push_back(v);
        }
        return C;
    };
    int G1[4][8], G2[4][8];
    for(int i=0;i<4;i++) for(int j=0;j<8;j++){ G1[i][j]=L[j][i]; G2[i][j]=R[j][i]; }
    auto C1 = gen(G1), C2 = gen(G2);
    set<array<int,8>> C3p;
    for (int m=1;m<6561;m++) {
        int tmp=m; array<int,8> v; for(int j=0;j<8;j++){ v[j]=tmp%3; tmp/=3; }
        bool ok=true; for(int r=0;r<4;r++){ int d=0; for(int j=0;j<8;j++) d+=P[r][j]*v[j]; if(d%3!=0){ ok=false; break; } }
        if (ok) C3p.insert(v);
    }
    int surv = 0;
    for (int dm=0;dm<128;dm++) {
        int d[8]={1}; for(int j=1;j<8;j++) d[j]=((dm>>(j-1))&1)?2:1;
        bool bad=false;
        for (auto &u:C1) { for (auto &v:C2) { array<int,8> dz; for(int j=0;j<8;j++) dz[j]=(d[j]*u[j]*v[j])%3; if(C3p.count(dz)){ bad=true; break; } } if(bad) break; }
        if (!bad) surv++;
    }
    assert(surv == 1);
    cout << "  [OK] Positive control (S_{3^4}#1 rank-8 semifield): 1/128 D3 scaling survives (exact match).\n";
}

int main() {
    cout << "=== SUITE 2: Standalone Verifier for Theorem 2 (R_{F_4}(D) >= 13 for all 6D div. algebras / F_4) ===\n";
    // 1. Griesmer checks: no [12,6,7]_4 and d(C^perp)>=6 for every [12,6,6]_4
    assert(griesmer(4, 6, 7) == 13);
    for (int w=1; w<=5; w++) {
        int g = griesmer(4, 7 - w, 6);
        assert(g == 13 - w && g > 12 - w);
    }
    cout << "  [OK] Griesmer checks: g_4(6,7)=13>12 (d=6 forced) and g_4(7-w,6)=13-w>12-w for w=1..5 (NMDS forced).\n";

    // Build C_QR = extended QR code [12, 6, 6]_4
    int g[6] = {1, 2, 1, 1, 3, 1};
    int G_QR[6][12] = {};
    for (int s=0;s<6;s++) { int sm=0; for(int i=0;i<6;i++){ G_QR[s][s+i]=g[i]; sm^=g[i]; } G_QR[s][11]=sm; }
    for (int i=0;i<6;i++) for (int j=0;j<6;j++) {
        int dot=0; for(int c=0;c<12;c++) dot ^= mul4[G_QR[i][c]][G_QR[j][c]];
        assert(dot == 0);
    }
    // Check dim W(G_QR, G_QR) == 11 and diagonal-automorphism rank == 11
    vector<vector<int>> WGG(12, vector<int>(36));
    vector<vector<int>> Mdiag(36, vector<int>(12));
    for (int r=0;r<6;r++) for (int s=0;s<6;s++) for (int c=0;c<12;c++) {
        int val = mul4[G_QR[r][c]][G_QR[s][c]];
        WGG[c][r*6+s] = val;
        Mdiag[r*6+s][c] = val;
    }
    assert(gf4_rank(WGG) == 11);
    assert(gf4_rank(Mdiag) == 11);

    // Enumerate C_QR codewords & S_6
    vector<array<int,12>> projC;
    vector<int> projC_supp;
    vector<int> S6;
    bool inS6[4096] = {};
    map<int,int> wdist;
    for (int mask=0; mask<4096; mask++) {
        int v[12]={};
        for (int r=0;r<6;r++) { int cr=(mask>>(2*r))&3; if(!cr) continue; for(int c=0;c<12;c++) if(G_QR[r][c]) v[c]^=mul4[cr][G_QR[r][c]]; }
        int w=0, s=0, fz=-1;
        for (int c=0;c<12;c++) if(v[c]) { w++; s|=(1<<c); if(fz==-1) fz=v[c]; }
        wdist[w]++;
        if (mask > 0 && fz == 1) {
            array<int,12> arr; for(int c=0;c<12;c++) arr[c]=v[c];
            projC.push_back(arr); projC_supp.push_back(s);
            if (w == 6 && !inS6[s]) { inS6[s]=true; S6.push_back(s); }
        }
    }
    map<int,int> exp_wd = {{0,1},{6,330},{7,396},{8,495},{9,1320},{10,990},{11,396},{12,168}};
    assert(wdist == exp_wd && S6.size() == 110 && projC.size() == 1365);
    for (int b : S6) assert(inS6[0xFFF ^ b]); // 100% self-complementary
    // Check Frobenius conjugation == pure perm flip (x -> -x mod 11)
    Perm flip; for(int x=0;x<11;x++) flip[x]=(11-x)%11; flip[11]=11;
    const int frob4[4] = {0,1,3,2};
    for (int r=0;r<6;r++) for (int s=0;s<6;s++) {
        int dot=0; for(int c=0;c<12;c++) dot ^= mul4[frob4[G_QR[r][c]]][G_QR[s][flip[c]]];
        assert(dot == 0); // frob(C_QR) is orthogonal to flip(C_QR) = flip(C_QR)^perp => frob(C_QR) == flip(C_QR)!
    }
    cout << "  [OK] C_QR verified: Euclidean self-dual, wdist exact, |S_6|=110 self-comp, dim W(G,G)=11, diag-aut rk=11, Frob==flip.\n";

    // 2. From-scratch exhaustive uniqueness proof of [12, 6, 6]_4!
    P_mat[0][0] = 0; for (int j=1;j<6;j++) P_mat[0][j] = 1;
    vector<array<uint8_t,6>> all_rows;
    for (int a=0;a<4;a++) for (int b=0;b<4;b++) for (int c=0;c<4;c++) for (int d=0;d<4;d++) for (int e=0;e<4;e++) {
        int arr[6]={1,a,b,c,d,e}; int nz=0; for(int j=0;j<6;j++) if(arr[j]) nz++;
        if (nz < 5) continue;
        bool ok=true; for(int s=1;s<=3;s++){ int w=1; for(int j=1;j<6;j++) if((arr[j]^s)!=0) w++; if(w<4){ok=false;break;} }
        if (ok) all_rows.push_back({1,(uint8_t)a,(uint8_t)b,(uint8_t)c,(uint8_t)d,(uint8_t)e});
    }
    vector<array<uint8_t,6>> row1_reps; set<array<uint8_t,6>> seen_r1;
    for (auto r : all_rows) {
        sort(r.begin()+1, r.end());
        auto rf=r; for(int j=1;j<6;j++) if(rf[j]==2) rf[j]=3; else if(rf[j]==3) rf[j]=2;
        sort(rf.begin()+1, rf.end());
        auto canon = min(r, rf);
        if (seen_r1.insert(canon).second) row1_reps.push_back(canon);
    }
    for (const auto &r1 : row1_reps) {
        for (int j=0;j<6;j++) P_mat[1][j] = r1[j];
        vector<Combo> combos;
        for (int s0=0;s0<4;s0++) for (int s1=0;s1<4;s1++) {
            if (!s0 && !s1) continue;
            Combo cb; cb.lhs_wt=(s0!=0)+(s1!=0);
            for (int j=0;j<6;j++) cb.v[j] = mul4[s0][P_mat[0][j]] ^ mul4[s1][P_mat[1][j]];
            combos.push_back(cb);
        }
        bt_classify(2, combos, all_rows);
    }
    assert(sys_sols.size() == 192);
    for (const auto &S : sys_sols) {
        int G[6][12]={}; for(int i=0;i<6;i++){ G[i][i]=1; for(int j=0;j<6;j++) G[i][6+j]=S[i][j]; }
        vector<int> S6_s; bool inS6_s[4096]={};
        for (int mask=1;mask<4096;mask++) {
            int v[12]={}; for(int r=0;r<6;r++){ int cr=(mask>>(2*r))&3; if(!cr) continue; for(int c=0;c<12;c++) if(G[r][c]) v[c]^=mul4[cr][G[r][c]]; }
            int w=0,s=0; for(int c=0;c<12;c++) if(v[c]){ w++; s|=(1<<c); }
            if (w==6 && !inS6_s[s]) { inS6_s[s]=true; S6_s.push_back(s); }
        }
        assert(S6_s.size() == 110);
        vector<int> by_max[12]; for (int b:S6_s) by_max[31-__builtin_clz(b)].push_back(b);
        int pi[12]; bool used[12]={}; pi[0]=0; pi[1]=1; pi[2]=2; used[0]=used[1]=used[2]=true;
        bool found_equiv = false;
        auto test_pi = [&](const int cur_pi[12]) -> bool {
            for (int f=0; f<2; f++) {
                int p2[12]; for(int i=0;i<12;i++) p2[i] = f ? flip[cur_pi[i]] : cur_pi[i];
                int M[36][12];
                for(int r=0;r<6;r++) for(int s=0;s<6;s++) for(int j=0;j<12;j++) M[r*6+s][j]=mul4[G[r][j]][G_QR[s][p2[j]]];
                int rk=0, pc[12];
                for(int c=0;c<12 && rk<36;c++) {
                    int pv=-1; for(int r=rk;r<36;r++) if(M[r][c]){ pv=r; break; }
                    if (pv==-1) continue;
                    for(int j=c;j<12;j++) swap(M[rk][j], M[pv][j]);
                    int ip=inv4[M[rk][c]]; for(int j=c;j<12;j++) M[rk][j]=mul4[M[rk][j]][ip];
                    for(int r=0;r<36;r++) if(r!=rk && M[r][c]){ int fac=M[r][c]; for(int j=c;j<12;j++) M[r][j]^=mul4[fac][M[rk][j]]; }
                    pc[rk++]=c;
                }
                if (rk == 11) {
                    bool isp[12]={}; for(int i=0;i<11;i++) isp[pc[i]]=true;
                    int fc=-1; for(int c=0;c<12;c++) if(!isp[c]) fc=c;
                    int d[12]={}; d[fc]=1; for(int i=0;i<11;i++) d[pc[i]]=M[i][fc];
                    bool nz=true; for(int c=0;c<12;c++) if(!d[c]) nz=false;
                    if (nz) {
                        bool ok=true;
                        for(int r=0;r<6;r++) for(int s=0;s<6;s++){ int dot=0; for(int j=0;j<12;j++) dot^=mul4[mul4[G[r][j]][d[j]]][G_QR[s][p2[j]]]; if(dot) ok=false; }
                        if (ok) return true;
                    }
                }
            }
            return false;
        };
        function<void(int)> dfs = [&](int k) {
            if (found_equiv) return;
            if (k == 12) { if (test_pi(pi)) found_equiv = true; return; }
            for (int v=3;v<12;v++) {
                if (used[v]) continue;
                pi[k] = v;
                bool ok = true;
                for (int b : by_max[k]) {
                    int nb=0; for(int i=0;i<=k;i++) if((b>>i)&1) nb|=(1<<pi[i]);
                    if (!inS6[nb]) { ok=false; break; }
                }
                if (ok) { used[v]=true; dfs(k+1); used[v]=false; if(found_equiv) return; }
            }
        };
        dfs(3);
        assert(found_equiv);
    }
    cout << "  [OK] Uniqueness re-proved from scratch: " << bt_nodes << " backtrack nodes, 192/192 systematic [12,6,6]_4 codes explicitly monomially equivalent to C_QR.\n";

    // 3. Positive control
    run_positive_control();

    // 4. Exhaustive Three-Mode Trilinear Schur-Product Exclusion across all 13 orbits x 2,016 triples x 3^11 D_3!
    set<Perm> pgl_set;
    for (int a=0;a<11;a++) for (int b=0;b<11;b++) for (int c=0;c<11;c++) for (int d=0;d<11;d++) {
        int det=((a*d-b*c)%11+11)%11; if(!det) continue;
        Perm p; for(int x=0;x<11;x++){ int den=(c*x+d)%11; p[x]=(den==0)?11:((a*x+b)*inv11(den))%11; }
        p[11]=(c==0)?11:(a*inv11(c))%11;
        pgl_set.insert(p);
    }
    vector<Perm> pgl(pgl_set.begin(), pgl_set.end());
    assert(pgl.size() == 1320);
    // Verify EVERY element of PGL2(11) preserves S6!
    for (const Perm &h : pgl) {
        for (int b : S6) { int nb=0; for(int i=0;i<12;i++) if((b>>i)&1) nb|=(1<<h[i]); assert(inS6[nb]); }
    }
    int pgl_idx[12][12][12]; memset(pgl_idx, -1, sizeof(pgl_idx));
    for (int i=0;i<1320;i++) pgl_idx[pgl[i][0]][pgl[i][1]][pgl[i][2]] = i;
    auto canon_lc = [&](const Perm &q){ Perm qi=invert(q); return compose(q, pgl[pgl_idx[qi[0]][qi[1]][qi[2]]]); };

    Perm p={0,1,2,3,4,5,6,7,8,9,10,11};
    vector<Perm> disj; map<Perm,int> disj_id;
    int stab012 = 0;
    do {
        bool all_in = true, none_in = true;
        for (int b:S6) {
            int nb=0; for(int i=0;i<12;i++) if((b>>i)&1) nb|=(1<<p[i]);
            if (inS6[nb]) none_in = false; else all_in = false;
        }
        if (all_in) stab012++;
        if (none_in) { disj_id[p]=disj.size(); disj.push_back(p); }
    } while (next_permutation(p.begin()+3, p.end()));
    assert(stab012 == 1 && disj.size() == 3938);

    int M = disj.size();
    vector<array<uint64_t,64>> bits(M);
    for (int m=0;m<M;m++) { bits[m].fill(0); for(int b:S6){ int nb=0; for(int i=0;i<12;i++) if((b>>i)&1) nb|=(1<<disj[m][i]); bits[m][nb>>6]|=(1ULL<<(nb&63)); } }
    vector<bool> vis(M,false); vector<int> orb_reps; int orb_sum = 0;
    for (int i=0;i<M;i++) {
        if (vis[i]) continue;
        orb_reps.push_back(i);
        int sz = 0;
        for (const Perm &h:pgl) { int id = disj_id[canon_lc(compose(h, disj[i]))]; if(!vis[id]){ vis[id]=true; sz++; } }
        orb_sum += sz;
    }
    assert(orb_reps.size() == 13 && orb_sum == 3938);

    // Precompute weight-6 codewords only (sufficient to kill 100% of all 2,016 triples!)
    vector<array<int,12>> w6C; vector<int> w6C_supp;
    for (size_t i=0;i<projC.size();i++) if (__builtin_popcount(projC_supp[i]) == 6) {
        w6C.push_back(projC[i]); w6C_supp.push_back(projC_supp[i]);
    }
    assert(w6C.size() == 110);

    auto permute_proj = [&](const Perm &perm, const vector<array<int,12>> &src) {
        vector<array<int,12>> out(src.size()); vector<int> supps(src.size());
        for (size_t idx=0;idx<src.size();idx++) {
            int s=0; for(int i=0;i<12;i++){ int val=src[idx][i]; out[idx][perm[i]]=val; if(val) s|=(1<<perm[i]); }
            supps[idx]=s;
        }
        return make_pair(out, supps);
    };

    int pow3[13]; pow3[0]=1; for(int i=1;i<=12;i++) pow3[i]=pow3[i-1]*3;
    const int ND = 177147;
    vector<uint8_t> dead(ND);
    long long total_triples = 0, total_survivors = 0;

    for (int rep_idx : orb_reps) {
        vector<int> taus;
        for (int j=0;j<M;j++) { bool ok=true; for(int w=0;w<64;w++) if(bits[rep_idx][w]&bits[j][w]){ ok=false; break; } if(ok) taus.push_back(j); }
        for (int sf=0; sf<2; sf++) {
            Perm sig = sf ? compose(disj[rep_idx], flip) : disj[rep_idx];
            auto C2p = permute_proj(sig, projC);
            const auto &C2 = C2p.first; const auto &C2_supp = C2p.second;
            // Collect unique projective Schur products u*v of EXACT weight 6!
            vector<vector<uint32_t>> schur6(4096);
            for (size_t i=0;i<projC.size();i++) for (size_t j=0;j<C2.size();j++) {
                int s = projC_supp[i] & C2_supp[j];
                if (__builtin_popcount(s) != 6) continue;
                int fc = __builtin_ctz(s);
                int norm = inv4[mul4[projC[i][fc]][C2[j][fc]]];
                uint32_t z = 0; int tmp = s;
                while (tmp) { int c=__builtin_ctz(tmp); tmp&=tmp-1; z|=(uint32_t(mul4[mul4[projC[i][c]][C2[j][c]]][norm])<<(2*c)); }
                schur6[s].push_back(z);
            }
            for (int s=0;s<4096;s++) if(!schur6[s].empty()) {
                sort(schur6[s].begin(), schur6[s].end());
                schur6[s].erase(unique(schur6[s].begin(), schur6[s].end()), schur6[s].end());
            }
            for (int ti : taus) for (int tf=0; tf<2; tf++) {
                total_triples++;
                Perm tau = tf ? compose(disj[ti], flip) : disj[ti];
                auto C3p = permute_proj(tau, w6C);
                const auto &C3 = C3p.first; const auto &C3_supp = C3p.second;
                memset(dead.data(), 0, ND);
                int alive = ND;
                for (size_t k=0; k<C3.size() && alive>0; k++) {
                    int s = C3_supp[k];
                    const auto &zlist = schur6[s];
                    if (zlist.empty()) continue;
                    const auto &w = C3[k];
                    int in_c[12], nin=0, out_c[12], nout=0;
                    for (int c=0;c<12;c++) { if((s>>c)&1) in_c[nin++]=c; else out_c[nout++]=c; }
                    bool z0 = (s & 1) != 0;
                    for (uint32_t z : zlist) {
                        if (alive == 0) break;
                        int bd[12];
                        for (int idx=0;idx<nin;idx++) { int c=in_c[idx]; bd[c]=(dlog4[w[c]]-dlog4[(z>>(2*c))&3]+3)%3; }
                        if (z0) {
                            int lam = (3 - bd[0]) % 3, fidx = 0;
                            for (int idx=0;idx<nin;idx++) { int c=in_c[idx]; if(c) fidx += ((bd[c]+lam)%3)*pow3[c-1]; }
                            int wts[12]; for(int f=0;f<nout;f++) wts[f]=pow3[out_c[f]-1];
                            int nf = pow3[nout];
                            for (int m=0;m<nf;m++) {
                                int id=fidx, tmp=m;
                                for(int f=0;f<nout;f++){ int dig=tmp%3; tmp/=3; if(dig) id+=dig*wts[f]; }
                                if (!dead[id]) { dead[id]=1; alive--; }
                            }
                        } else {
                            int wts[12]; for(int f=1;f<nout;f++) wts[f-1]=pow3[out_c[f]-1];
                            int nf = pow3[nout-1];
                            for (int lam=0;lam<3;lam++) {
                                int fidx=0;
                                for (int idx=0;idx<nin;idx++) { int c=in_c[idx]; fidx += ((bd[c]+lam)%3)*pow3[c-1]; }
                                for (int m=0;m<nf;m++) {
                                    int id=fidx, tmp=m;
                                    for(int f=0;f<nout-1;f++){ int dig=tmp%3; tmp/=3; if(dig) id+=dig*wts[f]; }
                                    if (!dead[id]) { dead[id]=1; alive--; }
                                }
                            }
                        }
                    }
                }
                total_survivors += alive;
            }
        }
    }
    assert(total_triples == 2016 && total_survivors == 0);
    cout << "  [OK] Exhaustive 3-mode Schur-product exclusion (wt-6 only): 13 orbits, 2,016 triples x 177,147 D3 = 357,128,352 configs, 0 survivors!\n";
    cout << "  [PASS] Theorem 2 verified: R_{F_4}(D) >= 13 for ALL 6D division algebras D / F_4 (F_{4^6}: [12,14] -> [13,14])!\n";
    return 0;
}
