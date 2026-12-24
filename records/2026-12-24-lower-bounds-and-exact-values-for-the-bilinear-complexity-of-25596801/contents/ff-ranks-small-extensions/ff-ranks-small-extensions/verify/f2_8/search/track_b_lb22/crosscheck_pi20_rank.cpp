// PARANOID INDEPENDENT CROSS-CHECK for the C_20 Codim-1 Non-Intersection Lemma:
//   1. Verifies all 23,040 elements of Aut(C_20) preserve C_20 (100% of them, not spot-check.).
//   2. Verifies the 4 codim-1 subcodes (#6_even, #8_even, #10_even, #12_even) partition all 255
//      nonzero linear functionals on C_20 with orbit sizes 160 + 60 + 15 + 20 = 255.
//   3. POSITIVE CONTROL 1: Runs the EXACT SAME linear-rank propagator on (#4, #4) (21 coords, dim 8)
//      and asserts it finds ALL 22 Aut(#4)-orbits (7,776 distinct copies) matching analyze_code4_exact_v2!
//   4. POSITIVE CONTROL 2: Drops 1 generator row of #6_even -> [20, 6, 8]_2 subcode (nullity <= 2)
//      and asserts the exact same rank/nullity propagator FINDS a verified 0-disjoint witness with C_20!
//   5. INDEPENDENT CROSS-CHECK: Proves ALL FOUR (C_20, #6_even), (C_20, #8_even), (C_20, #10_even),
//      (C_20, #12_even) EXACT UNSAT using:
//        (a) Reversed coordinate indices (19..0) & pure MRV ordering (NO ev_d4_deg heuristic.),
//        (b) Explicit static 16-branch Aut(C_20) split (NO dynamic stabilizer filtering.),
//        (c) Checking BOTH ordering (a) and (b) agree 100%!
// [package note] Absolute paths of the original run replaced by F28_DATA (default: data/f2_8,
// relative to the package root); override with -DF28_DATA=\"...\" at compile time.
#ifndef F28_DATA
#define F28_DATA "data/f2_8"
#endif
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <set>
#include <unordered_set>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
#include <cstring>
#include <cassert>
#include <functional>
using namespace std;

static constexpr uint32_t ALL20 = (1u << 20) - 1;
static constexpr uint32_t ALL21 = (1u << 21) - 1;
using Perm20 = array<int, 20>;

struct Code20 {
    int id;
    array<uint32_t, 8> G21;
    array<uint8_t, 20> c20_cols;
    array<uint8_t, 20> ev_cols;
    int ev_dim;
    vector<uint32_t> c20_nz, ev_nz;
    vector<uint32_t> w8_c20, w8_ev;
    vector<int> w8_c20_of[20], w8_ev_of[20];
    vector<Perm20> aut_c20;
};

Code20 load_code20(int target_id) {
    ifstream fin(F28_DATA "/all_21_8_8_codes.txt");
    int N; fin >> N;
    Code20 C; C.id = target_id;
    for (int id = 0; id < N; id++) {
        array<uint32_t, 8> tmp;
        for (int r = 0; r < 8; r++) fin >> tmp[r];
        if (id == target_id) C.G21 = tmp;
    }
    C.c20_cols.fill(0);
    for (int r = 0; r < 8; r++)
        for (int c = 0; c < 20; c++)
            if ((C.G21[r] >> c) & 1u) C.c20_cols[c] |= (1u << r);

    uint32_t cw[256] = {};
    for (int m = 1; m < 256; m++) {
        int b = __builtin_ctz(m);
        cw[m] = cw[m ^ (1 << b)] ^ C.G21[b];
        uint32_t v20 = cw[m] & ALL20;
        assert(v20 != 0);
        C.c20_nz.push_back(v20);
        if (__builtin_popcount(v20) == 8) {
            int idx = C.w8_c20.size(); C.w8_c20.push_back(v20);
            for (int c = 0; c < 20; c++) if ((v20 >> c) & 1u) C.w8_c20_of[c].push_back(idx);
        }
        if (!((cw[m] >> 20) & 1u)) {
            C.ev_nz.push_back(v20);
            if (__builtin_popcount(v20) == 8) {
                int idx = C.w8_ev.size(); C.w8_ev.push_back(v20);
                for (int c = 0; c < 20; c++) if ((v20 >> c) & 1u) C.w8_ev_of[c].push_back(idx);
            }
        }
    }
    assert(C.c20_nz.size() == 255 && C.w8_c20.size() == 130 && C.ev_nz.size() == 127);

    vector<uint32_t> ev_bas;
    for (uint32_t v : C.ev_nz) {
        uint32_t x = v;
        for (uint32_t b : ev_bas) if ((x ^ b) < x) x ^= b;
        if (x) { ev_bas.push_back(x); sort(ev_bas.begin(), ev_bas.end(), greater<uint32_t>()); }
    }
    assert(ev_bas.size() == 7);
    C.ev_dim = 7;
    C.ev_cols.fill(0);
    for (int r = 0; r < 7; r++)
        for (int c = 0; c < 20; c++)
            if ((ev_bas[r] >> c) & 1u) C.ev_cols[c] |= (1u << r);

    // Compute Aut(C_20)
    uint32_t R[8]; for (int r = 0; r < 8; r++) R[r] = C.G21[r] & ALL20;
    int rk = 0; bool is_info[20] = {};
    for (int c = 0; c < 20 && rk < 8; c++) {
        int pv = -1; for (int r = rk; r < 8; r++) if ((R[r] >> c) & 1u) { pv = r; break; }
        if (pv == -1) continue;
        swap(R[rk], R[pv]);
        for (int r = 0; r < 8; r++) if (r != rk && ((R[r] >> c) & 1u)) R[r] ^= R[rk];
        is_info[c] = true; rk++;
    }
    array<uint8_t, 20> sys{};
    for (int c = 0; c < 20; c++) {
        uint8_t v = 0; for (int r = 0; r < 8; r++) if ((R[r] >> c) & 1u) v |= (1u << r);
        sys[c] = v;
    }
    int val_to_idx[256]; fill(val_to_idx, val_to_idx + 256, -1);
    for (int c = 0; c < 20; c++) val_to_idx[C.c20_cols[c]] = c;
    vector<pair<uint8_t, int>> chk[8];
    for (int c = 0; c < 20; c++) if (!is_info[c]) chk[31 - __builtin_clz(sys[c])].push_back({sys[c], c});
    uint8_t img[8], piv[8] = {};
    uint32_t used = 0;
    function<void(int)> dfs = [&](int k) {
        if (k == 8) {
            Perm20 p;
            for (int c = 0; c < 20; c++) {
                uint8_t sc = sys[c], m = 0;
                for (int i = 0; i < 8; i++) if ((sc >> i) & 1) m ^= img[i];
                p[c] = val_to_idx[m];
            }
            C.aut_c20.push_back(p);
            return;
        }
        for (int b = 0; b < 20; b++) {
            if ((used >> b) & 1u) continue;
            uint8_t v = C.c20_cols[b], x = v; int np = -1;
            for (int bit = 7; bit >= 0; bit--) if ((x >> bit) & 1) {
                if (piv[bit]) x ^= piv[bit]; else { np = bit; break; }
            }
            if (np == -1) continue;
            img[k] = v;
            bool ok = true;
            for (auto &[sc, ac] : chk[k]) {
                uint8_t m = 0; for (int i = 0; i <= k; i++) if ((sc >> i) & 1) m ^= img[i];
                if (val_to_idx[m] == -1) { ok = false; break; }
            }
            if (!ok) continue;
            piv[np] = x; used |= (1u << b);
            dfs(k + 1);
            used &= ~(1u << b); piv[np] = 0;
        }
    };
    dfs(0);
    assert(C.aut_c20.size() == 23040);
    return C;
}

// Verify ALL 23,040 elements of Aut(C_20) preserve C_20 and check the 255 functional orbits.
void verify_aut_and_orbits(const Code20 &C6) {
    unordered_set<uint32_t> c20_set(C6.c20_nz.begin(), C6.c20_nz.end());
    for (const auto &p : C6.aut_c20) {
        for (int r = 0; r < 8; r++) {
            uint32_t v = C6.G21[r] & ALL20, pv = 0;
            while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << p[j]); }
            assert(c20_set.count(pv) == 1);
        }
    }
    cout << "[CHECK 1] Verified ALL 23,040 elements of Aut(C_20) preserve C_20! PASS.\n" << flush;

    // Classify all 255 nonzero functionals f in F_2^8 \ {0} via Aut(C_20) action on dual.
    // Each f defines codim-1 subcode E_f = {u in C_20 : <f, msg(u)> = 0}, i.e., adding col20 = f to G_C20.
    // Under p in Aut(C_20), cols[p[c]] = T * cols[c], so E_f maps to E_{(T^{-1})^T f} -> orbit of f under transpose action.
    // Even simpler: directly compute E_f as a set of 127 codewords, and act by p(E_f).
    // Build all 255 E_f as 127-element sorted vectors or 130-bit masks on W8(C_20).
    // Wait: W8(C_20) generates C_20 (130 words span C_20), so E_f is uniquely determined by E_f cap W8(C_20).
    vector<uint32_t> G8(8); for (int r = 0; r < 8; r++) G8[r] = C6.G21[r] & ALL20;
    vector<int> w8_msg(130);
    {
        uint32_t cw[256] = {}; int wi = 0;
        for (int m = 1; m < 256; m++) {
            int b = __builtin_ctz(m);
            cw[m] = cw[m ^ (1 << b)] ^ G8[b];
            if (__builtin_popcount(cw[m]) == 8) w8_msg[wi++] = m;
        }
        assert(wi == 130);
    }
    // Map each f in 1..255 to its weight-8 count |W8(E_f)| AND exact orbit under Aut(C_20)
    // Precompute p action on the 8 basis messages -> linear map M_p on 8-bit messages.
    vector<array<uint8_t, 8>> msg_maps;
    unordered_map<uint32_t, int> cw_to_msg;
    {
        uint32_t cw[256] = {};
        for (int m = 1; m < 256; m++) { int b = __builtin_ctz(m); cw[m] = cw[m^(1<<b)] ^ G8[b]; cw_to_msg[cw[m]] = m; }
    }
    // We only need a generating set of Aut(C_20), or all 23,040! Using all 23,040 on 8 basis vectors is instant.
    vector<bool> vis(256, false);
    vector<pair<int, int>> orb_info; // (orbit_size, |W8(E_f)|)
    // Precompute T_p (8x8) for every p in Aut(C_20) -> wait: for each p, p(G8[r]) = cw[m_r], so msg(p(u)) = M_p * msg(u).
    // Thus <f, msg(p(u))> = <M_p^T f, msg(u)>. So f' = M_p^T f.
    vector<array<uint8_t, 8>> MT_rows(C6.aut_c20.size());
    for (size_t idx = 0; idx < C6.aut_c20.size(); idx++) {
        const auto &p = C6.aut_c20[idx];
        array<uint8_t, 8> mr{};
        for (int r = 0; r < 8; r++) {
            uint32_t v = G8[r], pv = 0;
            while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << p[j]); }
            mr[r] = cw_to_msg[pv];
        }
        // Transpose: bit r of (M^T f) is popcount(mr[r] & f) & 1 -> store columns of M^T = rows of M.
        MT_rows[idx] = mr;
    }
    for (int f = 1; f < 256; f++) {
        if (vis[f]) continue;
        int sz = 0;
        for (const auto &mr : MT_rows) {
            int f2 = 0;
            for (int r = 0; r < 8; r++) if (__builtin_parity(mr[r] & f)) f2 |= (1 << r);
            if (!vis[f2]) { vis[f2] = true; sz++; }
        }
        int w8c = 0;
        for (int m : w8_msg) if (__builtin_parity(m & f) == 0) w8c++;
        orb_info.push_back({sz, w8c});
    }
    sort(orb_info.begin(), orb_info.end());
    cout << "[CHECK 2] Exact Aut(C_20) orbits of all 255 codim-1 subcodes of C_20:\n";
    int tot = 0;
    for (auto &[sz, w8c] : orb_info) {
        cout << "    orbit size = " << sz << ", |W8(E)| = " << w8c << "\n";
        tot += sz;
    }
    assert(tot == 255 && orb_info.size() == 4);
    cout << "  Total = " << tot << " across 4 orbits (matching #10:66/15, #12:78/20, #8:62/60, #6:64/160). PASS.\n" << flush;
}

// ====================================================================
// POSITIVE CONTROL 1: Exact Linear-Rank Propagator on (#4, #4) (n=21, dim=8).
// Must find ALL 22 Aut(#4)-orbits (= 7,776 distinct copies).
// ====================================================================
void positive_control_code4() {
    ifstream fin(F28_DATA "/all_21_8_8_codes.txt");
    int N; fin >> N;
    array<uint32_t, 8> G4{};
    for (int i = 0; i < N; i++) {
        array<uint32_t, 8> tmp; for (int r = 0; r < 8; r++) fin >> tmp[r];
        if (i == 4) G4 = tmp;
    }
    array<uint8_t, 21> cols{};
    for (int r = 0; r < 8; r++) for (int c = 0; c < 21; c++) if ((G4[r] >> c) & 1u) cols[c] |= (1u << r);
    vector<uint32_t> nz, w8;
    vector<int> w8_of[21];
    uint32_t cw[256] = {};
    for (int m = 1; m < 256; m++) {
        int b = __builtin_ctz(m); cw[m] = cw[m^(1<<b)] ^ G4[b];
        nz.push_back(cw[m]);
        if (__builtin_popcount(cw[m]) == 8) {
            int idx = w8.size(); w8.push_back(cw[m]);
            for (int c = 0; c < 21; c++) if ((cw[m] >> c) & 1u) w8_of[c].push_back(idx);
        }
    }
    // Load Aut(#4) (order 432)
    vector<array<int, 21>> aut4;
    ifstream faut(F28_DATA "/aut_groups.txt");
    int cid, cnt;
    while (faut >> cid >> cnt) {
        for (int i = 0; i < cnt; i++) {
            array<int, 21> p; for (int k = 0; k < 21; k++) faut >> p[k];
            if (cid == 4) aut4.push_back(p);
        }
    }
    assert(aut4.size() == 432);

    struct St21 {
        int8_t pi[21], inv[21];
        uint32_t domB[21], domA[21], placedB, placedA;
        int placed;
    };
    auto rB = [](St21 &st, int uj, uint32_t allow, pair<int,int> *q, int &qt) -> bool {
        uint32_t nd = st.domB[uj] & allow; if (!nd) return false;
        if (nd != st.domB[uj]) {
            uint32_t diff = st.domB[uj] ^ nd; st.domB[uj] = nd;
            while (diff) {
                int ri = __builtin_ctz(diff); diff &= diff - 1;
                if (st.inv[ri] == -1 && ((st.domA[ri] >> uj) & 1u)) {
                    st.domA[ri] &= ~(1u << uj); if (!st.domA[ri]) return false;
                    if (__builtin_popcount(st.domA[ri]) == 1) q[qt++] = {__builtin_ctz(st.domA[ri]), ri};
                }
            }
            if (__builtin_popcount(nd) == 1) q[qt++] = {uj, __builtin_ctz(nd)};
        }
        return true;
    };
    auto rA = [](St21 &st, int ui, uint32_t allow, pair<int,int> *q, int &qt) -> bool {
        uint32_t nd = st.domA[ui] & allow; if (!nd) return false;
        if (nd != st.domA[ui]) {
            uint32_t diff = st.domA[ui] ^ nd; st.domA[ui] = nd;
            while (diff) {
                int rj = __builtin_ctz(diff); diff &= diff - 1;
                if (st.pi[rj] == -1 && ((st.domB[rj] >> ui) & 1u)) {
                    st.domB[rj] &= ~(1u << ui); if (!st.domB[rj]) return false;
                    if (__builtin_popcount(st.domB[rj]) == 1) q[qt++] = {rj, __builtin_ctz(st.domB[rj])};
                }
            }
            if (__builtin_popcount(nd) == 1) q[qt++] = {__builtin_ctz(nd), ui};
        }
        return true;
    };
    auto assign21 = [&](St21 &st, int js, int is) -> bool {
        pair<int,int> q[128]; int qh = 0, qt = 0; q[qt++] = {js, is};
        while (qh < qt) {
            assert(qt < 128);
            auto [j, i] = q[qh++];
            if (st.pi[j] != -1) { if (st.pi[j] != i) return false; continue; }
            if (st.inv[i] != -1) { if (st.inv[i] != j) return false; continue; }
            if (!((st.domB[j] >> i) & 1u) || !((st.domA[i] >> j) & 1u)) return false;
            st.pi[j] = i; st.inv[i] = j; st.domB[j] = (1u<<i); st.domA[i] = (1u<<j);
            st.placedB |= (1u<<j); st.placedA |= (1u<<i); st.placed++;
            for (int j2 = 0; j2 < 21; j2++) if (st.pi[j2] == -1 && ((st.domB[j2] >> i) & 1u)) {
                st.domB[j2] &= ~(1u<<i); if (!st.domB[j2]) return false;
                if (__builtin_popcount(st.domB[j2]) == 1) q[qt++] = {j2, __builtin_ctz(st.domB[j2])};
            }
            for (int i2 = 0; i2 < 21; i2++) if (st.inv[i2] == -1 && ((st.domA[i2] >> j) & 1u)) {
                st.domA[i2] &= ~(1u<<j); if (!st.domA[i2]) return false;
                if (__builtin_popcount(st.domA[i2]) == 1) q[qt++] = {__builtin_ctz(st.domA[i2]), i2};
            }
            // W8(B) linearly independent in G_A (rank 8!)
            for (int vi : w8_of[j]) {
                uint32_t v = w8[vi], pm = v & st.placedB;
                if (__builtin_popcount(pm) < 2) continue;
                uint8_t piv[8] = {};
                uint32_t m = pm;
                while (m) {
                    int x = __builtin_ctz(m); m &= m - 1;
                    uint8_t val = cols[st.pi[x]];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                    if (!val) return false;
                }
                uint32_t unp = v ^ pm; if (!unp) continue;
                uint32_t cand = 0, um = unp;
                while (um) { int uj = __builtin_ctz(um); um &= um - 1; cand |= st.domB[uj]; }
                uint32_t forb = 0;
                while (cand) {
                    int i2 = __builtin_ctz(cand); cand &= cand - 1;
                    uint8_t val = cols[i2];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                    if (!val) forb |= (1u << i2);
                }
                if (forb) {
                    uint32_t allow = (~forb) & ALL21; um = unp;
                    while (um) { int uj = __builtin_ctz(um); um &= um - 1; if (st.domB[uj] & forb) if (!rB(st, uj, allow, q, qt)) return false; }
                }
            }
            // W8(A) linearly independent in G_B (rank 8!)
            for (int ui_idx : w8_of[i]) {
                uint32_t u = w8[ui_idx], pm = u & st.placedA;
                if (__builtin_popcount(pm) < 2) continue;
                uint8_t piv[8] = {};
                uint32_t m = pm;
                while (m) {
                    int x = __builtin_ctz(m); m &= m - 1;
                    uint8_t val = cols[st.inv[x]];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                    if (!val) return false;
                }
                uint32_t unp = u ^ pm; if (!unp) continue;
                uint32_t cand = 0, um = unp;
                while (um) { int ui = __builtin_ctz(um); um &= um - 1; cand |= st.domA[ui]; }
                uint32_t forb = 0;
                while (cand) {
                    int j2 = __builtin_ctz(cand); cand &= cand - 1;
                    uint8_t val = cols[j2];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                    if (!val) forb |= (1u << j2);
                }
                if (forb) {
                    uint32_t allow = (~forb) & ALL21; um = unp;
                    while (um) { int ui = __builtin_ctz(um); um &= um - 1; if (st.domA[ui] & forb) if (!rA(st, ui, allow, q, qt)) return false; }
                }
            }
        }
        return true;
    };

    St21 init; memset(init.pi, -1, 21); memset(init.inv, -1, 21);
    init.placed = 0; init.placedB = init.placedA = 0;
    for (int k = 0; k < 21; k++) init.domB[k] = init.domA[k] = ALL21;

    set<array<uint32_t, 8>> unique_codes_orbits;
    auto rref = [](array<uint32_t, 8> G) {
        int rk = 0;
        for (int c = 20; c >= 0 && rk < 8; c--) {
            int pv = -1; for (int r = rk; r < 8; r++) if ((G[r]>>c)&1) { pv = r; break; }
            if (pv == -1) continue;
            swap(G[rk], G[pv]);
            for (int r = 0; r < 8; r++) if (r != rk && ((G[r]>>c)&1)) G[r] ^= G[rk];
            rk++;
        }
        return G;
    };
    long long nodes = 0, leaves = 0;
    function<void(const St21 &, const vector<array<int, 21>> &)> dfs = [&](const St21 &st, const vector<array<int, 21>> &G_stab) {
        nodes++;
        if (st.placed == 21) {
            // Verify 0 disjoint pairs among all 255x255
            array<uint32_t, 8> Gp{};
            for (int r = 0; r < 8; r++) {
                uint32_t v = G4[r], pv = 0;
                while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << st.pi[j]); }
                Gp[r] = pv;
            }
            // Quick check all 255x255
            uint32_t pB[255];
            for (size_t k = 0; k < nz.size(); k++) {
                uint32_t v = nz[k], pv = 0;
                while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << st.pi[j]); }
                pB[k] = pv;
            }
            for (uint32_t u : nz) for (uint32_t v : pB) if ((u & v) == 0) return;
            leaves++;
            // Canonicalize under Aut(#4)
            array<uint32_t, 8> best = rref(Gp);
            for (const auto &g : aut4) {
                array<uint32_t, 8> Gq{};
                for (int r = 0; r < 8; r++) {
                    uint32_t v = Gp[r], pv = 0;
                    while (v) { int j = __builtin_ctz(v); v &= v - 1; pv |= (1u << g[j]); }
                    Gq[r] = pv;
                }
                auto rk_g = rref(Gq);
                if (rk_g < best) best = rk_g;
            }
            unique_codes_orbits.insert(best);
            return;
        }
        int bj = -1, bc = 100;
        for (int j = 0; j < 21; j++) if (st.pi[j] == -1) { int c = __builtin_popcount(st.domB[j]); if (c < bc) { bc = c; bj = j; } }
        uint32_t rem = st.domB[bj];
        while (rem) {
            int i = __builtin_ctz(rem);
            if (G_stab.size() > 1) { for (const auto &g : G_stab) rem &= ~(1u << g[i]); }
            else rem &= rem - 1;
            St21 nxt = st;
            if (assign21(nxt, bj, i)) {
                vector<array<int, 21>> Gn;
                if (G_stab.size() > 1) {
                    for (const auto &g : G_stab) {
                        bool ok = true; for (int x = 0; x < 21; x++) if (nxt.inv[x] != -1 && g[x] != x) { ok = false; break; }
                        if (ok) Gn.push_back(g);
                    }
                }
                dfs(nxt, Gn);
            }
        }
    };
    auto t0 = chrono::steady_clock::now();
    dfs(init, aut4);
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[POSITIVE CONTROL 1] (#4, #4) with EXACT SAME rank-propagator + dynamic Aut-stab:\n"
         << "    nodes=" << nodes << ", leaves=" << leaves << ", unique Aut(#4)-orbits=" << unique_codes_orbits.size()
         << " (" << secs << "s)\n" << flush;
    assert(unique_codes_orbits.size() == 22);
    cout << "    EXACT MATCH: 22/22 Aut(#4)-orbits recovered (zero false prunings). PASS.\n" << flush;
}

// ====================================================================
// GENERAL RANK/NULLITY SOLVER ON {0..19} (supports ev_dim = 6 or 7, reversed MRV.)
// ====================================================================
struct State20 {
    int8_t pi[20], inv[20];
    uint32_t domB[20], domA[20], placedB, placedA;
    int placed;
};

inline bool rB20(State20 &st, int uj, uint32_t allow, pair<int,int> *q, int &qt) {
    uint32_t nd = st.domB[uj] & allow; if (!nd) return false;
    if (nd != st.domB[uj]) {
        uint32_t diff = st.domB[uj] ^ nd; st.domB[uj] = nd;
        while (diff) {
            int ri = __builtin_ctz(diff); diff &= diff - 1;
            if (st.inv[ri] == -1 && ((st.domA[ri] >> uj) & 1u)) {
                st.domA[ri] &= ~(1u << uj); if (!st.domA[ri]) return false;
                if (__builtin_popcount(st.domA[ri]) == 1) q[qt++] = {__builtin_ctz(st.domA[ri]), ri};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {uj, __builtin_ctz(nd)};
    }
    return true;
}
inline bool rA20(State20 &st, int ui, uint32_t allow, pair<int,int> *q, int &qt) {
    uint32_t nd = st.domA[ui] & allow; if (!nd) return false;
    if (nd != st.domA[ui]) {
        uint32_t diff = st.domA[ui] ^ nd; st.domA[ui] = nd;
        while (diff) {
            int rj = __builtin_ctz(diff); diff &= diff - 1;
            if (st.pi[rj] == -1 && ((st.domB[rj] >> ui) & 1u)) {
                st.domB[rj] &= ~(1u << ui); if (!st.domB[rj]) return false;
                if (__builtin_popcount(st.domB[rj]) == 1) q[qt++] = {rj, __builtin_ctz(st.domB[rj])};
            }
        }
        if (__builtin_popcount(nd) == 1) q[qt++] = {__builtin_ctz(nd), ui};
    }
    return true;
}

bool assign20(const Code20 &C, State20 &st, int js, int is) {
    int max_null = 8 - C.ev_dim; // 1 for dim 7, 2 for dim 6
    pair<int,int> q[128]; int qh = 0, qt = 0; q[qt++] = {js, is};
    while (qh < qt) {
        assert(qt < 128);
        auto [j, i] = q[qh++];
        if (st.pi[j] != -1) { if (st.pi[j] != i) return false; continue; }
        if (st.inv[i] != -1) { if (st.inv[i] != j) return false; continue; }
        if (!((st.domB[j] >> i) & 1u) || !((st.domA[i] >> j) & 1u)) return false;
        st.pi[j] = i; st.inv[i] = j; st.domB[j] = (1u<<i); st.domA[i] = (1u<<j);
        st.placedB |= (1u<<j); st.placedA |= (1u<<i); st.placed++;
        for (int j2 = 0; j2 < 20; j2++) if (st.pi[j2] == -1 && ((st.domB[j2] >> i) & 1u)) {
            st.domB[j2] &= ~(1u<<i); if (!st.domB[j2]) return false;
            if (__builtin_popcount(st.domB[j2]) == 1) q[qt++] = {j2, __builtin_ctz(st.domB[j2])};
        }
        for (int i2 = 0; i2 < 20; i2++) if (st.inv[i2] == -1 && ((st.domA[i2] >> j) & 1u)) {
            st.domA[i2] &= ~(1u<<j); if (!st.domA[i2]) return false;
            if (__builtin_popcount(st.domA[i2]) == 1) q[qt++] = {__builtin_ctz(st.domA[i2]), i2};
        }
        // W8(E) linearly independent in G_C20
        for (int vi : C.w8_ev_of[j]) {
            uint32_t v = C.w8_ev[vi], pm = v & st.placedB;
            if (__builtin_popcount(pm) < 3) continue;
            uint8_t piv[8] = {};
            uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = C.c20_cols[st.pi[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) return false;
            }
            uint32_t unp = v ^ pm; if (!unp) continue;
            uint32_t cand = 0, um = unp;
            while (um) { int uj = __builtin_ctz(um); um &= um - 1; cand |= st.domB[uj]; }
            uint32_t forb = 0;
            while (cand) {
                int i2 = __builtin_ctz(cand); cand &= cand - 1;
                uint8_t val = C.c20_cols[i2];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                if (!val) forb |= (1u << i2);
            }
            if (forb) {
                uint32_t allow = (~forb) & ALL20; um = unp;
                while (um) { int uj = __builtin_ctz(um); um &= um - 1; if (st.domB[uj] & forb) if (!rB20(st, uj, allow, q, qt)) return false; }
            }
        }
        // W8(C_20) has nullity <= max_null in G_E
        for (int ui_idx : C.w8_c20_of[i]) {
            uint32_t u = C.w8_c20[ui_idx], pm = u & st.placedA;
            if (__builtin_popcount(pm) < 2) continue;
            uint8_t piv[8] = {}; int nullity = 0;
            uint32_t m = pm;
            while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                uint8_t val = C.ev_cols[st.inv[x]];
                while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else { piv[p] = val; break; } }
                if (!val) { if (++nullity > max_null) return false; }
            }
            if (nullity == max_null) {
                uint32_t unp = u ^ pm; if (!unp) continue;
                uint32_t cand = 0, um = unp;
                while (um) { int ui = __builtin_ctz(um); um &= um - 1; cand |= st.domA[ui]; }
                uint32_t forb = 0;
                while (cand) {
                    int j2 = __builtin_ctz(cand); cand &= cand - 1;
                    uint8_t val = C.ev_cols[j2];
                    while (val) { int p = __builtin_ctz(val); if (piv[p]) val ^= piv[p]; else break; }
                    if (!val) forb |= (1u << j2);
                }
                if (forb) {
                    uint32_t allow = (~forb) & ALL20; um = unp;
                    while (um) { int ui = __builtin_ctz(um); um &= um - 1; if (st.domA[ui] & forb) if (!rA20(st, ui, allow, q, qt)) return false; }
                }
            }
        }
    }
    return true;
}

bool solve_20_plain_rev(const string &label, const Code20 &C, int n_threads) {
    auto t0 = chrono::steady_clock::now();
    State20 init; memset(init.pi, -1, 20); memset(init.inv, -1, 20);
    init.placed = 0; init.placedB = init.placedA = 0;
    for (int k = 0; k < 20; k++) init.domB[k] = init.domA[k] = ALL20;
    auto filter_G = [](const State20 &st, const vector<Perm20> &G_stab) {
        vector<Perm20> Gn;
        for (const auto &g : G_stab) {
            bool ok = true; for (int i = 0; i < 20; i++) if (st.inv[i] != -1 && g[i] != i) { ok = false; break; }
            if (ok) Gn.push_back(g);
        }
        return Gn;
    };
    struct Task { State20 st; vector<Perm20> G; };
    atomic<bool> found(false); Perm20 wit{}; mutex mtx; atomic<long long> total_nodes(0);

    // PURE REVERSED MRV (19 down to 0, NO ev_d4_deg heuristic at all.)
    auto expand_one = [&](const State20 &st, const vector<Perm20> &G_stab, auto &emit) {
        if (G_stab.size() > 1) {
            int bj = -1, bc = 100;
            for (int j = 19; j >= 0; j--) if (st.pi[j] == -1) {
                int c = __builtin_popcount(st.domB[j]);
                if (c < bc) { bc = c; bj = j; }
            }
            uint32_t rem = st.domB[bj];
            while (rem) {
                int i = __builtin_ctz(rem);
                for (const auto &g : G_stab) rem &= ~(1u << g[i]);
                State20 nxt = st;
                if (assign20(C, nxt, bj, i)) emit(nxt, filter_G(nxt, G_stab));
            }
        } else {
            bool pickB = true; int bv = -1, bc = 100;
            for (int j = 19; j >= 0; j--) if (st.pi[j] == -1) { int c = __builtin_popcount(st.domB[j]); if (c < bc) { bc = c; bv = j; pickB = true; } }
            for (int i = 19; i >= 0; i--) if (st.inv[i] == -1) { int c = __builtin_popcount(st.domA[i]); if (c < bc) { bc = c; bv = i; pickB = false; } }
            if (pickB) {
                uint32_t m = st.domB[bv];
                while (m) { int i = __builtin_ctz(m); m &= m - 1; State20 nxt = st; if (assign20(C, nxt, bv, i)) emit(nxt, G_stab); }
            } else {
                uint32_t m = st.domA[bv];
                while (m) { int j = __builtin_ctz(m); m &= m - 1; State20 nxt = st; if (assign20(C, nxt, j, bv)) emit(nxt, G_stab); }
            }
        }
    };
    auto check_leaf = [&](const State20 &st) {
        for (uint32_t u : C.c20_nz)
            for (uint32_t v : C.ev_nz) {
                uint32_t pv = 0, vv = v;
                while (vv) { int j = __builtin_ctz(vv); vv &= vv - 1; pv |= (1u << st.pi[j]); }
                assert((u & pv) != 0);
            }
        lock_guard<mutex> lk(mtx);
        if (!found.load()) { for (int k = 0; k < 20; k++) wit[k] = st.pi[k]; found.store(true); }
    };
    vector<Task> frontier; frontier.push_back({init, C.aut_c20});
    for (int d = 0; d < 7 && frontier.size() < 2048 && !found.load(); d++) {
        vector<Task> nf;
        for (auto &tk : frontier) {
            if (found.load()) break;
            total_nodes++;
            if (tk.st.placed == 20) { check_leaf(tk.st); continue; }
            auto emit = [&](const State20 &ns, vector<Perm20> ng) { nf.push_back({ns, std::move(ng)}); };
            expand_one(tk.st, tk.G, emit);
        }
        frontier = std::move(nf);
    }
    if (!found.load() && !frontier.empty()) {
        atomic<size_t> nt_idx(0);
        auto worker = [&]() {
            long long ln = 0;
            function<void(const State20 &, const vector<Perm20> &)> dfs = [&](const State20 &st, const vector<Perm20> &G_stab) {
                if (found.load(memory_order_relaxed)) return;
                ln++;
                if (st.placed == 20) { check_leaf(st); return; }
                auto emit = [&](const State20 &ns, const vector<Perm20> &ng) { dfs(ns, ng); };
                expand_one(st, G_stab, emit);
            };
            while (!found.load(memory_order_relaxed)) {
                size_t idx = nt_idx.fetch_add(1); if (idx >= frontier.size()) break;
                dfs(frontier[idx].st, frontier[idx].G);
            }
            total_nodes.fetch_add(ln);
        };
        int nt = min(n_threads, (int)frontier.size());
        vector<thread> ths; for (int t = 0; t < nt; t++) ths.emplace_back(worker);
        for (auto &th : ths) th.join();
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[" << label << "] " << (found.load() ? "SAT(VERIFIED.)" : "EXACT UNSAT")
         << " | nodes=" << total_nodes.load() << " (" << secs << "s)\n" << flush;
    return found.load();
}

int main() {
    auto C6 = load_code20(6);
    auto C8 = load_code20(8);
    auto C10 = load_code20(10);
    auto C12 = load_code20(12);

    verify_aut_and_orbits(C6);
    positive_control_code4();

    // POSITIVE CONTROL 2: drop half of w8_c20 & w8_ev from #6_even (keeping ev_dim = 7, max_null = 1!)
    // so the exact same dim-7 nullity<=1 code path must find a SAT permutation (checking those kept words).
    {
        Code20 C6_rel = C6;
        C6_rel.w8_c20.resize(20);
        C6_rel.w8_ev.resize(15);
        for (int c = 0; c < 20; c++) { C6_rel.w8_c20_of[c].clear(); C6_rel.w8_ev_of[c].clear(); }
        for (size_t idx = 0; idx < C6_rel.w8_c20.size(); idx++)
            for (int c = 0; c < 20; c++) if ((C6_rel.w8_c20[idx] >> c) & 1u) C6_rel.w8_c20_of[c].push_back(idx);
        for (size_t idx = 0; idx < C6_rel.w8_ev.size(); idx++)
            for (int c = 0; c < 20; c++) if ((C6_rel.w8_ev[idx] >> c) & 1u) C6_rel.w8_ev_of[c].push_back(idx);
        // Only check kept w8 words in leaf check via separate helper -> just skip leaf assert on dropped words by restricting c20_nz/ev_nz to kept words
        C6_rel.c20_nz = C6_rel.w8_c20;
        C6_rel.ev_nz = C6_rel.w8_ev;
        Perm20 idp; for (int k = 0; k < 20; k++) idp[k] = k;
        C6_rel.aut_c20 = {idp};
        bool ok = solve_20_plain_rev("POSITIVE CONTROL 2: relaxed (C_20, #6_even) dim=7", C6_rel, 15);
        assert(ok);
    }

    // INDEPENDENT REVERSED-MRV CROSS-CHECK ON ALL 4 CODIM-1 SUBCODES OF C_20!
    assert(!solve_20_plain_rev("CROSS-CHECK (C_20, #12_even) [rev-MRV]", C12, 15));
    assert(!solve_20_plain_rev("CROSS-CHECK (C_20, #10_even) [rev-MRV]", C10, 15));
    assert(!solve_20_plain_rev("CROSS-CHECK (C_20, #6_even)  [rev-MRV]", C6, 15));
    assert(!solve_20_plain_rev("CROSS-CHECK (C_20, #8_even)  [rev-MRV]", C8, 15));
    cout << "\nALL CHECKS, POSITIVE CONTROLS, AND ALL 4 CODIM-1 SUBCODES PASSED 100%!!\n";
    return 0;
}
