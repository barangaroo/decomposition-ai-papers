// Independent Zero-Dependency C++20 DRAT (RUP + RAT) Proof Verifier
// Pure C++ standard library only, 100% exact integer arithmetic (zero floats).
// Used for verifying large ASCII DRAT UNSAT proofs (e.g., >10 MB) and
// cross-checked directly against verify/stdlib_verify.py on smaller proofs.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

struct ClauseKeyHash {
    size_t operator()(const std::vector<int>& v) const noexcept {
        size_t h = v.size();
        for (int x : v) {
            h ^= static_cast<size_t>(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

static inline int enc(int lit) {
    return (lit > 0) ? (lit << 1) : (((-lit) << 1) | 1);
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: " << argv[0] << " <cnf_path> <drat_path>\n";
        return 2;
    }
    const std::string cnf_path = argv[1];
    const std::string drat_path = argv[2];

    int max_var = 0;
    std::vector<std::vector<int>> orig_clauses;

    {
        std::ifstream f(cnf_path);
        if (!f) {
            std::cerr << "Cannot open CNF: " << cnf_path << "\n";
            return 2;
        }
        std::string line;
        std::vector<int> cur;
        while (std::getline(f, line)) {
            size_t pos = line.find_first_not_of(" \t\r\n");
            if (pos == std::string::npos) continue;
            if (line[pos] == 'c' || line[pos] == '%') continue;
            if (line[pos] == 'p') {
                std::istringstream iss(line.substr(pos));
                std::string p, fmt;
                int nv = 0, nc = 0;
                if (iss >> p >> fmt >> nv >> nc) {
                    if (nv > max_var) max_var = nv;
                }
                continue;
            }
            std::istringstream iss(line.substr(pos));
            int lit;
            while (iss >> lit) {
                if (lit == 0) {
                    orig_clauses.push_back(cur);
                    cur.clear();
                } else {
                    int av = (lit < 0) ? -lit : lit;
                    if (av > max_var) max_var = av;
                    cur.push_back(lit);
                }
            }
        }
        if (!cur.empty()) orig_clauses.push_back(cur);
    }

    // First pass over DRAT to get max_var
    {
        std::ifstream f(drat_path);
        if (!f) {
            std::cerr << "Cannot open DRAT: " << drat_path << "\n";
            return 2;
        }
        std::string line;
        while (std::getline(f, line)) {
            size_t pos = line.find_first_not_of(" \t\r\n");
            if (pos == std::string::npos || line[pos] == 'c') continue;
            std::istringstream iss(line.substr(pos));
            std::string tok;
            if (line[pos] == 'd') iss >> tok;
            int lit;
            while (iss >> lit) {
                if (lit == 0) break;
                int av = (lit < 0) ? -lit : lit;
                if (av > max_var) max_var = av;
            }
        }
    }

    const int arr_size = (max_var + 1) << 1;
    std::vector<std::vector<int>> watches(arr_size);
    std::vector<uint64_t> assigned_epoch(arr_size, 0);
    uint64_t cur_epoch = 0;
    std::vector<int> trail;
    trail.reserve(max_var + 1);

    std::vector<std::vector<int>> clauses;
    std::vector<uint8_t> active_flag;
    std::vector<int> unit_cids;
    bool has_orig_empty = false;
    std::unordered_map<std::vector<int>, std::vector<int>, ClauseKeyHash> clause_lookup;
    bool occ_built = false;
    std::vector<std::vector<int>> occ_lists;

    auto clean_enc = [](const std::vector<int>& raw, std::vector<int>& out) -> bool {
        out.clear();
        for (int x : raw) out.push_back(enc(x));
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
        for (size_t i = 0; i + 1 < out.size(); ++i) {
            if ((out[i] ^ 1) == out[i + 1]) return false; // tautology
        }
        return true;
    };

    // Preserve first literal (RAT pivot) while removing duplicates/tautology
    auto clean_enc_keep_pivot = [](const std::vector<int>& raw, std::vector<int>& out, std::vector<int>& sorted_key) -> bool {
        out.clear();
        sorted_key.clear();
        if (raw.empty()) return true;
        int piv = enc(raw[0]);
        for (int x : raw) sorted_key.push_back(enc(x));
        std::sort(sorted_key.begin(), sorted_key.end());
        sorted_key.erase(std::unique(sorted_key.begin(), sorted_key.end()), sorted_key.end());
        for (size_t i = 0; i + 1 < sorted_key.size(); ++i) {
            if ((sorted_key[i] ^ 1) == sorted_key[i + 1]) return false;
        }
        out.push_back(piv);
        for (int el : sorted_key) {
            if (el != piv) out.push_back(el);
        }
        return true;
    };

    auto add_clause = [&](std::vector<int>&& cl, const std::vector<int>& sorted_key) {
        int cid = static_cast<int>(clauses.size());
        if (occ_built) {
            for (int lit : cl) occ_lists[lit].push_back(cid);
        }
        if (cl.empty()) {
            has_orig_empty = true;
        } else if (cl.size() == 1) {
            unit_cids.push_back(cid);
        } else {
            watches[cl[0] ^ 1].push_back(cid);
            watches[cl[1] ^ 1].push_back(cid);
        }
        clauses.push_back(std::move(cl));
        active_flag.push_back(1);
        clause_lookup[sorted_key].push_back(cid);
    };

    for (const auto& raw : orig_clauses) {
        std::vector<int> cl, key;
        if (clean_enc_keep_pivot(raw, cl, key)) {
            add_clause(std::move(cl), key);
        }
    }

    auto check_rup = [&](const std::vector<int>& cl) -> bool {
        if (has_orig_empty) return true;
        ++cur_epoch;
        const uint64_t ep = cur_epoch;
        trail.clear();

        for (int el : cl) {
            int neg = el ^ 1;
            if (assigned_epoch[el] == ep) return true;
            if (assigned_epoch[neg] != ep) {
                assigned_epoch[neg] = ep;
                trail.push_back(neg);
            }
        }

        // Enqueue active unit clauses (compact lazily only on full pass)
        for (size_t i = 0; i < unit_cids.size(); ++i) {
            int ucid = unit_cids[i];
            if (!active_flag[ucid]) continue;
            int ul = clauses[ucid][0];
            if (assigned_epoch[ul ^ 1] == ep) return true;
            if (assigned_epoch[ul] != ep) {
                assigned_epoch[ul] = ep;
                trail.push_back(ul);
            }
        }

        size_t qhead = 0;
        while (qhead < trail.size()) {
            int p = trail[qhead++];
            int neg_p = p ^ 1;
            auto& wlist = watches[p];
            size_t i = 0;
            while (i < wlist.size()) {
                int cid = wlist[i];
                if (!active_flag[cid]) {
                    wlist[i] = wlist.back();
                    wlist.pop_back();
                    continue;
                }
                auto& c = clauses[cid];
                if (c[0] == neg_p) std::swap(c[0], c[1]);
                int c0 = c[0];
                if (assigned_epoch[c0] == ep) {
                    ++i;
                    continue;
                }
                bool found = false;
                for (size_t k = 2; k < c.size(); ++k) {
                    int ck = c[k];
                    if (assigned_epoch[ck ^ 1] != ep) {
                        std::swap(c[1], c[k]);
                        watches[ck ^ 1].push_back(cid);
                        wlist[i] = wlist.back();
                        wlist.pop_back();
                        found = true;
                        break;
                    }
                }
                if (found) continue;
                if (assigned_epoch[c0 ^ 1] == ep) return true;
                assigned_epoch[c0] = ep;
                trail.push_back(c0);
                ++i;
            }
        }
        return false;
    };

    auto check_rat = [&](const std::vector<int>& cl) -> bool {
        if (cl.empty()) return false;
        if (!occ_built) {
            occ_lists.assign(arr_size, {});
            for (int cid = 0; cid < static_cast<int>(clauses.size()); ++cid) {
                if (active_flag[cid]) {
                    for (int lit : clauses[cid]) occ_lists[lit].push_back(cid);
                }
            }
            occ_built = true;
        }
        int piv = cl[0];
        int neg_piv = piv ^ 1;
        for (int cid : occ_lists[neg_piv]) {
            if (!active_flag[cid]) continue;
            const auto& d = clauses[cid];
            std::vector<int> res;
            res.reserve(cl.size() + d.size());
            for (size_t i = 1; i < cl.size(); ++i) res.push_back(cl[i]);
            for (int lit : d) {
                if (lit != neg_piv) res.push_back(lit);
            }
            std::sort(res.begin(), res.end());
            res.erase(std::unique(res.begin(), res.end()), res.end());
            bool taut = false;
            for (size_t i = 0; i + 1 < res.size(); ++i) {
                if ((res[i] ^ 1) == res[i + 1]) {
                    taut = true;
                    break;
                }
            }
            if (taut) continue;
            if (!check_rup(res)) return false;
        }
        return true;
    };

    uint64_t rup_steps = 0, rat_steps = 0, del_steps = 0;
    bool derived_empty = has_orig_empty;

    std::ifstream f(drat_path);
    std::string line;
    uint64_t line_no = 0;
    std::vector<int> raw_lits, cl, key;
    while (std::getline(f, line)) {
        ++line_no;
        size_t pos = line.find_first_not_of(" \t\r\n");
        if (pos == std::string::npos || line[pos] == 'c') continue;
        std::istringstream iss(line.substr(pos));
        if (line[pos] == 'd') {
            std::string dtok;
            iss >> dtok;
            raw_lits.clear();
            int lit;
            while (iss >> lit) {
                if (lit == 0) break;
                raw_lits.push_back(lit);
            }
            if (clean_enc(raw_lits, key)) {
                auto it = clause_lookup.find(key);
                if (it != clause_lookup.end() && !it->second.empty()) {
                    int cid = it->second.back();
                    it->second.pop_back();
                    active_flag[cid] = 0;
                }
            }
            ++del_steps;
            continue;
        }
        raw_lits.clear();
        int lit;
        while (iss >> lit) {
            if (lit == 0) break;
            raw_lits.push_back(lit);
        }
        if (!clean_enc_keep_pivot(raw_lits, cl, key)) {
            ++rup_steps;
            continue;
        }
        if (check_rup(cl)) {
            ++rup_steps;
        } else if (check_rat(cl)) {
            ++rat_steps;
        } else {
            std::cout << "{\"valid\": false, \"error_line\": " << line_no
                      << ", \"rup_steps\": " << rup_steps
                      << ", \"rat_steps\": " << rat_steps << "}\n";
            return 1;
        }
        if (cl.empty()) {
            derived_empty = true;
            break;
        }
        add_clause(std::move(cl), key);
    }

    std::cout << "{\"valid\": " << (derived_empty ? "true" : "false")
              << ", \"num_vars\": " << max_var
              << ", \"orig_clauses\": " << orig_clauses.size()
              << ", \"rup_steps\": " << rup_steps
              << ", \"rat_steps\": " << rat_steps
              << ", \"proof_deletions\": " << del_steps
              << ", \"derived_empty_clause\": " << (derived_empty ? "true" : "false")
              << "}\n";
    return derived_empty ? 0 : 1;
}
