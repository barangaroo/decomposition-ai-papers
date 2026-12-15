// verifier_v2_cpp.cpp
// Standalone C++20 exact-integer (`__int128` / `int64_t`) clean-room verifier V2
// for Flagship X-76 (`02_DISCOVERIES/campaigns/x76-efx-4agents-lean/`).
//
// Zero binary-radix approximations anywhere in code or certificates.
// Character-level JSON parser explicitly rejects `.`, `e`, `E` inside numeric tokens.
//
// Build & run:
//   /usr/bin/clang++ -std=c++20 -O2 -Wall -Wextra -Werror 02_DISCOVERIES/campaigns/x76-efx-4agents-lean/verifier_v2_cpp.cpp -o /tmp/verifier_v2_cpp
//   /tmp/verifier_v2_cpp 02_DISCOVERIES/campaigns/x76-efx-4agents-lean/certs/x76_efx_certs.json --with-tampers

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {

using i128 = __int128_t;

// ---------------------------------------------------------------------------
// 1. Strict Pure-Integer JSON AST & Parser (Rejects `.`, `e`, `E`)
// ---------------------------------------------------------------------------
struct JsonVal;
using JsonArr = std::vector<JsonVal>;
using JsonObj = std::map<std::string, JsonVal>;

struct JsonVal {
    enum class Kind { Null, Bool, Int, Str, Arr, Obj };
    Kind kind = Kind::Null;
    bool bval = false;
    int64_t ival = 0;
    std::string sval;
    JsonArr aval;
    JsonObj oval;

    const JsonVal& at(const std::string& k) const {
        if (kind != Kind::Obj) throw std::runtime_error("Expected JSON object for key " + k);
        auto it = oval.find(k);
        if (it == oval.end()) throw std::runtime_error("Missing JSON key: " + k);
        return it->second;
    }
    bool has(const std::string& k) const {
        return kind == Kind::Obj && oval.find(k) != oval.end();
    }
    int64_t as_int() const {
        if (kind != Kind::Int) throw std::runtime_error("Expected JSON int");
        return ival;
    }
    bool as_bool() const {
        if (kind != Kind::Bool) throw std::runtime_error("Expected JSON bool");
        return bval;
    }
    const std::string& as_str() const {
        if (kind != Kind::Str) throw std::runtime_error("Expected JSON string");
        return sval;
    }
    const JsonArr& as_arr() const {
        if (kind != Kind::Arr) throw std::runtime_error("Expected JSON array");
        return aval;
    }
};

class StrictJsonParser {
public:
    explicit StrictJsonParser(const std::string& s) : src_(s), pos_(0), n_(s.size()) {}

    JsonVal parse_all() {
        JsonVal v = parse_value();
        skip_ws();
        if (pos_ != n_) throw std::runtime_error("Trailing characters in JSON");
        return v;
    }

private:
    const std::string& src_;
    std::size_t pos_;
    std::size_t n_;

    void skip_ws() {
        while (pos_ < n_ && (src_[pos_] == ' ' || src_[pos_] == '\t' || src_[pos_] == '\r' || src_[pos_] == '\n')) {
            ++pos_;
        }
    }

    std::string parse_string() {
        if (pos_ >= n_ || src_[pos_] != '"') throw std::runtime_error("Expected string quote");
        ++pos_;
        std::string out;
        while (pos_ < n_) {
            char c = src_[pos_++];
            if (c == '"') return out;
            if (c == '\\') {
                if (pos_ >= n_) throw std::runtime_error("Unterminated escape");
                char e = src_[pos_++];
                switch (e) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    case 'u': {
                        if (pos_ + 4 > n_) throw std::runtime_error("Short unicode escape");
                        unsigned code = 0;
                        for (int k = 0; k < 4; ++k) {
                            char hc = src_[pos_++];
                            code <<= 4;
                            if (hc >= '0' && hc <= '9') code |= static_cast<unsigned>(hc - '0');
                            else if (hc >= 'a' && hc <= 'f') code |= static_cast<unsigned>(hc - 'a' + 10);
                            else if (hc >= 'A' && hc <= 'F') code |= static_cast<unsigned>(hc - 'A' + 10);
                            else throw std::runtime_error("Bad hex digit in unicode escape");
                        }
                        out.push_back(static_cast<char>(code & 0x7FU));
                        break;
                    }
                    default: throw std::runtime_error("Unknown escape sequence");
                }
            } else {
                out.push_back(c);
            }
        }
        throw std::runtime_error("Unterminated string");
    }

    int64_t parse_int() {
        std::size_t start = pos_;
        bool neg = false;
        if (pos_ < n_ && src_[pos_] == '-') {
            neg = true;
            ++pos_;
        }
        if (pos_ >= n_ || !std::isdigit(static_cast<unsigned char>(src_[pos_]))) {
            throw std::runtime_error("Invalid integer token");
        }
        if (src_[pos_] == '0' && pos_ + 1 < n_ && std::isdigit(static_cast<unsigned char>(src_[pos_ + 1]))) {
            throw std::runtime_error("Leading zero in integer token");
        }
        i128 acc = 0;
        while (pos_ < n_ && std::isdigit(static_cast<unsigned char>(src_[pos_]))) {
            acc = acc * 10 + (src_[pos_] - '0');
            if (acc > static_cast<i128>(INT64_MAX)) {
                throw std::runtime_error("Integer overflow at byte " + std::to_string(start));
            }
            ++pos_;
        }
        if (pos_ < n_ && (src_[pos_] == '.' || src_[pos_] == 'e' || src_[pos_] == 'E')) {
            throw std::runtime_error("Decimal or exponent token forbidden in strict integer JSON");
        }
        return neg ? -static_cast<int64_t>(acc) : static_cast<int64_t>(acc);
    }

    JsonVal parse_value() {
        skip_ws();
        if (pos_ >= n_) throw std::runtime_error("Unexpected EOF");
        char c = src_[pos_];
        if (c == '"') {
            JsonVal v;
            v.kind = JsonVal::Kind::Str;
            v.sval = parse_string();
            return v;
        }
        if (c == '{') {
            ++pos_;
            skip_ws();
            JsonVal v;
            v.kind = JsonVal::Kind::Obj;
            if (pos_ < n_ && src_[pos_] == '}') {
                ++pos_;
                return v;
            }
            while (true) {
                skip_ws();
                std::string k = parse_string();
                skip_ws();
                if (pos_ >= n_ || src_[pos_] != ':') throw std::runtime_error("Expected ':'");
                ++pos_;
                v.oval[k] = parse_value();
                skip_ws();
                if (pos_ < n_ && src_[pos_] == ',') {
                    ++pos_;
                    continue;
                }
                if (pos_ < n_ && src_[pos_] == '}') {
                    ++pos_;
                    return v;
                }
                throw std::runtime_error("Expected ',' or '}'");
            }
        }
        if (c == '[') {
            ++pos_;
            skip_ws();
            JsonVal v;
            v.kind = JsonVal::Kind::Arr;
            if (pos_ < n_ && src_[pos_] == ']') {
                ++pos_;
                return v;
            }
            while (true) {
                v.aval.push_back(parse_value());
                skip_ws();
                if (pos_ < n_ && src_[pos_] == ',') {
                    ++pos_;
                    continue;
                }
                if (pos_ < n_ && src_[pos_] == ']') {
                    ++pos_;
                    return v;
                }
                throw std::runtime_error("Expected ',' or ']'");
            }
        }
        if (src_.compare(pos_, 4, "true") == 0) {
            pos_ += 4;
            JsonVal v;
            v.kind = JsonVal::Kind::Bool;
            v.bval = true;
            return v;
        }
        if (src_.compare(pos_, 5, "false") == 0) {
            pos_ += 5;
            JsonVal v;
            v.kind = JsonVal::Kind::Bool;
            v.bval = false;
            return v;
        }
        if (src_.compare(pos_, 4, "null") == 0) {
            pos_ += 4;
            JsonVal v;
            v.kind = JsonVal::Kind::Null;
            return v;
        }
        if (c == '-' || std::isdigit(static_cast<unsigned char>(c))) {
            JsonVal v;
            v.kind = JsonVal::Kind::Int;
            v.ival = parse_int();
            return v;
        }
        throw std::runtime_error(std::string("Unexpected char: ") + c);
    }
};

// ---------------------------------------------------------------------------
// 2. Exact __int128 Fair-Division & EFX_0 / EFX_+ Primitives
// ---------------------------------------------------------------------------
using Matrix = std::vector<std::vector<int64_t>>;

Matrix read_matrix(const JsonVal& jv) {
    Matrix M;
    for (const auto& r : jv.as_arr()) {
        std::vector<int64_t> row;
        for (const auto& x : r.as_arr()) row.push_back(x.as_int());
        M.push_back(std::move(row));
    }
    return M;
}

std::vector<int> read_int_vec(const JsonVal& jv) {
    std::vector<int> out;
    for (const auto& x : jv.as_arr()) out.push_back(static_cast<int>(x.as_int()));
    return out;
}

bool is_efx_0_exact(const Matrix& V, const std::vector<int>& alloc) {
    int n = static_cast<int>(V.size());
    if (n == 0) return false;
    int m = static_cast<int>(V[0].size());
    if (static_cast<int>(alloc.size()) != m) return false;
    for (int a : alloc) {
        if (a < 0 || a >= n) return false;
    }
    for (int i = 0; i < n; ++i) {
        std::vector<i128> bval(n, 0);
        for (int x = 0; x < m; ++x) bval[alloc[x]] += static_cast<i128>(V[i][x]);
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            for (int g = 0; g < m; ++g) {
                if (alloc[g] == j && bval[j] - static_cast<i128>(V[i][g]) > bval[i]) {
                    return false;
                }
            }
        }
    }
    return true;
}

bool is_efx_plus_exact(const Matrix& V, const std::vector<int>& alloc) {
    int n = static_cast<int>(V.size());
    if (n == 0) return false;
    int m = static_cast<int>(V[0].size());
    if (static_cast<int>(alloc.size()) != m) return false;
    for (int a : alloc) {
        if (a < 0 || a >= n) return false;
    }
    for (int i = 0; i < n; ++i) {
        std::vector<i128> bval(n, 0);
        for (int x = 0; x < m; ++x) bval[alloc[x]] += static_cast<i128>(V[i][x]);
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            for (int g = 0; g < m; ++g) {
                if (alloc[g] == j && V[i][g] > 0 && bval[j] - static_cast<i128>(V[i][g]) > bval[i]) {
                    return false;
                }
            }
        }
    }
    return true;
}

Matrix perturbed_val_exact(const Matrix& V) {
    int n = static_cast<int>(V.size());
    int m = static_cast<int>(V[0].size());
    int64_t scale = int64_t{1} << m;
    Matrix W(n, std::vector<int64_t>(m, 0));
    for (int i = 0; i < n; ++i) {
        for (int g = 0; g < m; ++g) {
            W[i][g] = scale * V[i][g] + (int64_t{1} << g);
        }
    }
    return W;
}

std::pair<int64_t, std::vector<int>> exhaustive_scan_4agents(const Matrix& V) {
    if (V.size() != 4) throw std::runtime_error("Expected 4 agents");
    int m = static_cast<int>(V[0].size());
    if (m < 1 || m > 12) throw std::runtime_error("Unsupported m");
    for (const auto& row : V) {
        if (static_cast<int>(row.size()) != m) throw std::runtime_error("Row size mismatch");
        for (int64_t x : row) {
            if (x < 0) throw std::runtime_error("Negative valuation entry");
        }
    }
    int masks = 1 << m;
    std::vector<std::vector<i128>> w(4, std::vector<i128>(masks, 0));
    std::vector<std::vector<i128>> r(4, std::vector<i128>(masks, 0));
    for (int i = 0; i < 4; ++i) {
        std::vector<i128> min_v(masks, 0);
        for (int msk = 1; msk < masks; ++msk) {
            int g = __builtin_ctz(static_cast<unsigned>(msk));
            int prev = msk & (msk - 1);
            w[i][msk] = w[i][prev] + static_cast<i128>(V[i][g]);
            i128 mv = (prev == 0) ? static_cast<i128>(V[i][g]) : std::min(min_v[prev], static_cast<i128>(V[i][g]));
            min_v[msk] = mv;
            r[i][msk] = w[i][msk] - mv;
        }
    }

    int full = masks - 1;
    int64_t cnt = 0;
    std::set<int> good0_sizes;
    for (int a0 = 0; a0 < masks; ++a0) {
        int rem0 = full ^ a0;
        i128 w0 = w[0][a0];
        i128 r1_0 = r[1][a0], r2_0 = r[2][a0], r3_0 = r[3][a0];
        int a1 = rem0;
        while (true) {
            i128 w1 = w[1][a1];
            if (r[0][a1] <= w0 && r1_0 <= w1) {
                int rem1 = rem0 ^ a1;
                i128 r2_01 = std::max(r2_0, r[2][a1]);
                i128 r3_01 = std::max(r3_0, r[3][a1]);
                int a2 = rem1;
                while (true) {
                    int a3 = rem1 ^ a2;
                    i128 w2 = w[2][a2], w3 = w[3][a3];
                    if (r[0][a2] <= w0 && r[0][a3] <= w0 &&
                        r[1][a2] <= w1 && r[1][a3] <= w1 &&
                        r2_01 <= w2 && r[2][a3] <= w2 &&
                        r3_01 <= w3 && r[3][a2] <= w3) {
                        ++cnt;
                        int msks[4] = {a0, a1, a2, a3};
                        for (int msk : msks) {
                            if (msk & 1) {
                                good0_sizes.insert(__builtin_popcount(static_cast<unsigned>(msk)));
                            }
                        }
                    }
                    if (a2 == 0) break;
                    a2 = (a2 - 1) & rem1;
                }
            }
            if (a1 == 0) break;
            a1 = (a1 - 1) & rem0;
        }
    }
    return {cnt, std::vector<int>(good0_sizes.begin(), good0_sizes.end())};
}

// ---------------------------------------------------------------------------
// 3. Independent Census & Motzkin-Farkas ConeProof Verifier
// ---------------------------------------------------------------------------
struct CensusRow {
    int64_t m = 0;
    int64_t pow4 = 0;
    int64_t total_branches = 0;
    int64_t hand_branches = 0;
    int64_t solver_branches = 0;
    int64_t all3_eq = 0;
    int64_t two_eq = 0;
    int64_t b1_zero = 0;
    int64_t cubes = 0;
    int64_t trisub = 0;
    int64_t rankgrid = 0;
};

CensusRow recompute_census(int m) {
    CensusRow c{};
    c.m = m;
    c.pow4 = int64_t{1} << (2 * m);
    for (int b1 = 0; b1 < m; ++b1) {
        for (int b2 = b1; b2 < m; ++b2) {
            for (int b3 = b2; b3 < m; ++b3) {
                ++c.total_branches;
                if (0 < b1 && b1 < b2 && b2 < b3) {
                    ++c.hand_branches;
                } else {
                    ++c.solver_branches;
                    if (b1 == b2 && b2 == b3) {
                        ++c.all3_eq;
                        // C((m-1)+2, 3) = (m+1)*m*(m-1)/6
                        c.cubes += static_cast<int64_t>(m + 1) * m * (m - 1) / 6;
                    } else if (b1 == b2 || b2 == b3) {
                        ++c.two_eq;
                        c.cubes += (static_cast<int64_t>(m) * (m - 1) / 2) * (m - 1);
                    } else {
                        ++c.b1_zero;
                        int64_t mm1 = m - 1;
                        c.cubes += mm1 * mm1 * mm1;
                    }
                }
            }
        }
    }
    int64_t mm2 = m - 2;
    int64_t mm3 = (m >= 4) ? (m - 3) : 0;
    c.trisub = mm2 * mm2 * mm2;
    c.rankgrid = mm3 * mm3 * mm3;
    return c;
}

struct NodeStats {
    int64_t farkas = 0;
    int64_t witness = 0;
    int64_t split = 0;
};

bool verify_cone_proof_node(
    int n,
    int m,
    const Matrix& rows,
    const std::vector<int>& activeP,
    const std::vector<int>& activeQ,
    const JsonVal& node,
    NodeStats& st)
{
    const int d = n * m;
    const int n_rows = static_cast<int>(rows.size());
    if (node.kind != JsonVal::Kind::Obj || !node.has("kind")) return false;
    const std::string& kind = node.at("kind").as_str();

    if (kind == "farkas") {
        ++st.farkas;
        const auto& s_terms = node.at("strict_terms").as_arr();
        const auto& w_terms = node.at("weak_terms").as_arr();
        std::set<int> pset(activeP.begin(), activeP.end());
        std::set<int> qset(activeQ.begin(), activeQ.end());
        i128 sum_strict = 0;
        std::vector<i128> comb(d, 0);

        for (const auto& pair : s_terms) {
            const auto& arr = pair.as_arr();
            if (arr.size() != 2) return false;
            int rid = static_cast<int>(arr[0].as_int());
            int64_t w = arr[1].as_int();
            if (w < 0 || rid < 0 || rid >= n_rows || pset.find(rid) == pset.end()) return false;
            sum_strict += static_cast<i128>(w);
            for (int k = 0; k < d; ++k) comb[k] += static_cast<i128>(w) * static_cast<i128>(rows[rid][k]);
        }
        if (sum_strict <= 0) return false;

        for (const auto& pair : w_terms) {
            const auto& arr = pair.as_arr();
            if (arr.size() != 2) return false;
            int rid = static_cast<int>(arr[0].as_int());
            int64_t w = arr[1].as_int();
            if (w < 0 || rid < 0 || rid >= n_rows || qset.find(rid) == qset.end()) return false;
            for (int k = 0; k < d; ++k) comb[k] += static_cast<i128>(w) * static_cast<i128>(rows[rid][k]);
        }
        for (int k = 0; k < d; ++k) {
            if (comb[k] < 0) return false;
        }
        return true;
    }

    if (kind == "witness") {
        ++st.witness;
        std::vector<int> alloc = read_int_vec(node.at("alloc"));
        if (static_cast<int>(alloc.size()) != m) return false;
        for (int a : alloc) {
            if (a < 0 || a >= n) return false;
        }
        std::set<int> qset(activeQ.begin(), activeQ.end());
        std::map<std::tuple<int, int, int>, std::vector<std::pair<int, int64_t>>> wmap;
        for (const auto& entry : node.at("wits").as_arr()) {
            const auto& ea = entry.as_arr();
            if (ea.size() != 4) return false;
            int i = static_cast<int>(ea[0].as_int());
            int j = static_cast<int>(ea[1].as_int());
            int g = static_cast<int>(ea[2].as_int());
            std::vector<std::pair<int, int64_t>> terms;
            for (const auto& tp : ea[3].as_arr()) {
                const auto& ta = tp.as_arr();
                if (ta.size() != 2) return false;
                terms.emplace_back(static_cast<int>(ta[0].as_int()), ta[1].as_int());
            }
            wmap[{i, j, g}] = std::move(terms);
        }

        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                for (int g = 0; g < m; ++g) {
                    if (alloc[g] != j) continue;
                    std::vector<i128> slack(d, 0);
                    for (int x = 0; x < m; ++x) {
                        if (alloc[x] == i) slack[i * m + x] += 1;
                        if (alloc[x] == j && x != g) slack[i * m + x] -= 1;
                    }
                    auto it = wmap.find({i, j, g});
                    if (it != wmap.end()) {
                        for (const auto& [rid, w] : it->second) {
                            if (w < 0 || rid < 0 || rid >= n_rows || qset.find(rid) == qset.end()) {
                                return false;
                            }
                            for (int k = 0; k < d; ++k) {
                                slack[k] += static_cast<i128>(w) * static_cast<i128>(rows[rid][k]);
                            }
                        }
                    }
                    for (int k = 0; k < d; ++k) {
                        if (slack[k] < 0) return false;
                    }
                }
            }
        }
        return true;
    }

    if (kind == "split") {
        ++st.split;
        int rid = static_cast<int>(node.at("r_id").as_int());
        int nrid = static_cast<int>(node.at("neg_r_id").as_int());
        if (rid < 0 || rid >= n_rows || nrid < 0 || nrid >= n_rows) return false;
        for (int k = 0; k < d; ++k) {
            if (static_cast<i128>(rows[nrid][k]) != -static_cast<i128>(rows[rid][k])) {
                return false;
            }
        }
        std::vector<int> nextP = {rid};
        nextP.insert(nextP.end(), activeP.begin(), activeP.end());
        std::vector<int> nextQ = {nrid};
        nextQ.insert(nextQ.end(), activeQ.begin(), activeQ.end());
        return verify_cone_proof_node(n, m, rows, nextP, activeQ, node.at("left"), st) &&
               verify_cone_proof_node(n, m, rows, activeP, nextQ, node.at("right"), st);
    }

    return false;
}

bool cone_holds_for_matrix(
    const Matrix& rows,
    const std::vector<int>& baseP,
    const std::vector<int>& baseQ,
    const Matrix& V)
{
    std::vector<i128> flat;
    for (const auto& r : V) {
        for (int64_t x : r) flat.push_back(static_cast<i128>(x));
    }
    for (int rid : baseP) {
        i128 dot = 0;
        for (std::size_t k = 0; k < flat.size(); ++k) dot += static_cast<i128>(rows[rid][k]) * flat[k];
        if (dot >= 0) return false;
    }
    for (int rid : baseQ) {
        i128 dot = 0;
        for (std::size_t k = 0; k < flat.size(); ++k) dot += static_cast<i128>(rows[rid][k]) * flat[k];
        if (dot > 0) return false;
    }
    return true;
}

// ---------------------------------------------------------------------------
// 4. Full Certificate Bundle Verification
// ---------------------------------------------------------------------------
bool verify_bundle(const JsonVal& bundle, std::string& err) {
    try {
        if (bundle.at("schema").as_str() != "x76_efx_4agents_exact_int_v1") {
            err = "Schema mismatch";
            return false;
        }
        if (bundle.at("agents_n").as_int() != 4) {
            err = "agents_n != 4";
            return false;
        }

        // (1) EFX_+ vs EFX_0 separation + 2^m binary perturbation
        const JsonVal& sep = bundle.at("efx_plus_vs_efx_0_separation");
        Matrix V_sep = read_matrix(sep.at("V"));
        std::vector<int> A_sep = read_int_vec(sep.at("alloc"));
        if (!sep.at("is_efx_plus").as_bool() || sep.at("is_efx_0").as_bool()) {
            err = "Invalid separation boolean flags";
            return false;
        }
        if (!is_efx_plus_exact(V_sep, A_sep) || is_efx_0_exact(V_sep, A_sep)) {
            err = "Separation witness failed EFX_+ / EFX_0 distinction";
            return false;
        }
        Matrix W_sep = perturbed_val_exact(V_sep);
        if (is_efx_plus_exact(W_sep, A_sep) || is_efx_0_exact(W_sep, A_sep)) {
            err = "Perturbed separation witness failed";
            return false;
        }

        // (2) S_4 x S_m canonical census (m = 5..10)
        const auto& census = bundle.at("canonical_census_m5_to_m10").as_arr();
        if (census.size() != 6) {
            err = "Expected 6 census rows";
            return false;
        }
        for (int idx = 0; idx < 6; ++idx) {
            int m = 5 + idx;
            CensusRow rc = recompute_census(m);
            const JsonVal& row = census[idx];
            if (row.at("m").as_int() != rc.m ||
                row.at("total_allocations_4_pow_m").as_int() != rc.pow4 ||
                row.at("total_branches").as_int() != rc.total_branches ||
                row.at("hand_distinct_nonzero_branches").as_int() != rc.hand_branches ||
                row.at("solver_branches").as_int() != rc.solver_branches ||
                row.at("branches_all3_equal").as_int() != rc.all3_eq ||
                row.at("branches_two_equal").as_int() != rc.two_eq ||
                row.at("branches_b1_zero_distinct").as_int() != rc.b1_zero ||
                row.at("canonical_solver_cubes").as_int() != rc.cubes ||
                row.at("trisub_arity_per_cube").as_int() != rc.trisub ||
                row.at("rankgrid_arity_per_trisub").as_int() != rc.rankgrid) {
                err = "Census mismatch at m=" + std::to_string(m);
                return false;
            }
        }

        // (3) Diagonal incompatibility exhibits (m=9 calibration + m=10 frontier)
        const JsonVal& diag = bundle.at("diagonal_incompatibility_exhibits");
        struct DiagSpec { const char* key; int m; int64_t cnt; int sz; };
        const DiagSpec specs[4] = {
            {"m9_alkassar_fouz_mehlhorn_vA", 9, 1680, 1},
            {"m9_alkassar_fouz_mehlhorn_vB", 9, 5544, 2},
            {"m10_diagonal_heavy_top_wA", 10, 6720, 1},
            {"m10_diagonal_plateau_wB", 10, 14880, 2},
        };
        for (const auto& sp : specs) {
            const JsonVal& ex = diag.at(sp.key);
            if (ex.at("m").as_int() != sp.m) {
                err = std::string("Wrong m in ") + sp.key;
                return false;
            }
            Matrix V_ex = read_matrix(ex.at("V"));
            auto [cnt, sizes] = exhaustive_scan_4agents(V_ex);
            if (cnt != ex.at("exact_efx0_count").as_int() || cnt != sp.cnt) {
                err = std::string("Count mismatch in ") + sp.key;
                return false;
            }
            std::vector<int> cert_sz = read_int_vec(ex.at("forced_good0_bundle_sizes"));
            std::vector<int> exp_sz = {sp.sz};
            if (sizes != cert_sz || sizes != exp_sz) {
                err = std::string("Forced bundle size mismatch in ") + sp.key;
                return false;
            }
            if (!is_efx_0_exact(V_ex, read_int_vec(ex.at("sample_alloc")))) {
                err = std::string("Invalid sample_alloc in ") + sp.key;
                return false;
            }
        }

        // (4) Extremal minimum-survivor frontier across m = 4..10
        const auto& frontier = bundle.at("extremal_min_survivor_frontier").as_arr();
        if (frontier.size() != 8) {
            err = "Expected 8 extremal survivor witnesses";
            return false;
        }
        for (const auto& ent : frontier) {
            int m = static_cast<int>(ent.at("m").as_int());
            bool spos = ent.at("strictly_positive").as_bool();
            Matrix V_f = read_matrix(ent.at("V"));
            bool has_zero = false;
            for (const auto& r : V_f) {
                for (int64_t x : r) {
                    if (x == 0) has_zero = true;
                }
            }
            if ((spos && has_zero) || (!spos && !has_zero)) {
                err = "Strict positivity mismatch in extremal witness";
                return false;
            }
            auto [cnt, _] = exhaustive_scan_4agents(V_f);
            int64_t exp_floor = (m == 4) ? 24 : 4;
            if (cnt != ent.at("exact_efx0_count").as_int() || cnt != exp_floor) {
                err = "Extremal survivor count mismatch at m=" + std::to_string(m);
                return false;
            }
            if (ent.at("total_allocations").as_int() != (int64_t{1} << (2 * m))) {
                err = "Wrong total_allocations";
                return false;
            }
            const auto& surv = ent.at("surviving_allocations").as_arr();
            if (surv.empty()) {
                err = "Empty surviving_allocations";
                return false;
            }
            for (const auto& sa : surv) {
                if (!is_efx_0_exact(V_f, read_int_vec(sa))) {
                    err = "Invalid surviving allocation witness";
                    return false;
                }
            }
        }

        // (5) All 15 Motzkin-Farkas ConeProof polyhedral chambers (m = 5..10)
        const auto& chambers = bundle.at("farkas_polyhedral_chambers").as_arr();
        if (chambers.size() != 15) {
            err = "Expected 15 polyhedral chambers";
            return false;
        }
        std::map<std::string, const JsonVal*> ch_map;
        for (const auto& ch : chambers) {
            const std::string& nm = ch.at("name").as_str();
            int n = static_cast<int>(ch.at("n").as_int());
            int m = static_cast<int>(ch.at("m").as_int());
            if (n != 4 || m < 5 || m > 10) {
                err = "Invalid chamber (n, m)";
                return false;
            }
            Matrix rows = read_matrix(ch.at("rows"));
            for (const auto& r : rows) {
                if (static_cast<int>(r.size()) != n * m) {
                    err = "Row length mismatch in " + nm;
                    return false;
                }
            }
            std::vector<int> baseP = read_int_vec(ch.at("base_P_ids"));
            std::vector<int> baseQ = read_int_vec(ch.at("base_Q_ids"));
            NodeStats st{};
            if (!verify_cone_proof_node(n, m, rows, baseP, baseQ, ch.at("proof"), st)) {
                err = "ConeProof verification failed in " + nm;
                return false;
            }
            const JsonVal& jst = ch.at("stats");
            if (st.farkas != jst.at("farkas").as_int() ||
                st.witness != jst.at("witness").as_int() ||
                st.split != jst.at("split").as_int() ||
                st.witness < 1) {
                err = "Chamber stats mismatch or vacuous witness count in " + nm;
                return false;
            }
            ch_map[nm] = &ch;
        }

        // Non-vacuity containment checks on m=9 and m=10 diagonal exhibits
        auto check_contain = [&](const std::string& ch_name, const std::string& ex_name) -> bool {
            auto it = ch_map.find(ch_name);
            if (it == ch_map.end()) return false;
            const JsonVal& ch = *(it->second);
            return cone_holds_for_matrix(
                read_matrix(ch.at("rows")),
                read_int_vec(ch.at("base_P_ids")),
                read_int_vec(ch.at("base_Q_ids")),
                read_matrix(diag.at(ex_name).at("V")));
        };
        if (!check_contain("m9_diag_heavy_top_vA", "m9_alkassar_fouz_mehlhorn_vA") ||
            !check_contain("m9_diag_plateau_vB", "m9_alkassar_fouz_mehlhorn_vB") ||
            !check_contain("m10_diag_heavy_top_vA", "m10_diagonal_heavy_top_wA") ||
            !check_contain("m10_diag_plateau_vB", "m10_diagonal_plateau_wB")) {
            err = "Chamber non-vacuity containment check failed";
            return false;
        }

        return true;
    } catch (const std::exception& ex) {
        err = ex.what();
        return false;
    }
}

// ---------------------------------------------------------------------------
// 5. Eight Adversarial Tamper Rejection Tests (>= 6 required)
// ---------------------------------------------------------------------------
bool run_tamper_suite(const JsonVal& bundle, const std::string& raw_text, std::string& summary) {
    int passed = 0;
    std::string dummy;

    // Tamper 1: Zero strict Farkas weight (`sum lambda == 0`)
    {
        JsonVal t = bundle;
        for (auto& ch : t.oval["farkas_polyhedral_chambers"].aval) {
            if (ch.at("name").as_str() == "m10_diag_plateau_vB") {
                ch.oval["proof"].oval["left"].oval["strict_terms"].aval[0].aval[1].ival = 0;
            }
        }
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 2: Cleared weak Farkas multipliers causing negative coordinate sum
    {
        JsonVal t = bundle;
        for (auto& ch : t.oval["farkas_polyhedral_chambers"].aval) {
            if (ch.at("name").as_str() == "m10_diag_plateau_vB") {
                ch.oval["proof"].oval["left"].oval["weak_terms"].aval.clear();
            }
        }
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 3: Non-negated split row pair (`r_id == neg_r_id`)
    {
        JsonVal t = bundle;
        for (auto& ch : t.oval["farkas_polyhedral_chambers"].aval) {
            if (ch.at("name").as_str() == "m9_diag_plateau_vB") {
                ch.oval["proof"].oval["neg_r_id"].ival = ch.oval["proof"].oval["r_id"].ival;
            }
        }
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 4: Dropped weak witness multipliers in m8_diag_heavy_top_vA
    {
        JsonVal t = bundle;
        for (auto& ch : t.oval["farkas_polyhedral_chambers"].aval) {
            if (ch.at("name").as_str() == "m8_diag_heavy_top_vA") {
                ch.oval["proof"].oval["wits"].aval.clear();
            }
        }
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 5: Invalid allocation witness on extremal matrix
    {
        JsonVal t = bundle;
        t.oval["extremal_min_survivor_frontier"].aval[0].oval["surviving_allocations"].aval[0].aval[0].ival = 1;
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 6: Falsified m=10 counterexample claim (`exact_efx0_count = 0`)
    {
        JsonVal t = bundle;
        t.oval["extremal_min_survivor_frontier"].aval[6].oval["exact_efx0_count"].ival = 0;
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 7: Corrupted m=10 canonical cube census (`64344 -> 64343`)
    {
        JsonVal t = bundle;
        t.oval["canonical_census_m5_to_m10"].aval[5].oval["canonical_solver_cubes"].ival = 64343;
        if (verify_bundle(t, dummy)) return false;
        ++passed;
    }

    // Tamper 8: Decimal numeric token (`"agents_n": 4.0`) injected into raw JSON stream
    {
        std::string bad = raw_text;
        auto pos = bad.find("\"agents_n\": 4");
        if (pos == std::string::npos) return false;
        bad.replace(pos, 13, "\"agents_n\": 4.0");
        bool rejected = false;
        try {
            StrictJsonParser p(bad);
            (void)p.parse_all();
        } catch (const std::exception&) {
            rejected = true;
        }
        if (!rejected) return false;
        ++passed;
    }

    summary = std::to_string(passed) + "/8 adversarial tampers rejected";
    return true;
}

} // namespace

int main(int argc, char** argv) {
    std::string cert_path = "02_DISCOVERIES/campaigns/x76-efx-4agents-lean/certs/x76_efx_certs.json";
    bool with_tampers = (argc == 1);
    bool path_given = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--with-tampers") {
            with_tampers = true;
        } else {
            cert_path = arg;
            path_given = true;
        }
    }
    (void)path_given;

    std::ifstream ifs(cert_path);
    if (!ifs) {
        std::cerr << "[V2 FAIL] Cannot open certificate file: " << cert_path << "\n";
        return 1;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    std::string raw = oss.str();

    JsonVal bundle;
    try {
        StrictJsonParser parser(raw);
        bundle = parser.parse_all();
    } catch (const std::exception& ex) {
        std::cerr << "[V2 FAIL] Strict integer JSON parser rejected " << cert_path << ": " << ex.what() << "\n";
        return 1;
    }

    std::string err;
    if (!verify_bundle(bundle, err)) {
        std::cerr << "[V2 FAIL] " << err << "\n";
        return 1;
    }

    std::string tamper_summary = "skipped";
    if (with_tampers) {
        if (!run_tamper_suite(bundle, raw, tamper_summary)) {
            std::cerr << "[V2 FAIL] Tamper suite failed to reject mutated certificate\n";
            return 1;
        }
    }

    int64_t total_splits = 0, total_wits = 0, total_farkas = 0;
    for (const auto& ch : bundle.at("farkas_polyhedral_chambers").as_arr()) {
        total_splits += ch.at("stats").at("split").as_int();
        total_wits += ch.at("stats").at("witness").as_int();
        total_farkas += ch.at("stats").at("farkas").as_int();
    }

    std::cout << "[V2 PASS] x76_efx_certs.json verified (C++20 __int128, 0 decimals): "
              << "census m=5..10 (m9=36152, m10=64344 cubes), "
              << "4 diagonal exhibits, 8 extremal survivor witnesses (m=5..10 floor=4), "
              << "15 Farkas chambers (" << total_splits << " splits, "
              << total_wits << " witnesses, " << total_farkas << " Farkas leaves); "
              << "tampers: " << tamper_summary << ".\n";
    return 0;
}
