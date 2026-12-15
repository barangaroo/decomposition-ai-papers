#include "hkz_svp.hpp"
#include <cstring>

using namespace hkz;

extern "C" {

// Evaluate point p (length num_vars(dim)).
// Outputs: defect, min_ratio, max_viol, sum_viol, level_min_ratios[dim-1].
void hkz_eval(
    int dim,
    const double* p,
    double* out_defect,
    double* out_min_ratio,
    double* out_max_viol,
    double* out_sum_viol,
    double* out_level_ratios)
{
    Param P;
    P.unpack(dim, p);
    EvalResult res = evaluate(P);
    *out_defect = res.defect;
    *out_min_ratio = res.min_ratio;
    *out_max_viol = res.max_violation;
    *out_sum_viol = res.sum_violation;
    for (int k = 0; k < dim - 1; ++k) {
        out_level_ratios[k] = res.level_min_ratio[k];
    }
}

// Enumerate short vectors at level k with Q_k(x)/r[k] <= max_ratio.
// Writes up to max_out vectors into out_vecs (row-major, dim ints per vector; entries < k are 0)
// and out_ratios (max_out doubles). Returns number of vectors written.
int hkz_enum_short(
    int dim,
    const double* p,
    int k,
    double max_ratio,
    int max_out,
    int* out_vecs,
    double* out_ratios)
{
    Param P;
    P.unpack(dim, p);
    auto vecs = enumerate_short_vectors(P, k, max_ratio, static_cast<size_t>(max_out));
    int count = static_cast<int>(std::min<size_t>(vecs.size(), static_cast<size_t>(max_out)));
    for (int i = 0; i < count; ++i) {
        out_ratios[i] = vecs[i].ratio;
        for (int j = 0; j < dim; ++j) {
            out_vecs[i * dim + j] = vecs[i].x[j];
        }
    }
    return count;
}

// Canonicalize signs in-place on p.
void hkz_canon_signs(int dim, double* p) {
    Param P;
    P.unpack(dim, p);
    P.canonicalize_signs();
    P.pack(p);
}

// Compute theta-series fingerprint up to max_norm_sq.
// Writes up to max_shells (norm_key_1e6, count) pairs. Returns count written.
int hkz_theta_fp(
    int dim,
    const double* p,
    double max_norm_sq,
    int max_shells,
    int64_t* out_keys,
    int* out_counts)
{
    Param P;
    P.unpack(dim, p);
    auto shells = theta_fingerprint(P, max_norm_sq);
    int count = static_cast<int>(std::min<size_t>(shells.size(), static_cast<size_t>(max_shells)));
    for (int i = 0; i < count; ++i) {
        out_keys[i] = shells[i].first;
        out_counts[i] = shells[i].second;
    }
    return count;
}

} // extern "C"
