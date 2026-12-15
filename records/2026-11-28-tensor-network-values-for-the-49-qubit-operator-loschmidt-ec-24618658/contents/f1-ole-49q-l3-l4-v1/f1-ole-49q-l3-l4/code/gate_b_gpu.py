"""
Gate B / C for F1 (see 03_TARGETS/briefs/F1_L4-exact-contraction.md).
GPU sliced contraction of the operator-Loschmidt-echo network using cotengra trees saved by Gate A.
Meant to run on a Colab GPU machine. Not for the Mac.

Stages (python gate_b_gpu.py STAGE ...):
  l3                      contract the simplified L=3 network on GPU with a saved tree (must give 0.822488318196)
  raw3 [search_s]         contract a plain gate-by-gate L=3 network (no simplifier, no hypergraph builder) on GPU
  time4 TREE DTYPE [K]    time K random slices of a saved L=4 tree and extrapolate the full run
  run4 TREE DTYPE [TAG]   contract all slices of a saved L=4 tree, checkpointing partial sums (resumable)

Needs: ole_engine.py importable, F1_QAT_DIR set, saved trees in F1_TREES (default ./trees).
"""
import sys, os, json, math, time, pickle, random

import numpy as np
import opt_einsum as oe
import cotengra as ctg
import cupy as cp

import ole_engine as eng

OBS = [52, 59, 72]
TREES = os.environ.get("F1_TREES", "trees")
OUT = os.environ.get("F1_GB_OUT", "gb_out")
os.makedirs(OUT, exist_ok=True)
REF_L3 = 0.822488318196


def log(rec):
    rec["t"] = round(time.time(), 1)
    with open(os.path.join(OUT, "gate_b_results.jsonl"), "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)


def sync():
    cp.cuda.Stream.null.synchronize()


def cutensor_loaded():
    """True only if cupy can really load cuTENSOR. Setting CUPY_ACCELERATORS alone is not enough:
    on Colab the pip package's lib folder must also be on LD_LIBRARY_PATH (see gpu_setup.sh)."""
    try:
        from cupyx import cutensor  # noqa: F401
        return "cutensor" in os.environ.get("CUPY_ACCELERATORS", "")
    except Exception:
        return False


def gpu_info():
    d = cp.cuda.Device(0)
    free, total = d.mem_info
    return {"cupy": cp.__version__, "gpu_total_gb": round(total / 2**30, 1), "gpu_free_gb": round(free / 2**30, 1),
            "cotengra": ctg.__version__, "cutensor": cutensor_loaded()}


class CachedSliceContractor:
    """Contract slices of a sliced cotengra tree, computing slice-independent intermediates once.
    Each step is one cupy.einsum (cuTENSOR-backed when cutensor_loaded()). Checked on 2026-11-28 against
    tree.contract_slice in complex128: slice values agree to about 1e-15 relative."""

    def __init__(self, tr, sym_orig, sliced_inds, gpu_arrays):
        self.tr, self.g, self.nleaf = tr, gpu_arrays, len(sym_orig)
        sl = set(sliced_inds)
        dep = {i: bool(set(inp) & sl) for i, inp in enumerate(sym_orig)}
        plan = []
        for parent, left, right in tr.traverse():
            dep[parent] = dep[left] or dep[right]
            plan.append((parent, left, right, dep[parent], tr.get_einsum_eq(parent)))
        sl0 = tr.slice_arrays(gpu_arrays, 0)
        store = {}
        for parent, left, right, d, eq in plan:
            if not d:
                a = store[left] if left in store else sl0[left]
                b = store[right] if right in store else sl0[right]
                store[parent] = cp.einsum(eq, a, b)
        self.dep_plan = [p for p in plan if p[3]]
        need = {c for p in self.dep_plan for c in (p[1], p[2]) if c in store}
        self.cache = {k: v for k, v in store.items() if k in need}
        self.all_independent = store[plan[-1][0]] if not self.dep_plan else None
        self.n_steps, self.n_dep = len(plan), len(self.dep_plan)

    def contract_slice(self, i):
        if self.all_independent is not None:
            return self.all_independent
        sl = self.tr.slice_arrays(self.g, i)
        store, res = {}, None
        for parent, left, right, d, eq in self.dep_plan:
            a = self.cache[left] if left in self.cache else (store.pop(left) if left in store else sl[left])
            b = self.cache[right] if right in self.cache else (store.pop(right) if right in store else sl[right])
            res = cp.einsum(eq, a, b)
            store[parent] = res
        return res


def make_slicer(tr, sym, tree_name, g):
    """Fast cached contractor by default; F1_FAST=0 falls back to cotengra's own contract_slice."""
    if os.environ.get("F1_FAST", "1") == "0":
        return (lambda i: tr.contract_slice(g, i)), {"route": "cotengra.contract_slice"}
    with open(os.path.join(TREES, tree_name), "rb") as f:
        sliced = pickle.load(f)["sliced_inds"]
    c = CachedSliceContractor(tr, sym, sliced, g)
    return c.contract_slice, {"route": "cached-einsum", "steps": c.n_steps, "steps_per_slice": c.n_dep}


def simplified_network(L, dtype):
    model = eng.extract_trotter_model()
    gW = model["g3"] if L == 3 else (model["g6"] if L == 6 else model["synth_gates"](L))
    ops_s, sc, st = eng.simplify_cyclic_echo(eng.build_echo_circuit(gW, OBS), model["qubits"])
    tensors, inputs, _ = eng.build_hypergraph_tn(ops_s, dtype=np.complex128)
    sym = [tuple(oe.get_symbol(i) for i in inp) for inp in inputs]
    sz = {oe.get_symbol(i): 2 for inp in inputs for i in inp}
    return [np.asarray(t, dtype=dtype) for t in tensors], sym, sz, complex(sc)


def load_tree(name, sym, sz):
    """Rebuild a (possibly sliced) cotengra tree from a Gate-A record and check it matches what was saved."""
    with open(os.path.join(TREES, name), "rb") as f:
        rec = pickle.load(f)
    assert [tuple(i) for i in rec["inputs"]] == sym, "network differs from the one the tree was found for"
    tr = ctg.ContractionTree.from_path(sym, (), sz, path=[tuple(p) for p in rec["path"]])
    for ix in rec["sliced_inds"]:
        tr.remove_ind_(ix)
    got = {"log2_flops": round(math.log2(float(tr.total_flops())), 3), "log2_max_size": round(math.log2(float(tr.max_size())), 2),
           "log2_slices": round(math.log2(float(tr.nslices)), 2)}
    return tr, rec["stats"], got


def stage_l3():
    arrays, sym, sz, sc = simplified_network(3, np.complex128)
    tr, saved, got = load_tree("L3_s0_search-then-slice_anneal.tree.pkl", sym, sz)
    g = [cp.asarray(a) for a in arrays]
    t0 = time.time(); raw = tr.contract(g); sync(); dt = time.time() - t0
    val = sc * complex(cp.asnumpy(raw).item())
    log({"stage": "l3", **gpu_info(), "tree_saved": saved, "tree_rebuilt": got, "value_re": val.real, "value_im": val.imag,
         "abs_diff_ref": abs(val.real - REF_L3), "sec": round(dt, 3), "pass": abs(val.real - REF_L3) < 5e-13})


def raw_network(gates, nq_all):
    """Plain network for Tr(product of gates): one tensor per gate, no fusion, no cancellation, no hyper-indices."""
    counter = [0]
    def new():
        counter[0] += 1
        return oe.get_symbol(counter[0])
    first, cur, last_slot = {}, {}, {}
    tensors, inputs = [], []
    CZ = np.zeros((2, 2, 2, 2), dtype=np.complex128)
    for a in range(2):
        for b in range(2):
            CZ[a, b, a, b] = -1.0 if (a == 1 and b == 1) else 1.0
    def wire(q):
        if q not in cur:
            first[q] = cur[q] = new()
        return cur[q]
    for g in gates:
        if g[0] == "cz":
            q1, q2 = g[1], g[2]
            i1, i2 = wire(q1), wire(q2)
            o1, o2 = new(), new()
            tensors.append(CZ); inputs.append([o1, o2, i1, i2])
            last_slot[q1] = (len(inputs) - 1, 0); last_slot[q2] = (len(inputs) - 1, 1)
            cur[q1], cur[q2] = o1, o2
        else:
            q, mat = g[3], np.asarray(g[4], dtype=np.complex128)
            i = wire(q); o = new()
            tensors.append(mat); inputs.append([o, i])      # mat[out, in]
            last_slot[q] = (len(inputs) - 1, 0)
            cur[q] = o
    for q, (k, pos) in last_slot.items():                   # close the trace on every wire
        inputs[k][pos] = first[q]
    sym = [tuple(i) for i in inputs]
    sz = {ix: 2 for inp in sym for ix in inp}
    return tensors, sym, sz, 0.5 ** len(first)


def stage_raw3(search_s=300):
    model = eng.extract_trotter_model()
    echo = eng.build_echo_circuit(model["g3"], OBS)
    tensors, sym, sz, sc = raw_network(echo, model["qubits"])
    log({"stage": "raw3-network", "gates": len(echo), "tensors": len(tensors), "indices": len(sz), "wires": round(-math.log2(sc))})
    opt = ctg.HyperOptimizer(methods=["kahypar", "greedy"], max_repeats=10**6, max_time=search_s, minimize="flops",
                             parallel=True, progbar=False, reconf_opts={"subtree_size": 10, "maxiter": 100})
    tr = opt.search(sym, (), sz)
    st0 = {"log2_flops": round(math.log2(float(tr.total_flops())), 2), "log2_max_size": round(math.log2(float(tr.max_size())), 1)}
    if tr.max_size() > 2**28:
        tr.slice_and_reconfigure_(target_size=2**28, reconf_opts={"subtree_size": 10, "maxiter": 50}, progbar=False)
    st1 = {"log2_flops": round(math.log2(float(tr.total_flops())), 2), "log2_max_size": round(math.log2(float(tr.max_size())), 1),
           "log2_slices": round(math.log2(float(tr.nslices)), 1)}
    log({"stage": "raw3-tree", "unsliced": st0, "sliced": st1})
    if st1["log2_flops"] > 47:
        log({"stage": "raw3", "skipped": "tree too expensive for a quick check", "pass": None}); return
    g = [cp.asarray(a) for a in tensors]
    t0 = time.time(); tot = 0j
    for i in range(tr.nslices):
        tot += complex(cp.asnumpy(tr.contract_slice(g, i)).item())
    sync(); dt = time.time() - t0
    val = sc * tot
    log({"stage": "raw3", "value_re": val.real, "value_im": val.imag, "abs_diff_ref": abs(val.real - REF_L3),
         "sec": round(dt, 2), "pass": abs(val.real - REF_L3) < 5e-12})


def stage_time4(tree_name, dtype_name, K=12):
    dtype = np.complex128 if dtype_name == "c128" else np.complex64
    arrays, sym, sz, sc = simplified_network(4, dtype)
    tr, saved, got = load_tree(tree_name, sym, sz)
    g = [cp.asarray(a) for a in arrays]
    n = tr.nslices
    do_slice, route = make_slicer(tr, sym, tree_name, g)
    log({"stage": "time4-route", **route, **gpu_info()})
    random.seed(1234)
    idx = random.sample(range(n), min(K, n))
    times, vals = [], []
    pool = cp.get_default_memory_pool()
    for j, i in enumerate(idx):
        t0 = time.time(); v = do_slice(i); sync(); dt = time.time() - t0
        times.append(dt); vals.append(complex(cp.asnumpy(v).item()))
        log({"stage": "time4-slice", "tree": tree_name, "dtype": dtype_name, "slice": i, "sec": round(dt, 3),
             "gpu_used_gb": round(pool.used_bytes() / 2**30, 2), "gpu_pool_gb": round(pool.total_bytes() / 2**30, 2)})
    warm = times[1:] if len(times) > 1 else times
    per = sum(warm) / len(warm)
    flops_real = 4.0 * float(tr.total_flops())
    log({"stage": "time4", "tree": tree_name, "dtype": dtype_name, "tree_saved": saved, "tree_rebuilt": got, "nslices": n,
         "sec_per_slice_mean": round(per, 3), "sec_per_slice_min": round(min(warm), 3), "sec_per_slice_max": round(max(warm), 3),
         "first_slice_sec": round(times[0], 3), "extrapolated_hours": round(per * n / 3600, 3),
         "effective_TFLOPs": round(flops_real / n / per / 1e12, 2),
         "sample_partial_mean_abs": float(np.mean(np.abs(vals))), "scalar_abs": abs(sc)})


def stage_run4(tree_name, dtype_name, tag="run"):
    dtype = np.complex128 if dtype_name == "c128" else np.complex64
    arrays, sym, sz, sc = simplified_network(4, dtype)
    tr, saved, got = load_tree(tree_name, sym, sz)
    g = [cp.asarray(a) for a in arrays]
    n = tr.nslices
    ck = os.path.join(OUT, f"L4_{tag}_{dtype_name}.partials.json")
    parts = {}
    if os.path.exists(ck):
        parts = {int(k): complex(*v) for k, v in json.load(open(ck)).items()}
    do_slice, route = make_slicer(tr, sym, tree_name, g)
    log({"stage": "run4-start", "tree": tree_name, "dtype": dtype_name, "nslices": n, "resumed": len(parts), "tree_rebuilt": got,
         **route, **gpu_info()})
    t0 = time.time(); last = t0
    def save():
        tmp = ck + ".tmp"
        json.dump({str(k): [v.real, v.imag] for k, v in parts.items()}, open(tmp, "w"))
        os.replace(tmp, ck)
    for i in range(n):
        if i in parts:
            continue
        parts[i] = complex(cp.asnumpy(do_slice(i)).item())
        if time.time() - last > 60:
            save(); last = time.time()
            done = len(parts)
            print(json.dumps({"stage": "run4-progress", "done": done, "of": n, "elapsed_min": round((time.time() - t0) / 60, 1)}), flush=True)
    save()
    tot = math.fsum(v.real for v in parts.values()) + 1j * math.fsum(v.imag for v in parts.values())
    val = sc * tot
    log({"stage": "run4", "tree": tree_name, "dtype": dtype_name, "nslices": n, "value_re": val.real, "value_im": val.imag,
         "hours": round((time.time() - t0) / 3600, 3), "checkpoint": ck})


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "l3":
        stage_l3()
    elif st == "raw3":
        stage_raw3(int(sys.argv[2]) if len(sys.argv) > 2 else 300)
    elif st == "time4":
        stage_time4(sys.argv[2], sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 12)
    elif st == "run4":
        stage_run4(sys.argv[2], sys.argv[3], sys.argv[4] if len(sys.argv) > 4 else "run")
    else:
        raise SystemExit("unknown stage")
