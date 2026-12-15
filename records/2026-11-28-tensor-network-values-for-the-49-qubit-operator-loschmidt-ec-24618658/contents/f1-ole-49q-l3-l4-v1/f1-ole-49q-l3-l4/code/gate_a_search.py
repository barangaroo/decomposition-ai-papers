"""
Gate A for F1 (see 03_TARGETS/briefs/F1_L4-exact-contraction.md):
contraction-path search for the simplified operator-Loschmidt-echo network,
with every candidate tree saved. CPU only. Meant to run on Colab.

Usage:  python gate_a_search.py OUT_DIR [search_seconds_L4] [n_workers]
Needs:  ole_engine.py importable, F1_QAT_DIR pointing at the tracker QASM folder.
Costs are cotengra "flops" (2*prod(dims) per step; x4 for real FLOPs of complex arithmetic).
"""
import sys, os, json, math, time, pickle, random, importlib.util, traceback
import multiprocessing as mp

OUT = sys.argv[1] if len(sys.argv) > 1 else "gate_a_out"
T_L4 = int(sys.argv[2]) if len(sys.argv) > 2 else 720
NW = int(sys.argv[3]) if len(sys.argv) > 3 else max(1, (os.cpu_count() or 2))
os.makedirs(OUT, exist_ok=True)
OBS = [52, 59, 72]


def lg(x):
    return math.log2(float(x))


def stats(tr):
    return {"log2_flops": round(lg(tr.total_flops()), 3), "log2_max_size": round(lg(tr.max_size()), 2),
            "width": float(tr.contraction_width()), "log2_slices": round(lg(tr.nslices), 2)}


def save_tree(tag, tr, sym, sz):
    rec = {"path": [list(map(int, p)) for p in tr.get_path()],
           "sliced_inds": sorted(map(str, getattr(tr, "sliced_inds", ()))),
           "inputs": [list(i) for i in sym], "size_dict": sz, "stats": stats(tr)}
    with open(os.path.join(OUT, tag + ".tree.pkl"), "wb") as f:
        pickle.dump(rec, f)


def log(rec):
    rec["t"] = round(time.time(), 1)
    with open(os.path.join(OUT, "results.jsonl"), "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)


def task(args):
    L, seed, methods, T, caps, mode = args
    import cotengra as ctg
    import numpy as np
    random.seed(seed); np.random.seed(seed)
    with open(os.path.join(OUT, f"network_L{L}.pkl"), "rb") as f:
        net = pickle.load(f)
    sym = [tuple(i) for i in net["inputs"]]; sz = net["size_dict"]
    tag = f"L{L}_s{seed}_{mode}"
    base = {"L": L, "seed": seed, "methods": methods, "mode": mode, "search_s": T}
    try:
        kw = dict(methods=methods, max_repeats=10**7, max_time=T, minimize="flops", parallel=False, progbar=False)
        if mode == "sliced-in-loop":
            kw["slicing_reconf_opts"] = {"target_size": 2 ** caps[0]}
        else:
            kw["reconf_opts"] = {"subtree_size": 10, "maxiter": 200}
        tr = ctg.HyperOptimizer(**kw).search(sym, (), sz)
        log({**base, "stage": "search", **stats(tr)}); save_tree(tag + "_search", tr, sym, sz)
        if mode == "sliced-in-loop":
            return
        try:
            t2 = tr.copy(); t2.simulated_anneal_(minimize="flops", tfinal=0.02, tstart=1.5, tsteps=50, numiter=40)
            if t2.total_flops() < tr.total_flops():
                tr = t2
            log({**base, "stage": "anneal", **stats(tr)}); save_tree(tag + "_anneal", tr, sym, sz)
        except Exception as e:
            log({**base, "stage": "anneal", "error": repr(e)[:200]})
        for cap in caps:
            try:
                ts = tr.copy()
                ts.slice_and_reconfigure_(target_size=2 ** cap, reconf_opts={"subtree_size": 10, "maxiter": 100}, progbar=False)
                log({**base, "stage": f"sliced<=2^{cap}", **stats(ts)}); save_tree(f"{tag}_cap{cap}", ts, sym, sz)
            except Exception as e:
                log({**base, "stage": f"sliced<=2^{cap}", "error": repr(e)[:200]})
    except Exception as e:
        log({**base, "stage": "search", "error": repr(e)[:300], "tb": traceback.format_exc()[-600:]})


def main():
    import opt_einsum as oe
    import cotengra as ctg
    import ole_engine as eng
    have_kahypar = importlib.util.find_spec("kahypar") is not None
    log({"stage": "env", "cotengra": ctg.__version__, "kahypar": have_kahypar, "cpus": os.cpu_count(), "workers": NW,
         "optuna": importlib.util.find_spec("optuna") is not None, "cotengrust": importlib.util.find_spec("cotengrust") is not None})
    model = eng.extract_trotter_model()
    for L in (3, 4, 5, 6):
        gW = model["g3"] if L == 3 else (model["g6"] if L == 6 else model["synth_gates"](L))
        ops_s, _, st = eng.simplify_cyclic_echo(eng.build_echo_circuit(gW, OBS), model["qubits"])
        _, inputs, n_idx = eng.build_hypergraph_tn(ops_s)
        sym = [tuple(oe.get_symbol(i) for i in inp) for inp in inputs]
        sz = {oe.get_symbol(i): 2 for inp in inputs for i in inp}
        with open(os.path.join(OUT, f"network_L{L}.pkl"), "wb") as f:
            pickle.dump({"inputs": sym, "size_dict": sz}, f)
        log({"stage": "network", "L": L, "tensors": len(inputs), "indices": n_idx,
             "simplifier": {k: (v if isinstance(v, (int, float, str)) else str(v)) for k, v in st.items()}})
    g = ["greedy"]; k = ["kahypar", "greedy"] if have_kahypar else ["greedy"]
    tasks = []
    # L = 4: the decision. complex128 on an 80 GB card wants <= 2^30 elements; complex64 allows 2^31.
    for s in range(6):
        tasks.append((4, s, k if s % 3 else g, T_L4, (30, 31, 28), "search-then-slice"))
    tasks.append((4, 100, k, T_L4, (30,), "sliced-in-loop"))
    tasks.append((4, 101, k, T_L4, (31,), "sliced-in-loop"))
    # L = 3 control (must land near the known 2^33.9) and L = 5, 6 pricing (unsliced only).
    tasks.append((3, 0, k, 120, (25,), "search-then-slice"))
    for L in (5, 6):
        for s in range(2):
            tasks.append((L, s, k if s else g, T_L4 // 2, (), "search-then-slice"))
    with mp.get_context("spawn").Pool(NW) as pool:
        list(pool.imap_unordered(task, tasks))
    log({"stage": "done"})
    open(os.path.join(OUT, "DONE"), "w").write("done\n")


if __name__ == "__main__":
    main()
