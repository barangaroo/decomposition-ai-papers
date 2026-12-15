#!/usr/bin/env bash
# Colab GPU setup for gate_b_gpu.py / speed_probe.py. Source it:  source gpu_setup.sh
# Lesson from 2026-11-28: match the CUDA major of the runtime's cupy. Installing the cu12 packages on a
# cu13 runtime pulls a second cupy and breaks the first; and cuTENSOR only loads if its lib folder is on
# LD_LIBRARY_PATH. Without that, CUPY_ACCELERATORS=cutensor is silently ignored.
CU=$(pip list 2>/dev/null | grep -o -E 'cupy-cuda1[0-9]x' | head -1 | grep -o -E '1[0-9]')
pip -q install cotengra opt_einsum autoray kahypar cotengrust "cutensor-cu${CU}"
export LD_LIBRARY_PATH="$(python -c 'import sysconfig,os;print(os.path.join(sysconfig.get_paths()["purelib"],"cutensor","lib"))'):${LD_LIBRARY_PATH}"
export CUPY_ACCELERATORS=cub,cutensor
python -W ignore -c 'from cupyx import cutensor; print("cuTENSOR loaded")'
