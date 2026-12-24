"""Run one verification step and print its output in a form that is stable between runs.

Usage (from this directory):  python3 run.py <folder> <script.py> [arguments]

The step runs with the same interpreter, inside <folder>, with assertions enabled. Its exit code
is passed on unchanged. Its output is printed unchanged except for three run-dependent details:
progress lines of the joblib worker pool (lines starting with "[Parallel("), absolute paths of
the temporary build folders (replaced by <dir>), wall-clock times (replaced by <t>) and the
number of worker processes (replaced by <n>; set it with the environment variable WORKERS).
Nothing is filtered that could hide a failure: tracebacks and assertion errors are printed.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
folder, args = sys.argv[1], sys.argv[2:]
assert os.path.isdir(os.path.join(here, folder)), folder
proc = subprocess.run([sys.executable, "-B", *args], cwd=os.path.join(here, folder),
                      capture_output=True, text=True)
root = os.path.dirname(here)
for line in (proc.stdout + proc.stderr).splitlines():
    if line.startswith("[Parallel("):
        continue
    line = line.replace(root, "<dir>")
    line = re.sub(r"(?<![\w<])/(?:private|tmp|var|Users|home)/\S*", "<dir>", line)
    line = re.sub(r"\b(seconds|finished|prepared|sieved|elapsed)\s+\d+(\.\d+)?(\s*s)?\b", r"\1 <t>", line)
    line = re.sub(r"\b\d+\.\d+\s*s\b", "<t>s", line)
    line = re.sub(r"\bworkers \d+\b", "workers <n>", line)
    line = re.sub(r"\b\d+ workers\b", "<n> workers", line)
    print(line)
sys.exit(proc.returncode)
