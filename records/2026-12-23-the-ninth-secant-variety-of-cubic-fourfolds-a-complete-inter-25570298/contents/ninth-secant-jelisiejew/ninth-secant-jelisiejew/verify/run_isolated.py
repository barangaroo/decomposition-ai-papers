"""Wrapper for the replay: python3 -I run_isolated.py <script>. -I drops the script directory and the user
site-packages from sys.path; add back the package directory (cwd, a fresh copy) and the user site (NumPy)."""
import sys, runpy, os, site
sys.path.insert(0, os.getcwd())
sys.path.append(site.getusersitepackages())
script = sys.argv[1]
sys.argv = [script]
runpy.run_path(script, run_name="__main__")
