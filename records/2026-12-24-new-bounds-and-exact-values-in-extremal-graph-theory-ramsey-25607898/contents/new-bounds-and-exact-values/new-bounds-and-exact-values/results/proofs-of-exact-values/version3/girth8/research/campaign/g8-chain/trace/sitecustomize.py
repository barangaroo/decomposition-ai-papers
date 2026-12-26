"""Loaded by every Python process that an adapter starts (PYTHONPATH, inherited by its children and workers): appends each file it opens for reading to $CHAIN_TRACE.
Imports are opens too (importlib uses open_code), and byte code is redirected to an empty folder, so the source is always what is read."""
import os, sys
_t = os.environ.get("CHAIN_TRACE")
if _t:
    _fd = os.open(_t, os.O_WRONLY | os.O_APPEND | os.O_CREAT)
    def _h(ev, a):
        if ev == "open" and isinstance(a[0], (str, bytes)) and not (isinstance(a[1], str) and a[1][:1] in "wax"):
            q = os.path.abspath(os.fsdecode(a[0])); p = os.path.realpath(q)
            if sys.pycache_prefix and q.startswith(os.path.abspath(sys.pycache_prefix) + os.sep): return      # the redirected byte-code folder is empty and never written
            if "/research/" in q or "/research/" in p: os.write(_fd, (("LINK " + q if p != os.path.realpath(os.path.dirname(q)) + "/" + os.path.basename(q) else p) + "\n").encode())
        elif ev in ("subprocess.Popen", "os.system", "os.exec", "os.posix_spawn"):      # what another program reads cannot be recorded, so its use is recorded and never accepted
            x = a[0] if ev != "subprocess.Popen" or a[0] else a[1][0]; x = os.fsdecode(x) if isinstance(x, (str, bytes)) else str(x)
            if ev == "os.system" or not os.path.basename(x).startswith("python"): os.write(_fd, ("PROGRAM " + x.split("\n")[0] + "\n").encode())
    sys.addaudithook(_h)
