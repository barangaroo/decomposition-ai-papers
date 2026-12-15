"""Locate and integrity-check the authors' input files. Standard library only.

The authors' repository (github.com/Wideep886/Equiangular_Lines_Maxima, audited at commit 9277bb1) carries
no open licence, so none of its files are shipped with these scripts. The two checks that need them read
them from a local checkout of that repository instead:

  needed file (inside the checkout)                    member                                 used by
  dimension-19/reproduction/EL19_Certificates.zip      root19_all_mixed_certificates.jsonl    coverage.py
                                                       root19_homogeneous_DE_recheck.jsonl    coverage.py
                                                       Asche72_integer_vectors.txt            lower_bound.py

Checkout location, first match wins: the --upstream argument, the environment variable X30_UPSTREAM_DIR,
then ../../upstream relative to this directory. Members are extracted to a temporary directory and their
SHA-256 must equal the hashes written below (the files we audited). If the checkout or the zip is absent the
caller prints SKIPPED and exits with status 77, which run_all.py reports as NOT RUN, never as PASS. A hash
mismatch is a failure, not a skip.
"""
import contextlib
import hashlib
import os
import tempfile
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENV_VAR = "X30_UPSTREAM_DIR"
DEFAULT_UPSTREAM = HERE / ".." / ".." / "upstream"
ZIP_REL = Path("dimension-19") / "reproduction" / "EL19_Certificates.zip"
SKIP_EXIT = 77

ZIP_SHA256_AUDITED = "ca70a54357a533dba21e47b0d71a3cad2218b7a94ea86eea9bba4e61ca002e25"
MEMBER_SHA256 = {
    "root19_all_mixed_certificates.jsonl": "6c7884c4f6073f88e3f8b3d8a9a2f37ec2ca599061c120a9332f9d08e5b34523",
    "root19_homogeneous_DE_recheck.jsonl": "8b47bf99d9f1222bc7212ad6f9f634bce29dba25035704f2cf3077c55aeebda8",
    "Asche72_integer_vectors.txt": "a98eba6c30bd333258ff034eecbbca755b5edd5abb23eff0cc653e331011c70d",
}


class UpstreamMissing(Exception):
    """The upstream checkout (or the zip inside it) is not there: the dependent check cannot run."""


class UpstreamMismatch(Exception):
    """An upstream file exists but is not the file we audited."""


def resolve(upstream=None):
    if upstream:
        return Path(upstream).expanduser().resolve()
    if os.environ.get(ENV_VAR):
        return Path(os.environ[ENV_VAR]).expanduser().resolve()
    return DEFAULT_UPSTREAM.resolve()


@contextlib.contextmanager
def upstream_files(names, upstream=None):
    """Yield {member name: path of a verified temporary copy}. Raises UpstreamMissing / UpstreamMismatch."""
    root = resolve(upstream)
    zip_path = root / ZIP_REL
    if not zip_path.is_file():
        raise UpstreamMissing(f"{zip_path} not found (upstream checkout expected at {root}; "
                              f"set --upstream or {ENV_VAR})")
    zip_hash = hashlib.sha256(zip_path.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix="x30-d19-upstream-") as td:
        out = {}
        try:
            with zipfile.ZipFile(zip_path) as z:
                for name in names:
                    if name not in MEMBER_SHA256:
                        raise KeyError(f"no audited hash recorded for {name!r}")
                    try:
                        data = z.read(name)
                    except KeyError:
                        raise UpstreamMismatch(f"{zip_path} has no member {name}")
                    got = hashlib.sha256(data).hexdigest()
                    if got != MEMBER_SHA256[name]:
                        raise UpstreamMismatch(f"{name}: SHA-256 {got} differs from the audited {MEMBER_SHA256[name]}")
                    path = Path(td) / name
                    path.write_bytes(data)
                    out[name] = path
        except zipfile.BadZipFile as e:
            raise UpstreamMismatch(f"{zip_path} is not a readable zip ({e})")
        print(f"upstream inputs: {zip_path}")
        print(f"  zip SHA-256 {zip_hash} ({'equals' if zip_hash == ZIP_SHA256_AUDITED else 'DIFFERS FROM'} the audited archive); "
              f"{len(out)} member(s) match their audited SHA-256")
        yield out
