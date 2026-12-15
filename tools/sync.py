#!/usr/bin/env python3
"""Mirror every published Zenodo record by ORCID 0009-0005-2870-4637 into records/.
Each record folder holds the files exactly as on Zenodo (MD5-checked), a README with
title, DOI, version, date and description, and zip archives unpacked under contents/.
Standard library plus curl. Run: python3 tools/sync.py"""
import json, os, re, subprocess, hashlib, zipfile, html, sys
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORCID = "0009-0005-2870-4637"

def curl_json(url):
    out = subprocess.run(["curl", "-sS", "--retry", "5", "--retry-all-errors", url],
                         check=True, capture_output=True).stdout
    return json.loads(out)

def slug(s):
    s = re.sub(r"[^A-Za-z0-9]+", "-", s.lower()).strip("-")
    return s[:60].rstrip("-")

def md5(p):
    h = hashlib.md5()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def text(desc):
    d = re.sub(r"<br\s*/?>|</p>|</li>", "\n", desc or "")
    d = re.sub(r"<li>", "- ", d)
    d = re.sub(r"<[^>]+>", "", d)
    return re.sub(r"\n{3,}", "\n\n", html.unescape(d)).strip()

recs, page = {}, 1
while True:
    d = curl_json(f"https://zenodo.org/api/records?q=creators.orcid:%22{ORCID}%22&size=25&page={page}&sort=newest")
    for r in d["hits"]["hits"]: recs[r["id"]] = r
    if len(recs) >= d["hits"]["total"] or not d["hits"]["hits"]: break
    page += 1
recs = sorted(recs.values(), key=lambda r: (r["metadata"]["publication_date"], r["id"]))
print(len(recs), "records")

def fetch(job):
    p, url, want = job
    for _ in range(4):
        if os.path.exists(p) and md5(p) == want: return
        subprocess.run(["curl", "-sS", "-L", "--retry", "5", "--retry-all-errors", "--connect-timeout", "20", "--speed-time", "30", "--speed-limit", "1000", "-o", p, url])
jobs = []
for r in recs:
    m = r["metadata"]
    rd = os.path.join(ROOT, "records", f"{m['publication_date']}-{slug(m['title'])}-{r['id']}"); os.makedirs(rd, exist_ok=True)
    for f in r.get("files", []): jobs.append((os.path.join(rd, f["key"]), f["links"]["self"], f["checksum"].split(":", 1)[1]))
with ThreadPoolExecutor(6) as ex: list(ex.map(fetch, jobs))

rows, bad = [], []
for r in recs:
    m = r["metadata"]; rid = r["id"]
    folder = f"{m['publication_date']}-{slug(m['title'])}-{rid}"
    rd = os.path.join(ROOT, "records", folder); os.makedirs(rd, exist_ok=True)
    for f in r.get("files", []):
        p = os.path.join(rd, f["key"])
        want = f["checksum"].split(":", 1)[1]
        if not (os.path.exists(p) and md5(p) == want):
            subprocess.run(["curl", "-sS", "-L", "--retry", "5", "--retry-all-errors", "--connect-timeout", "20", "--speed-time", "30", "--speed-limit", "1000", "-o", p, f["links"]["self"]], check=True)
        if md5(p) != want: bad.append(p); continue
        if f["key"].lower().endswith(".zip"):
            dest = os.path.join(rd, "contents", f["key"][:-4])
            if not os.path.isdir(dest):
                with zipfile.ZipFile(p) as z:
                    for n in z.namelist():
                        t = os.path.normpath(os.path.join(dest, n))
                        if not t.startswith(dest): raise SystemExit("unsafe zip path " + n)
                    z.extractall(dest)
                big = []
                for dp, _, fs in os.walk(dest):
                    for n in fs:
                        q = os.path.join(dp, n)
                        if os.path.getsize(q) > 5_000_000:
                            big.append(os.path.relpath(q, dest)); os.remove(q)
                if big:
                    open(os.path.join(dest, "OMITTED_LARGE_FILES.txt"), "w").write(
                        "Files over 5 MB are left out of this unpacked view to keep the repository small.\n"
                        f"They are inside {f['key']} one level up (byte-identical to Zenodo):\n" + "\n".join(sorted(big)) + "\n")
    doi = r.get("doi") or m.get("doi")
    lic = (m.get("license") or {}).get("id", "")
    files = "\n".join(f"- [{f['key']}]({f['key'].replace(' ', '%20')}) ({f['size']:,} bytes, md5 `{f['checksum'].split(':',1)[1]}`)" for f in r.get("files", []))
    creators = "; ".join(c["name"] for c in m.get("creators", []))
    open(os.path.join(rd, "README.md"), "w").write(
        f"# {m['title']}\n\n**DOI:** [{doi}](https://doi.org/{doi})  \n**Zenodo record:** https://zenodo.org/records/{rid}  \n"
        f"**Authors:** {creators}  \n**Published:** {m['publication_date']}  \n**Version:** {m.get('version','')}  \n**License:** {lic}\n\n"
        f"The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).\n\n"
        f"## Files\n\n{files}\n\n## Description\n\n{text(m.get('description'))}\n")
    rows.append((m["publication_date"], m["title"], doi, folder))

with open(os.path.join(ROOT, "INDEX.md"), "w") as f:
    f.write("| Published | Title | DOI | Files |\n|---|---|---|---|\n")
    for date, title, doi, folder in reversed(rows):
        f.write(f"| {date} | {title.replace('|','∣')} | [{doi}](https://doi.org/{doi}) | [folder](records/{folder}) |\n")
print("checksum failures:", bad)
sys.exit(1 if bad else 0)
