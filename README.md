# Papers and verification files from decomposition.ai

This repository mirrors every published Zenodo record by Aditya Reddy Pullagurla
([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)): papers, certificates, verifier code and Lean sources.

- **[INDEX.md](INDEX.md)** lists every record, newest first, with its DOI.
- Each folder under `records/` holds the record's files exactly as on Zenodo (MD5 checked against Zenodo's checksums), a README with the title, DOI, version, date, license and description, and any zip archive unpacked under `contents/` so code and proofs can be read here. Unpacked files over 5 MB are left out of `contents/` and listed in `OMITTED_LARGE_FILES.txt`; they are inside the zip.

The Zenodo record is the version of record. Please cite its DOI. Each record keeps the license shown in its README.

To refresh the mirror: `python3 tools/sync.py` (needs Python 3 and curl).
