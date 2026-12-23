"""Check the numbers in the note and figure against the verification inputs."""
if not __debug__:
    raise SystemExit("Verification requires assertions. Remove -O.")

from pathlib import Path
from runpy import run_path
import re

ROOT = Path(__file__).resolve().parents[1]
A = run_path(str(ROOT / "verify" / "check.py"))
B = run_path(str(ROOT / "verify" / "stress.py"))


def flat(s):
    return re.sub(r"[$_{}\s\\]", "", s)


def numbers(line):
    return tuple(int(i) for i in re.findall("[0-9]+", line))


def compare(doc, figure):
    source = {}
    for line in B["SOURCE"].strip().splitlines():
        name, data = line.split(None, 1)
        left, right = data.split("/")
        source[name] = (numbers(left), numbers(right))
    kernels = {}
    rows = {}
    for line in doc.splitlines():
        fields = line.rstrip("\\").split(" & ")
        if len(fields) == 8 and fields[1].isdigit():
            for j in (0, 4):
                name = flat(fields[j])
                assert name not in kernels
                kernels[name] = (numbers(fields[j + 1] + " " + fields[j + 2]), numbers(fields[j + 3]))
        if len(fields) == 4 and fields[0].isdigit():
            w = int(fields[0])
            assert w not in rows and numbers(fields[3]) == (42, w)
            coefficients = {}
            for equation in flat(fields[2]).split(","):
                lhs, rhs = equation.split("=")
                assert lhs.startswith("ell") and lhs[3:] not in coefficients
                coefficients[lhs[3:]] = int(rhs)
            assert coefficients == A["FORMS"][w]
            rows[w] = tuple(flat(fields[1]).split(","))
    assert kernels == source and len(kernels) == 16
    assert tuple((kernels[i][0][0], kernels[i][0][1:]) for i in A["LABELS"]) == A["ROWS"]
    assert tuple(rows) == tuple(A["FORMS"])
    diagonal = re.findall(r"The mask of \$\\mathbf b\$ is \$(\d+)\$", doc)
    assert diagonal == ["2"] and A["beta"](8, 8) == int(diagonal[0])
    assert r"u_4v_4\,\mathbf b+" in doc
    assert any(numbers(line) == A["COMM"] for line in doc.splitlines())
    sites = [A["span"](basis) for _, basis in A["ROWS"]]
    repeats = tuple(u for u in range(1, 64) if sum(u in U for U in sites) > 1)
    assert any(numbers(line) == repeats for line in doc.splitlines()) and len(repeats) == 18
    for w in rows:
        assert rows[w] == tuple(l for l, U in zip(A["LABELS"], sites) if w in U)
    # Read the two TikZ data lines, ignoring layout.
    names, marks = [line.split(" in {", 1)[1].rsplit("} {", 1)[0]
                    for line in figure.splitlines() if "[count=" in line]
    assert flat(names).split(",") == A["LABELS"]
    picture = {}
    for row in marks.split(","):
        w, p, q, r = map(int, row.split("/"))
        assert w not in picture and all(1 <= x <= 16 for x in (p, q, r))
        picture[w] = tuple(A["LABELS"][x - 1] for x in (p, q, r))
    assert picture == rows and tuple(picture) == tuple(rows)


def main():
    doc = (ROOT / "paper" / "stabilizer-states-after-mergers.md").read_text(encoding="utf-8")
    figure = (ROOT / "paper" / "figures" / "incidence.tex").read_text(encoding="utf-8")
    compare(doc, figure)
    changes = ((doc.replace(r"\mathbf b$ is $2$", r"\mathbf b$ is $0$"), figure),
               (doc.replace("36,16,14", "36,16,15"), figure),
               (doc.replace("=48$", "=49$"), figure),
               (doc, figure.replace("1/2/7/14", "1/2/7/15")))
    for article, image in changes:
        try:
            compare(article, image)
        except AssertionError:
            continue
        raise RuntimeError("Corrupt paper or diagram went undetected")
    print("Paper tables and TikZ incidence data agree, 4 altered copies rejected")


if __name__ == "__main__":
    main()
