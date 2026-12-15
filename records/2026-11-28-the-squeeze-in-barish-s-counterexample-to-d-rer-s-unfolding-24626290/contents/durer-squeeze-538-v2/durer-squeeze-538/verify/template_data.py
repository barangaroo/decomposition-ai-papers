"""Template data (71 rows, 137 faces) read from ../data/template.json, with basic checks."""
import json, os
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))

def load():
    d = json.load(open(os.path.join(HERE, "..", "data", "template.json")))
    rows = [tuple(int(v) for v in r) for r in d["rows"]]
    faces = [tuple(f) for f in d["faces"]]; birth = [tuple(b) for b in d["birth"]]
    assert len(rows) == 71 and len(faces) == 137 and len(birth) == 68
    return rows, faces, birth

def check():
    rows, faces, birth = load()
    P = [(F(x, 2**168), F(y, 2**168)) for x, y, h in rows]
    det = lambda a, b: a[0]*b[1] - a[1]*b[0]
    sub = lambda a, b: (a[0]-b[0], a[1]-b[1])
    area = 0
    for a, b, c in faces:
        d = det(sub(P[b], P[a]), sub(P[c], P[a])); assert d > 0, "face not counterclockwise"; area += d
    assert area == 1
    fs = {(0, 1, 2)}
    norm = lambda t: min((t[i], t[(i+1) % 3], t[(i+2) % 3]) for i in range(3))
    for v, (a, b, c) in enumerate(birth, start=3):
        t = norm((a, b, c)); assert t in fs
        fs.remove(t); fs |= {norm((a, b, v)), norm((b, c, v)), norm((c, a, v))}
    assert fs == {norm(f) for f in faces}
    return "71 rows; 137 faces counterclockwise; areas sum to the triangle; stacked triangulation reproduced"

if __name__ == "__main__":
    print("OK:", check())
