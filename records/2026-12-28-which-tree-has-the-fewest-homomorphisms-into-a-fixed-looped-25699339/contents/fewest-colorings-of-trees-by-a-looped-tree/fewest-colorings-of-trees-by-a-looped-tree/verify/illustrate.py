"""Rebuild the comparison at order nine from the displayed tree edges."""
from pathlib import Path
import micro_test as count

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

panels = [
    ("Path", "P₉", [(i, 0) for i in range(-4, 5)], [(i, i+1) for i in range(8)]),
    ("One fork", "E₉", [(i-3.5, 0) for i in range(8)] + [(-1.5, -1)],
     [(i, i+1) for i in range(7)] + [(2, 8)]),
    ("Two forks", "D₉", [(i-3, 0) for i in range(7)] + [(-1, -1), (1, -1)],
     [(i, i+1) for i in range(6)] + [(2, 7), (4, 8)]),
    ("Five arms", "S", [(0, 0), (-1, 0), (-2, 0), (1, 0), (2, 0),
                        (0, -1), (0, -2), (-0.86, 0.65), (0.86, 0.65)],
     [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (0, 7), (0, 8)]),
]


def evaluate(points, edges):
    assert len(set(points)) == 9 and len(edges) == 8
    g = [[] for _ in points]
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    visited = set()

    def rec(i, p):
        assert i not in visited
        visited.add(i)
        return count.multiply(*(count.step(rec(j, i)) for j in g[i] if j != p))

    total = count.count(rec(0, -1))
    assert len(visited) == 9
    return total, [len(v) for v in g]


def draw():
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="432" viewBox="0 0 960 432">',
         '<title>Four trees on nine vertices and their exact coloring counts</title>',
         '<rect width="960" height="432" fill="#faf9f5"/>',
         '<path d="M480 18V414 M20 216H940" fill="none" stroke="#c7cecc"/>']
    values = []
    for index, (name, symbol, points, edges) in enumerate(panels):
        value, deg = evaluate(points, edges)
        values.append(value)
        s.append(f'<g transform="translate({index%2*480} {index//2*216})" '
                 'font-family="system-ui, sans-serif" fill="#142e3c">')
        s.append(f'<text x="32" y="39" font-size="20" font-weight="600">{symbol}  ·  {name}</text>')
        s.append(f'<text x="32" y="190" font-size="19">{value:,} colorings</text>')
        mid = (max(y for x, y in points)+min(y for x, y in points))/2
        pts = [(round(240+48*x), round(105+36*(y-mid))) for x, y in points]
        for i, j in edges:
            a, b = pts[i]
            c, d = pts[j]
            s.append(f'<line x1="{a}" y1="{b}" x2="{c}" y2="{d}" stroke="#2e4a58" stroke-width="3"/>')
        for j, (a, b) in enumerate(pts):
            color = "#a43817" if deg[j] >= 3 else "#142e3c"
            r = 8 if deg[j] >= 3 else 6
            s.append(f'<circle cx="{a}" cy="{b}" r="{r}" fill="{color}"/>')
        s.append('</g>')
    assert values == [401900468261728001, 401767002184174801, 401680432970312401, 402065063319533201]
    s.append('</svg>')
    return "\n".join(s)+"\n"


if __name__ == "__main__":
    Path(__file__).with_name("nine.svg").write_text(draw())
