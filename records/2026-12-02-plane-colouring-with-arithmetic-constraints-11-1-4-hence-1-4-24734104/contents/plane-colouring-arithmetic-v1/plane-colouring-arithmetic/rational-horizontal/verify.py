"""Verify a four-chromatic unit-distance graph with rational horizontal coordinates."""
import json
from itertools import combinations
from pathlib import Path


def at_unit_distance(first, second):
    dx, dy, dz = (a - b for a, b in zip(first, second))
    # The square of the vertical difference has irrational coefficient
    # 12*dy*dz multiplying sqrt(11). The common denominator squared is 900.
    return dy * dz == 0 and dx * dx + 36 * dy * dy + 11 * dz * dz == 900


def three_colourable(neighbours):
    """Exhaust all assignments after fixing the colour names on one edge."""
    domains = [0b111] * len(neighbours)
    left = max(range(len(neighbours)), key=lambda i: len(neighbours[i]))
    right = min(neighbours[left])
    domains[left], domains[right] = 1, 2

    def search(allowed):
        # Remove each forced vertex after propagating its unique colour.
        while True:
            if any(mask == 0 for mask in allowed):
                return False
            vertex = next((i for i, mask in enumerate(allowed) if mask in (1, 2, 4)), None)
            if vertex is None:
                break
            colour = allowed[vertex]
            allowed[vertex] = -1
            for other in neighbours[vertex]:
                if allowed[other] != -1:
                    allowed[other] &= ~colour
        free = [i for i, mask in enumerate(allowed) if mask != -1]
        if not free:
            return True
        vertex = min(free, key=lambda i: (
            bin(allowed[i]).count("1"), -sum(allowed[j] != -1 for j in neighbours[i]), i
        ))
        for colour in (1, 2, 4):
            if allowed[vertex] & colour:
                child = allowed.copy()
                child[vertex] = colour
                if search(child):
                    return True
        return False

    return search(domains)


def main():
    data = json.loads(Path(__file__).with_name("witness.json").read_text())
    points = data["points"]
    assert data["denominator"] == 30
    assert all(len(p) == 3 and all(type(a) is int for a in p) for p in points)
    assert len({tuple(p) for p in points}) == len(points)
    edges = [(i, j) for i, j in combinations(range(len(points)), 2)
             if at_unit_distance(points[i], points[j])]
    neighbours = [set() for _ in points]
    for i, j in edges:
        neighbours[i].add(j)
        neighbours[j].add(i)
    colours = data["four_colouring"]
    assert len(colours) == len(points) and set(colours) == {0, 1, 2, 3}
    assert all(colours[i] != colours[j] for i, j in edges)
    assert all(neighbours[i].isdisjoint(neighbours[j]) for i, j in edges)
    deleted = data["three_colours_after_deletion"]
    assert len(deleted) == len(points)
    for i, assignment in enumerate(deleted):
        assert len(assignment) == len(points) and assignment[i] == "-"
        assert all(c in "012" for j, c in enumerate(assignment) if i != j)
        assert all(assignment[a] != assignment[b] for a, b in edges if i not in (a, b))
    assert not three_colourable(neighbours)
    print(f"{len(points)} distinct points, {len(edges)} induced unit edges, no triangles.")
    print("Proper four-colouring checked. Every three-colouring excluded. 68 vertex-deletion witnesses checked.")


if __name__ == "__main__":
    main()
