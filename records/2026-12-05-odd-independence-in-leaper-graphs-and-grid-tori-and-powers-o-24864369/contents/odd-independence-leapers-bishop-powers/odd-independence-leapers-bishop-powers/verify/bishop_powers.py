"""Finite check of Theorem 3 (powers of rectangular bishop graphs). Exact integers only.

Builds the bishop graph B_{p,q} from legal diagonal moves (p rows, q columns), computes
all graph distances by breadth-first search, and for every board 2 <= p <= 9,
p <= q <= 25 and every power 2 <= t <= 8 asserts:
  * the reach formula of Lemma 8 for every unordered pair of squares;
  * every checkerboard class inside a block of w = (t-1)(p-1)+2 consecutive columns
    is a clique of B^t (this gives alpha <= 2 ceil(q/w) and chi >= ceil(p min(q,w)/2));
  * the reflected-copy colouring with ceil(p min(q,w)/2) colours is proper in B^t;
  * the 2 ceil(q/w) squares in rows 0, 1 of the first column of every block are
    pairwise at distance > t.
For t = 2 it also checks the odd-independence and strong-odd-colouring conditions
directly in B. These are finite checks; the theorem is proved in the paper.
"""

from collections import Counter, deque
from itertools import combinations, product


def neighbors(board, source):
    x, y = source
    for dx, dy in product((-1, 1), repeat=2):
        a, b = x + dx, y + dy
        while (a, b) in board:
            yield a, b
            a += dx
            b += dy


def distances(graph, source):
    seen = {source: 0}
    queue = deque([source])
    while queue:
        cell = queue.popleft()
        for other in graph[cell]:
            if other not in seen:
                seen[other] = seen[cell] + 1
                queue.append(other)
    return seen


def check(rows, columns):
    board = set(product(range(columns), range(rows)))
    graph = {cell: tuple(neighbors(board, cell)) for cell in board}
    reach = {cell: distances(graph, cell) for cell in board}
    checked_pairs = 0
    for power in range(2, 9):
        span = rows - 1
        width = (power - 1) * span + 2
        blocks = (columns + width - 1) // width
        labels = {}
        counts = Counter()
        for x, y in product(range(min(columns, width)), range(rows)):
            parity = (x + y) % 2
            labels[x, y] = counts[parity]
            counts[parity] += 1

        coloring = {}
        packing = set()
        for x, y in board:
            block, offset = divmod(x, width)
            row = span - y if power % 2 == 0 and block % 2 else y
            coloring[x, y] = labels[offset, row]
            if offset == 0 and row < 2:
                packing.add((x, y))
        assert len(set(coloring.values())) == (rows * min(columns, width) + 1) // 2
        assert len(packing) == 2 * blocks

        for u, v in combinations(board, 2):
            h = abs(u[0] - v[0])
            extra = abs(u[1] + v[1] - span) if power % 2 == 0 else abs(u[1] - v[1])
            same_parity = (sum(u) - sum(v)) % 2 == 0
            conflict = reach[u].get(v, power + 1) <= power
            assert conflict == (same_parity and h <= (power - 1) * span + extra)
            if conflict:
                assert coloring[u] != coloring[v]
                assert u not in packing or v not in packing
            if same_parity and u[0] // width == v[0] // width:
                assert conflict
            checked_pairs += 1
        if power == 2:
            for u in board:
                adjacent = set(graph[u]).intersection(packing)
                assert not adjacent if u in packing else len(adjacent) <= 1
                neighbor_colors = Counter(coloring[v] for v in graph[u])
                assert coloring[u] not in neighbor_colors
                assert all(n % 2 for n in neighbor_colors.values())
    return checked_pairs


if __name__ == "__main__":
    boards = [(p, q) for p in range(2, 10) for q in range(p, 26)]
    total = sum(check(p, q) for p, q in boards)
    print(f"{len(boards)} boards, powers 2 through 8, {total:,} pair-power checks")
