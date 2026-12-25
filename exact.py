"""Independent reference routines on the original weak, incomplete lists.

No role assignment, tie-breaking, completion or proposal algorithm. Null
partners are encoded by None. This file can be run on its own.
"""
from functools import lru_cache


def arrangements(rows):
    """Generate every partial matching exactly once, including the empty one."""
    mate = [None]*len(rows)

    def visit(left):
        if not left:
            yield tuple(mate)
            return
        i = min(left)
        rest = left - {i}
        yield from visit(rest)
        for j in sorted(rest.intersection(rows[i])):
            mate[i], mate[j] = j, i
            yield from visit(rest - {j})
            mate[i] = mate[j] = None
    return list(visit(set(range(len(rows)))))


def brute(rows, current, options):
    """Count people by directly comparing two assignments."""
    def wins(other):
        return sum(b is not None and (a is None or row[b] < row[a])
                   for row, a, b in zip(rows, current, other))
    return max(map(wins, options))


def exact(rows, current):
    """A separate subset recursion over edge weights, allowing all skips."""
    w = {}
    for i, row in enumerate(rows):
        for j in row:
            if current[i] is None or row[j] < row[current[i]]:
                key = tuple(sorted((i, j)))
                w[key] = w.get(key, 0) + 1

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        i = mask.bit_length()-1
        rest = mask ^ (1 << i)
        val = solve(rest)
        for j in rows[i]:
            if rest & (1 << j) and (j, i) in w:
                val = max(val, w[j, i] + solve(rest ^ (1 << j)))
        return val
    score = solve((1 << len(rows))-1)
    solve.cache_clear()
    return score


def cycles(lengths, complete):
    n = sum(lengths)
    rows = [{} for _ in range(n)]
    offset = 0
    for k in lengths:
        assert k in (1, 2, 3, 5)
        if k > 1:
            for x in range(k):
                i = x+offset
                rows[i][offset+(x+1)%k] = 0
                if k > 2:
                    rows[i][offset+(x-1)%k] = 1
        offset += k
    if complete:
        for i in range(n):
            for j in range(n):
                if i != j:
                    rows[i].setdefault(j, 2+j)
    return rows


def sharpness():
    counts = []
    for sizes in ([1], [2], [3], [3, 1], [5], [3, 3],
                  [3, 3, 1], [5, 3], [3, 3, 3]):
        n = sum(sizes)
        goal = 0 if n == 2 else (2*n)//3
        for full in (False, True):
            rows = cycles(sizes, full)
            options = arrangements(rows)
            scores = [exact(rows, m) for m in options]
            if n <= 6:
                assert scores == [brute(rows, m, options) for m in options]
            assert min(scores) == goal
            if full:
                counts.append((n, len(options), min(scores)))
    print('complete sharp examples (n, partial matchings, optimum)', counts)


if __name__ == '__main__':
    sharpness()
