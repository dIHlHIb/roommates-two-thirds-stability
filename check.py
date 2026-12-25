"""Run the finite checks in one process with Python 3.9 or newer."""
from itertools import combinations, product
from collections import Counter
from random import Random
from construct import construct
from exact import arrangements, brute, exact, sharpness
from alternate import audit


def weak_lists(neighbors):
    d = len(neighbors)
    for ranks in product(range(d), repeat=d):
        if set(ranks) == set(range(len(set(ranks)))):
            yield dict(zip(neighbors, ranks))


def all_profiles(n):
    edges = list(combinations(range(n), 2))
    for present in product((False, True), repeat=len(edges)):
        graph = [[] for _ in range(n)]
        for (i, j), use in zip(edges, present):
            if use:
                graph[i].append(j)
                graph[j].append(i)
        yield from product(*(weak_lists(g) for g in graph))


def challenge(rows, events, small):
    n = len(rows)
    trace = []
    m = construct(rows, trace, audit=True)
    events.update(t[0] for t in trace)
    for i, p in enumerate(m):
        assert p is None or (p in rows[i] and p != i and m[p] == i)
    # Inspect the final certificate on the ORIGINAL lists, after projection.
    leaves = {a for c, a in trace[-1][1]}
    assert n == 1 or 3*len(leaves) >= n
    def improves(i, j):
        return int(m[i] is None or rows[i][j] < rows[i][m[i]])
    for i in range(n):
        for j in rows[i]:
            assert improves(i,j)+improves(j,i) <= (i not in leaves)+(j not in leaves)
    if small:
        best = exact(rows, m)
        assert best <= min(2*n//3, n-len(leaves))
        if n <= 7:
            assert brute(rows, m, arrangements(rows)) == best
    return len(trace)


def run():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    sharpness()
    events = Counter()
    for n in range(1,5):
        total = 0
        for rows in all_profiles(n):
            challenge(rows, events, True)
            total += 1
        print('all markets, ties and omissions included', n, total)
    rng = Random(91207)
    count = 0
    longest = 0
    for n in [5, 6, 7, 8, 9, 10, 11, 12, 18, 32, 67]:
        for trial in range(75):
            rows = [{} for _ in range(n)]
            for i,j in combinations(range(n), 2):
                if trial % 3 == 0 and rng.randrange(5) < 2:
                    continue
                for u,v in ((i,j), (j,i)):
                    if trial % 3 == 1:
                        rows[u][v] = 3*v + rng.randrange(9)
                    else:
                        rows[u][v] = rng.randrange(1+trial%11)
            longest = max(challenge(rows, events, n <= 12), longest)
            count += 1
    print('additional profiles, longest trace', count, longest)
    print('events', sorted(events.items()))
    assert all(events[t] > 0 for t in
               'pair replace join split promote retire absorb move shrink'.split())
    audit()
    print('All checks passed.')


if __name__ == '__main__':
    run()
