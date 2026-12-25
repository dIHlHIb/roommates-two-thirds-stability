"""Construct a roommates matching with at most floor(2n/3) beneficiaries.

Rows are dictionaries mapping acceptable partners to integer ranks, smaller
is better. Equal numbers are ties. Use symmetric acceptability, no self loops.
The optional trace is a list of events for the tests. No dependencies.
"""


def construct(rows, trace=None, audit=False):
    n = len(rows)
    if n == 1:
        if trace is not None:
            trace.append(('certificate', ()))
        return [None]
    people = range(n)
    assert all(i != j and j in people and i in rows[j]
               for i in people for j in rows[i])
    lists = [sorted((j for j in people if i != j),
                    key=lambda j: (j not in rows[i], rows[i].get(j, 0), j))
             for i in people]
    rank = [{y: k for k, y in enumerate(order)} for order in lists]
    # In a star, a leaf applies to its centre. A free person is in neither set.
    stars = {}
    at = {}

    def log(*record):
        if trace is not None:
            trace.append(record)

    def audit_state():
        assert not set(at).intersection(stars)
        assert all(1 <= len(star) <= 2 for star in stars.values())
        assert sorted(x for group in stars.values() for x in group) == sorted(at)
        assert all(x in stars[c] for x, c in at.items())
        for a, c in at.items():
            for b in lists[a][:rank[a][c]]:
                assert b in stars and all(rank[b][u] < rank[b][a] for u in stars[b])

    def free_people():
        return [i for i in people if i not in stars and i not in at]

    def accept(c, x):
        stars.setdefault(c, set()).add(x)
        at[x] = c

    # With the set of centres fixed, a leaf or free applicant can move
    # only up to (and excluding) their first noncentre.
    for turn in range(n + 1):
        if audit:
            audit_state()
        assert len(at) + len(stars) >= turn
        r = len(stars)
        if 3*r >= n:
            break
        free = free_people()
        worst = {c: max(rank[c][a] for a in group) for c, group in stars.items()}
        first = {x: next(y for y in lists[x] if y not in stars)
                 for x in people if x not in stars}
        def willing(x, c):
            return rank[x][c] < rank[x][at.get(x, first[x])]
        # Grow singletons, or replace the worse of two leaves. Each
        # replacement improves a centre and keeps the centre set fixed.
        waiting = list(free)
        choices = {x: iter(lists[x]) for x in first}
        while waiting:
            x = waiting.pop()
            c = next(j for j in choices[x] if j == first[x] or rank[j][x] < worst[j])
            if c == first[x]:
                continue
            if len(stars[c]) == 2:
                lost = max(stars[c], key=rank[c].get)
                stars[c].remove(lost)
                del at[lost]
                waiting.append(lost)
                log('replace', x, c, lost)
            else:
                log('join', x, c)
            accept(c, x)
            worst[c] = max(rank[c][a] for a in stars[c])
        if audit:
            audit_state()
        free = free_people()
        fans = {}
        for x in free:
            fans.setdefault(first[x], []).append(x)
        y = next((z for z in fans if z not in at or len(stars[at[z]]) >= 2), None)
        if y is not None:
            x = fans[y][0]
            if y in at:
                log('split', x, y)
                stars[at.pop(y)].remove(y)
            else:
                log('pair', x, y)
            accept(y, x)
            continue

        y = next(z for z in fans if len(fans[z]) >= 2)
        hole = at.pop(y)
        log('promote', y, hole, tuple(fans[y]))
        stars[hole].remove(y)
        # y stays out during repairs. With a fixed set of centres the
        # willingness of everyone else can only decrease.
        applicants = set(first) - {y}
        scan = {c: iter(lists[c]) for c in stars}
        while True:
            x = next((a for a in scan[hole] if a in applicants and willing(a, hole)), None)
            if x is None:
                log('retire', hole)
                del stars[hole]
                break
            old = at.get(x)
            accept(hole, x)
            if old is None:
                log('absorb', x, hole)
                break
            log('move', x, old, hole)
            stars[old].remove(x)
            if stars[old]:
                log('shrink', old)
                break
            hole = old
        for x in fans[y][:2]:
            if x not in at:
                accept(y, x)
        assert y in stars
    assert len(stars)*3 >= n
    if audit:
        audit_state()
    selected = {c: min(group, key=rank[c].get) for c, group in stars.items()}
    log('certificate', tuple(selected.items()))
    partner = [None]*n
    for c, a in selected.items():
        if a in rows[c]:
            partner[c], partner[a] = a, c
    return partner
