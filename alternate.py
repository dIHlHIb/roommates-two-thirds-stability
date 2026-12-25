"""Second implementation. Recompute all choices and take a different order.

Use strict, complete lists. No preference pointers or queues. Verify the
temporary invariant by testing all ordered pairs at each change of roles.
This is a proof audit, not the cubic implementation.
"""
from collections import Counter
from random import Random


def recompute(order, rng, counts, initial=None):
    n = len(order)
    population = set(range(n))
    rank = [[line.index(y) if y != x else n for y in range(n)]
            for x, line in enumerate(order)]

    def prefers(x, y, z):
        return rank[x][y] < rank[x][z]

    # Store the temporary assignment in the direction leaf -> centre.
    a = dict(initial or {})
    def sound():
        assert set(a).isdisjoint(a.values())
        assert all(v <= 2 for v in Counter(a.values()).values())
        for x,y in a.items():
            for b in population:
                if prefers(x,b,y):
                    group = [i for i in a if a[i] == b]
                    assert group and all(prefers(b,i,x) for i in group)
    def pick(s):
        return rng.choice(sorted(s))

    while 3*len(set(a.values())) < n:
        sound()
        centers = set(a.values())
        old = len(centers) + len(a)
        people = population - centers
        fallback = {i: min(people, key=rank[i].__getitem__) for i in people}
        while True:
            proposals = {}
            for x in people - a.keys():
                choices = {c for c in centers if prefers(x,c,fallback[x]) and
                           any(a[z] == c and prefers(c,x,z) for z in a)}
                if choices:
                    proposals[x] = min(choices, key=rank[x].__getitem__)
            if not proposals:
                break
            x = pick(proposals)
            b = proposals[x]
            a[x] = b
            team = [z for z in a if a[z] == b]
            if len(team) == 3:
                del a[max(team, key=rank[b].__getitem__)]
            sound()
        dest = {x:fallback[x] for x in people - a.keys()}
        light = [x for x,y in dest.items() if y not in a or
                 list(a.values()).count(a[y]) > 1]
        if light:
            x = pick(light)
            y = dest[x]
            a.pop(y, None)
            a[x] = y
        else:
            y = pick([j for j,k in Counter(dest.values()).items() if k >= 2])
            pair = rng.sample(sorted(x for x in dest if dest[x] == y), 2)
            del a[y]
            seen = []
            while centers - set(a.values()):
                b, = centers - set(a.values())
                if b in seen:
                    counts['revisit'] += 1
                seen.append(b)
                contenders = [x for x in people - {y}
                              if prefers(x,b,a.get(x,fallback[x]))]
                if not contenders:
                    break
                best = min(contenders,key=rank[b].__getitem__)
                a[best] = b
            counts['repairs'] += 1
            counts['longest'] = max(counts['longest'], len(seen))
            for x in pair:
                if x not in a:
                    a[x] = y
        sound()
        assert len(a)+len(set(a.values())) > old
    mate = [None]*n
    for c in set(a.values()):
        # Keep the less preferred of two, also allowed by the invariant.
        x = max((z for z in a if a[z] == c), key=rank[c].__getitem__)
        mate[x],mate[c] = c,x
    return mate


def audit():
    from exact import exact
    rng = Random(100351)
    counts = Counter()
    for n in (4, 7, 8, 10, 11, 12, 13, 16):
        for k in range(90):
            order = [sorted((j for j in range(n) if j != i),
                            key=lambda j: j*(k%6) + rng.randrange(1,11))
                     for i in range(n)]
            rows = [{v:r for r,v in enumerate(p)} for p in order]
            m = recompute(order, rng, counts)
            assert exact(rows,m) <= (2*n)//3
            counts['runs'] += 1
    print('independent construction',sorted(counts.items()))
    # A legal intermediate state, supplied directly. Centres 0,1,2 have
    # leaves 3,4,5 respectively. Every free applicant points to 3.
    # After removing 3 the vacancy visits 0,1,2,0.
    prefixes = [[3,4],[4,5],[5,4],[0],[2,0,1],[1,2],[3],[3],[3],[3]]
    order = [p+[j for j in range(10) if j != i and j not in p]
             for i,p in enumerate(prefixes)]
    special = Counter()
    m = recompute(order,rng,special,{3:0,4:1,5:2})
    rows = [{v:r for r,v in enumerate(p)} for p in order]
    assert exact(rows,m) <= 6
    assert special['revisit'] and special['longest'] >= 4
    print('seeded vacancy test',sorted(special.items()))


if __name__ == '__main__':
    audit()
