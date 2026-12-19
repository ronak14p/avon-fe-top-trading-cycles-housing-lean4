"""Finite cross-checks using explicit orders, permutations and coalition trades."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def ranks(order):
    return tuple(order.index(i) + 1 for i in range(len(order)))


def ttc(p):
    # Remove ALL directed cycles together, by pruning vertices of indegree zero.
    active = set(range(len(p)))
    out = [-1] * len(p)
    while active:
        point = {i: next(h for h in p[i] if h in active) for i in active}
        live = active
        while (image := {point[i] for i in live}) != live:
            live = image
        assert live
        for i in live:
            out[i] = point[i]
        active -= live
    return tuple(out)


def sd(p, order):
    out = [-1] * len(p)
    taken = set()
    for i in order:
        for h in p[i]:
            if h not in taken:
                out[i] = h
                taken.add(h)
                break
    return tuple(out)


def bound(n, d):
    return sum(range(n - d + 1, n)) - 1


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def trades(n):
    for mask in range(1, 1 << n):
        s = tuple(i for i in range(n) if mask >> i & 1)
        for y in permutations(s):
            yield s, tuple(zip(s, y))


def blockers(r, x, catalog):
    result = set()
    for s, trade in catalog:
        strict = False
        for i, j in trade:
            if r[i][j] > r[i][x[i]]:
                break
            strict |= j != x[i]
        else:
            if strict:
                result.add(s)
    return result


def exhaustive(n):
    agents = tuple(range(n))
    orders = tuple(permutations(agents))
    rank = {o: ranks(o) for o in orders}
    catalog = tuple(trades(n))
    # For every order and assigned house, a bitset of weakly better allocations.
    masks = {(i, o, h): sum(1 << k for k, z in enumerate(orders)
                             if rank[o][z[i]] <= rank[o][h])
             for i in agents for o in orders for h in agents}
    menu = [{} for _ in agents]
    gaps, ratios, count, deviations, pairs = {}, {}, 0, 0, 0
    max_smallest = max_largest = 0
    borda = [Fraction(1), Fraction(1)]
    for p in product(orders, repeat=n):
        count += 1
        r = tuple(rank[o] for o in p)
        x = ttc(p)
        assert tuple(sorted(x)) == agents
        for i in agents:
            key = p[:i] + p[i+1:]
            menu[i].setdefault(key, []).append(x[i])
        efficient = set()
        for k, y in enumerate(orders):
            better = (1 << len(orders)) - 1
            for i in agents:
                better &= masks[i, p[i], y[i]]
            if better == 1 << k:
                efficient.add(y)
        outcomes = {sd(p, order) for order in orders}
        assert efficient == outcomes and x in outcomes
        assert all(r[i][x[i]] <= r[i][i] for i in agents)
        assert not blockers(r, x, catalog)
        cx = sum(r[i][x[i]] for i in agents)
        for y in outcomes - {x}:
            pairs += 1
            if all(r[i][y[i]] <= r[i][i] for i in agents):
                deviations += 1
                sizes = [len(s) for s in blockers(r, y, catalog)]
                assert sizes and min(sizes) >= 2 and max(sizes) < n
                max_smallest = max(max_smallest, min(sizes))
                max_largest = max(max_largest, max(sizes))
            d = distance(x, y)
            cy = sum(r[i][y[i]] for i in agents)
            wx, wy = n*(n+1) - cx, n*(n+1) - cy
            assert 2*min(wx, wy) >= n*(n+1)
            for idx, (big, small) in enumerate(((wx, wy), (wy, wx))):
                if big*borda[idx].denominator > small*borda[idx].numerator:
                    borda[idx] = Fraction(big, small)
            for name, u, v in (("TTC", cx, cy), ("SD", cy, cx)):
                key = name, d
                gaps[key] = max(gaps.get(key, -n*n), u-v)
                if key not in ratios or u*ratios[key].denominator > v*ratios[key].numerator:
                    ratios[key] = Fraction(u, v)
    assert count == factorial(n)**n
    for choices in menu:
        for vector in choices.values():
            assert len(vector) == len(orders)
            for o, got in zip(orders, vector):
                assert rank[o][got] == min(rank[o][h] for h in vector)
    assert max_smallest == max_largest == (n-1 if n >= 3 else 0)
    print(f"n={n} profiles={count} distinct_nonidentical_SD_outcomes_summed={pairs} "
          f"IR_PE_nonTTC={deviations} max_min_block={max_smallest} max_max_block={max_largest}")
    for d in range(2, n+1):
        g = bound(n, d)
        ratio = 1 + Fraction(g, n+1)
        for name in ("TTC", "SD"):
            assert gaps[name, d] == g and ratios[name, d] == ratio
        print(f"  d={d} both directions gap={g} ratio={ratio}")
    if n >= 2:
        assert borda == [Fraction(2*(n-1), n)] * 2
        print(f"  maximum positive Borda ratio both ways={borda[0]}")
    return count


def first(order, *prefix):
    return prefix + tuple(j for j in order if j not in prefix)


def rank_example(n, d):
    b = d-1
    a = tuple(range(n))
    bad = (0,) + a[d:] + a[1:d]
    good = a[1:] + (0,)
    z = (b,) + a[:b] + a[d:]
    p = (first(bad, 0, b),) + tuple(first(bad, z[i]) for i in a[1:])
    assert sd(p, bad) == a and sd(p, good) == z
    for initial, order, sign in ((a, good, 1), (z, bad, -1)):
        owner = {h: i for i, h in enumerate(initial)}
        q = tuple(tuple(owner[j] for j in row) for row in p)
        x, y = ttc(q), sd(q, order)
        assert x == a and distance(x, y) == d
        cx, cy = (sum(q[i].index(h)+1 for i, h in enumerate(v)) for v in (x, y))
        assert cx-cy == sign*bound(n, d)
        wx, wy = n*(n+1) - cx, n*(n+1) - cy
        assert abs(wx-wy) == bound(n, d)
        if d == n:
            assert Fraction(max(wx, wy), min(wx, wy)) == Fraction(2*(n-1), n)
            assert {q[-1].index(x[-1]), q[-1].index(y[-1])} == {0, n-1}
        assert Fraction(max(cx, cy), min(cx, cy)) == 1 + Fraction(bound(n, d), n+1)


def chain_example(n, k):
    a = tuple(range(n))
    p = (first(a, k-1, n-1),) + tuple(first(a, i-1, i) for i in a[1:])
    x = sd(p, a[1:] + (0,))
    assert x == (n-1,) + a[:-1] and x != ttc(p)
    r = tuple(map(ranks, p))
    assert all(r[i][x[i]] <= r[i][i] for i in a)
    if n <= 8:
        assert blockers(r, x, trades(n)) == {a[:k]}
    # Reachability in the weak-improvement graph, seeded at each strict edge.
    weak = [{j for j in a if r[i][j] <= r[i][x[i]]} for i in a]
    strict = [(i, j) for i in a for j in weak[i] if j != x[i]]
    assert strict == [(0, k-1)]
    path = [0, k-1]
    while path[-1]:
        options = weak[path[-1]]
        assert len(options) == 1 and len(path) <= n
        path.append(next(iter(options)))
    assert path == [0] + list(reversed(a[:k]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("Exact enumeration: strict orders, identity endowments, all priorities.")
    total = sum(map(exhaustive, range(1, 5)))
    print(f"{total} profiles passed feasibility, IR, PE, strict core, unilateral menus and SD checks.")
    print("Only IR and PE outcomes require block enumeration to certify core uniqueness.")
    for n in range(2, 65):
        for d in range(2, n+1):
            rank_example(n, d)
        if n >= 3:
            for k in range(2, n):
                chain_example(n, k)
    print("4032 directional witnesses passed for every 2 <= d <= n <= 64.")
    print("1953 chains passed for every 2 <= k < n <= 64. All coalition trades checked directly for n=3..8.")
    print("PASS")
