"""Independent exact tests of both width increments, using only Python integers.

Graph vertices are numbered 0 .. n-1; rows are adjacency bitmasks.  No
degree, shadow, or projection lemma is used in the width oracle.
"""
import collections
import itertools
import json

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def rows(n, pairs):
    g = [0] * n
    for i, j in pairs:
        assert i != j
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def allgraphs(n):
    e = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(e)):
        yield rows(n, (e[i] for i in bits(mask)))


def cut(g, s, cap=None):
    """An induced matching of size j exists iff j crossing rows each
    have a column not present in the union of the other selected rows.
    Identical rows cannot coexist; same-shore edges are ignored.
    With cap return min(exact maximum, cap).
    """
    a = tuple({g[i] & ~s for i in bits(s)} - {0})
    for k in range(1, 1 + (len(a) if cap is None else min(cap, len(a)))):
        for r in itertools.combinations(a, k):
            seen = dup = 0
            for u in r:
                dup |= seen & u
                seen |= u
            if all(u & ~dup for u in r):
                break
        else:
            return k - 1
    return min(len(a), cap) if cap is not None else len(a)


def optimum(g):
    """Exhaustive subset DP for both input widths, returning witnesses."""
    t, l = [(0, ())], [(0, ())]
    for s in range(1, 1 << len(g)):
        u = cut(g, s)
        i = (s & -s).bit_length() - 1
        if s & (s - 1) == 0:
            t.append((u, i))
        else:
            j, best = (s-1) & s, len(g)+1
            while j:
                if j & (1 << i):
                    hi = max(t[j][0], t[s ^ j][0], u)
                    if hi < best:
                        best, tree = hi, (t[j][1], t[s ^ j][1])
                j = (j-1) & s
            t.append((best, tree))
        l.append(min((max(u,l[s ^ (1 << j)][0]),l[s ^ (1 << j)][1]+(j,)) for j in bits(s)))
    return t[-1], l[-1]


def cover(g):
    n = len(g)
    return tuple(m | (1 << (i+n)) for i,m in enumerate(g)) + tuple(
        (((1 << n)-1) << n) ^ (1 << (i+n)) ^ (1 << i) for i in range(n))


def combine(seq):
    acc, *rest = seq
    for e in rest:
        acc = (acc, e)
    return acc


def ordinary(g, witness):
    n, m = len(g), len(g)*7
    if not n:
        return rows(2, [(0,1)]), (0,1)
    b = rows(m, ((u,v) for u,v in itertools.combinations(range(m),2)
                 if (g[u//7] >> (v//7)) & 1))

    def expand(tree):
        if isinstance(tree, int):
            return combine((i,i+m) for i in range(tree*7, tree*7+7))
        return tuple(map(expand, tree))
    return cover(b), expand(witness)


def linear(g, witness):
    n, m = len(g), len(g)*3
    if not n:
        return rows(2, [(0,1)]), (0,1)
    b = tuple(mask << (j*n) for j in range(3) for mask in g)
    order = tuple(i for j in range(3) for x in witness for i in (j*n+x,j*n+x+m))
    return cover(b), order


def treevalue(g, tree, counts):
    def visit(node):
        if isinstance(node, int):
            s, cost = 1 << node, 0
        else:
            (a,i),(b,j) = map(visit,node)
            assert not a & b
            s, cost = a|b, max(i,j)
        counts["binary_cuts"] += 1
        return s, max(cost, cut(g,s))
    s,c = visit(tree)
    assert s == (1 << len(g))-1
    return c


def linevalue(g, order, counts):
    s = cost = 0
    assert sorted(order) == list(range(len(g)))
    for x in order:
        s |= 1 << x
        counts["linear_cuts"] += 1
        cost = max(cost, cut(g,s))
    return cost


def exact_line_rejection(g, cap, counts):
    """Exhaustive reachable prefixes at the next lower threshold."""
    full = (1 << len(g))-1
    queue = [0]
    seen = {0}
    for s in queue:
        assert s != full
        for i in bits(full ^ s):
            a = s | (1 << i)
            if a in seen:
                continue
            seen.add(a)
            if cut(g, a, cap+1) <= cap:
                queue.append(a)
    counts["line_dp_visited"] += len(seen)
    counts["line_dp_rejections"] += 1


def histograms(n):
    # t type-0 originals alone, s shadows alone, b intact pairs; all others absent.
    for t in range(n+1):
        for s in range(n-t+1):
            for b in range(n-t-s+1):
                yield (t,s,b)


def split_states(h):
    """All decompositions of h, up to simultaneous permutations of a
    cloud's clone-shadow pairs.  Each intact pair can go to either
    child intact or be split in one of two orientations.
    """
    t,s,b = h
    out = set()
    for a in range(t+1):
        for d in range(s+1):
            for i,j,k in histograms(b):
                rest = b-i-j-k
                out.add(((a+i,d+j,k),(t-a+j,s-d+i,rest)))
    return sorted(out)


def representative(h):
    t,s,b = h
    return (1 << (b+t))-1, ((1 << b)-1) | (((1 << s)-1) << (b+t))


def exact_two_clouds(g, cap, counts):
    """Exact binary width decision on the actual 28-vertex output,
    not on the original graph.  The 120 x 120 orbits suffice: applying
    the same clone-shadow permutation to any child tree changes no cuts.
    """
    assert len(g) == 28
    hist = list(histograms(7))
    split = {x:split_states(x) for x in hist}
    reps = {x:representative(x) for x in hist}

    def mask(x,y):
        a,b = reps[x]
        u,v = reps[y]
        return a | (u << 7) | (b << 14) | (v << 21)

    states = sorted(itertools.product(hist, repeat=2),
                    key=lambda p:mask(*p).bit_count())
    good = set()
    zero = (0,0,0)
    for x,y in states:
        s = mask(x,y)
        if not s or cut(g,s,cap+1) > cap:
            continue
        if s.bit_count()==1:
            good.add((x,y))
            continue
        for (a,b),(u,v) in itertools.product(split[x],split[y]):
            if (a,u) in good and (b,v) in good:
                assert (a,u) != (zero,zero) and (b,v) != (zero,zero)
                good.add((x,y))
                break
    counts["clone_orbits"] += len(states)
    counts["clone_feasible_clades"] += len(good)
    return ((0,0,7),(0,0,7)) in good


def cycle_lower(counts):
    """The first nontrivial cycle: exact linear-width rejection at 2
    on 30 vertices. Quotient by independent dihedral actions on each
    5-cycle and by permutation of the three copies.
    """
    base = rows(5, [(x, (x+1)%5) for x in range(5)])
    g,r = linear(base, tuple(range(5)))
    assert linevalue(g, r, counts) == 3
    rep = {}
    for s in range(1024):
        rep[s] = min(sum(1 << (5*(j//5)+(b+a*(j%5))%5) for j in bits(s))
                     for a in (-1,1) for b in range(5))
    steps = {s:{rep[s|(1<<i)] for i in bits(1023^s)} for s in set(rep.values())}
    queue = [(0,0,0)]
    seen = set(queue)
    for p in queue:
        assert p != (1023,)*3
        for j in range(3):
            for t in steps[p[j]]:
                q = tuple(sorted(p[:j]+(t,)+p[j+1:]))
                if q not in seen:
                    seen.add(q)
                    s = sum(((z & 31) | ((z >> 5) << 15)) << (5*h)
                            for h,z in enumerate(q))
                    if cut(g, s, 3) <= 2:
                        queue.append(q)
    counts["cycle30_tested_orbits"] = len(seen)
    counts["cycle30_reachable_orbits"] = len(queue)


def spider(counts):
    """One graph with ordinary and linear widths unequal."""
    g = rows(10,[(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(0,7),(7,8),(8,9)])
    (w,t), (l,r) = optimum(g)
    assert (w,l)==(1,2)
    a,b = ordinary(g,t)
    c,d = linear(g,r)
    assert treevalue(a,b,counts) == 2
    assert linevalue(c,d,counts) == 3
    counts["tree_with_different_widths"] = 1


def run():
    counts = collections.Counter()
    profile = collections.Counter()
    for n in range(6):
        for g in allgraphs(n):
            (w,t), (l,r) = optimum(g)
            profile[f"{w},{l}"] += 1
            a,b = ordinary(g,t)
            c,d = linear(g,r)
            assert treevalue(a,b,counts) == w+1
            assert linevalue(c,d,counts) == l+1
            if n <= 3:
                exact_line_rejection(c,l,counts)
            if n == 2:
                assert not exact_two_clouds(a,w,counts)
                assert exact_two_clouds(a,w+1,counts)
            counts["graph_pairs"] += 1
    assert counts["graph_pairs"] == 1100
    assert profile["2,2"] > 0
    cycle_lower(counts)
    spider(counts)
    return {"verified":dict(counts), "input_widths":dict(profile)}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
