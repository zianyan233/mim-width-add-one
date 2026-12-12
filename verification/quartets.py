"""Exact independent checks of cloud-majority projection and local gadgets.

The vector DP forgets the ports and rejects richly split quartets.
It is a test of the necessary condition on binary decomposition trees,
not an exponential full-width calculation on the complete large graph.
"""
import itertools as it
import json
from math import comb

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def quartet_list(n):
    return [(a,b,c,d) for a,*r in it.combinations(range(n),4)
            for b in r for c,d in [tuple(x for x in r if x != b)]]


def shown(s, qs):
    return sum(1 << i for i,(a,b,c,d) in enumerate(qs)
               if ((s >> a)&1) == ((s >> b)&1) != ((s >> c)&1) == ((s >> d)&1))


def shapes(n, qs):
    """Enumerate all attainable quartet display sets by ordinary splits.
    For orders, enumerate every permutation independently.
    """
    layers = [{0}]
    for s in range(1, 1 << n):
        f = shown(s, qs)
        answers = {f} if s.bit_count() == 1 else set()
        j = (s-1) & s
        while j:
            if j < (s ^ j):
                answers.update(f | a | b for a in layers[j] for b in layers[s ^ j])
            j = (j-1) & s
        layers.append(answers)
    line = set()
    for order in it.permutations(range(n)):
        s = f = 0
        for x in order:
            s |= 1 << x
            f |= shown(s, qs)
        line.add(f)
    assert all(p.bit_count() == comb(n,4) for p in layers[-1])
    assert line <= layers[-1]
    return layers[-1], line


def masks(n, qs, trees):
    """Use all inputs for n<=5. At n=6 use a deterministic test set
    including all complete tree systems and their one-quartet extensions.
    """
    if n <= 5:
        count = 1 << len(qs)
        full = (1 << count)-1
        absent = []
        for i in range(len(qs)):
            step = 1 << i
            absent.append(full // (1 + (1 << step)))
        return count, absent, full
    samples = {0, (1 << len(qs))-1}
    for i in range(len(qs)):
        samples.add(1 << i)
        samples.update(p | (1 << i) for p in trees)
        samples.update(p & ~(1 << i) for p in trees)
    tests = sorted(samples)
    return len(tests), [sum(1 << j for j,q in enumerate(tests) if not (q >> i)&1)
                        for i in range(len(qs))], (1 << len(tests))-1


def displayable(shapes_, full, absent):
    good = 0
    for p in shapes_:
        allowed = full
        for i,m in enumerate(absent):
            if not (p >> i)&1:
                allowed &= m
        good |= allowed
    return good


def projected(n, c):
    qs = quartet_list(n)
    trees, lines = shapes(n, qs)
    m = 4*c-3
    count, absent, full = masks(n, qs, trees)
    target = displayable(trees, full, absent)
    line_target = displayable(lines, full, absent)
    r = m+1
    place = tuple(r**i for i in reversed(range(n)))
    binary, prefix = [full], [full]
    states = it.product(range(r), repeat=n)
    next(states)
    trials = 0
    for idx,v in enumerate(states, 1):
        allowed = full
        # A split is rich when either orientation supplies c terminals
        # of one point on one side and c of the other on the other side.
        def cut(a,b):
            return (v[a] >= c and v[b] <= m-c) or (v[b] >= c and v[a] <= m-c)

        for j,(a,b,d,e) in enumerate(qs):
            if cut(a,b) and cut(d,e):
                allowed &= absent[j]
        small = 0
        for x,f in zip(v, place):
            if x:
                small |= prefix[idx-f]
        small &= allowed
        prefix.append(small)
        possible = small  # Singleton extensions are valid binary splits too.
        if possible != allowed:
            # Every nontrivial bipartition is represented by counts in the
            # left child. Distinct copies can always be relabelled locally.
            for parts in it.product(*(range(0,(x+1)*f,f) for x,f in zip(v,place))):
                a = sum(parts)
                if 2*a > idx:
                    break
                if a:
                    trials += 1
                    possible |= allowed & binary[a] & binary[idx-a]
                    if possible == allowed:
                        break
        binary.append(possible)
    assert len(binary) == r**n
    assert binary[-1] == target and prefix[-1] == line_target
    if n == 6:
        assert len(trees) == 105 and len(lines) == 90 and target != line_target
    return dict(n=n,c=c,systems=count,compatible=target.bit_count(),
                ordered=line_target.bit_count(),states=len(binary),splits=trials)


def induced_paths(c):
    """Check all c=2 gadget choices and every per-path endpoint orientation
    and port placement for c=2,3 on the resulting induced union of P4s.
    """
    m, w = 4*c-3, 2*c
    if c == 2:
        choices = list(it.combinations(range(m),c))
        seen = set()
        for selection in it.product(choices, repeat=4):
            terminals = tuple((role*m+i) for role,s in enumerate(selection) for i in s)
            assert len(set(terminals)) == 4*c
            seen.add(terminals)
        assert len(seen) == comb(m,c)**4
    adj = [0]*(4*w)
    for i in range(w):
        for j in range(4*i, 4*i+3):
            adj[j] |= 1 << (j+1)
            adj[j+1] |= 1 << j
    # A 4-bit pattern with first and last endpoints on opposite shores.
    patterns = [p for p in range(16) if (p ^ (p >> 3)) & 1]
    total = 0
    for assignment in it.product(patterns, repeat=w):
        used = 0
        for i,p in enumerate(assignment):
            changes = (p ^ (p >> 1)) & 7
            j = (changes & -changes).bit_length()-1
            assert 0 <= j <= 2
            x = 4*i+j
            assert adj[x] & (1 << (x+1))
            assert not ((adj[x] | adj[x+1]) & used)
            used |= 3 << x
        assert used.bit_count() == 2*w
        total += 1
    return dict(c=c,placements=total,all_choices_checked=len(seen) if c==2 else 0)


def prefix_stress(c):
    """Compute all crossing matchings up to c+1 by private-column tests
    on overlapping induced samples of four whole gadgets.  The order
    includes prefixes splitting an owner's arbitrarily ordered ports.
    """
    from operators import cut, rows
    m = 4*c-3
    choices = list(it.combinations(range(m),c))
    cases = cuts = maxval = 0
    for seed in range(32):
        n = 6*m
        owner = list(range(n))
        gadgets = {}
        ports = []
        pairs = []
        for j,q in enumerate([(0,1,2,5),(0,2,3,4),(1,3,4,5),(0,1,2,3)]):
            subset = [choices[(seed*(j+1)+3*i+j) % len(choices)] for i in range(4)]
            for side in range(2):
                for k in range(c):
                    a = len(owner)
                    for h in (side*2, side*2+1):
                        v = len(owner)
                        x = q[h]*m + subset[h][k]
                        owner.append(x)
                        pairs.append((x,v))
                        pairs.extend((p,v) for p in ports if gadgets[p] != j)
                        gadgets[v] = j
                        ports.append(v)
                    pairs.append((a,a+1))
        graph = rows(len(owner),pairs)
        order = sorted(range(len(graph)),key=lambda x:(owner[x],(x*(seed+7))%101,x))
        a = 0
        for x in order:
            a |= 1 << x
            value = cut(graph,a,c+1)
            assert value <= c
            maxval = max(maxval,value)
            cuts += 1
        cases += 1
    assert maxval == c
    return dict(c=c,cases=cases,cuts=cuts,maximum=maxval)


if __name__ == "__main__":
    print(json.dumps({
        "projection":[projected(n,c) for n,c in ((4,2),(4,3),(5,2),(6,2))],
        "ports":[induced_paths(c) for c in (2,3)],
        "prefix":[prefix_stress(c) for c in (2,3)]}, sort_keys=True, indent=2))
