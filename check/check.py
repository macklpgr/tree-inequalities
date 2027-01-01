"""Exact finite checks for Linear inequalities in tree densities.

Run with Python 3.9 or later. No third-party packages are needed.
These tests do not prove the uniform stability or computability statements.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def check_order():
    """One signed output with three primary variables and three companions."""
    primary = (121, 132, 246)
    factors = (10**6, 10**7, 10**8)
    entries = primary + tuple(p*x+1 for x, p in zip(primary, factors))

    def residual(a):
        return ((a[2]-a[1]-a[0]+7)**2
                + sum((a[i+3]-p*a[i]-1)**2 for i, p in enumerate(factors)))

    solutions = [a for a in permutations(entries) if residual(a) == 0]
    assert solutions == [entries]
    print("Companions: 1 valid ordering among 720 permutations.")


def branches(edges, least=2):
    """Non-leaf branch sizes, with any unused edges given to root leaves."""
    yield ()
    for size in range(least, edges+1):
        for tail in branches(edges-size, size):
            yield (size,) + tail


def tree(shape, edges):
    """A parent array in which the parent always precedes its children."""
    parents = []
    for size in shape:
        first = len(parents)+1
        parents.append(0)
        parents.extend([first]*(size-1))
    return tuple(parents + [0]*(edges-len(parents)))


def count(parents, adj):
    """Count homomorphisms by eliminating children, without degree ratios."""
    ways = [[1]*len(adj) for _ in range(len(parents)+1)]
    for child in range(len(parents), 0, -1):
        row = ways[parents[child-1]]
        for x, neighbours in enumerate(adj):
            row[x] *= sum(ways[child][y] for y in neighbours)
    return sum(ways[0])


def check_moments():
    edges = 6
    patterns = [(shape, tree(shape, edges)) for shape in branches(edges)]
    hosts = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            hosts += 1
            adj = [[] for _ in range(n)]
            for bit, (x, y) in enumerate(pairs):
                if mask >> bit & 1:
                    adj[x].append(y)
                    adj[y].append(x)
            degrees = list(map(len, adj))
            totals = [0]*len(patterns)
            for x, dx in enumerate(degrees):
                if not dx:
                    continue
                ratios = [Q(degrees[y], dx) for y in adj[x]]
                moments = {j: sum(t**j for t in ratios)/dx for j in range(1, edges)}
                for i, (shape, _) in enumerate(patterns):
                    # Multiply the density formula by n^(edges+1).
                    totals[i] += dx**edges * prod(moments[b-1] for b in shape)
            for total, (_, parents) in zip(totals, patterns):
                assert total == count(parents, adj), (n, mask, parents)
    print(f"Moment expansion: {len(patterns)} rooted branch lists, "
          f"{hosts} labelled hosts, {len(patterns)*hosts} identities.")


def slots(k):
    """For u=1/(10 k^2) the square root in the quartet is 1/(100 k)."""
    u = Q(1, 10*k*k)
    return (4+u, Q(1, 20)-u, Q(1, 40)+Q(1, 100*k), Q(1, 40)-Q(1, 100*k))


def check_decoder():
    tests = 0
    center, shift = Q(81, 40), Q(-2)
    for s in range(1, 5):
        for ks in product((3, 4, 5, 6), repeat=s):
            values = [Q(1, 10*k*k) for k in ks]
            atoms = [t for k in ks for t in slots(k)]
            powers, elementary = [s], [1]
            for j in range(1, s+1):
                odd = sum((t-center)**(2*j+1) for t in atoms)
                coefficients = [2*comb(2*j+1, 2*i)*shift**(2*j+1-2*i)/1000**i
                                for i in range(j+1)]
                powers.append((odd-sum(a*b for a, b in zip(coefficients, powers)))
                              / coefficients[j])
                elementary.append(sum((-1)**(i-1)*elementary[j-i]*powers[i]
                                      for i in range(1, j+1))/j)
                assert elementary[j] == sum(prod(v) for v in combinations(values, j))
            tests += 1
    print(f"Odd-moment decoder: {tests} tuples including repeated slots.")


def phi(t):
    return (t-Q(7, 2))*(Q(11, 2)-t)


def q(a, t):
    return (5*a-1)*(t-4)-(1-4*a)


def check_walk():
    """Assemble a whole rational weighted example with two paths."""
    ks = (3, 4)
    # d, mass and p are indexed by vertex. Use sparse rows including loops.
    d, mass, p = [Q(1)], [Q(1)], [{}]

    def attach(x, t, forward, backward):
        y = len(d)
        d.append(d[x]*t)
        mass.append(mass[x]*d[x]*forward/(d[y]*backward))
        p[x][y] = forward
        p.append({x: backward})
        return y

    for k in ks:
        first, *small = slots(k)
        start = Q(1, 4*len(ks))
        for t in small:
            back = 1/(1/t-1)
            y = attach(0, t, start, back)
            p[y][y] = 1-back
        x, prob = 0, start
        for n in range(10*k*k, 0, -1):
            ratio = 4+Q(1, n)
            assert x != 0 or ratio == first
            if n == 1:
                attach(x, ratio, prob, Q(1))
            else:
                a, t = 1/ratio, 4+Q(1, n-1)
                back = phi(t)/(phi(t)-phi(a))
                x = attach(x, ratio, prob, back)
                prob = 1-back

    total = sum(mass)
    mass = [v/total for v in mass]
    scale = min(mass[y]/(d[x]*prob)
                for x, row in enumerate(p) for y, prob in row.items())
    d = [scale*v for v in d]
    kernel = [{y: d[x]*v/mass[y] for y, v in row.items()} for x, row in enumerate(p)]
    steps = ends = others = arrivals = 0
    for x, row in enumerate(kernel):
        assert all(0 < w <= 1 and kernel[y][x] == w for y, w in row.items())
        assert sum(mass[y]*w for y, w in row.items()) == d[x]
        law = [(d[y]/d[x], mass[y]*w/d[x]) for y, w in row.items()]
        assert sum(v for _, v in law) == 1
        for y in row:
            t = d[y]/d[x]
            assert mass[y]*d[y]**6*p[y][x] == t**5*mass[x]*d[x]**6*p[x][y]
            arrivals += 1
        if x == 0:
            assert sorted(t for t, _ in law) == sorted(t for k in ks for t in slots(k))
            assert all(v == Q(1, 8) for _, v in law)
            assert len(set(t for t, _ in law)) >= 3
            continue
        assert len(law) <= 2
        if x in row:
            others += 1
            m1 = sum(t*v for t, v in law)
            m2 = sum(t*t*v for t, v in law)
            assert m1 == 2
            assert all((a-1)*(a-m2+m1) == 0 for a, _ in law)
        elif len(row) == 1:
            ends += 1
            assert law == [(Q(1, 5), Q(1))]
        else:
            steps += 1
            assert sum(phi(t)*v for t, v in law) == 0
            for a, _ in law:
                assert all((t-a)*q(a, t)*q(t, a) == 0 for t, _ in law)
            a, t = sorted(v for v, _ in law)
            assert q(a, t) == 0 and 1/(1/a-4)-1/(t-4) == 1
    print(f"Weighted example: {len(p)} vertices, {steps} steps, {ends} terminals, "
          f"{others} looped vertices, {arrivals} directed reversal checks.")


def check_lift():
    """Compare an explicit simple bipartite host with its weighted model."""
    qden = 3
    sizes = (3, 6, 9)
    m = sum(sizes)
    weights = ((2, 1, 0), (1, 3, 2), (0, 2, 1))
    side = [(i, k % qden) for i, n in enumerate(sizes) for k in range(n)]
    adj = [[] for _ in range(2*m)]
    for x, (i, a) in enumerate(side):
        for y, (j, b) in enumerate(side, start=m):
            if (b-a) % qden < weights[i][j]:
                adj[x].append(y)
                adj[y].append(x)
    tests = 0
    for edges in range(7):
        for parents in product(*(range(i) for i in range(1, edges+1))):
            # Type recurrence scaled by m per vertex and qden per edge.
            rows = [list(sizes) for _ in range(edges+1)]
            for child in range(edges, 0, -1):
                for x in range(len(sizes)):
                    rows[parents[child-1]][x] *= sum(w*z for w, z in
                                                     zip(weights[x], rows[child]))
            assert count(parents, adj)*qden**edges == 2*sum(rows[0])
            tests += 1
    print(f"Bipartite lift: {2*m} vertices, {tests} increasing tree encodings.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    check_order()
    check_moments()
    check_decoder()
    check_walk()
    check_lift()
