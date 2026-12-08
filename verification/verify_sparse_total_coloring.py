"""Finite checks for Total coloring with prescribed edge colors on sparse graphs.

Run with Python 3.8 or later on macOS or Linux, with assertions enabled.
Counting and graph tests are exact. Interval enclosures use decimal endpoints.
Independent-set trials use fixed seeds to make the finite examples reproducible.
"""

import itertools
import math
import os
import random
import resource
import sys
import time
from collections import Counter, deque
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as F
from functools import lru_cache


# Decimal.exp is correctly rounded to nearest; widen by one representable
# neighbor on each side. The elementary arithmetic instead uses directed modes.
DOWN = Context(prec=78, rounding=ROUND_FLOOR)
UP = Context(prec=78, rounding=ROUND_CEILING)
NEAR = Context(prec=78, rounding=ROUND_HALF_EVEN)


class Interval:
    """Closed decimal interval with outward-rounded arithmetic."""

    def __init__(self, low, high=None):
        self.lo = Decimal(low)
        self.hi = self.lo if high is None else Decimal(high)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = box(other)
        return Interval(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + -box(other)

    def __rsub__(self, other):
        return box(other) + -self

    def __mul__(self, other):
        other = box(other)
        pairs = list(itertools.product((self.lo, self.hi), (other.lo, other.hi)))
        return Interval(
            min(DOWN.multiply(a, b) for a, b in pairs),
            max(UP.multiply(a, b) for a, b in pairs),
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        assert other.lo > 0
        return self * Interval(DOWN.divide(1, other.hi), UP.divide(1, other.lo))

    def exp(self):
        return Interval(
            NEAR.next_minus(NEAR.exp(self.lo)), NEAR.next_plus(NEAR.exp(self.hi))
        )


def box(value):
    return value if isinstance(value, Interval) else Interval(value)


def constants():
    a, s, r, eps = F(105, 1000), F(265, 1000), F(95, 100), F(1, 1000)

    def budget(x, y, z):
        return x + z + (1 - z) * 4 * y + F(1, 4)

    cost = budget(a / r, a, s)
    assert cost == F(177503, 190000) and 1 - cost == F(12497, 190000)
    floor = r - eps
    robust = budget((a + eps) / floor, a + eps / floor, s + eps / floor)
    assert 4 * (a + eps / floor) < 1
    assert robust == F(8457555237, 9006010000) < F(94, 100)
    inv_e = box(-1).exp()
    assert (3 * inv_e - 1 + box(".0001")).hi < Decimal(".105")
    assert (1 - 2 * inv_e).hi < Decimal(".265")
    assert (box(-256) / 21).exp().hi < Decimal(".0001")
    # The ideal unweighted extension cost exceeds one even at reserve fraction one.
    # D + S = 1/e, so squaring the remaining positive terms suffices.
    rejection = 3 * inv_e - 1
    deficit = 1 - inv_e
    assert (4 * rejection - deficit * deficit).lo > 0
    tau, h = 2048, 32
    assert (box(1) / 4).exp().hi < 2 and (box(1) / 2).exp().hi < 2
    assert F(7, 8) - F(2, h) == F(13, 16)
    assert F(1, 2) * F(3, 4) * F(13, 16) > F(1, 4) and F(tau, 8) == 256
    m = 17
    p = F(1, m)

    def rejection_given_competitors(j):
        return F(max(0, j - 1), j + 1)

    loss = sum(
        math.comb(m - 1, j)
        * p**j
        * (1 - p) ** (m - 1 - j)
        * rejection_given_competitors(j)
        for j in range(m)
    )
    p0, p1 = (1 - p) ** m, (1 - p) ** (m - 1)
    assert loss == -1 + 2 * p0 + p1 and loss < a and 1 - p0 - p1 < s
    print("Reserve slack", 1 - cost, "| adjusted cost", robust)


def lll_margins():
    # A witness for the two layout/concentration estimates, independent of
    # how large b must be for the one-site theorem. Here log(q) < 20000.
    q = 1 << 20000
    lo, hi = 1 << 996, 1 << 1000
    n = q // 20
    assert hi**20 >= n and (2 * (lo + 1)) ** 20 <= n
    assert lo >= 170 * 15 * 20000 and lo >= (5 * 15 * 20000) ** 2
    assert (3528 * hi**3) ** 2 <= q and lo >= (3 * 32) ** 2
    # Each of the three terms <= q^-15, with at most 10q groups.
    assert 2 * 3 * 30 * (q**6 + 1) < q**14
    radius = 4 * 1436 + 4
    assert 2 * q > 25000**2 * hi**5 * (2 * radius + 9) * 20000**3
    assert 2 * 24 < q**3
    delta = F(2, 5)
    assert F(7, 40) - delta / 16 > 0 and F(1, 2) + F(1, 4) + F(1, 5) + delta / 8 == 1
    print("Local lemma margins at q = 2^20000")


def nibble_rounds(finite):
    # For x=1/(2Kt), log(1-pi)=-x*h, h=log(1+x)/x in [1-x/2,1].
    # Using this enclosure avoids cancellation even at degree exp(600).
    ratio = box(21)
    threshold = Decimal(".00001")
    delta = box(1) / 360000 if finite else box(0)
    palette = box(600).exp() / 21 if finite else None
    cutoff = box(300).exp() if finite else None
    drift, shrink = box(1), box(1)
    previous = None
    for i in range(1, 2001):
        if finite:
            degree = ratio * palette
            assert degree.lo > cutoff.hi
            x = box(1) / (32 * degree)
            assert x.hi < 1
            correction = Interval((1 - x / 2).lo, 1)
        else:
            correction = box(1)
        beta = (-correction / 16).exp()
        shrink = shrink * (1 - delta / 8)
        g = 1 - drift / 2
        assert g.lo > 0
        alpha = (-(g * shrink * beta * correction) / (32 * ratio)).exp()
        if alpha.hi < threshold:
            assert previous is not None and previous.lo > threshold
            if finite:
                # The last trial uses the preceding target. Its update reaches
                # the cutoff in this finite example.
                assert (ratio * alpha * palette * beta).hi < cutoff.lo
            return i, alpha
        assert alpha.lo > threshold, "the enclosure did not separate the threshold"
        previous = alpha
        ratio = ratio * alpha
        if finite:
            palette = palette * beta
        drift = drift * (1 + delta)
    raise AssertionError("prefix longer than the checked range")


def parameters():
    j, a = nibble_rounds(False)
    i, _ = nibble_rounds(True)
    assert (j, i) == (1436, 1440)
    assert Decimal("1.9806e-8") < a.lo <= a.hi < Decimal("1.9807e-8")
    print("Sampler crossings:", j, "(limit),", i, "(log b = 600)")
    print("Final limiting survival in (1.9806e-8, 1.9807e-8)")


def stars(n, edges):
    """Index each incident edge by its seed color, checking simplicity and properness."""
    rows = [{} for _ in range(n)]
    seen = set()
    for u, v, c in edges:
        e = tuple(sorted((u, v)))
        assert 0 <= u < n and 0 <= v < n and u != v and e not in seen
        assert c not in rows[u] and c not in rows[v]
        seen.add(e)
        rows[u][c] = v
        rows[v][c] = u
    return rows


def adjacency(rows):
    return [set(row.values()) for row in rows]


def ball(g, root, radius):
    dist = {root: 0}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        if dist[v] == radius:
            continue
        for w in g[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return set(dist)


def triangle_free(g):
    return all(g[u].isdisjoint(g[v]) for u, row in enumerate(g) for v in row)


def conflicts(n, edges, f):
    """Return incoming counts, destinations and the undirected blank graph."""
    incoming = [0] * n
    out = [None] * n
    blank = [set() for _ in range(n)]
    for u, v, c in edges:
        assert f[u] != f[v]
        if c == f[v]:
            u, v = v, u
        if c == f[u]:
            assert out[u] is None
            out[u] = v
            incoming[v] += 1
            blank[u].add(v)
            blank[v].add(u)
    return incoming, out, blank


def verify_total(n, edges, f, palette_size):
    rows = stars(n, edges)
    assert all(
        0 <= f[v] < palette_size and f[v] not in row for v, row in enumerate(rows)
    )
    assert all(f[u] != f[v] and 0 <= c < palette_size for u, v, c in edges)


def complete_blanks(n, edges, f, q, globally_omitted_zero=False):
    """Color each blank pseudoforest, reusing zero when it is absent from the seed."""
    inc, out, blank = conflicts(n, edges, f)
    assert max(inc, default=0) <= 2
    if globally_omitted_zero:
        assert all(c != 0 for _, _, c in edges)
    fresh = [q, q + 1, 0 if globally_omitted_zero else q + 2]
    remaining = {v for v in range(n) if blank[v]}
    used = [set() for _ in range(n)]
    color = {}

    def put(v, w, c):
        assert c not in used[v] | used[w] | {f[v], f[w]}
        used[v].add(c)
        used[w].add(c)
        color[tuple(sorted((v, w)))] = c

    while remaining:
        component = ball(blank, min(remaining), n)
        remaining -= component
        roots = [v for v in component if out[v] is None]
        if roots:
            assert len(roots) == 1
        else:
            walk, pos = [], {}
            v = min(component)
            while v not in pos:
                pos[v] = len(walk)
                walk.append(v)
                v = out[v]
            roots = walk[pos[v] :]
            for i, w in enumerate(roots):
                c = fresh[2] if len(roots) % 2 and i == len(roots) - 1 else fresh[i % 2]
                put(w, out[w], c)
        seen = set(roots)
        queue = deque(roots)
        while queue:
            v = queue.popleft()
            for w in sorted(blank[v] - seen):
                c = next(c for c in fresh if c not in used[v] | {f[v], f[w]})
                put(v, w, c)
                seen.add(w)
                queue.append(w)
        assert seen == component
    result = [(u, v, color.get(tuple(sorted((u, v))), c)) for u, v, c in edges]
    assert all(
        (z == c) == (c not in (f[u], f[v]))
        for (u, v, c), (_, _, z) in zip(edges, result)
    )
    verify_total(n, result, f, q + (2 if globally_omitted_zero else 3))
    return result


def two_color_residual(n, edges, f, q):
    _, _, blank = conflicts(n, edges, f)
    assert all(len(row) <= 2 for row in blank)
    finished = [(u, v, c) for u, v, c in edges if c not in (f[u], f[v])]
    seen = set()
    starts = sorted(range(n), key=lambda v: len(blank[v]))
    for start in starts:
        if start in seen or not blank[start]:
            continue
        prev, v = None, start
        index = 0
        while True:
            seen.add(v)
            candidates = blank[v] - {prev}
            if not candidates:
                break
            w = min(candidates)
            finished.append((v, w, q + index % 2))
            index += 1
            if w == start:
                assert index % 2 == 0
                break
            assert w not in seen
            prev, v = v, w
    assert len(finished) == len(edges)
    verify_total(n, finished, f, q + 2)


def double(n, edges, d):
    rows = stars(n, edges)
    added = [
        (v, v + n, next(c for c in range(d + 1) if c not in row))
        for v, row in enumerate(rows)
        if len(row) < d
    ]
    return 2 * n, edges + [(u + n, v + n, c) for u, v, c in edges] + added


def regularization():
    # Original zero-colored endpoint sends across a newly added zero-edge.
    path = [(0, 1, 1), (1, 2, 2), (2, 3, 1)]
    n, edges = double(4, path, 2)
    rows = stars(n, edges)
    assert all(len(r) == 2 for r in rows) and triangle_free(adjacency(rows))
    assert rows[0][0] == 4 and edges[:3] == path
    count = lost_send = 0
    for f in itertools.product(range(3), repeat=n):
        if any(f[u] == f[v] for u, v, _ in edges):
            continue
        inc, out, _ = conflicts(n, edges, f)
        sub, subout, _ = conflicts(4, path, f[:4])
        assert all(a <= b for a, b in zip(sub, inc))
        if f[0] == 0 and out[0] == 4:
            assert subout[0] is None
            lost_send += 1
        complete_blanks(4, path, f[:4], 3, True)
        count += 1
    assert lost_send and count
    star = [(0, 1, 1), (0, 2, 2)]
    result = complete_blanks(3, star, (0, 1, 2), 3, True)
    assert {c for _, _, c in result} == {3, 4}
    # An odd blank cycle with an attached edge, and a saturated zero sink.
    cycle = [(i, (i + 1) % 5, i + 1) for i in range(5)] + [(5, 0, 6)]
    star = [(6, 6 + c, c) for c in range(1, 7)]
    f = [1, 2, 3, 4, 5, 6, 0, 1, 2, 1, 1, 1, 1]
    complete_blanks(len(f), cycle + star, f, 7, True)
    complete_blanks(len(f), cycle + star, f, 7)
    # Multiple doublings with a preexisting triangle; counts survive exactly.
    n, edges = 5, [(0, 1, 1), (1, 2, 2), (0, 2, 3), (0, 3, 2)]
    while True:
        rows = stars(n, edges)
        if min(map(len, rows)) == 3:
            break
        g = adjacency(rows)
        triangles = [sum(len(g[v] & g[u]) for u in g[v]) // 2 for v in range(n)]
        n, edges = double(n, edges, 3)
        g = adjacency(stars(n, edges))
        assert [
            sum(len(g[v] & g[u]) for u in g[v]) // 2 for v in range(n)
        ] == triangles * 2
    print("Regularization:", count, "colorings,", lost_send, "restricted zero sends")


def class_two_lift(q):
    assert q % 2 == 1
    edges = [
        (3 * i + a, 3 * j + (a + 1) % 3, ((i + j) * ((q + 1) // 2)) % q)
        for i in range(q)
        for j in range(i + 1, q)
        for a in range(3)
    ]
    n = 3 * q
    f = [v // 3 for v in range(n)]
    rows = stars(n, edges)
    assert all(set(range(q)) - set(row) == {f[v]} for v, row in enumerate(rows))
    g = adjacency(rows)
    assert triangle_free(g) and len(ball(g, 0, n)) == n
    assert len(edges) > (q - 1) * (n // 2)
    assert not any(conflicts(n, edges, f)[0])
    verify_total(n, edges, f, q)
    return n, edges, f


def release_two(q):
    n, seed, _ = class_two_lift(q)
    shared = {0, 1, q, q + 1}
    # Split one independent layer to realize four actual vertex names.
    f = [
        (q + 1 if v // 3 % 2 else 0) if v % 3 == 0 else (1 if v % 3 == 1 else q)
        for v in range(n)
    ]
    assert set(f) == shared
    todo = [set() for _ in range(n)]
    result = []
    for u, v, c in seed:
        if c >= 2:
            result.append((u, v, c))
        else:
            todo[u].add(v)
            todo[v].add(u)
    order = sorted(range(n), key=lambda v: len(todo[v]))
    for root in order:
        edges = []
        v = root
        while todo[v]:
            w = min(todo[v])
            todo[v].remove(w)
            todo[w].remove(v)
            edges.append((v, w))
            v = w
        if not edges:
            continue
        lists = [shared - {f[u], f[w]} for u, w in edges]
        cycle = v == root
        first = None
        if cycle:
            assert len(edges) % 2 == 0
            boundary = next(
                (i for i, names in enumerate(lists) if names != lists[i - 1]), None
            )
            if boundary is not None:
                first = min(lists[boundary] - lists[boundary - 1])
                edges = edges[boundary:] + edges[:boundary]
                lists = lists[boundary:] + lists[:boundary]
        prev = None
        for i, ((u, w), names) in enumerate(zip(edges, lists)):
            label = first if i == 0 and first is not None else min(names - {prev})
            result.append((u, w, label))
            prev = label
    assert len(result) == len(seed)
    verify_total(n, result, f, q + 2)


def tripartite_cover(t):
    # K6 has five round-robin matchings. Removing one makes three independent pairs.
    factors = [
        [(5, k)] + [((k + i) % 5, (k - i) % 5) for i in (1, 2)] for k in range(5)
    ]
    bag = {v: j for j, pair in enumerate(factors[0]) for v in pair}
    edges = [
        (a * t + x, b * t + (x + s) % t, 1 + (k - 1) * t + s)
        for k in range(1, 5)
        for a, b in factors[k]
        for s in range(t)
        for x in range(t)
    ]
    f = [bag[v // t] for v in range(6 * t)]
    rows = stars(6 * t, edges)
    assert all(len(row) == 4 * t for row in rows)
    g = adjacency(rows)
    assert not triangle_free(g)
    assert all(
        f[u] != f[v] for u, v, _ in edges
    )  # Three independent bags certify K4-freeness.
    complete_blanks(6 * t, edges, f, 4 * t + 1, True)


def trial_locality():
    # Same tape, different graph boundaries; also couple every color permutation.
    length, rounds, palette_size = 48, 3, 4
    g = [set() for _ in range(2 * length)]
    for v in range(2 * length):
        side, i = divmod(v, length)
        g[v] = {
            (1 - side) * length + i,
            side * length + (i + 1) % length,
            side * length + (i - 1) % length,
        }
    assert triangle_free(g)
    rng = random.Random(20261209)
    scale = 2**40
    tape = {
        (i, v, c): tuple(rng.randrange(scale) for _ in range(3))
        for i in range(rounds)
        for v in range(len(g))
        for c in range(palette_size)
    }

    def run(vertices, perm):
        palettes = {v: set(perm) for v in vertices}
        colors = {}
        inverse = {b: a for a, b in enumerate(perm)}
        t = [3, 1, 1, 1]
        for i in range(rounds):
            prob = F(1, 5)
            beta = (1 - prob) ** (2 * t[i])
            marks, keeps = {}, {}
            for v, names in palettes.items():
                marks[v], keeps[v] = set(), set()
                for c in names:
                    a, b, _ = tape[i, v, inverse[c]]
                    cd = sum(c in palettes[w] for w in g[v] if w in palettes)
                    rc = beta / (1 - prob) ** cd
                    if a < scale * prob:
                        marks[v].add(c)
                    if rc <= 1 and b < scale * rc:
                        keeps[v].add(c)
            prov = {
                v: names - set().union(*(marks.get(w, set()) for w in g[v]))
                for v, names in keeps.items()
            }
            live = set(palettes)
            for v in palettes:
                good = marks[v] & prov[v]
                if good:
                    colors[v] = min(good, key=lambda c: tape[i, v, inverse[c]][2])
                    live.remove(v)
            palettes = {
                v: {
                    c
                    for c in prov[v]
                    if sum(c in prov[w] for w in g[v] & live) <= 2 * t[i + 1]
                }
                for v in live
            }
        assert all(colors[u] != colors[v] for u in colors for v in g[u] if v in colors)
        return colors

    identity = tuple(range(palette_size))
    all_vertices = set(range(len(g)))
    full = run(all_vertices, identity)
    assert 0 < len(full) < len(g)
    for v in (0, 1, 12, 36, 48, 60):
        local = ball(g, v, 4 * rounds + 4)
        assert local != all_vertices and run(local, identity).get(v) == full.get(v)
    for perm in itertools.permutations(identity):
        assert run(all_vertices, perm) == {v: perm[c] for v, c in full.items()}
    print("Local trials: 6 balls, 24 color permutations")


def layout_and_erasure():
    """Enumerate the bin colorings of a fixed seed on K_{4,4}."""
    edges = [(x, 4 + y, (x + y) % 4) for x in range(4) for y in range(4)]
    rows = stars(8, edges)
    g = adjacency(rows)
    bins = ({0, 1}, {2, 3})
    # At head 4 the four aligned neighbors occupy two double bins.
    owner = (0, 0, 1, 1, 0, 1, 0, 1)
    sites = [
        tuple(v for v in range(8) if owner[v] == bin_index) for bin_index in range(2)
    ]
    configurations = []
    for bin_index, group in enumerate(sites):
        opts = [
            dict(zip(group, t))
            for t in itertools.product(
                [-1] + sorted(bins[bin_index]), repeat=len(group)
            )
        ]
        opts = [
            x
            for x in opts
            if all(x[u] < 0 or x[u] != x[v] for u in group for v in g[u] & set(group))
        ]
        configs = len(opts)
        for v in group:
            for name in bins[bin_index]:
                assert 2 * sum(x[v] == name for x in opts) <= configs
        for v, w in itertools.permutations(group, 2):
            for a, b in itertools.permutations(bins[bin_index], 2):
                assert 2 * sum(x[v] == a and x[w] == b for x in opts) <= configs
        configurations.append(opts)
    accessible = [
        {rows[v][c] for v in sites[bin_index] for c in bins[bin_index]}
        for bin_index in range(2)
    ]
    anchors = [
        set(sites[bin_index])
        | {
            v
            for v in range(8)
            if any(rows[v][c] in accessible[bin_index] for c in bins[owner[v]])
        }
        for bin_index in range(2)
    ]

    def erase(x, y):
        values = dict(x)
        values.update(y)
        heads = [[] for _ in g]
        unfinished = {v for v, a in values.items() if a < 0}
        for v, a in values.items():
            if a >= 0:
                heads[rows[v][a]].append(v)
        for arrivals in heads:
            unfinished.update(sorted(arrivals)[2:])
        return (
            unfinished,
            {v for v, arrivals in enumerate(heads) if len(arrivals) >= 2},
            max(map(len, heads)),
        )

    blanks = [dict.fromkeys(group, -1) for group in sites]
    biggest = 0
    for x, y in itertools.product(*configurations):
        u, s, raw = erase(x, y)
        biggest = max(biggest, raw)
        for bin_index, (u0, s0, _) in enumerate(
            (erase(blanks[0], y), erase(x, blanks[1]))
        ):
            assert (u ^ u0) <= anchors[bin_index] and (s ^ s0) <= accessible[bin_index]
    assert biggest == 4
    print(
        "Erasure:",
        math.prod(map(len, configurations)),
        "bin pairs, maximum raw load",
        biggest,
    )


def reserve_counts():
    """Count valid assignments and one-site marginals on every induced subset."""
    m = 20
    edges = [
        (0, 1, 7),
        (2, 3, 7),
        (0, 4, 0),
        (1, 4, 1),
        (4, 6, 20),
        (4, 7, 21),
        (0, 5, 2),
        (1, 5, 3),
        (2, 5, 4),
    ]
    rows = stars(8, edges)
    u = set(range(4))
    old = {4: 22, 5: 22, 6: 20, 7: 21}
    sat = {4}
    g = adjacency(rows)
    proper_charge = F(max(len(g[v] & u) for v in u), m)
    send_charge = F(
        max(sum(c < m and w in u for c, w in row.items()) for row in rows), m
    )
    sat_charge = F(
        max(sum(c < m and w in sat for c, w in rows[v].items()) for v in u), m
    )
    assert send_charge == F(3, 20) and sat_charge > 0 and proper_charge > 0
    assert proper_charge + sat_charge + (1 - sat_charge) * 4 * send_charge + F(1, 4) < 1
    counts = {}
    worst_ratio = F(m)
    for size in range(5):
        for x in itertools.combinations(sorted(u), size):
            vertex_pairs = [
                (i, j) for i, v in enumerate(x) for j in range(i) if x[j] in g[v]
            ]
            marginals = [Counter() for _ in x]
            total = 0
            for values in itertools.product(range(m), repeat=size):
                if any(values[i] == values[j] for i, j in vertex_pairs):
                    continue
                heads = [rows[v][c] for v, c in zip(x, values) if c in rows[v]]
                if sat.intersection(heads) or len(heads) != len(set(heads)):
                    continue
                total += 1
                for table, c in zip(marginals, values):
                    table[c] += 1
                if size == 4 and total == 1:
                    f = dict(zip(x, values))
                    f.update(old)
                    assert max(conflicts(8, edges, f)[0]) <= 2
            key = frozenset(x)
            counts[key] = total
            for v, table in zip(x, marginals):
                smaller = counts[key - {v}]
                assert max(table.values()) <= smaller and total * 4 >= m * smaller
                assert m * max(table.values()) <= 4 * total
                worst_ratio = min(worst_ratio, F(total, smaller))
    print("Reserve: 16 subsets and all marginals, minimum ratio", worst_ratio)


def modifier_moments(g, weights, mass_bound, target, clique):
    """Exact E[D_u] and E[D_u D_v] via the set of sampled centers.

    The lemma permits sorting sampled centers before forming their groups.
    Duplicates then have empty groups. The k indexed group probabilities
    stay 1/(2k), including dummy/empty groups.
    """
    n = len(g)
    assert sum(weights) <= mass_bound

    @lru_cache(None)
    def visit(vertices, c, t):
        allowed = set(vertices)
        if t == 2 or all(not (g[v] & allowed) for v in vertices):
            assert all(not (g[v] & allowed) for v in vertices)
            return {v: F(1) for v in vertices}, {
                (u, v): F(1) for u in vertices for v in vertices
            }
        samples = max(1, -((-4 * mass_bound) // c))
        probs = [(1 << v, weights[v] / mass_bound) for v in vertices if weights[v]]
        probs.append((0, 1 - sum(p for _, p in probs)))
        masks = {0: F(1)}
        for _ in range(samples):
            new = Counter()
            for mask, prob in masks.items():
                for bit, p in probs:
                    if p:
                        new[mask | bit] += prob * p
            masks = new
        assert sum(masks.values()) == 1
        means, pairs = Counter(), Counter()
        for mask, prob in masks.items():
            free = allowed.copy()
            groups = []
            for v in vertices:
                if mask & (1 << v):
                    group = g[v] & free
                    if group:
                        groups.append(tuple(sorted(group)))
                        free -= group
            for v in free:
                means[v] += prob
                for u in free:
                    pairs[u, v] += prob * 2
            for group in groups:
                cm, cp = visit(group, c / (4 * samples), t - 1)
                for v, avg in cm.items():
                    means[v] += prob * avg
                for pair, avg in cp.items():
                    pairs[pair] += prob * 2 * samples * avg
        assert all(means[v] == 1 for v in vertices)
        assert all(
            sum(weights[u] * pairs[u, v] for u in g[v] & allowed) <= c for v in vertices
        )
        return means, pairs

    means, pairs = visit(tuple(range(n)), target, clique)
    return means, {(u, v): pairs.get((u, v), F(0)) for u in range(n) for v in range(n)}


def modifier_checks():
    def graph(n, joins):
        g = [set() for _ in range(n)]
        for u, v in joins:
            g[u].add(v)
            g[v].add(u)
        return g

    examples = [
        (graph(5, [(v, (v + 1) % 5) for v in range(5)]), (F(1, 5),) * 5, 3),
        (
            graph(4, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]),
            (F(1, 3), F(1, 4), F(1, 6), F(0)),
            4,
        ),
    ]
    for g, weights, t in examples:
        means, pairs = modifier_moments(g, weights, F(1), F(1, 2), t)
        assert all(x == 1 for x in means.values())
        assert all(
            sum(weights[u] * pairs[u, v] for u in g[v]) <= F(1, 2)
            for v in range(len(g))
        )
    # Compute the exact raw pair expectations in a single round on K_{2,2,2}.
    # Its adjacent vertices have two common sending neighbors.
    g = [{w for w in range(6) if w // 2 != v // 2} for v in range(6)]
    weights = tuple(F(i, 40) for i in (2, 3, 5, 7, 4, 6))
    c, theta = F(1, 2), F(1, 10000)
    moments = {}
    for w in range(6):
        nbrs = sorted(g[w])
        sub = [{j for j, v in enumerate(nbrs) if v in g[u]} for u in nbrs]
        _, pairs = modifier_moments(sub, tuple(weights[u] for u in nbrs), F(1), c, 3)
        moments[w] = {(nbrs[i], nbrs[j]): val for (i, j), val in pairs.items()}
    for v in range(6):
        initial = weights[v] * sum(weights[u] for u in g[v])
        expected = F(0)
        for u in g[v]:
            factor = F(1)
            x = F(0)
            for w in g[u] & g[v]:
                both = 2 * moments[w][u, v]
                factor *= 1 + theta * weights[w] * (both - 1)
                x += theta * weights[w] * both
            assert x <= 1 and factor <= 1 + 2 * x
            expected += weights[u] * weights[v] * factor
        assert expected <= (1 + 4 * c * theta) * initial
    print("Modifiers: 2 recursion depths, 6 vertex energy bounds on K_{2,2,2}")


def private_set_trials():
    # Exercise the entire update on a triangle-containing graph at small
    # parameters. The manuscript proves the marginal bound with asymptotic parameters.
    g = [{w for w in range(12) if w // 4 != v // 4} for v in range(12)]
    cap, h, c, theta = 8, F(4), F(1), F(1, 2)
    k = int(4 * h / c)

    def bernoulli(rng, p):
        assert 0 <= p <= 1
        return rng.randrange(p.denominator) < p.numerator

    def draw_group(w, weights, rng):
        # Every covered group in the K_{4,4} neighborhood has no edges.
        nbrs = sorted(g[w])
        assert sum(weights[u] for u in nbrs) <= h
        samples = []
        for _ in range(k):
            # All weights in this finite example are multiples of 1/cap.
            ticket = rng.randrange(int(h * cap))
            center = None
            for u in nbrs:
                count = weights[u] * cap
                assert count.denominator == 1
                ticket -= int(count)
                if ticket < 0:
                    center = u
                    break
            samples.append(center)
        idx = -1 if rng.randrange(2) else rng.randrange(k)
        group_of = dict.fromkeys(nbrs, -1)
        for j, center in enumerate(samples):
            if center is not None:
                for u in g[center] & g[w]:
                    if group_of[u] == -1:
                        group_of[u] = j
        return {
            u: (2 if idx == -1 else 2 * k) if idx == group_of[u] else 0 for u in nbrs
        }

    clipped = 0
    sets = []
    for name in range(12):
        weights = [F(1, cap) for _ in g]
        chosen = set()
        for i in range(28):
            send, marked, heads = {}, set(), set()
            for w, nbrs in enumerate(g):
                rng = random.Random((name * 28 + i) * len(g) + w)
                if sum(weights[u] for u in nbrs) > h or not bernoulli(
                    rng, theta * weights[w]
                ):
                    continue
                marked.add(w)
                if rng.randrange(2):
                    heads.add(w)
                    send[w] = dict.fromkeys(nbrs, 0)
                else:
                    send[w] = {u: 2 * x for u, x in draw_group(w, weights, rng).items()}
            chosen |= {w for w in heads if not (g[w] & marked)}
            new = weights.copy()
            for v in range(len(g)):
                for w in g[v] & marked:
                    new[v] *= send[w][v]
                if cap * new[v] > 8:
                    new[v] = F(0)
                    clipped += 1
            weights = new
            assert all(chosen.isdisjoint(g[v]) for v in chosen)
            assert all(weights[u] == 0 for v in chosen for u in g[v])
        sets.append(chosen)
    labels = []
    for v in range(len(g)):
        options = [i for i, chosen in enumerate(sets) if v in chosen]
        tie_break = random.Random(20261209 + v)
        labels.append(tie_break.choice(options) if options else None)
    assert any(v is not None for v in labels) and clipped
    assert all(
        labels[u] is None or labels[u] != labels[v] for v in range(len(g)) for u in g[v]
    )
    # Entropy additivity is exact in base two on this dyadic, mean-one law.
    law = {0: F(3, 32), 1: F(7, 8), 4: F(1, 32)}

    def y_log2_y(y):
        return y * (y.bit_length() - 1) if y else 0

    product = Counter()
    for x, px in law.items():
        for y, py in law.items():
            product[x * y] += px * py
    assert (
        sum(x * p for x, p in product.items())
        == sum(x * p for x, p in law.items())
        == 1
    )
    assert sum(y_log2_y(x) * p for x, p in product.items()) == 2 * sum(
        y_log2_y(x) * p for x, p in law.items()
    )
    lost = sum(x * p for x, p in product.items() if x > 8)
    assert (
        lost == F(1, 64)
        and sum(x * p for x, p in product.items() if x <= 8) == 1 - lost
    )
    print("Independent sets: 12 trials, threshold deletion, entropy identity")


def unmatched_cycle():
    d = 11
    f = list(range(5))
    seed = [(i, (i + 1) % 5, i) for i in range(5)]
    holes = [{(i - 1) % 5, 5 + i} for i in range(5)]

    def add(label):
        f.append(label)
        return len(f) - 1

    for i in range(5):
        for b in sorted(set(range(d + 1)) - holes[i] - {i}):
            t = add(11 if b == 10 else 10)
            seed.append((i, t, b))
            for c in sorted(holes[i]):
                seed.append((t, add(b), c))
    n = len(f)
    assert triangle_free(adjacency(stars(n, seed)))
    inc, _, _ = conflicts(n, seed, f)
    assert inc[:5] == [1] * 5 and sum(inc) == 5
    kept = [(u, v, c) for u, v, c in seed if c not in (f[u], f[v])]
    rows = stars(n, kept)

    def permitted(row, v):
        return set(range(d + 1)) - set(row) - {f[v]}

    assert all(permitted(rows[i], i) == holes[i] for i in range(5))
    legal = 0
    for a, b in itertools.combinations(range(d + 1), 2):
        seen = set()
        for start in range(n):
            if start in seen or (a not in rows[start] and b not in rows[start]):
                continue
            comp = {start}
            queue = [start]
            for v in queue:
                for c in (a, b):
                    w = rows[v].get(c)
                    if w is not None and w not in comp:
                        comp.add(w)
                        queue.append(w)
            seen |= comp
            changed = {}
            for v in comp:
                colors = set(rows[v])
                if (a in colors) != (b in colors):
                    colors ^= {a, b}
                changed[v] = colors
            if any(f[v] in colors for v, colors in changed.items()):
                continue
            legal += 1
            assert all(
                permitted(changed.get(i, rows[i]), i) == holes[i] for i in range(5)
            )
    t = rows[0][6]
    after = [(u, v, c) for u, v, c in kept if (u, v, c) != (0, t, 6)]
    after.append((0, 1, 6))
    path = [1, 2, 3, 4, 0, t]
    after.extend((u, v, d + 1 + i % 2) for i, (u, v) in enumerate(zip(path, path[1:])))
    assert len(seed) == len(after)
    verify_total(n, after, f, d + 3)
    print("Odd cycle:", legal, "legal maximal switches, 1 transfer to a path")


def pristine_tree(d, budget):
    sides = [set(range((d + 1) // 2)), set(range((d + 1) // 2, d + 1))]
    depth = 2 * budget + 3
    edges, labels, levels = [], [], []
    # The direction at the child is relative to its parent.
    todo = [(None, None, "neutral", 0)]
    for parent, name, role, level in todo:
        v = len(labels)
        own, opposite = sides[level % 2], sides[1 - level % 2]
        fv = name if role == "out" else min(opposite - {name})
        assert fv in opposite
        labels.append(fv)
        levels.append(level)
        if parent is not None:
            edges.append((parent, v, name))
        if level == depth:
            continue
        missing = min(own - {name})
        colors = sorted(set(range(d + 1)) - {missing, name})
        needed = 2 if parent is None else int(role != "in")
        arrivals = set(sorted(own.intersection(colors))[:needed])
        assert len(arrivals) == needed
        for c in colors:
            child_role = "in" if c == fv else "out" if c in arrivals else "neutral"
            todo.append((v, c, child_role, level + 1))
    n = len(labels)
    inc, out, blanks = conflicts(n, edges, labels)
    assert max(inc) == 2 and inc[0] == 2
    kept = [(u, v, c) for u, v, c in edges if c not in (labels[u], labels[v])]
    rows = stars(n, kept)
    for v, level in enumerate(levels):
        if level == depth:
            continue
        permitted = set(range(d + 1)) - set(rows[v]) - {labels[v]}
        assert permitted <= sides[level % 2]
        assert out[v] is not None and len(blanks[v]) == 2 + (v == 0)
    # Exhaust every ordinary first kick affecting the overloaded head.
    transfers = 0
    root_holes = set(range(d + 1)) - set(rows[0]) - {labels[0]}
    for u in blanks[0]:
        if out[u] != 0:
            continue
        for c in root_holes - {labels[u]}:
            w = rows[u].get(c)
            assert w is not None and w != 0 and len(blanks[w]) == 2
            transfers += 1
    assert transfers > 0
    print("Fixed-label tree:", n, "vertices,", transfers, "root transfers")
    if (d, budget) == (5, 2):
        full = stars(n, edges)
        g = adjacency(full)
        # At each change of vertex color fill the old outgoing edge and erase the new
        # outgoing edge, if present. Recomputing from the same seed is exact.
        for v, new, old_head, new_head, max_degree in [
            (1, 0, 0, 6, 3),
            (6, 1, 27, None, 2),
        ]:
            assert full[v][labels[v]] == old_head and full[v].get(new) == new_head
            assert all(labels[u] != new for u in g[v])
            labels[v] = new
            _, _, after = conflicts(n, edges, labels)
            assert max(map(len, after)) == max_degree
        two_color_residual(n, edges, labels, d + 1)
        print("Tree completion: 2 vertex changes and 2 fresh colors")


def one_class_modules(d):
    """Join one obstruction per candidate color and check their protected edges."""
    palette = set(range(d + 3))
    fresh = set(range(5, d + 3))
    connector, excess = 5, d + 3
    edges = []
    vertex_labels = []
    connectors, protected = [], []
    for c in sorted(palette):
        base = len(vertex_labels)

        def vid(copy, side, x):
            return base + (2 * copy + side) * d + x

        vertex_labels.extend(
            side for copy in range(2) for side in range(2) for _ in range(d)
        )
        alpha = sorted({2, 3, 4} - {c})[:2]
        delta = sorted(fresh - {c, connector})[:2]
        retained = [palette - {0, 1, alpha[i], delta[i]} for i in range(2)]
        common = retained[0] & retained[1]
        special = c in common
        assert special == (c not in (0, 1))
        names = []
        for i in range(2):
            rank = sorted(common - {c}) + sorted(retained[i] - common)
            if special:
                rank.append(c)
            rank.append(excess)
            assert len(rank) == d
            names.append(rank)
        witness, splice = [], None
        for i in range(2):
            for j, color in enumerate(names[i]):
                cross = color == excess or (special and color == c)
                for x in range(d):
                    u = vid(i, 0, x)
                    v = vid(1 - i if cross else i, 1, (x + j) % d)
                    edge = (u, v, color)
                    if i == 0 and x == 0 and cross:
                        witness.append(edge)
                    if i == 0 and x == d - 1 and color == connector:
                        assert splice is None
                        splice = edge
                    else:
                        edges.append(edge)
        assert splice and len(witness) == 1 + special
        connectors.append(splice)
        protected.append(witness)
    for i, (u, _, color) in enumerate(connectors):
        edges.append((u, connectors[(i + 1) % len(connectors)][1], color))
    n = len(vertex_labels)
    verify_total(n, edges, vertex_labels, d + 4)
    rows = stars(n, edges)
    g = adjacency(rows)
    assert len(ball(g, 0, n)) == n and all(len(row) == d for row in rows)
    assert all(vertex_labels[u] != vertex_labels[v] for u, v, _ in edges)
    assert all(len(set(row) & {2, 3, 4}) == 2 for row in rows)
    for c, witness in enumerate(protected):
        for u, v, a in witness:
            assert rows[u][a] == v

            def holes(w):
                retained = set(rows[w]) - {excess, c}
                return palette - retained - {vertex_labels[w]}

            intersection = holes(u) & holes(v)
            assert intersection == ({c} if c >= 2 else set())
        assert len({u for u, _, _ in witness}) == 1
    print(f"One-class release: {n} vertices, degree {d}, {len(palette)} candidates")


def independent_cover(t):
    assert t >= 3 and t % 2 == 1
    n, d = 5 * t, 2 * t
    g = [{w for w in range(n) if (w // t - v // t) % 5 in (1, 4)} for v in range(n)]
    assert triangle_free(g) and all(len(row) == d for row in g)
    size = (t - 1) // 2
    matching = [(0, t), (2 * t, 3 * t)]
    for i in range(5):
        matching.extend(
            (i * t + 1 + j, ((i + 1) % 5) * t + 1 + size + j) for j in range(size)
        )
    used = {v for edge in matching for v in edge}
    assert len(used) == 2 * len(matching) == n - 1
    assert all(v in g[u] for u, v in matching)
    assert len(matching) > 2 * t
    independent_bags = [
        sum(bits)
        for bits in itertools.product(range(2), repeat=5)
        if all(not (bits[i] and bits[(i + 1) % 5]) for i in range(5))
    ]
    assert max(independent_bags) * t == 2 * t
    assert n % 2 == 1 and n * d // 2 > d * (n // 2)
    print(
        "Matching cover:", len(matching), "disjoint edges, independence number", 2 * t
    )


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that every assertion is checked.")
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    if sys.platform.startswith("linux"):
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        limits = [1500000000] + [x for x in (soft, hard) if x != resource.RLIM_INFINITY]
        resource.setrlimit(resource.RLIMIT_AS, (min(limits), hard))
    start = time.monotonic()
    constants()
    lll_margins()
    parameters()
    regularization()
    for q in (5, 9, 21):
        release_two(q)
    for t in (1, 3, 7):
        tripartite_cover(t)
    print("Total colorings: 3 Class 2 lifts, 3 K4-free tripartite covers")
    trial_locality()
    layout_and_erasure()
    reserve_counts()
    modifier_checks()
    private_set_trials()
    unmatched_cycle()
    pristine_tree(5, 2)
    for d in (8, 11):
        one_class_modules(d)
    independent_cover(5)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_bytes = rss if sys.platform == "darwin" else rss * 1024
    assert peak_bytes < 1500000000
    print(
        "PASS | %.2f s | %.1f MiB peak RSS | OMP_NUM_THREADS=%s"
        % (time.monotonic() - start, peak_bytes / 2**20, os.environ["OMP_NUM_THREADS"])
    )


if __name__ == "__main__":
    main()
