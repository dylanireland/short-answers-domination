#!/usr/bin/env python3
"""second_check.py: a second check of the paper "Short answers to questions about domination in graphs and tournaments".

It shares no code with verify.py. Where verify.py searches, this program carries out the steps of the proofs on many graphs and
tournaments, also on larger ones, and uses other methods: colourings instead of packings, linear equations instead of a
search for functions, and a breadth-first search over sets of vertices for broadcasts.

    python3 second_check.py

needs Python 3.8 or later and no other packages, and takes less than a minute. The last line is CONFIRMED. If a check
fails, the program stops with an error."""
import json
import random
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

EXAMPLES = json.loads(Path(__file__).resolve().with_name('examples.json').read_text(encoding='utf-8'))
RANDOM = random.Random(20261224)


def need(ok, what):
    if not ok:
        print('ERROR:', what)
        sys.exit(1)


class Graph:
    """An undirected graph as a dictionary: vertex -> set of neighbours."""

    def __init__(self, vertices, edges):
        self.near = {v: set() for v in vertices}
        for a, b in edges:
            self.near[a].add(b)
            self.near[b].add(a)

    def ball(self, v):
        return self.near[v] | {v}

    def distances(self, v):
        d, row = {v: 0}, [v]
        for a in row:
            for b in self.near[a]:
                if b not in d:
                    d[b] = d[a] + 1
                    row.append(b)
        return d

    def dominated_by(self, D):
        return all(self.ball(v) & D for v in self.near)


def random_connected_graph(n, extra):
    edges = {(RANDOM.randrange(b), b) for b in range(1, n)}
    free = [e for e in combinations(range(n), 2) if e not in edges]
    return sorted(edges | set(RANDOM.sample(free, min(extra, len(free)))))


# ---- Section 2 ----

def multicolouring_exists(G, x, k):
    """k dominating sets that use every vertex v at most x[v] times are the same as sets of at most x[v] colours for the vertices
    such that every closed neighbourhood sees all k colours."""
    vertices = list(G.near)
    choices = [[set(c) for c in combinations(range(k), min(x[v], k))] for v in vertices]
    return any(all(len(set().union(*(col[i] for i, u in enumerate(vertices) if u in G.ball(v)))) == k for v in vertices)
               for col in product(*choices))


def section2():
    ex = EXAMPLES['unfolding']
    G = Graph(ex['vertices'], ex['edges'])
    need(all(sum(ex['x'][u] for u in G.ball(v)) >= ex['k'] for v in G.near), 'weights in the example with 6 vertices')
    need(not multicolouring_exists(G, ex['x'], ex['k']), 'the example with 6 vertices contains 3 dominating sets')
    C = Graph(range(5), [(0, 1), (1, 2), (2, 3), (3, 0)])
    need(not multicolouring_exists(C, {0: 1, 1: 1, 2: 1, 3: 1, 4: 3}, 3), 'the example with 5 vertices contains 3 dominating sets')
    pairs = list(combinations(range(5), 2))
    for choice in product((0, 1), repeat=10):                        # Theorem 2.1 for all graphs F with the vertices 0, ..., 4
        F = [e for e, c in zip(pairs, choice) if c]
        G = Graph(range(7), F + [(v, 5) for v in range(5)] + [(5, 6)])
        for r in range(1, 8):
            for C in combinations(range(7), r):
                C = set(C)
                least = min(len(G.ball(v) & C) for v in G.near)
                need(least <= 2, 'a 3-fold dominating set')
                if least == 2:
                    need({5, 6} <= C and G.dominated_by({5}) and G.dominated_by(C - {5}), 'the partition in the proof of Theorem 2.1')
    for m in range(1, 5):                                            # no connected example with 5 vertices: a 4-cycle and a vertex with m neighbours
        for near in combinations(range(4), m):
            G = Graph(range(5), [(0, 1), (1, 2), (2, 3), (3, 0)] + [(v, 4) for v in near])
            if m == 1:
                C = set(range(5)) - {(near[0] + 2) % 4}
                need(min(len(G.ball(v) & C) for v in G.near) == 2, 'a 2-fold dominating set')
                need(not multicolouring_exists(G, {v: int(v in C) for v in G.near}, 2), 'a partition for m = 1')
            else:
                k = min(len(G.ball(v)) for v in G.near)
                centres = [v for v in G.near if len(G.ball(v)) == 5]
                need((m, k, len(centres)) in ((2, 3, 0), (3, 3, 0), (4, 4, 1)) and len(centres) + 2 * (k - len(centres)) > 5, 'the counting for m > 1')
    print('Section 2: both examples, the partition of Theorem 2.1 for all graphs with 5 vertices, no connected example with 5 vertices', flush=True)


# ---- Section 3 ----

def section3():
    ex = EXAMPLES['limited_packing']
    arcs = {tuple(a) for a in ex['arcs']}
    pairs_seen = 0

    def test(vertices, arcs, S, B):
        """Are S a total 2-dominating set and B a total 2-limited packing?"""
        touch = {frozenset(a) for a in arcs}
        good_S = all(any(frozenset((s, t)) in touch for t in S if t != s) for s in S) and all(sum((s, v) in arcs for s in S) >= 2 for v in vertices - S)
        good_B = all(sum(frozenset((b, c)) in touch for c in B if c != b) <= 1 for b in B) and all(sum((v, b) in arcs for b in B) <= 2 for v in vertices - B)
        return good_S, good_B
    need(test(set(ex['vertices']), arcs, set(ex['total 2-dominating set']), set(ex['total 2-limited packing'])) == (True, True), 'the example with 5 vertices')
    for t in range(1, 8):                                            # D(H) for random H with out-degrees 2 and all in-degrees at least 1
        while True:
            H = [(u, RANDOM.randrange(t)) for u in range(t) for _ in range(2)]
            if {v for _, v in H} == set(range(t)):
                break
        arcs = {a for i, (u, v) in enumerate(H) for a in ((('h', u), ('x', i)), (('y', i), ('x', i)), (('y', i), ('h', v)))}
        vertices = {v for a in arcs for v in a}
        S = {v for v in vertices if v[0] != 'x'}
        B = {v for v in vertices if v[0] != 'h'}
        need((len(vertices), len(S), len(B)) == (5 * t, 3 * t, 4 * t) and test(vertices, arcs, S, B) == (True, True), 'Theorem 3.1(b)')
    for n, rounds in ((4, 400), (5, 400), (6, 150), (7, 40)):        # the inequalities in the proof of Theorem 3.1(a)
        for _ in range(rounds):
            p = RANDOM.choice((0.15, 0.25, 0.35))
            arcs = {(a, b) for a in range(n) for b in range(n) if a != b and RANDOM.random() < p}
            vertices = set(range(n))
            subsets = [set(c) for r in range(n + 1) for c in combinations(range(n), r)]
            tests = [(S, test(vertices, arcs, S, S)) for S in subsets]
            for S in (S for S, (good, _) in tests if good):
                for B in (B for B, (_, good) in tests if good):
                    S1, S2, X = S - B, S & B, B - S
                    X1 = {x for x in X if any((s, x) in arcs for s in S2)}
                    need(all(sum((s, x) in arcs for s in S2) <= 1 for x in X), 'an element of B with two neighbours in B')
                    need(len(X1) + 2 * len(X - X1) <= 2 * len(S1) and len(X1) <= len(S2) and 3 * len(B) <= 4 * len(S), 'the proof of Theorem 3.1(a)')
                    pairs_seen += 1
    print('Section 3: the example, D(H) for up to 7 vertices of H, the inequalities of the proof for %d pairs of sets' % pairs_seen, flush=True)


# ---- Section 4 ----

def solution_is_unique(rows, right, wanted):
    """Gauss elimination with fractions: do the equations have exactly one solution, and is it the one that is wanted?"""
    need(all(sum(a * b for a, b in zip(row, wanted)) == r for row, r in zip(rows, right)), 'the values do not solve the equations')
    m = [[Fraction(a) for a in row] for row in rows]
    rank = 0
    for col in range(len(wanted)):
        pivot = next((i for i in range(rank, len(m)) if m[i][col]), None)
        if pivot is None:
            return False
        m[rank], m[pivot] = m[pivot], m[rank]
        m[rank] = [a / m[rank][col] for a in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][col]:
                m[i] = [a - m[i][col] * b for a, b in zip(m[i], m[rank])]
        rank += 1
    return True


def section4():
    for k in range(2, 9):                                            # Proposition 4.1: a function and a lower bound for every entry
        A, B = [('A', i) for i in range(k)], [('B', i) for i in range(k)]
        G = Graph(['v'] + A + B, [e for P in (A, B) for e in combinations(['v'] + P, 2)])
        for j in range(1, k + 3):
            for l in range(1, j * (k + 1) + 1):
                f = {'v': min(j, l)}
                for P in (A, B):
                    left = l - f['v']
                    for u in P:
                        f[u] = min(j, left)
                        left -= f[u]
                need(all(sum(f[u] for u in G.ball(w)) >= l for w in G.near) and max(f.values()) <= j, 'the function for G_k')
                # weight >= f(N[a]) >= l, and weight = f(N[a]) + f(N[b]) - f(v) >= 2l - j for a in A and b in B
                need(G.ball(A[0]) | G.ball(B[0]) == set(G.near) and G.ball(A[0]) & G.ball(B[0]) == {'v'}, 'closed neighbourhoods in G_k')
                need(sum(f.values()) == max(l, 2 * l - j), 'the weight for G_k')
    count = 0
    for k in range(1, 7):                                            # Theorem 4.2, step by step
        for j in range(1, k + 1):
            for d in range(1, 9):
                if j * (1 + d) < k:
                    continue
                Y = ['y%d' % i for i in range(max(k, d) + 1)]
                V = ['v%d' % i for i in range(d + 1)]
                sets = [frozenset(J) for J in combinations(range(1, k + 1), j)]
                Z = sets + ['a%d' % i for i in range(max(1, d - len(sets)))]
                edges = [e for P in (Y, V, Z) for e in combinations(P, 2)]
                for z in Z:
                    ones = range(1, k + 1) if isinstance(z, str) else [m for m in range(1, k + 1) if m not in z]
                    edges += [(z, 'y%d' % m) for m in ones] + ([] if isinstance(z, str) else [(z, 'v0')])
                G = Graph(Y + V + Z, edges)
                need(min(map(len, G.near.values())) == d and len(G.distances('a0')) == len(G.near), 'minimum degree or connectedness')
                need(G.ball('y0') == set(Y) and G.ball('v1') == set(V), 'the vertices y0 and v1')
                need(all(G.near[z] & set(Y[1:k + 1] + V[:1]) for z in Z), 'a vertex of Z that is not next to y_1, ..., y_k, v_0')
                # So f has weight k on Y and on V and vanishes on Z. The other equations have the unknowns f(y_1), ..., f(y_k), f(v_0).
                rows = [[int(Y[m] in G.near[z]) for m in range(1, k + 1)] + [int('v0' in G.near[z])] for z in Z]
                if j < k:
                    need(solution_is_unique(rows, [k] * len(Z), [1] * k + [j]), 'the values of an efficient function')
                else:                                                # here only f(v_0) = k is determined
                    need([0] * k + [1] in rows, 'the value f(v_0) for j = k')
                f = dict.fromkeys(G.near, 0)
                f.update({'y%d' % m: 1 for m in range(1, k + 1)})
                f['v0'], left = j, k - j
                for v in V[1:]:
                    f[v] = min(j, left)
                    left -= f[v]
                need(all(sum(f[u] for u in G.ball(w)) == k for w in G.near) and max(f.values()) == j, 'the efficient function')
                count += 1
    print('Section 4: the table of G_k for k = 2, ..., 8, the proof of Theorem 4.2 for %d triples (j,k,d) with k <= 6 and d <= 8' % count, flush=True)


# ---- Section 5 ----

def broadcast(G):
    """Least weight of a dominating broadcast and one of this weight: breadth-first search over the sets of vertices that are reached."""
    vertices = list(G.near)
    reach = []
    for v in vertices:
        d = G.distances(v)
        for r in range(1, max(1, max(d.values())) + 1):
            reach.append((r, v, frozenset(u for u in d if d[u] <= r)))
    levels = [{frozenset(): {}}]
    while True:
        c, new = len(levels), {}
        for r, v, ball in reach:
            if r <= c:
                for old, f in levels[c - r].items():
                    if not ball <= old:
                        new.setdefault(old | ball, dict(f, **{str(v): (v, r)}))
        whole = frozenset(vertices)
        if whole in new:
            return c, dict(new[whole].values())
        levels.append({s: f for s, f in new.items() if not any(s < t for t in new)} if len(new) < 400 else new)


def reached(G, f):
    return {u for v, r in f.items() for u, d in G.distances(v).items() if d <= r}


def section5():
    for b in range(2, 8):                                            # the examples: radius and multipackings
        for s in range(1, b):
            edges, ends = [], {}
            for root, name, legs in (('x', 'L', list(range(1, b + 1)) + [b]), ('v', 'M', list(range(1, s + 1)) + [s])):
                for number, length in enumerate(legs, 1):
                    path = [root] + [(name, number, i) for i in range(1, length + 1)]
                    edges += zip(path, path[1:])
                    ends[name, number] = path[-1]
            edges.append((ends['L', b + 1], ends['M', s + 1]))
            names = {u for e in edges for u in e}
            H, G = Graph(names, edges), Graph(names, edges + [('x', 'v')])
            need(max(G.distances('x').values()) <= b and reached(H, {'x': b, 'v': s}) == names, 'upper bounds for the examples')
            M = [ends['L', i] for i in range(1, b + 1)]
            for K, packing in ((G, M), (H, M + [ends['M', i] for i in range(1, s + 1)])):
                for w in names:
                    d = K.distances(w)
                    need(all(sum(d[m] <= r for m in packing) <= r for r in range(1, len(packing) + 1)), 'multipacking')
    tree = Graph({u for e in EXAMPLES['broadcast']['edges'] for u in e}, EXAMPLES['broadcast']['edges'])
    more = Graph(tree.near, EXAMPLES['broadcast']['edges'] + [EXAMPLES['broadcast']['additional edge']])
    need((broadcast(tree)[0], broadcast(more)[0]) == (5, 3), 'the tree in examples.json')
    tested = 0
    for n, rounds in ((5, 40), (6, 40), (7, 40), (8, 30), (9, 15)):  # the proof of Theorem 5.1(a) on random graphs
        for _ in range(rounds):
            edges = random_connected_graph(n, RANDOM.randrange(4))
            G = Graph(range(n), edges)
            b, f = broadcast(G)
            need(reached(G, f) == set(range(n)) and sum(f.values()) == b, 'a dominating broadcast')
            for e in edges:
                D = Graph(range(n), [a for a in edges if a != e])
                best = {}
                for u, v in (e, e[::-1]):                            # vertices that are lost in the direction from u to v
                    best[u, v] = max([0] + [f[x] - G.distances(x)[u] for x in f
                                            if G.distances(x)[v] == G.distances(x)[u] + 1 and reached(G, {x: f[x]}) != reached(D, {x: f[x]})])
                (u, v), p = max(best.items(), key=lambda item: item[1])
                g = dict(f)
                if p:
                    g[v] = max(g.get(v, 0), 1, p - 1)
                need(reached(D, g) == set(range(n)) and sum(g.values()) <= b + (max(1, p - 1) if p else 0) and p <= b, 'the new broadcast')
                c = broadcast(D)[0]
                need(b <= c <= b + max(1, b - 1) and c - b <= max(1, (c - 1) // 2), 'the bounds of Theorem 5.1')
                tested += 1
    print('Section 5: the examples for b = 2, ..., 7, the proof of the upper bound for %d edges of random graphs' % tested, flush=True)


# ---- Section 6 ----

class Tournament:
    def __init__(self, vertices, beats):
        self.vertices = list(vertices)
        self.beats = {u: {v for v in self.vertices if u != v and beats(u, v)} for u in self.vertices}
        need(all((v in self.beats[u]) != (u in self.beats[v]) for u, v in combinations(self.vertices, 2)), 'not a tournament')

    def order(self, S):
        """The vertices of S such that each beats all later ones, or None if S is not transitive."""
        row = sorted(S, key=lambda v: -len(self.beats[v] & set(S)))
        return row if all(b in self.beats[a] for a, b in combinations(row, 2)) else None

    def longest(self, bound=10 ** 9):
        """Order of a largest transitive set, or the bound as soon as a set of this order is found. The sets are built from the last
        vertex to the first."""
        best = 0

        def search(candidates, length):
            nonlocal best
            best = max(best, length)
            for v in candidates:
                earlier = [u for u in candidates if v in self.beats[u]]
                if best < bound and length + 1 + len(earlier) > best:
                    search(earlier, length + 1)
        search(self.vertices, 0)
        return best

    def private(self, S, s):
        """Private neighbours of s with respect to S."""
        return {w for w in self.beats[s] | {s} if all(w != t and w not in self.beats[t] for t in S if t != s)}

    def dominating(self, S):
        return all(v in S or any(v in self.beats[s] for s in S) for v in self.vertices)


def residue(q):
    squares = {a * a % q for a in range(1, q)}
    return Tournament(range(q), lambda i, j: (j - i) % q in squares)


def follow_the_proof(T, S):
    """The first part of the proof of Theorem 6.1: a transitive set with |S| elements, if at most 6 elements of S are not their own private neighbours."""
    S = set(S)
    own = [s for s in S if s in T.private(S, s)]
    need(T.dominating(S) and all(T.private(S, s) for s in S) and len(own) <= 1, 'S is not a minimal dominating set')
    rest = sorted(S - set(own), key=str)
    if len(rest) > 6:
        return False
    p = {s: min(T.private(S, s) - S, key=str) for s in rest}
    need(len(set(p.values())) == len(rest), 'two elements with the same private neighbour')
    for r in range(len(rest) + 1):
        for X in combinations(rest, r):
            U = set(X) | {p[s] for s in rest if s not in X} | set(own)
            if T.order(X) is not None and T.order([p[s] for s in rest if s not in X]) is not None:
                need(len(U) == len(S) and T.order(U) is not None, 'the transitive set of the proof')
                return True
    need(False, 'no partition as in Lemma 6.2')


def doubled(A, star):
    """T(A) and T*(A)"""
    m = len(A.vertices)
    vertices = [('s', i) for i in A.vertices] + [('p', i) for i in A.vertices] + ([('z', 0)] if star else [])

    def beats(u, v):
        if 'z' in (u[0], v[0]):
            return (u[0], v[0]) in (('p', 'z'), ('z', 's'))
        if u[0] == v[0]:
            return v[1] in A.beats[u[1]]
        return (u[1] == v[1]) == (u[0] == 's')
    T = Tournament(vertices, beats)
    S = [v for v in vertices if v[0] != 'p']
    need(T.dominating(S) and all(T.private(S, s) for s in S) and len(S) == m + int(star), 'the minimal dominating set')
    return T, S


def section6():
    Q = residue(7)
    R = Tournament(range(13), lambda i, j: (j - i) % 13 in EXAMPLES['tournament13']['differences'])
    need(Q.longest() == 3 and R.longest() == 4, 'the tournaments with 7 and 13 vertices')
    beats = EXAMPLES['tournament']['beats']
    T = Tournament(beats, lambda u, v: v in beats[u])
    S = ['s%d' % i for i in range(7)]
    need(T.longest() == 6 and T.dominating(S) and all(T.private(S, s) == {'p' + s[1]} for s in S), 'the example with 14 vertices')
    for m in range(7, 17):                                           # the second part of the proof of Theorem 6.1, orders 14, ..., 33
        if m == 8:
            A = Tournament(range(8), lambda i, j: j == 7 or (i != 7 and j in Q.beats[i]))
        elif m <= 13:
            A = Q if m == 7 else Tournament(range(m), lambda i, j: j in R.beats[i])
        elif m == 14:
            A = Tournament(range(14), lambda i, j: i // 7 < j // 7 or (i // 7 == j // 7 and j % 7 in Q.beats[i % 7]))
        else:                                                        # 8 or 9 vertices of the tournament with 13 vertices, then Q
            A = Tournament(range(m), lambda i, j, c=m - 7: (i < c <= j) or (i < c and j < c and j in R.beats[i]) or (i >= c and j >= c and j - c in Q.beats[i - c]))
        need(A.longest() <= 4 if m == 8 else 2 * A.longest() < m, 'the largest transitive set of A')
        for star in (False, True):
            T, S = doubled(A, star)
            need(len(T.vertices) == 2 * m + int(star) and T.longest(len(S)) < len(S), 'Theorem 6.1')
    print('Section 6: the example with 14 vertices, and examples with 14, ..., 33 vertices', flush=True)
    done = 0
    for _ in range(3000):                                            # the first part of the proof, on random tournaments
        m, star, extra = RANDOM.randrange(1, 7), RANDOM.random() < 0.5, RANDOM.randrange(4)
        vertices = [('s', i) for i in range(m)] + [('p', i) for i in range(m)] + [('z', 0)] * star + [('e', i) for i in range(extra)]
        coin = {frozenset(e): RANDOM.random() < 0.5 for e in combinations(vertices, 2)}
        master = {('e', i): RANDOM.choice([v for v in vertices if v[0] in 'sz']) for i in range(extra)}

        def beats(u, v):
            kinds = u[0] + v[0]
            if kinds in ('pz', 'zs') or master.get(v) == u:
                return True
            if kinds in ('zp', 'sz') or master.get(u) == v:
                return False
            if kinds in ('sp', 'ps'):
                return (u[1] == v[1]) == (kinds == 'sp')
            return coin[frozenset((u, v))] == (str(u) < str(v))
        T = Tournament(vertices, beats)
        need(follow_the_proof(T, [v for v in vertices if v[0] in 'sz']), 'the first part of the proof')
        done += 1
    for n in range(2, 14):                                           # and on arbitrary tournaments with a minimal dominating set
        for _ in range(60):
            coin = {e: RANDOM.random() < 0.5 for e in combinations(range(n), 2)}
            T = Tournament(range(n), lambda i, j: coin[i, j] if i < j else not coin[j, i])
            S = set(range(n))
            for v in RANDOM.sample(range(n), n):
                if T.dominating(S - {v}):
                    S.remove(v)
            need(follow_the_proof(T, S), 'the first part of the proof')
            done += 1
    print('           the first part of the proof of Theorem 6.1 for %d random tournaments' % done, flush=True)
    for n in (2, 5, 9):                                              # Problems 6 and 7
        for sizes in ((n, n, n), (n, 1, 1)):
            block = [i for i, c in enumerate(sizes) for _ in range(c)]
            T = Tournament(range(len(block)), lambda i, j: i < j if block[i] == block[j] else (block[j] - block[i]) % 3 == 1)
            for i in range(3):                                       # the union of two blocks is transitive, and no vertex can be added
                two = [v for v in T.vertices if block[v] != i]
                need(T.order(two) is not None, 'a union of two blocks')
                need(all(T.order(list(c)) is None for c in product(*([v for v in T.vertices if block[v] == j] for j in range(3)))), 'cyclic triples')
            need(T.longest() == sizes[0] + sizes[1], 'the largest transitive set')
            need(T.dominating({0, sizes[0] + sizes[1]}) and not any(len(T.beats[v]) == len(block) - 1 for v in T.vertices), 'gamma = 2')
    P = residue(19)                                                  # Problem 4
    for r in range(1, 4):
        for S in combinations(range(19), r):
            if all(P.private(S, s) for s in S):
                need(any(all(P.private(S + (v,), s) for s in S + (v,)) for v in range(19) if v not in S), 'a maximal irredundant set with fewer than 4 elements')
    need(P.dominating({0, 1, 5, 8}) and not any(P.dominating(set(c)) for c in combinations(range(19), 3)), 'gamma = 4')
    print('           Problems 6 and 7, and ir = 4 for the quadratic residue tournament with 19 vertices', flush=True)


if __name__ == '__main__':
    for section in (section2, section3, section4, section5, section6):
        section()
    print('CONFIRMED')
