#!/usr/bin/env python3
"""verify.py: checks the paper "Short answers to questions about domination in graphs and tournaments".

The program works from the definitions. It goes through all sets of vertices, all functions with small values, or all small
graphs, and does not use the proofs. The examples of the paper are read from examples.json.

    python3 verify.py

needs Python 3.8 or later and no other packages, and takes less than a minute. The last line is CONFIRMED. If a check
fails, the program stops with an error."""
import itertools
import json
import os
import time

START = time.time()
DATA = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'examples.json'), encoding='utf-8'))


def say(text):
    print('%5.1f s  %s' % (time.time() - START, text), flush=True)


def check(condition, text):
    if not condition:
        raise SystemExit('ERROR: ' + text)


def size(s):
    return bin(s).count('1')


def elements(s):
    return [v for v in range(s.bit_length()) if s >> v & 1]


def bitset(vertices):
    return sum(1 << v for v in vertices)


# ---------------------------------------------------------------------------------------------------------------------------
# Section 2: unfolding and strong unfolding. A graph is the list of its closed neighbourhoods, each one a bit set.

def closed(n, edges):
    nb = [1 << v for v in range(n)]
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return nb


def minimal_dominating_sets(nb):
    n = len(nb)
    good = [all(N & D for N in nb) for D in range(1 << n)]
    return [D for D in range(1 << n) if good[D] and not any(good[D & ~(1 << v)] for v in elements(D))]


def failure(nb, top):
    """Let x run through all vectors with entries 0, ..., top. Returns the first x for which every closed neighbourhood has
    weight at least k, but no k dominating sets use every vertex v at most x[v] times. Returns None if there is no such x."""
    n = len(nb)
    sets = [elements(D) for D in minimal_dominating_sets(nb)]
    most = {}
    for x in itertools.product(range(top + 1), repeat=n):           # in lexicographic order, so smaller vectors come first
        best = 0
        for D in sets:
            if all(x[v] for v in D):
                y = list(x)
                for v in D:
                    y[v] -= 1
                best = max(best, 1 + most[tuple(y)])
        most[x] = best
        if best < min(sum(x[v] for v in elements(N)) for N in nb):
            return x
    return None


def unfolding(nb):
    return failure(nb, 1) is None


def graphs_up_to_isomorphism(largest):
    found = {1: [()]}
    for n in range(2, largest + 1):
        permutations = list(itertools.permutations(range(n)))
        new = set()
        for old in found[n - 1]:
            for m in range(1 << (n - 1)):
                edges = list(old) + [(v, n - 1) for v in elements(m)]
                new.add(min(tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in edges)) for p in permutations))
        found[n] = sorted(new)
    return found


def with_y_and_w(n, edges):
    return n + 2, list(edges) + [(v, n) for v in range(n)] + [(n, n + 1)]


def section2():
    ex = DATA['unfolding']
    index = {name: i for i, name in enumerate(ex['vertices'])}
    n, edges = len(index), [(index[a], index[b]) for a, b in ex['edges']]
    x = [ex['x'][name] for name in ex['vertices']]
    cycle = [(0, 1), (1, 2), (2, 3), (0, 3)]
    check(sorted(map(sorted, edges)) == sorted(map(sorted, with_y_and_w(4, cycle)[1])), 'the graph in examples.json is not the one of the paper')
    nb = closed(n, edges)
    check(unfolding(nb), 'the example with 6 vertices is not unfolding')
    check(min(sum(x[v] for v in elements(N)) for N in nb) == ex['k'] == 3, 'the weights of the closed neighbourhoods are wrong')

    def packing(x, sets):
        return max([0] + [1 + packing([c - (v in D) for v, c in enumerate(x)], sets) for D in sets if all(x[v] for v in D)])
    check(packing(x, [elements(D) for D in minimal_dominating_sets(nb)]) == 2, 'the multiset of the example has 3 dominating sets')
    check(not unfolding(closed(4, cycle)), 'the 4-cycle is unfolding')
    check(unfolding(closed(5, cycle)) and failure(closed(5, cycle), 3) is not None, 'the 4-cycle with an isolated vertex')
    small = graphs_up_to_isomorphism(5)
    check([len(small[n]) for n in range(1, 6)] == [1, 2, 4, 11, 34], 'numbers of graphs')
    for n in range(1, 5):                                            # Theorem 2.1, and its converse, for all graphs with at most 4 vertices
        for edges in small[n]:
            nb = closed(*with_y_and_w(n, edges))
            check(unfolding(nb), 'Theorem 2.1, unfolding')
            check((failure(nb, 3) is None) == (failure(closed(n, edges), 3) is None), 'Theorem 2.1, strong unfolding')
    bad = [(n, edges) for n in small for edges in small[n] if unfolding(closed(n, edges)) and failure(closed(n, edges), 3) is not None]
    check(len(bad) == 1 and bad[0][0] == 5 and sorted(size(N) for N in closed(*bad[0])) == [1, 3, 3, 3, 3], 'graphs with at most 5 vertices')
    say('Section 2: examples with 5 and 6 vertices, no other example with at most 5 vertices, Theorem 2.1 for graphs with at most 4 vertices')


# ---------------------------------------------------------------------------------------------------------------------------
# Section 3: total 2-limited packings and total 2-dominating sets in digraphs. A digraph is the list of its out-neighbourhoods.

def packing_and_domination(out):
    """The total 2-limited packing number and the total 2-domination number."""
    n = len(out)
    into = [bitset(u for u in range(n) if out[u] >> v & 1) for v in range(n)]
    both = [out[v] | into[v] for v in range(n)]
    check(all(both), 'the digraph has an isolated vertex')
    largest, least = 0, n
    for S in range(1, 1 << n):
        c = size(S)
        if c < least and all(both[v] & S if S >> v & 1 else size(into[v] & S) >= 2 for v in range(n)):
            least = c
        if c > largest and all(size(both[v] & S) <= 1 if S >> v & 1 else size(out[v] & S) <= 2 for v in range(n)):
            largest = c
    return largest, least


def digraphs(n, kinds):
    """All digraphs without isolated vertices; kinds 1, 2, 3 of a pair a < b: arc from a to b, from b to a, both."""
    pairs = list(itertools.combinations(range(n), 2))
    for choice in itertools.product(kinds, repeat=len(pairs)):
        out, touched = [0] * n, 0
        for (a, b), c in zip(pairs, choice):
            if c:
                touched |= 1 << a | 1 << b
                if c & 1:
                    out[a] |= 1 << b
                if c & 2:
                    out[b] |= 1 << a
        if touched == (1 << n) - 1:
            yield out


def replaced(t, arcs):
    """The digraph D(H): every arc u -> v of H becomes a path u -> x <- y -> v."""
    out = [0] * (t + 2 * len(arcs))
    for i, (u, v) in enumerate(arcs):
        x, y = t + 2 * i, t + 2 * i + 1
        out[u] |= 1 << x
        out[y] |= 1 << x | 1 << v
    return out


def section3():
    ex = DATA['limited_packing']
    index = {name: i for i, name in enumerate(ex['vertices'])}
    out = [bitset(index[b] for a, b in ex['arcs'] if a == name) for name in ex['vertices']]
    check(packing_and_domination(out) == (4, 3), 'the example with 5 vertices')
    copies = {tuple(bitset(p[w] for w in elements(out[p.index(v)])) for v in range(5)) for p in itertools.permutations(range(5))}
    for n in (2, 3, 4):
        for D in digraphs(n, (0, 1, 2, 3)):
            most, least = packing_and_domination(D)
            check(most <= least, 'an example with fewer than 5 vertices')
    exceptions = set()
    for D in digraphs(5, (0, 1, 2)):
        most, least = packing_and_domination(D)
        check(3 * most <= 4 * least, 'Theorem 3.1(a)')
        if most > least:
            exceptions.add(tuple(D))
    check(exceptions == copies, 'the exceptions with 5 vertices are not the copies of the example')
    for t in (1, 2, 3):
        arcs = [(i, (i + 1) % t) for i in range(t) for _ in range(2)]
        check(packing_and_domination(replaced(t, arcs)) == (4 * t, 3 * t), 'Theorem 3.1(b)')
    say('Section 3: the digraph with 5 vertices is the only exception among all digraphs with at most 5 vertices (those with 5 vertices without')
    say('           opposite arcs), 3L <= 4g for all of them, and the digraphs with 5, 10 and 15 vertices have L = 4t and g = 3t')


# ---------------------------------------------------------------------------------------------------------------------------
# Section 4: (j,k)-dominating functions.

def domination_table(nb, j):
    """gamma_(j,l) for l = 1, 2, ..., found by going through all functions V -> {0, ..., j}."""
    lists = [elements(N) for N in nb]
    best = {}
    for f in itertools.product(range(j + 1), repeat=len(nb)):
        least, weight = min(sum(f[v] for v in N) for N in lists), sum(f)
        if weight < best.get(least, 10 ** 9):
            best[least] = weight
    return [min(w for m, w in best.items() if m >= l) for l in range(1, max(best) + 1)]


def two_complete_graphs(k):
    return closed(2 * k + 1, [e for part in (range(k + 1), [0] + list(range(k + 1, 2 * k + 1))) for e in itertools.combinations(part, 2)])


def gadget(j, k, d):
    """The graph of Theorem 4.2 with minimum degree d: names of the vertices and closed neighbourhoods."""
    big = max(k, d)
    Y = [('y', m) for m in range(big + 1)]
    V = [('v', m) for m in range(d + 1)]
    Z = [('c', J) for J in itertools.combinations(range(1, k + 1), j)] + [('a', 1)]
    while len(Z) < d:
        Z.append(('a', Z[-1][1] + 1))
    names = Y + V + Z
    index = {name: i for i, name in enumerate(names)}
    edges = [e for part in (Y, V, Z) for e in itertools.combinations(part, 2)]
    for z in Z:
        if z[0] == 'a':
            edges += [(z, ('y', m)) for m in range(1, k + 1)]
        else:
            edges += [(z, ('v', 0))] + [(z, ('y', m)) for m in range(1, k + 1) if m not in z[1]]
    return names, closed(len(names), [(index[a], index[b]) for a, b in edges])


def efficient_function_exists(nb, k, top):
    """Is there a function V -> {0, ..., top} with sum k over every closed neighbourhood? All of them are tried, vertex by vertex."""
    n = len(nb)
    lists = [elements(N) for N in nb]
    order = sorted(range(n), key=lambda v: -size(nb[v]))
    total, open_places = [0] * n, [size(N) for N in nb]

    def extend(i):
        if i == n:
            return True
        near = lists[order[i]]
        for w in near:
            open_places[w] -= 1
        for value in range(top + 1):
            if all(total[w] + value <= k <= total[w] + value + open_places[w] * top for w in near):
                for w in near:
                    total[w] += value
                if extend(i + 1):
                    return True
                for w in near:
                    total[w] -= value
        for w in near:
            open_places[w] += 1
        return False
    return extend(0)


def connected(nb):
    reached = 1
    while True:
        more = reached
        for v in elements(reached):
            more |= nb[v]
        if more == reached:
            return reached == (1 << len(nb)) - 1
        reached = more


def section4():
    for k, highest in ((2, 4), (3, 4), (4, 2)):
        nb = two_complete_graphs(k)
        check(min(size(N) for N in nb) - 1 == k, 'minimum degree of G_k')
        for j in range(1, highest + 1):
            check(domination_table(nb, j) == [l if l <= j else 2 * l - j for l in range(1, j * (k + 1) + 1)], 'Proposition 4.1')
    for k in range(1, 5):
        for j in range(1, k + 1):
            for d in range(1, 6):
                if k <= j * (1 + d):
                    names, nb = gadget(j, k, d)
                    check(min(size(N) for N in nb) - 1 == d and connected(nb), 'the graph of Theorem 4.2')
                    check(efficient_function_exists(nb, k, j) and not efficient_function_exists(nb, k, j - 1), 'Theorem 4.2')
    ex = DATA['efficient']
    names = list(ex['values'])
    index = {name: i for i, name in enumerate(names)}
    nb = closed(len(names), [(index[a], index[b]) for a, b in ex['edges']])
    check(all(sum(ex['values'][names[v]] for v in elements(N)) == ex['k'] for N in nb), 'the function in examples.json')
    check(max(ex['values'].values()) == ex['j'] and not efficient_function_exists(nb, ex['k'], ex['j'] - 1), 'the graph in examples.json')
    check(min(size(N) for N in nb) == 3 and ex['k'] <= (ex['j'] - 1) * 3, 'the graph in examples.json has a (1,3)-dominating function')
    say('Section 4: the table of G_k for k = 2, 3 and a part of it for k = 4, Theorem 4.2 for k <= 4 and minimum degree at most 5')


# ---------------------------------------------------------------------------------------------------------------------------
# Section 5: broadcast domination. An isolated vertex needs strength 1.

def broadcast_number(nb):
    """The least total strength of a dominating broadcast."""
    n, everything = len(nb), (1 << len(nb)) - 1
    balls = []
    for v in range(n):
        ball, rows = 1 << v, []
        while True:
            more = ball
            for w in elements(ball):
                more |= nb[w]
            if more == ball and rows:
                break
            rows.append(more)
            ball = more
        balls.append(rows)

    def enough(rest, strength):
        if not rest:
            return True
        w = rest & -rest
        for rows in balls:
            for r, ball in enumerate(rows[:strength], 1):
                if ball & w and enough(rest & ~ball, strength - r):
                    return True
        return False
    strength = 1
    while not enough(everything, strength):
        strength += 1
    return strength


def two_spiders(b, s):
    """The tree H(b,s): edges as pairs of names."""
    edges = []

    def leg(root, name, length):
        path = [root] + ['%s_%d' % (name, i) for i in range(1, length + 1)]
        edges.extend(zip(path, path[1:]))
        return path[-1]
    for i in range(1, b + 1):
        leg('x', 'L%d' % i, i)
    for i in range(1, s + 1):
        leg('v', "L'%d" % i, i)
    edges.append((leg('x', 'L', b), leg('v', "L'", s)))
    return edges


def section5():
    for b in range(2, 5):
        for s in range(1, b):
            edges = two_spiders(b, s)
            if (b, s) == (DATA['broadcast']['b'], DATA['broadcast']['s']):
                check(sorted(map(sorted, edges)) == sorted(map(sorted, DATA['broadcast']['edges'])), 'the tree in examples.json')
            index = {name: i for i, name in enumerate(sorted({v for e in edges for v in e}))}
            H = [(index[p], index[q]) for p, q in edges]
            check(connected(closed(len(index), H)), 'the tree H(b,s)')
            check(broadcast_number(closed(len(index), H)) == b + s, 'the value of H(b,s)')
            check(broadcast_number(closed(len(index), H + [(index['x'], index['v'])])) == b, 'the value of H(b,s) + xv')
    seen = set()
    for n in range(2, 7):
        pairs = list(itertools.combinations(range(n), 2))
        value = [broadcast_number(closed(n, [pairs[i] for i in elements(m)])) for m in range(1 << len(pairs))]
        for m in range(1, 1 << len(pairs)):
            for i in elements(m):
                b, c = value[m], value[m & ~(1 << i)]
                check(0 <= c - b <= max(1, b - 1) and c - b <= max(1, (c - 1) // 2), 'the bounds of Theorem 5.1')
                seen.add((b, c - b))
    check((1, 1) in seen, 'equality for b = 1')
    say('Section 5: the values of the examples for b <= 4, and the bounds for every edge of every graph with at most 6 vertices')


# ---------------------------------------------------------------------------------------------------------------------------
# Section 6: tournaments. A tournament is the list of the sets of vertices that the vertices beat.

def is_tournament(out):
    n = len(out)
    return all((out[i] >> j & 1) + (out[j] >> i & 1) == (i != j) for i in range(n) for j in range(n))


def circulant(n, differences):
    return [bitset((i + d) % n for d in differences) for i in range(n)]


def residues(q):
    return circulant(q, {a * a % q for a in range(1, q)})


def largest_transitive(out):
    known = {0: 0}

    def largest(C):                                                  # the first vertex v beats all the others
        if C not in known:
            known[C] = max(1 + largest(C & out[v]) for v in elements(C))
        return known[C]
    return largest((1 << len(out)) - 1)


def dominates(out, S):
    covered = S
    for v in elements(S):
        covered |= out[v]
    return covered == (1 << len(out)) - 1


def minimal_dominating(out, S):
    return dominates(out, S) and not any(dominates(out, S & ~(1 << v)) for v in elements(S))


def doubled(A, B, star=False):
    """Vertices s_i (numbers 0..m-1) and p_i (m..2m-1), and z (2m) if star is set. With B = A these are T(A) and T*(A)."""
    m = len(A)
    out = [A[i] | 1 << (m + i) for i in range(m)] + [B[i] << m | bitset(j for j in range(m) if j != i) for i in range(m)]
    if star:
        for i in range(m):
            out[m + i] |= 1 << (2 * m)
        out.append((1 << m) - 1)
    return out


def followed_by(A, B):
    """All vertices of A beat all vertices of B."""
    a, b = len(A), len(B)
    return [A[i] | ((1 << b) - 1) << a for i in range(a)] + [B[i] << a for i in range(b)]


def base(m):
    """The tournament A with m vertices that the proof of Theorem 6.1 uses."""
    if m == 7:
        return residues(7)
    if m == 8:
        return followed_by(residues(7), [0])
    if m <= 13:
        return [N & ((1 << m) - 1) for N in circulant(13, DATA['tournament13']['differences'])[:m]]
    return followed_by(base(m - 7), residues(7))


def tournaments(n):
    pairs = list(itertools.combinations(range(n), 2))
    for m in range(1 << len(pairs)):
        out = [0] * n
        for i, (a, b) in enumerate(pairs):
            if m >> i & 1:
                out[a] |= 1 << b
            else:
                out[b] |= 1 << a
        yield out


def three_blocks(a, b, c):
    block = [0] * a + [1] * b + [2] * c
    n = a + b + c
    return [bitset(j for j in range(n) if (block[i] == block[j] and i < j) or (block[j] - block[i]) % 3 == 1) for i in range(n)]


def orders_of_maximal_transitive(out):
    n = len(out)

    def transitive(S):
        return sorted(size(out[v] & S) for v in elements(S)) == list(range(size(S)))
    return {size(S) for S in range(1, 1 << n) if transitive(S) and not any(transitive(S | 1 << v) for v in range(n) if not S >> v & 1)}


def domination_number(out):
    n = len(out)
    return min(k for k in range(1, n + 1) if any(dominates(out, bitset(c)) for c in itertools.combinations(range(n), k)))


def irredundant(out, S):
    """Has every element of S a private neighbour?"""
    for s in S:
        private = out[s] | 1 << s
        for t in S:
            if t != s:
                private &= ~(out[t] | 1 << t)
        if not private:
            return False
    return True


def small_irredundant_sets_grow(q, r):
    """In the quadratic residue tournament with q vertices, is every irredundant set with fewer than r vertices contained in a larger
    irredundant set? For every arc there is an automorphism that maps it to 0 -> 1, so it is enough to look at sets with 0 and 1."""
    out = residues(q)
    check(is_tournament(out) and irredundant(out, (0, 1)), 'quadratic residue tournament')
    for k in range(r - 2):
        for rest in itertools.combinations(range(2, q), k):
            S = (0, 1) + rest
            if irredundant(out, S) and not any(irredundant(out, S + (v,)) for v in range(q) if v not in S):
                return False
    return True


def section6():
    Q = residues(7)
    names = ['%s%d' % (c, i) for c in 'sp' for i in range(7)]
    example = [bitset(names.index(w) for w in DATA['tournament']['beats'][v]) for v in names]
    check(example == doubled(Q, Q) and is_tournament(example), 'the tournament in examples.json')
    check(largest_transitive(example) == 6, 'TR of the example')
    check(max(size(S) for S in range(1 << 14) if size(S) > 5 and minimal_dominating(example, S)) == 7, 'Gamma of the example')
    check(largest_transitive(Q) == 3 and largest_transitive(circulant(13, DATA['tournament13']['differences'])) == 4, 'TR of the tournaments with 7 and 13 vertices')
    for n in range(14, 41):
        m, star = divmod(n, 2)
        A = base(m)
        T = doubled(A, A, star == 1)
        S = (1 << m) - 1 | (1 << 2 * m if star else 0)
        check(len(T) == n and is_tournament(T) and minimal_dominating(T, S) and largest_transitive(T) < size(S), 'Theorem 6.1 for n = %d' % n)
    say('Section 6: the example with 14 vertices has TR = 6 and Gamma = 7, and there are examples with n vertices for n = 14, ..., 40')
    triples = [bitset(c) for c in itertools.combinations(range(6), 3)]
    for out in tournaments(6):
        check(sum(any(size(out[v] & t) == 2 for v in elements(t)) for t in triples) >= 12, 'number of transitive triples')
    for m in range(1, 5):                                            # the tournaments on S and its private neighbours, for |S'| <= 4
        for A in tournaments(m):
            for B in tournaments(m):
                check(largest_transitive(doubled(A, B)) >= m and largest_transitive(doubled(A, B, True)) >= m + 1, 'Theorem 6.1, small cases')
    for n in range(2, 6):
        for out in tournaments(n):
            most = max(size(S) for S in range(1, 1 << n) if minimal_dominating(out, S))
            check(largest_transitive(out) >= most, 'a small tournament with TR < Gamma')
    for n in range(1, 4):
        T = three_blocks(n, n, n)
        check(orders_of_maximal_transitive(T) == {2 * n} and domination_number(T) == 2, 'Problem 6')
        check(orders_of_maximal_transitive(three_blocks(n, 1, 1)) == {2, n + 1}, 'Problem 7')
    check(small_irredundant_sets_grow(7, 3) and domination_number(residues(7)) == 3, 'ir = 3 for 7 vertices')
    check(small_irredundant_sets_grow(19, 4) and domination_number(residues(19)) == 4, 'ir = 4 for 19 vertices')
    five = DATA['dominating_set_67']
    check(small_irredundant_sets_grow(67, 5) and len(five) == 5 and dominates(residues(67), bitset(five)), 'ir = 5 for 67 vertices')
    say('           at least 12 transitive triples for 6 vertices, small cases of the proof, Problems 6 and 7, ir = 3, 4, 5 for 7, 19, 67 vertices')


if __name__ == '__main__':
    section2()
    section3()
    section4()
    section5()
    section6()
    print('CONFIRMED')
