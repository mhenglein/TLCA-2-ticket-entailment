#!/usr/bin/env python3
"""Small checks for ordered.md. Run with python3 -B from the repository root.

These compare position assignments with stack executions, check supplied
closed terms, compare derivatives with direct supports on finite graphs, and test
requests for extra leaves in tiny recursive grammars.
They do not verify the unbounded arguments or search all normal proofs.
"""
from functools import lru_cache
from itertools import combinations, product
from math import lcm
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from check_fixed_alphabet import apply, bind, checked
from check_layers import arrow, order


def require(condition):
    if not condition:
        raise AssertionError("ordered-pop check failed")


def assignments(steps, stack=""):
    """Yield later uses of positions already in scope, once per assignment."""
    if not steps:
        yield set()
        return
    push, w = steps[0]
    if push:
        fresh = {len(stack), len(stack)+1}
        for later in assignments(steps[1:], stack+w):
            if fresh <= later:
                yield later - fresh
    else:
        for later in assignments(steps[1:], stack):
            for i, j in combinations(range(len(stack)), 2):
                if stack[i]+stack[j] == w and max(later, default=-1) <= i:
                    yield later | {i, j}


def stack_tests():
    cases = 0
    for n in range(1, 4):
        for pushes in combinations(range(2*n), n):
            for words in product(("AB", "AC"), repeat=2*n):
                steps = tuple((i in pushes, w) for i, w in enumerate(words))
                stack = []
                valid = True
                for push, w in steps:
                    if push:
                        stack.append(w)
                    elif not stack or stack.pop() != w:
                        valid = False
                        break
                require(sum(1 for _ in assignments(steps)) == int(valid))
                cases += 1
    print(f"PASS {cases} scripts with equal push and pop counts through six transitions")


class Terms:
    """One distinct word on I,J ending at R for each control."""

    def __init__(self, states):
        width = (len(states)-1).bit_length()
        self.words = {q: tuple("IJ"[int(b)] for b in format(i, f"0{width}b"))
                      for i, q in enumerate(states)}
        require(len(self.words) == len(states))
        self.outer = []
        self.target = {}
        self.serial = 0

    def state(self, q):
        return arrow(*self.words[q], "R")

    def head(self, name, q, *args):
        require(name not in self.target)
        self.target[name] = q
        self.outer.append((name, arrow(*args, self.state(q))))

    def call(self, name, *args):
        self.serial += 1
        tag = [(f"bit{self.serial}/{j}", x)
               for j, x in enumerate(self.words[self.target[name]])]
        return bind(tag, apply(name, *args, *(v for v, _ in tag)))

    def verify(self, q, proof):
        outer = self.outer + [("delim", "D")]
        target = arrow(*(t for _, t in outer), self.state(q))
        require(order(target) == 3)
        checked(bind(outer, proof), target)


def fork_test():
    t = Terms(range(6))
    t.head("ab", 0, arrow("A", "B", t.state(1)))
    t.head("ac", 1, arrow("A", "C", t.state(2)))
    t.head("fork", 2, t.state(3), t.state(4))
    t.head("left", 3, t.state(5), "A", "B")
    t.head("right", 4, t.state(5), "A", "C")
    t.head("end", 5, "D")
    left = t.call("left", t.call("end", "delim"), "a1", "b")
    right = t.call("right", t.call("end", "delim"), "a2", "c")
    body = t.call("fork", left, right)
    body = t.call("ac", bind([("a2", "A"), ("c", "C")], body))
    t.verify(0, t.call("ab", bind([("a1", "A"), ("b", "B")], body)))
    print("PASS a closed fork proof with disjoint stack supports")


def cycles(k):
    return [(i, j) for i in range(1, k+1) for j in range(i)]


def reader(t, i, n, records=0):
    """Build outwards from the oldest record. The actual scan runs backwards."""
    first, last = ("X", "B") if records else ("A", "C")
    t.head(f"stop{i}", (i, 0), "D")
    for j in range(i):
        t.head(f"pop{i}/{j}", (i, j), t.state((i, (j+1) % i)), first, last)
    if records:
        t.head(f"sep{i}", (i, 0), t.state((i, 0)), "Y", "E")
    proof = t.call(f"stop{i}", "delim")
    for b in range(records or 1):
        if records:
            proof = t.call(f"sep{i}", proof, f"y{b}", f"e{b}/{i}")
        for j in range(n):
            proof = t.call(f"pop{i}/{(-j-1) % i}", proof, f"x{b}/{j}", f"b{b}/{j}/{i}")
    return proof


def simple(k):
    n = lcm(*range(1, k+1))
    require(n >= 2**(k-1))
    t = Terms(["W"] + cycles(k))
    t.head("write", "W", arrow("A", *("C"*k), t.state("W")))
    t.head("exit", "W", *(t.state((i, 0)) for i in range(1, k+1)))
    body = t.call("exit", *(reader(t, i, n) for i in range(1, k+1)))
    for j in reversed(range(n)):
        record = [(f"x0/{j}", "A")] + [(f"b0/{j}/{i}", "C") for i in range(1, k+1)]
        body = t.call("write", bind(record, body))
    t.verify("W", body)
    print(f"PASS {k} cyclic readers at {n} records")


def nested(k, recursive=False, mixed=False):
    n = lcm(*range(1, k+1))
    records = 2
    # In the recursive example each leaf can read just one pair.
    if mixed:
        require(k == 2 and not recursive)
        main = ["tree", "loop", "first", "both", "push", "pop", "second", "done"]
    else:
        main = ["tree", "done"] if recursive else list(range(n.bit_length()))
    data = "AF" if mixed else "AA"
    t = Terms(["W", "V"] + main + cycles(k))
    pulse = arrow("C", "X", *("B"*k), t.state("V"))
    for letter in sorted(set(data)):
        t.head("begin"+letter, "W", arrow(letter, "Y", *("E"*k), pulse))
    t.head("more", "V", pulse)
    t.head("again", "V", t.state("W"))
    next_slot = 0

    if mixed:
        # Leaves read the first, both, and second records. The middle
        # reader processes a private position between its two pairs.
        t.head("split", "tree", t.state("loop"), t.state("second"))
        t.head("repeat", "loop", t.state("loop"), t.state("both"))
        t.head("start", "loop", t.state("first"))
        t.head("A", "first", t.state("done"), "A", "C")
        t.head("both", "both", t.state("push"), "F", "C")
        t.head("push", "push", arrow("Z", t.state("pop")))
        t.head("pop", "pop", t.state("first"), "Z")
        t.head("F", "second", t.state("done"), "F", "C")
        t.head("halt", "done", "D")
        left = t.call("start", t.call("A", t.call("halt", "delim"), "a0", "c0/0"))
        sub = t.call("A", t.call("halt", "delim"), "a0", "c0/1")
        private = t.call("push", bind([("z", "Z")], t.call("pop", sub, "z")))
        middle = t.call("both", private, "a1", "c1/0")
        right = t.call("F", t.call("halt", "delim"), "a1", "c1/1")
        proof = t.call("split", t.call("repeat", left, middle), right)
        roots, trees = ["tree"], [proof]
    elif recursive:
        t.head("split", "tree", t.state("tree"), t.state("tree"))
        t.head("take", "tree", t.state("done"), "A", "C")
        t.head("halt", "done", "D")
        leaves = [t.call("take", t.call("halt", "delim"), f"a{b}", f"c{b}/{j}")
                  for b in range(records) for j in range(n)]
        proof = leaves[0]
        for child in leaves[1:]:
            proof = t.call("split", proof, child)
        roots, trees = ["tree"], [proof]
    else:
        t.head("halt", 0, "D")
        t.head("take", 0, t.state(0), "A", "C")
        for j in main[1:]:
            t.head(f"split{j}", j, t.state(j-1), t.state(j-1))

        def build(j):
            nonlocal next_slot
            if j:
                return t.call(f"split{j}", build(j-1), build(j-1))
            slot = next_slot
            next_slot += 1
            leaf = t.call("halt", "delim")
            for b in range(records):
                leaf = t.call("take", leaf, f"a{b}", f"c{b}/{slot}")
            return leaf

        roots = [j for j in main if n & (1 << j)]
        trees = [build(j) for j in roots]
        require(next_slot == n)

    t.head("exit", "V", *(t.state(j) for j in roots),
           *(t.state((i, 0)) for i in range(1, k+1)))
    body = t.call("exit", *trees, *(reader(t, i, n, records) for i in range(1, k+1)))
    for b in reversed(range(records)):
        for j in reversed(range(n)):
            chunk = [(f"c{b}/{j}", "C"), (f"x{b}/{j}", "X")]
            chunk.extend((f"b{b}/{j}/{i}", "B") for i in range(1, k+1))
            if j:
                body = t.call("more", bind(chunk, body))
            else:
                header = [(f"a{b}", data[b]), (f"y{b}", "Y")]
                header.extend((f"e{b}/{i}", "E") for i in range(1, k+1))
                body = t.call("begin"+data[b], bind(header + chunk, body))
        if b:
            body = t.call("again", body)
    t.verify("W", body)
    if mixed:
        print("PASS different readers in a recursive grammar with a private push and pop")
    elif recursive:
        print(f"PASS {2*n} one-pair leaves splitting two records at k={k}")
    else:
        print(f"PASS {n} main readers sharing two records at k={k}")


def compare(graph, exact):
    """Compare all masks for a support word in a finite acyclic graph."""
    def combine(sets, mask=0):
        masks = {mask}
        for choices in sets:
            masks = {p | m for p in masks for m in choices}
        return masks

    @lru_cache(None)
    def direct(q, w):
        out = set()
        for rule, a, r, t, mask in graph[q]:
            if rule == "stop" and not w:
                out.add(mask)
            if rule == "push":
                out.update(m | mask for m in direct(r, a+w))
            if rule == "pop" and w.startswith(a):
                out.update(m | mask for x in (w, w[1:]) for m in direct(r, x))
            if rule == "fork":
                roles = (3,) if exact else (1, 2, 3)
                for allocation in product(roles, repeat=len(w)):
                    if w and allocation[0] == 1:
                        continue
                    x = "".join(s for s, b in zip(w, allocation) if b & 1)
                    y = "".join(s for s, b in zip(w, allocation) if b & 2)
                    out.update(combine([direct(r, x), direct(t, y)], mask))
        return out

    empty, first = {}, {}

    def step(states, a):
        choices = [first[q, a] if exact else first[q, a] | {(0, (q,))} for q in states]
        for items in product(*choices):
            mask = 0
            children = []
            for m, f in items:
                mask |= m
                children.extend(f)
            if mask:
                yield mask, tuple(sorted(children))

    for q in reversed(range(len(graph))):
        empty[q] = set()
        for a in "ab":
            first[q, a] = set()
        for rule, a, r, t, mask in graph[q]:
            if rule == "stop":
                empty[q].add(mask)
            if rule == "pop":
                first[q, a].add((mask, (r,)))
                first[q, a].update((mask | m, f) for m, f in first[r, a])
            if rule == "push":
                for m, f in first[r, a]:
                    empty[q].update(combine([empty[j] for j in f], mask | m))
                    for x in "ab":
                        first[q, x].update((mask | m | l, g) for l, g in step(f, x))
            if rule == "fork":
                empty[q].update(combine([empty[r], empty[t]], mask))
                for x in "ab":
                    left = first[r, x] if exact else first[r, x] | {(0, (r,))}
                    first[q, x].update((mask | l | m, tuple(sorted(f+g)))
                                       for l, f in left for m, g in first[t, x])

    @lru_cache(None)
    def derived(states, w):
        if not w:
            return combine([empty[q] for q in states])
        return {m | n for m, f in step(states, w[0]) for n in derived(f, w[1:])}

    for length in range(4):
        for u in product("ab", repeat=length):
            w = "".join(u)
            require(direct(0, w) == derived((0,), w))


def table_tests():
    rng = Random(31)
    for _ in range(300):
        graph = []
        for i in range(5):
            graph.append([])
            for j in range(2):
                rule = rng.choice(["stop", "pop", "push", "fork", "pop"]) if i < 4 else "stop"
                r, t = [rng.randrange(i+1, 5) if i < 4 else None for _ in range(2)]
                graph[i].append((rule, rng.choice("ab"), r, t, 1 << (2*i+j)))
        for exact in (True, False):
            compare(graph, exact)
    print("PASS 9000 direct and derivative support comparisons, including all use masks")


def event_tests():
    """Check simultaneous leaf requests by direct finite-tree closure.

    A reader role may finish at zero and/or at C positions from some
    threshold onward. Each requested (role, endpoint) has its own bit.
    Keep exactly one distinguished hole of fixed control and endpoint,
    so success witnesses a context into which that subtree can be put.
    This checks existence of small sets of simultaneous requests. It
    does not test arbitrary multiplicities, deletion, or head masks.
    """
    rng = Random(73)
    controls = range(3)
    endpoints = range(4)
    roles = range(3)
    replicas, bridges = 0, 0

    def bit(u, e):
        return 1 << (4*u+e)

    def closure(edges):
        rows = {p: edges[p] | {p} for p in controls}
        for q in controls:
            for p in controls:
                if q in rows[p]:
                    rows[p].update(rows[q])
        return rows

    for _ in range(100):
        thresholds = [rng.randint(1, 4) for u in roles]
        available = [{u for u in roles if rng.randrange(2)}]
        available += [{u for u in roles if thresholds[u] <= e} for e in (1, 2, 3)]
        launches = {p: {rng.choice(roles)} if rng.randrange(4) else set()
                    for p in controls}
        go = {p: {rng.choice(controls)} if rng.randrange(2) else set()
              for p in controls}
        forks = {p: {(rng.choice(controls), rng.choice(controls))
                     for _ in range(rng.randint(1, 2))} for p in controls}

        @lru_cache(None)
        def direct(hole=None):
            # Binary grammar, no events. Maximal use sets suffice as
            # all further tests are monotone in the requested bits.
            table = {(p, e, h): set() for p in controls for e in endpoints for h in (0, 1)}
            if hole:
                table[(*hole, 1)].add(0)
            for p in controls:
                for e in endpoints:
                    table[p, e, 0].update(bit(u, e) for u in launches[p] & available[e])
            changed = True
            while changed:
                changed = False
                for (p, e, h), old in table.items():
                    new = old.copy()
                    for q in go[p]:
                        new.update(table[q, e, h])
                    for q, r in forks[p]:
                        for a in range(e+1):
                            for m in range(h+1):
                                new.update(x | y for x in table[q, a, m]
                                           for y in table[r, e, h-m])
                    if new != old:
                        new = {x for x in new if not any(x != y and x | y == y for y in new)}
                        if new != old:
                            table[p, e, h] = new
                            changed = True
            return table

        def meets(p, e, hole, wanted):
            return any(m & wanted == wanted for m in direct(hole)[p, e, 1])

        possible = direct()
        offers, paths, right = [], [], []
        for e in endpoints:
            free = {p for p in controls if any(possible[p, a, 0] for a in range(e+1))}
            # A rightward path launches u with a multiset of pending
            # children. Two per control distinguish two different slots.
            current = {p: {(u, ()) for u in launches[p] & available[e]}
                       for p in controls}
            changed = True
            while changed:
                changed = False
                for p in controls:
                    add = set()
                    for r in go[p]:
                        add.update(current[r])
                    for q, r in forks[p]:
                        if q in free:
                            for u, children in current[r]:
                                items = children
                                if items.count(q) < 2:
                                    items = tuple(sorted(items+(q,)))
                                add.add((u, items))
                    if add - current[p]:
                        current[p].update(add)
                        changed = True
            for p in controls:
                require(bool(current[p]) == bool(possible[p, e, 0]))
            offers.append(current)
            paths.append(closure({p: {q for u, children in current[p] for q in children}
                                  for p in controls}))
            right.append(closure({p: go[p] | {r for q, r in forks[p] if q in free}
                                  for p in controls}))

        for end in (1, 2, 3):
            start = min(e for e in range(1, end+1) if available[e] == available[end])
            for p in controls:
                if not offers[end][p]:
                    continue
                component = {q for q in paths[end][p] if p in paths[end][q]}
                # Rightward repetition returning to p, or a second
                # pending child through which one can return to p.
                sources = {q for q, r in forks[p]
                           if p in right[end][r]
                           and any(possible[q, e, 0] for e in range(end+1))}
                for u, children in offers[end][p]:
                    for i, q in enumerate(children):
                        if any(j != i and v in component for j, v in enumerate(children)):
                            sources.add(q)
                wanted = 0
                for r in sources:
                    for q in paths[end][r]:
                        for e in range(1, end+1):
                            for u, _ in offers[e][q]:
                                wanted |= bit(u, e)
                if wanted:
                    require(meets(p, end, (p, end), wanted))
                    replicas += 1
                # Test the whole interval, with an endpoint at its
                # lower boundary reserved for the continuation.
                wanted = 0
                for q in component:
                    for e in range(start, end+1):
                        for u, children in offers[e][q]:
                            if component.intersection(children):
                                wanted |= bit(u, e)
                if wanted:
                    for bottom in component:
                        require(any(meets(p, e, (bottom, start), wanted)
                                    for e in range(start, end+1)))
                        bridges += 1
    require(replicas and bridges)
    print(f"PASS {replicas} replication and {bridges} chain requests on 100 recursive grammars")


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    stack_tests()
    fork_test()
    for size in range(1, 6):
        simple(size)
    for size in range(2, 5):
        nested(size)
    nested(2, recursive=True)
    nested(2, mixed=True)
    table_tests()
    event_tests()
