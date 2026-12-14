#!/usr/bin/env python3
"""Small, sound positive tests of the demand graph in Sections 5, 6 and 9.

An intentionally tiny norm cap applies to all rows, including side queries.
Missing rows or cycles at that cap are inconclusive. The two recorded flags
indicate only that a proof or a reachable cycle was found. A separate exact
solver is used for comparison through order two.
"""
from collections import defaultdict
from itertools import combinations

from check_layers import arrow, examples, order
from check_reduction import proofs


def subsets(xs):
    for n in range(len(xs) + 1):
        for ys in combinations(xs, n):
            yield frozenset(ys)


def tails(heads):
    """Only arrow suffixes of a free head can occur as function holes."""
    out = set()
    for t in heads:
        while isinstance(t, tuple):
            out.add(t)
            t = t[1]
    return out


def join(x, y):
    return tuple(sorted(x + y, key=repr))


def selections(slots, allowed, choices, cap):
    """All nominal selections, recording possible individual marked children.

    For each prefix, merge justifications with identical credits and hit bit.
    A dependency means one child can be marked, never that all can be marked
    together. Produced tokens are never added to the input slots.
    """
    partial = {((), False): set()}
    for t in slots:
        nxt = defaultdict(set)
        for (v, hit), deps in partial.items():
            if t in allowed:
                nxt[v, hit].update(deps)
                if len(v) < cap:
                    nxt[join(v, (t,)), hit].update(deps)
            for w, child in choices(t):
                if len(v) + len(w) <= cap:
                    row = nxt[join(v, w), True]
                    row.update(deps)
                    row.add(child)
        partial = nxt
    for (v, hit), deps in partial.items():
        if hit and len(slots) <= len(v) + 1:
            yield v, deps


def strengthen(facts, edges):
    """Strict submultisets may request a stronger row in the same frame."""
    for frame, vectors in facts.items():
        for w in vectors:
            for i in range(len(w)):
                for v in combinations(w, i):
                    if v in vectors:
                        edges[frame, v].add((frame, w))


def graph_test(target, cap):
    """Saturate productive capped demands, then follow actual dependencies."""
    if not isinstance(target, tuple):
        return False, False
    root = (target[0], False, target[1], frozenset())
    # A frame fixes the control and allowed set. A row adds a sorted
    # tuple of requested units. Querying a child schedules its frame.
    facts = {root: set()}
    edges = defaultdict(set)

    def rows(frame):
        for v in tuple(facts.setdefault(frame, set())):
            yield v, (frame, v)

    def justify(frame):
        a, neutral, goal, allowed = frame
        heads = tails(allowed | {a})
        if neutral:
            if a == goal:
                yield (), ()
            for fn in heads:
                x, b = fn
                if b != goal:
                    continue
                for v, right in rows((a, False, x, allowed)):
                    if fn in allowed:  # Required even if its credit is zero.
                        yield v, (right,)
                        if len(v) < cap:
                            yield join(v, (fn,)), (right,)
                    for w, left in rows((a, True, fn, allowed)):
                        if len(w) + len(v) <= cap:
                            yield join(w, v), (left, right)
            return
        for v, child in rows((a, True, goal, allowed)):
            yield v, (child,)
        if not isinstance(goal, tuple):
            return
        c, b = goal

        def continuations(t):
            return rows((a, True, t, allowed))

        # A slot outside the allowed set needs a neutral continuation.
        # Its type is an arrow suffix of a or of an output hole, by
        # following the left spine of that continuation.
        for extra in subsets(heads - allowed):
            if not all(() in facts.setdefault((a, True, t, allowed), set())
                       for t in extra):
                continue
            for slots, base in rows((c, False, b, allowed | extra)):
                for v, marked in selections(slots, allowed, continuations, cap):
                    yield v, marked | {base}  # No edge to a mere guard.

    while True:
        before = len(facts), sum(map(len, facts.values()))
        for frame in tuple(facts):
            for v, deps in justify(frame):
                facts[frame].add(v)
                edges[frame, v].update(deps)
        if before == (len(facts), sum(map(len, facts.values()))):
            break
    if () not in facts[root]:
        return False, False

    strengthen(facts, edges)

    # On the reachable subgraph, repeatedly delete vertices with no
    # remaining successor. A vertex survives exactly if it reaches a cycle.
    live = {(root, ())}
    pending = list(live)
    while pending:
        q = pending.pop()
        for child in edges[q] - live:
            live.add(child)
            pending.append(child)
    while True:
        keep = {q for q in live if not live.isdisjoint(edges[q])}
        if keep == live:
            return True, bool(keep)
        live = keep


def exact_low(target):
    """Expose outer binders oldest first. Body arguments must all be atoms."""
    def unpack(ty):
        args = []
        while isinstance(ty, tuple):
            arg, ty = ty
            args.append(arg)
        return ty, args

    goal, heads = unpack(target)

    def name(t):
        return "R" if t == goal else ("atom", t)

    rules = []
    for head in heads:
        result, args = unpack(head)
        if not all(isinstance(t, str) for t in args):
            raise ValueError("order above two")
        rules.append((name(result), tuple(map(name, args))))
    # Each head must occur fully applied in the opened atomic body.
    outputs = {r for r, _ in rules}
    if any(t not in outputs for _, args in rules for t in args):
        return False, False
    return proofs(rules)


def compare(alphabet, limit):
    # All binary trees in the order-two fragment. Left branches have
    # order at most one. The last atom may be any alphabet symbol.
    levels = [list(alphabet)]
    for n in range(1, limit + 1):
        levels.append([(x, y) for i in range(n) for x in levels[i]
                       if order(x) <= 1 for y in levels[n - 1 - i]])
    total = finite = infinite = 0
    for ts in levels:
        for t in ts:
            actual = graph_test(t, 2)
            expected = exact_low(t)
            if actual != expected:
                raise ValueError((t, expected, actual))
            total += 1
            finite += int(expected == (True, False))
            infinite += int(expected[1])
    print(f"PASS {len(alphabet)} atoms, 0-{limit} arrows, order at most two, cap 2")
    print(f"{total} comparisons, {total-finite-infinite} empty, "
          f"{finite} finite nonempty, {infinite} infinite")


def check_edges():
    # A present demand may grow even if some components stay unchanged.
    x, xx, xy, xxy = ("x",), ("x", "x"), ("x", "y"), ("x", "x", "y")
    edges = defaultdict(set)
    strengthen({0: {x, xx, xy, xxy}, 1: {xx}}, edges)
    if edges != {(0, x): {(0, xx), (0, xy), (0, xxy)},
                 (0, xx): {(0, xxy)}, (0, xy): {(0, xxy)}}:
        raise ValueError(edges)

    # The two-slot example of Section 6 needs fewer than m+1 slots.
    # A single zero-credit selection also has a genuine dependency.
    def choose(t):
        if t == "x":
            yield (), "zero"
            yield ("y",), "one"

    hits = dict(selections(("w", "x"), {"w", "y"}, choose, 2))
    if hits.get(("w", "y")) != {"one"}:
        raise ValueError(hits)
    hits = dict(selections(("x",), {"y"}, choose, 2))
    if hits.get(()) != {"zero"} or list(selections(("w",), {"w"}, choose, 2)):
        raise ValueError(hits)
    print("PASS strict strengthening, two-slot credit, marked zero credit, required selection")


def main():
    check_edges()
    compare("pq", 6)
    compare("pqr", 5)
    # Regression checks, including cases where a small cap loses a proof.
    cases = {label: t for label, t, _, _ in examples()}
    p, q, r = "pqr"
    x = arrow(arrow(p, q), r)
    cases["higher identity without a detected cycle"] = arrow(x, x)
    for label, cap, expected in [
            ("higher identity without a detected cycle", 2, (True, False)),
            ("counter", 2, (True, True)),
            ("alternating", 2, (True, True)),
            ("synchronized", 2, (False, False)),
            ("synchronized", 3, (True, True)),
            ("shared counter", 4, (False, False)),
            ("shared counter", 5, (True, True)),
            ("marker too old", 5, (False, False))]:
        actual = graph_test(cases[label], cap)
        if actual != expected:
            raise ValueError((label, cap, actual))
        print(f"PASS {label}, cap {cap}, proof found {actual[0]}, cycle found {actual[1]}")
    print("A failed search at these caps is inconclusive without the exact comparison.")


if __name__ == "__main__":
    main()
