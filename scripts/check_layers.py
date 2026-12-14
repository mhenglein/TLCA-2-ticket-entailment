#!/usr/bin/env python3
"""Compare two bounded searches for closed NF node counts.

The first carries exact sets of binder positions. The second has no binder
positions and uses multisets of neutral holes. We compare every positive
cost up to the printed inclusive limit, counting mode changes. A set of
costs records existence at each size, with no proof multiplicities.

Exponential test code for small bounds only. At node budget N with s
distinct subformulas there are at most (s+1)**N possible scopes and 2**N
support masks per scope. The second search uses at most 2**s allowed sets
and binomial(N+s, s) multisets of at most N holes. Proof recursion spends
nodes and each batch step removes one old slot. Caches are local to each
target. Empty output says nothing about larger costs or infinitude.
"""
from functools import cache


def arrow(*types):
    t = types[-1]
    for a in reversed(types[:-1]):
        t = (a, t)
    return t


def order(t):
    return max(order(t[0]) + 1, order(t[1])) if isinstance(t, tuple) else 0


def nf_costs(target, bound):
    """Normal proofs in the given scope, from oldest to newest."""
    @cache
    def forms(scope, goal, budget):
        out = set()
        if budget < 2:
            return out
        if isinstance(goal, tuple):
            a, b = goal
            fresh = 1 << len(scope)
            for mask, n in forms(scope + (a,), b, budget - 1):
                if mask & fresh:
                    out.add((mask ^ fresh, n + 1))

        # Build the neutral spine from a variable, then change mode.
        for index, head in enumerate(scope):
            args = []
            while isinstance(head, tuple) and head != goal:
                arg, head = head
                args.append(arg)
            if head != goal or 2 + 3 * len(args) > budget:
                continue
            rows = {(1 << index, 2 + len(args))}
            for i, arg in enumerate(args):
                if not rows:
                    break
                available = budget - 2 * (len(args) - i - 1)
                choices = forms(scope, arg, available - min(n for _, n in rows))
                # Union implements sharing. The right side must use the
                # newest position in the union, even for equal binder types.
                rows = {(x | y, n + m) for x, n in rows for y, m in choices
                        if n + m <= available and x.bit_length() <= y.bit_length()}
            out.update(rows)
        return out

    result = {n for mask, n in forms((), target, bound) if mask == 0}
    forms.cache_clear()
    return result


def union(left, right):
    return tuple(sorted(left + right, key=repr))


def batch_search(neutral):
    @cache
    def batch(a, slots, allowed, n, selected):
        # Only the old slots can be processed. Produced holes never go
        # back into this batch. A lambda must process at least one slot.
        if not slots:
            return {()} if selected and n == 0 else set()
        first, rest = slots[0], slots[1:]
        out = set()
        if first in allowed:
            for xs in batch(a, rest, allowed, n, selected):
                out.add(union((first,), xs))
        for i in range(1, n + 1):
            for xs in neutral(a, first, allowed, i):
                for ys in batch(a, rest, allowed, n - i, True):
                    out.add(union(xs, ys))
        return out
    return batch


def check_batches():
    # A tiny fixed relation isolates simultaneous choice from the rest
    # of the grammar. Each x may turn into y and each y into z at cost 1.
    def step(a, slot, allowed, n):
        y = {"x": "y", "y": "z"}.get(slot)
        return {(y,)} if n == 1 and y in allowed else set()

    batch = batch_search(step)
    tests = [
        ("x", "xyz", 0, set()),               # all skipped
        ("x", "xyz", 2, set()),               # cannot chain x to z
        ("xy", "xyz", 2, {("y", "z")}),
        ("xx", "xyz", 2, {("y", "y")}),
        ("xx", "xyz", 1, {("x", "y")}),
        ("xx", "y", 1, set()),                # forbidden leftover
    ]
    for slots, allowed, n, expected in tests:
        result = batch("a", tuple(slots), frozenset(allowed), n, False)
        if result != expected:
            raise ValueError((slots, allowed, n, result, expected))
    print(f"PASS {len(tests)} simultaneous batch tests")


def layer_costs(target, bound):
    """Exact-cost layers. A sorted tuple retains every copy of every hole."""
    if not isinstance(target, tuple):
        return set()

    @cache
    def spines(heads):
        arrows = set()
        for t in heads:
            while isinstance(t, tuple):
                arrows.add(t)
                t = t[1]
        return frozenset(arrows)

    @cache
    def layer(a, neutral, goal, allowed, n):
        # A neutral layer obtains its head from a or an output hole.
        # Following left children proves this by induction. Hence relevant
        # function types are arrow suffixes of a or an allowed output type.
        heads = spines(allowed | {a})
        out = set()
        if neutral:
            if n == 1 and a == goal:
                out.add(())
            for fn in heads:
                arg, result = fn
                if result != goal:
                    continue
                if fn in allowed and n >= 3:
                    for xs in layer(a, False, arg, allowed, n - 1):
                        out.add(union((fn,), xs))
                for i in range(1, n - 2):
                    for xs in layer(a, True, fn, allowed, i):
                        for ys in layer(a, False, arg, allowed, n - 1 - i):
                            out.add(union(xs, ys))
        elif n >= 2:
            out.update(layer(a, True, goal, allowed, n - 1))
            if isinstance(goal, tuple):
                c, body = goal
                # A base slot either passes through or becomes the goal
                # of a neutral layer at a. Both cases put it in heads.
                for i in range(2, n):
                    for slots in layer(c, False, body, heads, i):
                        out.update(batch(a, slots, allowed, n - 1 - i, False))
        return out

    batch = batch_search(lambda a, t, s, n: layer(a, True, t, s, n))
    # The outer lambda costs one. An unfilled neutral hole cannot close.
    a, b = target
    result = {n for n in range(1, bound + 1) if () in layer(a, False, b, frozenset(), n - 1)}
    for table in (batch, layer, spines):
        table.cache_clear()
    return result


def examples():
    p, q, r, s = "pqrs"
    f = arrow(p, p)
    g = arrow(f, q, r)
    x = arrow(arrow(f, p), p)
    yield "unfilled hole", arrow(p, q), 9, set()
    yield "shared function", arrow(arrow(f, f, p), f, p), 10, {10}
    yield "two equal binders", arrow(arrow(f, f, p), arrow(p, q), f, f, q), 15, {15}
    yield "ordered arguments", arrow(arrow(r, s), g, f, q, s), 19, {15, 19}
    yield "reversed arguments", arrow(arrow(r, s), g, q, f, s), 19, set()
    yield "higher identity", arrow(x, x), 11, {3, 7, 11}
    yield "missing result", arrow(x, q), 15, set()

    # Counter.A from Ticket/Nonregular.lean
    yield "counter", arrow(arrow(f, p), arrow(p, p, p), p), 18, {14, 18}

    # Alternating.A from Ticket/Alternating.lean
    h = arrow(p, q, r)
    a = arrow(arrow(q, p, q, h, r), arrow(q, h), arrow(q, h))
    yield "alternating", a, 36, {22, 26, 30, 36}

    # Name the four heads F, G, C, H in binder order. Each F opens p,q.
    # H and the C applications take pairs in strict level order. With
    # k >= 2 pairs, k F and k-1 C give 14*k+6 nodes.
    sync = arrow(arrow(h, r), arrow(s, r), arrow(s, p, q, s), arrow(p, q, s), r)
    yield "synchronized", sync, 48, {34, 48}

    # An increment followed by a split. Both decrements need the same
    # counter. The marker must be newer than that counter.
    d, e = "d", "e"
    rest = (arrow(q, q, q), arrow(e, r, q), arrow(d, r), arrow(d, d, d), d, p)
    yield "shared counter", arrow(arrow(arrow(e, d, q), p), *rest), 49, {43, 49}
    yield "marker too old", arrow(arrow(arrow(d, e, q), p), *rest), 49, set()


def compare(target, bound):
    normal = nf_costs(target, bound)
    layers = layer_costs(target, bound)
    if normal != layers:
        raise ValueError((target, bound, normal, layers))
    return normal


def main():
    check_batches()
    for name, target, bound, expected in examples():
        costs = compare(target, bound)
        if costs != expected:
            raise ValueError((name, bound, costs, expected))
        print(f"PASS {name}, order {order(target)}, through {bound} nodes, costs {sorted(costs)}")

    # All ordered implication trees over two atoms, including size zero.
    groups = [["p", "q"]]
    for size in range(1, 6):
        groups.append([(a, b) for i in range(size)
                       for a in groups[i] for b in groups[size - 1 - i]])
    bound = 13
    counts = [[0, 0] for _ in groups]
    for trees in groups:
        for target in trees:
            costs = compare(target, bound)
            counts[order(target)][bool(costs)] += 1
    total = sum(map(len, groups))
    print(f"PASS {total} binary-alphabet types with 0-5 arrows, {total * bound} cost comparisons")
    for k, (empty, nonempty) in enumerate(counts):
        print(f"Order {k} through {bound} nodes, {nonempty} with a proof, {empty} without")
    print("Only the stated finite ranges were tested.")


if __name__ == "__main__":
    main()
