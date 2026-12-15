#!/usr/bin/env python3
"""Finite tests of the reserve arguments in paths.md and loops.md.

Operations have a source and a tuple of outputs. Inputs are distinct by
count, even with repeated types. The reference execution below instead
keeps individual slots. This tests supplied walks, not a decision procedure.
"""
from collections import Counter
from itertools import product
from typing import NamedTuple


class Edge(NamedTuple):
    src: int
    dst: int
    letter: str = ""
    ops: tuple = ()
    supply: tuple = ()


def require(ok):
    if not ok:
        raise AssertionError("invalid path certificate")


def play(start, path, compulsory, menu):
    """Remove all sources before making any of the new slots available."""
    stock = list(start)
    state = path[0].src
    for edge in path:
        require(edge.src == state)
        state = edge.dst
        require(edge.letter not in compulsory or edge.ops)
        require(not (edge.supply and edge.letter))
        pending = list(edge.supply)
        for t, outputs in edge.ops:
            require((edge.letter, t, outputs) in menu)
            if t not in stock:
                raise ValueError("source missing before batch")
            stock.remove(t)
            pending.extend(outputs)
        stock.extend(pending)
    return Counter(stock)


def trace(path, goal, compulsory):
    """Backward credit allocation, using supplies before passes."""
    need = Counter(goal)
    kept = []
    for edge in reversed(path):
        need -= Counter(edge.supply)
        selected = []
        for op in edge.ops:
            out = Counter(op[1])
            if need & out:
                need -= out
                selected.append(op)
        if not selected and edge.letter in compulsory:
            selected.append(edge.ops[0])
        need.update(t for t, _ in selected)
        kept.append(edge._replace(ops=tuple(selected)))
    return need, list(reversed(kept))


def projections(edges):
    menu = set()
    for edge in edges:
        for t, out in edge.ops:
            menu.add((edge.letter, t, out))
            menu.add((edge.letter, t, ()))
            menu.update((edge.letter, t, (u,)) for u in out)
    return menu


def activation(depth, h, goal, old, order, dropped):
    """Reach a payable source only through previous optional steps.

    Every original optional batch exhausts the moving stock, so merely
    appending a duplicate operation without first trimming would fail.
    The first payable step can itself be deleted by the shortening.
    """
    size = sum(goal.values()) + 2*h + 1
    stock = ["old"] * old + [0] * size
    prefix = [Edge(0, 0, "b", (("old", ()),)) for _ in range(old)]
    route = []
    for r in range(depth):
        op = (r, (r+1, "junk"))
        prefix.append(Edge(r, r+1, "c", (op,) * size))
        route.append((r, (r+1,)))
    # An older small source pays a different compulsory letter at the
    # beginning. No descendant of the large stock can pay it.
    compulsory = {"a", "b"}
    first = Edge(depth, depth, "a", ((depth, ()),))
    rest = []
    for admit in order:
        if admit:
            rest.append(Edge(depth, depth, supply=("payload",)))
        else:
            rest.append(first)
    original = prefix + [first] + rest
    menu = projections(original)
    require(not (goal - play(stock, original, compulsory, menu)))

    # Remove the activating step or an arbitrary later payment.
    suffix = [first] + rest
    require(suffix[dropped].letter == "a")
    short = suffix[:dropped] + suffix[dropped+1:]
    require(len(short) == h)
    need, kept = trace(short, goal, compulsory - {"a"})
    incoming, trimmed = trace(prefix, need, compulsory)
    require(incoming[0] + h <= size)
    for i, op in enumerate(route, start=old):
        trimmed[i] = trimmed[i]._replace(ops=trimmed[i].ops + (op,)*h)
    for i, edge in enumerate(kept):
        if edge.letter == "a" and not edge.ops:
            kept[i] = edge._replace(ops=((depth, ()),))
    actual = play(stock, trimmed + kept, compulsory, menu)
    require(not (goal - actual))


def activation_tests():
    tested = 0
    for depth, h, old in product(range(4), range(1, 6), range(3)):
        for order in product(range(2), repeat=h):
            goal = Counter({depth: h, "payload": sum(order)})
            for dropped, kind in enumerate((0,) + order):
                if not kind:
                    activation(depth, h, goal, old, order, dropped)
                    tested += 1
    print(f"PASS {tested} reserve replays, including deletion of the activating step")


def delayed_tests():
    """Run rooted trees whose parent edges can be later than their children.

    A recurring source at the end of each period feeds a chain. Extra
    nonnegative supply is allowed. A separate balanced cycle uses two
    tokens and an untouched visit slot is required throughout.
    """
    tested = 0
    for depth in range(1, 6):
        for timing in product(range(3), repeat=depth):
            menu = set()
            for i in range(depth):
                menu.add((str(timing[i]), i, (i+1,)))
            for j in range(3):
                menu.add((str(j), "reserve", ()))
            menu.update([("c", "left", ("right",)), ("d", "right", ("left",))])
            stock = ["visit", "left", "right", "surplus"] + ["reserve"] * (3*depth)
            for period in range(depth+2):
                edges = []
                for j in sorted(set(timing)):
                    ops = [(i, (i+1,)) for i, label in enumerate(timing)
                           if i < period and label == j]
                    if not ops:
                        ops.append(("reserve", ()))
                    edges.append(Edge(0, 0, str(j), tuple(ops)))
                edges.extend([Edge(0, 0, "c", (("left", ("right",)),)),
                              Edge(0, 0, "d", (("right", ("left",)),)),
                              Edge(0, 0, supply=(0, "extra"))])
                result = play(stock, edges, {"0", "1", "2", "c", "d"}, menu)
                require(result["visit"] == result["surplus"] == 1)
                if period >= depth:
                    require(not (Counter(stock) - result))
                stock = list(result.elements())
            tested += 1
    print(f"PASS {tested} schedules with delayed inputs, balanced payments and surplus")

    try:
        play([0], [Edge(0, 0, "a", ((0, (1,)), (1, ())))],
             {"a"}, {("a", 0, (1,)), ("a", 1, ())})
    except ValueError as e:
        require(str(e) == "source missing before batch")
    else:
        raise AssertionError("sequential reuse of outputs accepted")
    print("PASS same-step reuse rejected")


if __name__ == "__main__":
    activation_tests()
    delayed_tests()
