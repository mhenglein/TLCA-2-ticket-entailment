#!/usr/bin/env python3
"""Check supplied normal terms, including false positives for flat token codes.

Run python3 -B scripts/check_fixed_alphabet.py. No bounded search is used to
claim nonexistence. See research/fixed-alphabet/coding.md for the arguments.
"""
from itertools import count, permutations, product

from check_layers import arrow, order


def checked(term, target):
    """Check a closed normal term with de Bruijn levels for support.

    Syntax is name, (function, argument), or (name, domain, body). Each
    new binder must occur. Only a neutral left proof can be applied.
    """
    def infer(t, env):
        if isinstance(t, str):
            ty, level = env[t]
            return ty, {level}, True
        if len(t) == 3:
            name, domain, body = t
            level = len(env)
            if name in env:
                raise ValueError("shadowed binder")
            ty, use, _ = infer(body, {**env, name: (domain, level)})
            if level not in use:
                raise ValueError("unused binder")
            return (domain, ty), use - {level}, False
        fn, arg = t
        f, left, neutral = infer(fn, env)
        a, right, _ = infer(arg, env)
        if not neutral or not isinstance(f, tuple) or f[0] != a:
            raise ValueError("bad application")
        if max(left, default=-1) > max(right, default=-1):
            raise ValueError("newest position missing on right")
        return f[1], left | right, True

    ty, support, _ = infer(term, {})
    if support or ty != target:
        raise ValueError("wrong conclusion")


def apply(head, *args):
    for arg in args:
        head = (head, arg)
    return head


def bind(params, body):
    for x, t in reversed(params):
        body = (x, t, body)
    return body


def bits(q, width):
    return tuple("XY"[int(b)] for b in format(q, f"0{width}b"))


def fixture(i, j, *, mixed=True, wrong=False):
    """Path +j,+i,+j,(-j)*,-j, with binary states and five rule heads."""
    def word(q):
        return bits(q, 3)

    def state(q):
        return arrow(*word(q), "R")

    def inc(q, w, r):
        return arrow(arrow(*w, "D", state(r)), state(q))

    def dec(q, r):
        return arrow(*j, state(r), state(q))

    outer = [("f", inc(0, j, 1)), ("g", inc(1, i, 2)), ("h", inc(2, j, 3)),
             ("loop", dec(3, 3)), ("exit", dec(3, 4)), ("stop", arrow("D", state(4))),
             ("pack", arrow("D", "D", "D")), ("m", "D")]
    target = arrow(*(t for _, t in outer), state(int(wrong)))

    def block(name, letters):
        return [(name + str(k), t) for k, t in enumerate(letters)]

    def names(params):
        return [name for name, _ in params]

    def node(q, head, *args):
        # Nested self-loops need fresh names even though their types agree.
        prefix = "rep" + str(len(steps)) if q == 3 else "q" + str(q)
        params = block(prefix + "_", word(q))
        return bind(params, apply(head, *args, *names(params)))

    old, middle, new = block("x", j), block("y", i), block("z", j)
    xs, ys, zs = map(names, [old, middle, new])
    steps = [xs]
    if mixed:
        for var, letter in middle:
            at = j.index(letter)
            steps.append(xs[:at] + [var] + zs[at + 1:])
    else:
        steps.append(ys)
    steps.append(zs)
    packed = "m"
    for marker in ["mx", "my", "mz"]:
        packed = apply("pack", packed, marker)
    tree = node(4, "stop", packed)
    tree = node(3, "exit", *steps.pop(), tree)
    while steps:
        tree = node(3, "loop", *steps.pop(), tree)
    for q, head, params, marker in [(2, "h", new, "mz"), (1, "g", middle, "my"),
                                    (0, "f", old, "mx")]:
        tree = node(q, head, bind(params + [(marker, "D")], tree))
    return bind(outer, tree), target


def branching_fixture(words):
    """Build all d+1 branches, with one shared family of decrement paths."""
    d = len(words)
    coords = list(range(d))
    j, i = next((j, i) for i in coords for j in range(i)
                if set(words[j]) == set(words[i]))
    # Two common states c and leaf, d splits, 2d² increments and
    # d(2(d-1)-1) private states on the decrement paths.
    size = 4 * d * d - 2 * d + 2
    width = (size - 1).bit_length()
    states, names = count(), count()
    c, leaf = next(states), next(states)
    rules = []

    def state(q):
        return arrow(*bits(q, width), "R")

    def head(*types):
        name = f"f{len(rules)}"
        rules.append((name, arrow(*types)))
        return name

    def fresh(letters):
        return [(f"x{next(names)}", t) for t in letters]

    def node(q, f, *args):
        params = fresh(bits(q, width))
        return bind(params, apply(f, *args, *(x for x, _ in params)))

    paths = []
    for omitted in coords:
        path = []
        q = c
        indices = [b for b in coords if b != omitted]
        for b in indices:
            u = next(states)
            r = leaf if b == indices[-1] else next(states)
            enter = head(*words[b], state(u), state(q))
            loop = head(*words[b], state(u), state(u))
            leave = head(*words[b], state(r), state(u))
            path.append((b, q, u, enter, loop, leave))
            q = r
        paths.append(path)

    branches = []
    for omitted in [None] + coords:
        main = omitted is None
        sequence = (coords + coords[::-1] if main else
                    [b for b in coords if b != omitted for _ in range(2)])
        blocks = [[] for _ in coords]
        packed = "m"
        increments = []
        start = q = next(states)
        for pos, b in enumerate(sequence):
            r = c if pos + 1 == len(sequence) else next(states)
            f = head(arrow(*words[b], "D", state(r)), state(q))
            letters = fresh(words[b])
            marker = f"m{next(names)}"
            blocks[b].append([x for x, _ in letters])
            packed = apply("pack", packed, marker)
            increments.append((q, f, letters + [(marker, "D")]))
            q = r

        tree = node(leaf, "stop", packed)
        for b, q, u, enter, loop, leave in reversed(paths[i if main else omitted]):
            old, new = blocks[b]
            tree = node(u, leave, *new, tree)
            if not main:
                tree = node(u, loop, *old, tree)
            elif b == j:
                # The two j blocks bracket every binder of both i blocks.
                for block in blocks[i]:
                    for x, letter in zip(block, words[i]):
                        at = words[j].index(letter)
                        tree = node(u, loop, *old[:at], x, *new[at + 1:], tree)
            tree = node(q, enter, *old, tree)
        for q, f, params in reversed(increments):
            tree = node(q, f, bind(params, tree))
        branches.append((start, tree))

    root, tree = branches.pop()
    for left, subtree in reversed(branches):
        q = next(states)
        split = head(state(left), state(root), state(q))
        root, tree = q, node(q, split, subtree, tree)
    if next(states) != size or len(rules) != 5 * d * d - 2 * d:
        raise AssertionError("wrong branching instance size")
    outer = rules + [("stop", arrow("D", state(leaf))),
                     ("pack", arrow("D", "D", "D")), ("m", "D")]
    return bind(outer, tree), arrow(*(t for _, t in outer), state(root))


def expect_failure(term, ty, reason):
    try:
        checked(term, ty)
    except ValueError as error:
        if str(error) == reason:
            return
        raise
    raise AssertionError("invalid proof accepted")


def main():
    # Compare state words by passing the fresh variables in binder order.
    count = 0
    for width in range(1, 6):
        for q in range(1 << width):
            letters = bits(q, width)
            params = [("b" + str(i), t) for i, t in enumerate(letters)]
            for r in range(1 << width):
                head = arrow(*bits(r, width), "R")
                ty = arrow(head, *letters, "R")
                term = bind([("u", head)] + params, apply("u", *(x for x, _ in params)))
                if r == q:
                    checked(term, ty)
                else:
                    expect_failure(term, ty, "bad application")
                count += 1
    print(f"PASS {count} equal-width binary state comparisons (widths 1..5)")

    expect_failure(bind([("u", arrow("X", "X", "R")), ("a", "X"), ("b", "X")],
                        apply("u", "b", "a")), arrow(arrow("X", "X", "R"), "X", "X", "R"),
                   "newest position missing on right")
    expect_failure(bind([("a", "X"), ("b", "X")], "b"), arrow("X", "X", "X"),
                   "unused binder")
    expect_failure(*fixture("AB", "BA", wrong=True), "wrong conclusion")
    print("PASS reversed equal labels, missing binder and wrong root rejected")

    words = ["".join(w) for n in range(1, 5) for w in product("AB", repeat=n)]
    valid, mixed = 0, 0
    for j in words:
        term, target = fixture(j, j, mixed=False)
        checked(term, target)
        if order(target) != 3:
            raise AssertionError("wrong order")
        valid += 1
        for i in words:
            if i == j or not set(i) <= set(j):
                continue
            term, target = fixture(i, j)
            checked(term, target)
            if order(target) != 3:
                raise AssertionError("wrong order")
            mixed += 1
    print(f"PASS {valid} same-coordinate positive terms at order 3")
    print(f"PASS {mixed} mixed-code false positives at order 3 (nonempty binary words through length 4)")
    # Move the only colliding pair through every pair of positions at d=5.
    cases = [("", "")] + list(product(("", "A", "AAA"), repeat=3))
    cases += list(permutations(("", "A", "B", "AB", "BAAB")))
    for assignment in cases:
        term, target = branching_fixture(assignment)
        checked(term, target)
        if order(target) != 3:
            raise AssertionError("wrong branching target order")
    print(f"PASS {len(cases)} full d+1 branch false positives at order 3 (d=2,3,5)")
    higher = arrow(arrow(arrow(arrow("A", "B"), "D", "R"), "R"), "R")
    if order(higher) != 4:
        raise AssertionError("order increase missed")
    print("PASS one order-one counter under an increment gives order 4")


if __name__ == "__main__":
    main()
