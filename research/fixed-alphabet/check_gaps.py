#!/usr/bin/env python3
"""Check the explicit proofs, possible preceding arrows and exposures in gaps.md.

Run python3 -B research/fixed-alphabet/check_gaps.py from the repository root.
The checks cover six supplied proofs. They do not search for shorter proofs
or enumerate the possible annotations of a proof.
"""
from collections import Counter, defaultdict
from pathlib import Path
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from check_fixed_alphabet import apply, bind, checked
from check_layers import arrow, order


def require(condition):
    if not condition:
        raise AssertionError("invalid gap example")


def domains(t):
    while isinstance(t, tuple):
        yield t[0]
        t = t[1]


def measure(term, normal=True):
    """Count Ticket.NF constructors, then maximum constructors on one path."""
    if isinstance(term, str):
        return 1 + normal, 1 + normal
    if len(term) == 3:
        require(normal)
        size, height = measure(term[2])
        return size + 1, height + 1
    left, hl = measure(term[0], False)
    right, hr = measure(term[1])
    return left + right + 1 + normal, max(hl, hr) + 1 + normal


def expected_cost(outer_count, r, m, d):
    """Independently sum the cost of the spines and the forced leaf counts."""
    length = r + m + 1
    count = 2**d

    def atomic_spine(arity):
        return 2 + 3*arity

    # K with its own arguments other than the word subproofs.
    total = 2 + (1 + 3*r) + 2*(1 + r)
    for i in range(1, r+1):
        for e in (1, 2):
            total += 4*(count-1)  # internal J nodes
            total += sum(atomic_spine(length + i + m - j) for j in range(1, m))
            if e == 2:
                total += atomic_spine(length + i + 2)
            total += (count - (m-1) - (e == 2))*atomic_spine(i + m)
    total += r*(m+2)  # G abstractions
    total += 2 + (4 + 3*r) + 2*(3 + r) + 2*r*atomic_spine(length)
    return total + outer_count


def check_predecessors(outer, blocks, slots, m, d):
    """Walk all preceding arrows on the outer head spines, ignoring timing."""
    pred = defaultdict(set)
    for _, head in outer:
        while isinstance(head, tuple):
            pred[head[1]].add(head)
            head = head[1]

    def labels(t):
        return {v[0] for v in pred[t]}

    for i, block in enumerate(blocks, 1):
        g = block[0][1]
        for e in (1, 2):
            source = slots[i, e, m-1]
            require(labels(source) == ({g, "C", "D"} if e == 2 else {g, "C"}))
            todo = [(source, False)]
            seen = set()
            while todo:
                node, crossed = todo.pop()
                if (node, crossed) in seen:
                    continue
                seen.add((node, crossed))
                require(labels(node) <= ({"A", "B", "M"} if crossed else {"C", "D", g}))
                todo.extend((v, crossed or v[0] == g) for v in pred[node])

    # A C or D layer could end with a functional argument, a C or D
    # argument or a variable. The other atomic arguments cannot use it.
    possible = {"C", "D"}
    for target in pred:
        if any(a not in {"A", "B", "M"} for a in labels(target)):
            possible.add(target)
    require(len(possible - set(slots.values())) <= 12*len(blocks)*(d+1) + 10)


class Neutral(NamedTuple):
    newest: int
    result: object
    children: tuple = ()


def check_exposure(outer, blocks, body, slots, m, count):
    """All subterms of the given X body are variable-headed."""
    bindings = outer + [item for block in blocks for item in block]
    env = {v: Neutral(idx, t) for idx, (v, t) in enumerate(bindings)}

    def parse(expr):
        if isinstance(expr, str):
            return env[expr]
        fn, arg = map(parse, expr)
        require(fn.newest <= arg.newest and fn.result[0] == arg.result)
        return Neutral(arg.newest, fn.result[1], (fn, arg))

    def expose(slot, position):
        # Keep a neutral proof using older positions as one hole.
        if slot.newest < position:
            yield slot
        else:
            for child in slot.children:
                yield from expose(child, position)

    holes = [parse(body)]
    for i in range(len(blocks), 0, -1):
        for j, (name, _) in reversed(list(enumerate(blocks[i-1]))):
            current = env[name].newest
            require(max(x.newest for x in holes) == current)
            holes = [z for x in holes for z in expose(x, current)]
            stock = Counter(x.result for x in holes)
            if j == m+1:  # the final D, including the exposure of the X body
                require(stock[slots[i, 1, m-1]] == count)
                require(stock[slots[i, 2, m-1]] == count-1)
            if j == 2:  # all the C,D positions in this block have been processed
                require(all(stock[slots[i, e, s]] for s in range(m) for e in (1, 2)))
            if j == 0:  # the pair of g positions has been processed
                require(not any(stock[slots[i, e, s]] for s in range(m) for e in (1, 2)))


def fixture(r, p, d):
    u = "CD"*p
    m = len(u)
    length = r + m + 1
    count = 2**d
    require(r >= 1 and p >= 1 and count >= m+1)
    width = (2*r*(d+1)-1).bit_length()
    g = ("AB"*r)[:r]

    def word(i, e, k):
        index = (2*(i-1) + e-1)*(d+1) + k
        bits = ["AB"[int(b)] for b in format(index, f"0{width}b")]
        return arrow(*bits, "E")

    slots = {}
    blocks = []
    args_h = ["C", "D", "M"]
    args_k = ["M"]
    early = [("c", "C"), ("b", "D"), ("m0", "M")]
    left = ["c", "b", "m0"]
    right = ["last"]
    vs, js, fs, ps, os = [], [], [], [], []
    for i, a in enumerate(g, 1):
        early.extend([(f"a{i}", a), (f"m{i}", "M")])
        left.append(f"a{i}")
        right.append(f"first{i}")
        args_h.append(a)
        args_k.append(a)
        block = [(f"first{i}", a), (f"second{i}", a)]
        block += [(f"x{i},{j}", x) for j, x in enumerate(u)]
        blocks.append(block)
        gs = [f"second{j}" for j in range(1, i+1)]
        xs = [name for name, _ in block[2:]]
        for e in (1, 2):
            suffix = f"{i}/{e}"
            result = word(i, e, 0)
            for j in range(m):
                slots[i, e, j] = arrow(*u[j:], result)
            vs.append(("V"+suffix, arrow(*("M"*length), result)))
            left.append(apply("V"+suffix, *([f"m{i}"]*length)))
            args_h.append(result)
            args_k.append(word(i, e, d))
            fs.append(("F"+suffix, arrow(*g[:i], slots[i, e, 0])))
            leaves = []
            for j in range(1, m):
                name = f"P{suffix}/{j}"
                ps.append((name, arrow(*("M"*length), *g[:i], slots[i, e, j])))
                leaves.append(apply(name, *(["last"]*length), *gs, *xs[j:]))
            if e == 2:
                name = f"O{i}"
                os.append((name, arrow(*("M"*length), *g[:i], "D", "D", result)))
                leaves.append(apply(name, *(["last"]*length), *gs, xs[-1], xs[-1]))
            leaves += [apply("F"+suffix, *gs, *xs)] * (count - len(leaves))
            for k in range(1, d+1):
                name = f"J{suffix}/{k}"
                child = word(i, e, k-1)
                js.append((name, arrow(child, child, word(i, e, k))))
                leaves = [apply(name, a, b) for a, b in zip(leaves[::2], leaves[1::2])]
            require(len(leaves) == 1)
            right.extend(leaves)

    inner = [item for block in blocks for item in block]
    argument = arrow(*(t for _, t in inner), "X")
    outer = [("H0", arrow(*args_h, argument, "Z")), ("K", arrow(*args_k, "X"))]
    outer += vs + js + early + fs + ps + os + [("last", "M")]
    body = apply("K", *right)
    term = bind(outer, apply("H0", *left, bind(inner, body)))
    target = arrow(*(t for _, t in outer), "Z")
    checked(term, target)
    require(order(target) == 3)
    require({z for x in domains(target) for y in domains(x) for z in domains(y)} == set("ABCD"))
    cost, height = measure(term)
    require(cost == expected_cost(len(outer), r, m, d))
    check_predecessors(outer, blocks, slots, m, d)
    check_exposure(outer, blocks, body, slots, m, count)
    print(f"PASS r={r} p={p} d={d} cost={cost} height={height} T_counts={count},{count-1}")


if __name__ == "__main__":
    for params in [(1, 1, 2), (2, 2, 3), (3, 4, 4), (5, 8, 6), (3, 11, 7), (10, 3, 5)]:
        fixture(*params)
