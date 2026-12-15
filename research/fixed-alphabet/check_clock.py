#!/usr/bin/env python3
"""Finite checks of clock.md.

Check explicit closed normal terms and two invalid uses of C.
Compare exact increasing lists of positions with the simultaneous
stock rules. A support family records every subset of positions
whose coverage can be required. Check the deletion counts separately.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement, count, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from check_fixed_alphabet import apply, bind, bits, checked
from check_layers import arrow, order


LETTERS = "ABCD"
CLOCK = "ABA"
TESTS = [CLOCK[:i] + x for i in range(1, len(CLOCK)+1) for x in "CD"]
# A one-letter call denotes a capacity of two for that letter.
CALLS = TESTS + list(LETTERS)


def require(condition, case):
    if not condition:
        raise AssertionError(case)


def lower_demands(masks):
    """Allow arbitrary ignored positions, retaining distinct position identities."""
    result = set()
    for mask in masks:
        part = mask
        while part:
            result.add(part)
            part = (part-1) & mask
        result.add(0)
    return result


def direct(prefix, call):
    """A capacity can repeat its only available position."""
    words = (call, call+call) if len(call) == 1 else (call,)
    for word in words:
        for indices in combinations(range(len(prefix)), len(word)):
            if "".join(prefix[i] for i in indices) == word:
                yield sum(1 << i for i in indices)


def phases_and_calls(ctx):
    """Downward scan. Also check eligibility at every prefix directly."""
    j = 0
    last = {"C": -1, "D": -1}
    seen = set()
    phases = [0]
    choices = {}
    for i in range(len(ctx)+1):
        if i:
            letter = ctx[i-1]
            seen.add(letter)
            if letter in last:
                last[letter] = j
            if j < len(CLOCK) and letter == CLOCK[j]:
                j += 1
            phases.append(j)
        for call in CALLS:
            if len(call) == 1:
                eligible = call in seen
            else:
                eligible = last[call[-1]] >= len(call)-1
            masks = tuple(direct(ctx[:i], call))
            require(bool(masks) == eligible, (ctx, i, call))
            if masks:
                choices[i, call] = masks
    return phases, choices


def issue(call):
    # *a is raw e(a). A word ending C,D is t(i,x). Its nonempty
    # proper prefixes are w units. The last letter is paid first.
    return ("*"+call,)*2 if len(call) == 1 else (call,)


@cache
def spend(stock, letter, j):
    """Pay with any batch of old slots. New outputs enter only on return."""
    if not stock:
        return (((), False),)
    slot, rest = stock[0], stock[1:]
    out = set()
    for left, used in spend(rest, letter, j):
        if slot.startswith("*") or slot[-1] in "CD" or len(slot) <= j:
            out.add(((slot,)+left, used))
        if slot == "*"+letter:
            out.add((left, True))
        elif slot[-1] == letter and len(slot)-1 <= j:
            over = (slot[:-1],) if len(slot) > 1 else ()
            out.add((over+left, True))
    return tuple(out)


def step(states, letter, j, index):
    """An empty batch records an uncovered position."""
    return {(tuple(sorted(left)), mask | (int(used) << index))
            for stock, mask in states
            for left, used in spend(stock, letter, j)}


def numerical(ctx, phases, arrivals):
    states = {((), 0)}
    for i in range(len(ctx), -1, -1):
        born = tuple(t for at, call in arrivals if at == i for t in issue(call))
        if born:
            states = {(tuple(sorted(stock+born)), m) for stock, m in states}
        if i:
            states = step(states, ctx[i-1], phases[i-1], i-1)
    # Unused t units may be completed independently by the issuing guard.
    return lower_demands(mask for _, mask in states)


def linear_cases():
    guards = cases = 0
    for length in range(6):
        for letters in product(LETTERS, repeat=length):
            ctx = "".join(letters)
            phases, choices = phases_and_calls(ctx)
            guards += (length+1)*len(CALLS)
            for call_count in range(3):
                for arrivals in combinations_with_replacement(choices, call_count):
                    exact = {0}
                    for call in arrivals:
                        exact = {x | y for x in exact for y in choices[call]}
                    result = numerical(ctx, phases, arrivals)
                    require(lower_demands(exact) == result, (ctx, arrivals))
                    cases += 1
    print(f"PASS {guards} eligibility comparisons and {cases} linear support families")


def arms(common, branch):
    """One call after either zero or one local binders on this arm."""
    n = len(common)
    shared = (1 << n)-1
    for extra in [""] + list(LETTERS):
        phases, choices = phases_and_calls(common+extra)
        for (at, call), masks in choices.items():
            if at != n+len(extra):
                continue
            # The two local positions have different bits in the joint support.
            exact = {(m & shared) | ((m & ~shared) << branch) for m in masks}
            states = {(issue(call), 0)}
            if extra:
                states = step(states, extra, phases[n], n+branch)
            yield (extra, call), exact, states


def split_cases():
    cases = 0
    for n in range(4):
        for letters in product(LETTERS, repeat=n):
            common = "".join(letters)
            phases, _ = phases_and_calls(common)
            for left, right in product(arms(common, 0), arms(common, 1)):
                exact = lower_demands(x | y for x in left[1] for y in right[1])
                states = {(tuple(sorted(s+t)), x | y)
                          for s, x in left[2] for t, y in right[2]}
                for i in reversed(range(n)):
                    states = step(states, common[i], phases[i], i)
                result = lower_demands(mask for _, mask in states)
                require(exact == result, (common, left[0], right[0]))
                cases += 1
    print(f"PASS {cases} split support families with independent local positions")


def script_term(direct_vars, early):
    """Two arms, shared clocks, a capacity of two and one controller state."""
    q = arrow("X", "R")
    checker = arrow("L", "Y", "R")
    outer = [("pack", arrow("M", "M", "M")), ("stop", arrow("M", q)),
             ("split", arrow(q, q, q)), ("call", arrow(checker, q, q)),
             ("pair", arrow("C", "C", "L", "Y", "R"))]
    for a in LETTERS:
        outer.append(("+"+a, arrow(arrow(a, "M", q), q)))
    for i, test in enumerate(TESTS):
        tag = arrow(*("UV"[int(b)] for b in format(i, "03b")), "E")
        outer.extend([("gate"+test, arrow(*test, tag)), ("read"+test, arrow(tag, q, q))])
        if direct_vars:
            outer.append(("plain"+test, tag))
    outer.append(("m", "M"))

    scope = "CABACD"
    packed = "m"
    for i in range(len(scope)):
        packed = apply("pack", packed, f"m{i}")
    children = []
    for x in "CD":
        term = apply("stop", packed)
        if x == "C":
            pair = ("d", "L", apply("pair", "x0", "x4", "d"))
            term = apply("call", pair, term)
        for test in TESTS:
            if test[-1] != x:
                continue
            if direct_vars:
                term = apply("read"+test, "plain"+test, term)
            positions = [f"x{i}" for i in range(1, len(test))]
            data = "x4" if x == "C" else "x5"
            if early and test == "ABAC":
                data = "x0"  # Predates the mandatory clock prefix.
            gate = apply("gate"+test, *positions, data)
            term = apply("read"+test, gate, term)
        children.append(term)
    term = apply("split", *children)
    for i, a in reversed(list(enumerate(scope))):
        term = apply("+"+a, bind([(f"x{i}", a), (f"m{i}", "M")], term))
    return bind(outer, term), arrow(*(t for _, t in outer), q)


def nested_term(defect):
    """L(2,O), one clock A, one colour C and a binary addition checker."""
    goal = 15 if defect else 16
    sizes = set()

    def visit(size):
        if size in sizes:
            return
        sizes.add(size)
        if size > 2:
            visit(size//2)
            visit(size-size//2)

    visit(goal)
    width = len(sizes).bit_length()
    states = {size: arrow(*bits(i, width), "R")
              for i, size in enumerate([0] + sorted(sizes))}
    q = states[0]
    tag = arrow("U", "E")
    outer = [("pack", arrow("M", "M", "M")), ("stop", arrow("M", q)),
             ("gate", arrow("A", "C", tag)), ("read", arrow(tag, q, q)),
             ("call", arrow(arrow("L", states[goal]), q, q))]
    for a in "ACO":
        outer.append(("+"+a, arrow(arrow(a, "M", q), q)))
    for size in sorted(sizes):
        args = ["O"]*size if size <= 2 else [
            arrow("L", states[size//2]), arrow("L", states[size-size//2])]
        outer.append((f"node{size}", arrow(*args, "L", states[size])))
    outer.append(("m", "M"))

    steps = []

    def introduce(letter):
        name = f"x{len(steps)}"
        steps.append((letter, name))
        return name

    clock = introduce("A")
    prefix = [introduce("C") for _ in range(2)]
    # The shortened first loop leaves its second scratch position
    # available for the outer loop, along with its two new outputs.
    pay = prefix[1:] if defect else []
    for token in prefix[:1 if defect else 2]:
        steps.append(("read", token))
        pay.extend(introduce("C") for _ in range(2))
    data = []
    for token in pay:
        steps.append(("read", token))
        for inner in [introduce("C"), introduce("C")]:
            steps.append(("read", inner))
            data.extend(introduce("O") for _ in range(2))
    require(len(data) == (12 if defect else 16), "generator size")
    packed = "m"
    for step, var in steps:
        if step != "read":
            packed = apply("pack", packed, "m"+var)

    names = count()

    def capacity(items):
        size = len(items)
        d = f"d{next(names)}"
        args = items if size <= 2 else [capacity(items[:size//2]), capacity(items[size//2:])]
        return d, "L", apply(f"node{size}", *args, d)

    proof = capacity(data + [data[-1]]*(goal-len(data)))
    term = apply("call", proof, apply("stop", packed))
    for step, var in reversed(steps):
        if step == "read":
            term = apply("read", apply("gate", clock, var), term)
        else:
            term = apply("+"+step, bind([(var, step), ("m"+var, "M")], term))
    return bind(outer, term), arrow(*(t for _, t in outer), q)


def typing_cases():
    for direct_vars in [False, True]:
        term, target = script_term(direct_vars, False)
        require(order(target) == 3, "script order")
        checked(term, target)
        try:
            checked(*script_term(direct_vars, True))
        except ValueError as exc:
            require(str(exc) == "newest position missing on right", str(exc))
        else:
            raise AssertionError("accepted a test using data older than its clocks")
    print("PASS two order-three split proofs and two rejected early-position arguments")
    for defect in [False, True]:
        term, target = nested_term(defect)
        require(order(target) == 3, "generator order")
        checked(term, target)
    print("PASS order-three generator proofs with 16 outputs at capacity 16 and 12 at 15")


def deletion_cases():
    """Check the counts, without enumerating controller words or whole loops."""
    cases = 0
    for k in range(1, 6):
        for q in range(1, 11):
            i = 6
            first = 2**(2**(i-1))
            require(first >= 4*q**(k+3), (k, q))
            lengths = sorted({1, q, q//2+1})
            for j in range(i+1, i+k+1):
                for periods in product(lengths, repeat=k):
                    for multiple in range(1, q+1):
                        ell = multiple * prod(periods)
                        size, removed = first, ell
                        require(0 < removed < size, (k, q, ell))
                        for level, period in enumerate(periods, start=i+1):
                            removed = removed*size - (ell if level == j else 0)
                            size *= size
                            ok = (0 < removed < size and removed % period == 0
                                  and removed//period <= size//(2*q*q))
                            require(ok, (k, q, periods, j, ell, level))
                        cases += 1
    print(f"PASS {cases} arithmetic checks of nested deletion profiles")


if __name__ == "__main__":
    typing_cases()
    linear_cases()
    split_cases()
    deletion_cases()
