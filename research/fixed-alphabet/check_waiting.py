#!/usr/bin/env python3
"""Finite checks of future signatures and substitution in waiting.md."""

from collections import Counter
from itertools import combinations_with_replacement, product


def words(letters, bound):
    for size in range(bound+1):
        for letters_tuple in product(letters, repeat=size):
            yield "".join(letters_tuple)


def require(statement):
    if not statement:
        raise AssertionError("invalid waiting certificate")


def route(wait, future):
    """Indices of all greedy matches, even if the last request fails."""
    steps = []
    for event in wait:
        index = future.find(event, steps[-1]+1 if steps else 0)
        if index < 0:
            break
        steps.append(index)
    return steps


def simultaneous(future, waits):
    """Independent forward advancement. Use a separate position for failure."""
    ready = {}
    for index, signal in enumerate(future + "#"):
        for job, wait in enumerate(waits):
            if not wait:
                ready.setdefault(job, index)
        waits = [wait.removeprefix(signal) for wait in waits]
    return tuple(ready.get(i, len(future)+1) for i in range(len(waits)))


def signature(future, waits):
    positions = set()
    for wait in waits:
        positions.update(route(wait, future))
    return "".join(future[i] for i in sorted(positions))


def ranks(ready):
    order = {v: i for i, v in enumerate(sorted(set(ready)))}
    return tuple(order[t] for t in ready)


def signature_tests():
    total = shortened = shared = 0
    for alphabet, length, depth in (("a", 12, 4), ("ab", 10, 3), ("abc", 7, 2)):
        waits = list(words(alphabet, depth))
        seen = {}
        for future in words(alphabet, length):
            code = signature(future, waits)
            require(len(code) <= (depth+1)**len(alphabet)-1)
            times = simultaneous(future, waits)
            after = simultaneous(code, waits)
            require(ranks(times) == ranks(after))
            require([t <= len(future) for t in times] == [t <= len(code) for t in after])
            if code in seen:
                require(ranks(times) == seen[code])
                shared += 1
            seen[code] = ranks(times)
            total += 1
            shortened += int(len(code) < len(future))
    print(f"PASS {total} signal words, {shortened} shorter signatures, {shared} repeat visits")


def splice_tests():
    """Compare all equal-energy two-credit residual examples.

    The gap alphabet is {a}. A pending b is inert there but may mature
    on the future. Include cases replacing a new inert unit by ready stock.
    """
    repeated = replaced = 0
    types = tuple(words("ab", 2))
    stocks = list(combinations_with_replacement(types, 2))
    for suffix in words("ab", 4):
        ready = {stock: sorted(simultaneous(suffix, stock)) for stock in stocks}
        for gap in ("a", "aa", "aaa"):
            if signature(gap + suffix, types) != signature(suffix, types):
                continue
            def hist(stock, future):
                times = ranks(simultaneous(future, types))
                return Counter(times[types.index(t)] for t in stock if t.startswith("a"))
            past = {x: hist(x, gap+suffix) for x in stocks}
            later = {x: hist(x, suffix) for x in stocks}
            frozen = {x: Counter(t for t in x if t.startswith("b")) for x in stocks}
            for x, y in product(stocks, repeat=2):
                if past[x] != later[y] or not frozen[x] <= frozen[y]:
                    continue
                require(all(a <= b for a, b in zip(ready[x], ready[y])))
                repeated += 1
                replaced += int(frozen[x] != frozen[y])
    print(f"PASS {repeated} equal-record substitutions, {replaced} replacing extra inert credits")


def delayed_repeat():
    def can_pay(word):
        # The same token needs a mandatory A before B can unlock its last A.
        phase = 0
        for letter in word:
            if letter == "B":
                if phase == 1:
                    phase = 2
            elif phase in (0, 2):
                phase += 1
            else:
                return False
        return True

    require(can_pay("ABA") and not can_pay("AAB") and not can_pay("BAA"))
    print("PASS one renewable source accepts ABA and rejects AAB and BAA")


if __name__ == "__main__":
    signature_tests()
    splice_tests()
    delayed_repeat()
