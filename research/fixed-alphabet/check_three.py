#!/usr/bin/env python3
"""Check the transfer case of the payment chain in three.md.

Use three letters and three slot types. Assume monotonicity and the two
crossing laws on the displayed sets. Try every possible new singleton
type at each transfer, assuming that projection persists on larger sets.
The tables need not arise from layers. This checks the available letters
only, without constructing stock paths or proving any length bound.
"""
from collections import Counter
from itertools import combinations, product
from typing import NamedTuple


LETTERS = range(3)
TYPES = range(3)


class Menu(NamedTuple):
    first: tuple  # D(a,t,S_h) holds exactly when first[t] <= h
    fixed: tuple  # an ordinary edge is possible only at a fixed point


def menus(sizes, crossings, letter):
    """Relabel slots so each S_h is the initial segment of size sizes[h]."""
    steps = [h for h, a in enumerate(crossings, 1) if a == letter]
    # The final possible threshold means never available on this chain.
    for first in product(range(len(sizes) + 1), repeat=len(TYPES)):
        for h in steps:
            # Phi_a(S_{h-1}) = S_h, with no new D at S_h for this letter.
            reached = set(range(sizes[h-1])) | {t for t in TYPES if first[t] < h}
            if reached != set(range(sizes[h])) or h in first:
                break
        else:
            fixed = tuple(all(t < size or first[t] > h for t in TYPES)
                          for h, size in enumerate(sizes))
            yield Menu(first, fixed)


def check_table(sizes, crossings, table, counts):
    ordinary = [{a for a in LETTERS if table[a].fixed[h]} for h in range(len(sizes))]

    def require(condition):
        if not condition:
            raise AssertionError((sizes, crossings, table))

    def follow(i, a, t, depth, exceptions):
        j = table[a].first[t]
        require(j <= i)
        # At depth zero use the retained ordinary edge. Later transfers
        # use retained crossings. At j=0 the chain ends without a transfer.
        outputs = range(sizes[j-1], sizes[j]) if j else (None,)
        for u in outputs:
            extra = exceptions
            relaxed = set() if depth else {a}
            if j:
                b = crossings[j-1]
                require(b != a and table[b].first[u] < j)
                relaxed.add(b)
            for h in range(i, j-1, -1):
                if depth:
                    require(a not in ordinary[h])
                elif a in ordinary[h]:
                    require(t < sizes[h] and table[a].first[t] <= h)
                if j:
                    require(u < sizes[h] and table[b].first[u] <= h)
                unpaid = ordinary[h] - relaxed
                if len(unpaid) > 1:
                    require(len(unpaid) == 2 and j == 0 and h == i)
                    extra += 1
                    require(extra <= 1)
            if j:
                follow(j-1, b, u, depth+1, extra)
            else:
                counts["routes"] += 1
                counts["exception"] += extra
                counts["three"] += depth == 3

    for i in range(1, len(sizes)):
        for a in ordinary[i]:
            for t in TYPES:
                if 0 < table[a].first[t] <= i:
                    counts["starts"] += 1
                    follow(i, a, t, 0, 0)


def main():
    counts = Counter()
    for d in range(1, len(TYPES)+1):
        for sizes in combinations(range(len(TYPES)+1), d+1):
            for crossings in product(LETTERS, repeat=d):
                choices = [menus(sizes, crossings, a) for a in LETTERS]
                for table in product(*choices):
                    counts["tables"] += 1
                    check_table(sizes, crossings, table, counts)
    print(f'PASS {counts["tables"]} chains with crossing labels and threshold tables')
    print(f'PASS {counts["starts"]} activations requiring an initial transfer')
    print(f'PASS {counts["routes"]} routes, including {counts["three"]} with three transfers')
    print(f'PASS {counts["exception"]} routes with one exceptional block, none with more')


if __name__ == "__main__":
    main()
