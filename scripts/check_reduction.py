#!/usr/bin/env python3
"""Small independent tests for the paper's complexity reduction.

Each rule is an outer binder. Its key is its result atom, and its premises
are atomic argument types. The test saturates exact sets of used positions
without consulting the truth assignments. This is exponential test code.
"""
from itertools import combinations_with_replacement, product


def binders(n, clauses, loop):
    signs = [f"S{i}" for i in range(1, n + 1)]
    atoms = [f"C{j}" for j in range(len(clauses))]
    out = [("R", ("R",))] if loop else []
    out += [("R", ("D", *signs, "Y")),
            ("D", (*[s for s in signs for _ in range(2)], "Z"))]
    for i, s in enumerate(signs, 1):
        for lit in (i, -i):
            args = [f"L{j}" for j, clause in enumerate(clauses) for x in clause if x == lit]
            out.append((s, (*args, "Y")))
    out += [(f"L{j}", (a, "Y")) for j, a in enumerate(atoms)]
    out += [(x, ()) for x in (*atoms, "Y", "Z", *atoms, "Y")]
    return out


def proofs(rules):
    # For each result and support store all ways to obtain it. A dependency
    # cycle on the way to a finite derivation gives unboundedly many proofs.
    by_type = {r: set() for r, _ in rules}
    children = {}
    changed = True
    while changed:
        changed = False
        for i, (r, args) in enumerate(rules):
            partials = {1 << i: set()}
            for a in args:
                extended = {}
                for left, prev in partials.items():
                    for arg in by_type[a]:
                        if left.bit_length() <= arg.bit_length():
                            deps = extended.setdefault(left | arg, set())
                            deps.update(prev)
                            deps.add((a, arg))
                partials = extended
            for mask, deps in partials.items():
                if mask not in by_type[r]:
                    by_type[r].add(mask)
                    changed = True
                children.setdefault((r, mask), set()).update(deps)
    root = ("R", (1 << len(rules)) - 1)
    if root not in children:
        return False, False
    done = set()

    def cycle(q, path):
        if q in path:
            return True
        if q in done:
            return False
        if any(cycle(p, path | {q}) for p in children[q]):
            return True
        done.add(q)
        return False

    return True, cycle(root, set())


def sat(n, clauses):
    return any(all(any(values[abs(lit)-1] == (lit > 0) for lit in clause)
                   for clause in clauses)
               for values in product([False, True], repeat=n))


def main():
    total = positive = 0
    for n in (1, 2):
        lits = [s*i for i in range(1, n+1) for s in (1, -1)]
        pool = list(combinations_with_replacement(lits, 3))
        for size in (1, 2, 3):
            for clauses in combinations_with_replacement(pool, size):
                yes = sat(n, clauses)
                for loop in (False, True):
                    actual = proofs(binders(n, clauses, loop))
                    if actual != (yes, yes and loop):
                        raise ValueError((n, clauses, loop, actual, yes))
                total += 1
                positive += yes
    print(f"PASS {total} formulas, {positive} satisfiable, {total-positive} unsatisfiable")
    print(f"PASS {2*total} exact-support tests for provability and infinitude")


if __name__ == "__main__":
    main()
