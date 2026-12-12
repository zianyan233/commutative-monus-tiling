"""Finite companion to the additive-selector argument.

Every finite partially ordered natural monoid can be labelled by a
linear extension with zero first. Thus i+j >= max(i,j) numerically.
Enumerating such tables covers all isomorphism types, possibly repeatedly.
No inference about unbounded orders is based on this finite check.
"""
import json
from itertools import product, combinations_with_replacement
from collections import Counter


def monoids(n):
    E = range(n)
    cells = list(combinations_with_replacement(range(1,n),2))
    table = [[max(i,j) for j in E] for i in E]
    for values in product(*(range(j,n) for _,j in cells)):
        for (i,j),v in zip(cells,values):
            table[i][j] = table[j][i] = v
        if any(table[table[x][x]][x] != table[x][x] for x in E):
            continue
        if any(table[table[x][y]][z] != table[x][table[y][z]]
               for x,y,z in product(E,repeat=3)):
            continue
        yield tuple(map(tuple,table))


def inspect(A):
    n = len(A)
    E = range(n)
    pair = tuple(product(E,repeat=2))
    le = [[y in A[x] for y in E] for x in E]
    assert all((le[x][y] and le[y][x]) == (x == y) for x,y in pair)
    assert all(not le[x][y] or x <= y for x,y in pair)
    lower = [{y for y in E if le[y][x]} for x in E]
    def least(x,y):
        Z = {v for v in E if le[x][A[y][v]]}
        return next((v for v in Z if all(le[v][u] for u in Z)),None)
    monus = all(least(x,y) is not None for x,y in pair)
    def ideal(J):
        return (all(lower[x] <= J for x in J) and
                all(A[x][y] in J for x,y in product(J,J)))
    ideals = [{x for x in E if (m>>x)&1} for m in range(1,1<<n,2)]
    ideals = [J for J in ideals if ideal(J)]
    for z in E:
        if A[z][z] == z:
            continue
        shade = {x for x in E if A[z][x] == z}
        assert shade in ideals
        candidates = [J for J in ideals if shade<=J and z not in J]
        assert candidates
        for J in candidates:
            if any(J<K for K in candidates):
                continue
            X = set(E)-J
            assert all(any(le[z][A[j][A[x][x]]] for j in J) for x in X)
            common = all((lower[x]&lower[y])-J for x,y in product(X,X))
            exclusive = all(not le[A[x][y]][z] for x,y in product(X,X))
            if monus:
                assert common and exclusive
                # Close under appending any element. The second component
                # counts terms outside the ideal, saturated at two, so this
                # also checks arbitrary finite tuple lengths in each table.
                reached = {(0,0)}
                queue = [(0,0)]
                while queue:
                    v, seen = queue.pop()
                    if v == z:
                        assert seen == 1
                    for t in E:
                        step = A[v][t],min(2, seen + (t not in J))
                        if step not in reached:
                            reached.add(step)
                            queue.append(step)
                assert (z,1) in reached
            yield monus, common, exclusive, z, J


def main():
    counts = {}
    first = {}
    for n in range(1,7):
        C = Counter()
        for A in monoids(n):
            C["tables"] += 1
            for monus, common, exclusive, z, J in inspect(A):
                C["monus_cuts" if monus else "other_cuts"] += 1
                for name,ok in [("no_common",common),("no_exclusivity",exclusive)]:
                    if not ok:
                        C[name]+=1
                        first.setdefault(name,dict(A=A,z=z,ideal=sorted(J)))
        counts[n]=dict(C)
    def total(field):
        return sum(c.get(field,0) for c in counts.values())
    assert total("tables") == 435
    assert total("monus_cuts") == 30 and total("other_cuts") == 761
    assert total("no_common") == 605 and total("no_exclusivity") == 15
    assert len(first["no_common"]["A"]) == 4
    assert len(first["no_exclusivity"]["A"]) == 5
    print(json.dumps(dict(by_size=counts,negative_controls=first),sort_keys=True,indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Python assertions required")
    main()
