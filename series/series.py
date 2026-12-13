# Exact relationship: semi-magic squares <-> ordered orthogonal pairs of partitions of the number set into magic series.
# #semi = (n!)^2 * #{(P,Q): P,Q partitions into magic series, |p & q| = 1 for all p in P, q in Q}
# #magic = sum over those pairs of #{(row order, column order) : both diagonals are magic series}
import sys, itertools
from math import factorial

def series(nums, n, S):
    return [frozenset(c) for c in itertools.combinations(nums, n) if sum(c) == S]

def partitions(nums, sers):
    # all partitions of the set nums into blocks taken from sers
    by_min = {}
    for s in sers: by_min.setdefault(min(s), []).append(s)
    out = []
    def rec(rest, acc):
        if not rest: out.append(tuple(acc)); return
        m = min(rest)
        for s in by_min.get(m, []):
            if s <= rest: acc.append(s); rec(rest - s, acc); acc.pop()
    rec(frozenset(nums), [])
    return out

def counts(nums, n):
    tot = sum(nums); assert tot % n == 0; S = tot // n
    sers = series(nums, n, S); parts = partitions(nums, sers)
    pairs = 0; magic = 0
    perms = list(itertools.permutations(range(n)))
    for P in parts:
        for Q in parts:
            if all(len(p & q) == 1 for p in P for q in Q):
                pairs += 1
                cell = [[next(iter(p & q)) for q in Q] for p in P]
                for sg in perms:
                    for tg in perms:
                        if sum(cell[sg[i]][tg[i]] for i in range(n)) == S and sum(cell[sg[i]][tg[n-1-i]] for i in range(n)) == S:
                            magic += 1
    return len(sers), len(parts), pairs, factorial(n)**2 * pairs, magic

def brute3(nums):
    # independent count of 3x3 semi-magic and magic squares by brute force over all arrangements
    S = sum(nums)//3; semi = mag = 0
    for p in itertools.permutations(nums):
        g = [p[0:3], p[3:6], p[6:9]]
        if all(sum(r) == S for r in g) and all(g[0][j]+g[1][j]+g[2][j] == S for j in range(3)):
            semi += 1
            if g[0][0]+g[1][1]+g[2][2] == S and g[0][2]+g[1][1]+g[2][0] == S: mag += 1
    return semi, mag

if __name__ == '__main__':
    for n in (3, 4):
        nums = list(range(1, n*n+1))
        ns, np_, pairs, semi, magic = counts(nums, n)
        print(f"n={n} 1..{n*n}: magic series {ns}, partitions {np_}, orthogonal ordered pairs {pairs}, semi-magic = (n!)^2*pairs = {semi}, magic {magic}")
    print("n=3 brute force check (semi, magic):", brute3(list(range(1, 10))))
