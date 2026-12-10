#!/usr/bin/env python3
"""Independent check of the text file alone (reads nothing but the file): exact Python integers.
Works for any order n (read from the first line): A[x][y][z] = number z+1 on line n*x+y+1.
Checks: n*n lines of n integers; the numbers are 1..n^3 each once;
all 3n^2 + 6n + 4 lines (rows, columns, pillars, 2 diagonals of every axis-parallel plane, 4 space diagonals)
have the magic sum for powers 1, 2 and 3."""
import sys
L = open(sys.argv[1]).read().split("\n")
assert L[-1] == ""
n = len(L[0].split(" ")); N = n ** 3   # the order is read from the first line
assert len(L) == n * n + 1, len(L)
A = [[None] * n for _ in range(n)]
for i, s in enumerate(L[:-1]):
    r = [int(t) for t in s.split(" ")]
    assert len(r) == n
    A[i // n][i % n] = r
flat = sorted(v for P in A for r in P for v in r)
print("lines", n * n, "numbers per line", n, "| numbers are exactly 1..%d each once:" % N, flat == list(range(1, N + 1)))
R = range(n); rv = lambda i: n - 1 - i
lines = []
for a in R:
    for b in R:
        lines.append([(i, a, b) for i in R]); lines.append([(a, i, b) for i in R]); lines.append([(a, b, i) for i in R])
for a in R:
    lines.append([(a, i, i) for i in R]); lines.append([(a, i, rv(i)) for i in R])
    lines.append([(i, a, i) for i in R]); lines.append([(i, a, rv(i)) for i in R])
    lines.append([(i, i, a) for i in R]); lines.append([(i, rv(i), a) for i in R])
lines += [[(i, i, i) for i in R], [(i, i, rv(i)) for i in R], [(i, rv(i), i) for i in R], [(rv(i), i, i) for i in R]]
assert len(lines) == 3 * n * n + 6 * n + 4
bad_total = 0
for p in (1, 2, 3):
    T, rem = divmod(sum(k ** p for k in range(1, N + 1)), n * n); assert rem == 0
    bad = sum(1 for ln in lines if sum(A[x][y][z] ** p for x, y, z in ln) != T)
    bad_total += bad
    print("power", p, "magic sum", T, "| lines", len(lines), "bad", bad)
print("RESULT", "PASS" if bad_total == 0 and flat == list(range(1, N + 1)) else "FAIL")
