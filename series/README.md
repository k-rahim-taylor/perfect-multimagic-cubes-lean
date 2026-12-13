# Magic series and magic squares

A magic series of order n is a set of n distinct numbers from 1, ..., n^2 whose sum is n(n^2 + 1)/2.
A semi-magic square (rows and columns magic) is exactly two orthogonal partitions of 1, ..., n^2 into magic series
(the rows and the columns: every row meets every column in one number) plus an order of each, so

    #semi-magic = (n!)^2 x #orthogonal ordered pairs of partitions

and the magic squares are those orderings whose two diagonals are magic series too.

    python3 series.py
    # n=3 1..9: magic series 8, partitions 2, orthogonal ordered pairs 2, semi-magic = (n!)^2*pairs = 72, magic 8
    # n=4 1..16: magic series 86, partitions 392, orthogonal ordered pairs 954, semi-magic = (n!)^2*pairs = 549504, magic 7040
    # n=3 brute force check (semi, magic): (72, 8)

    python3 cex.py
    # SAME number of magic series (6) but different squares:
    #   [2, 12, 13, 15, 17, 23, 25, 28, 30]: semi-magic 72, magic 0
    #   [21, 22, 23, 24, 26, 28, 29, 30, 31]: semi-magic 0, magic 0

So the number of magic series alone does not determine the number of squares. This is not a new count of the
magic squares of order 6 or 7; those remain open.
