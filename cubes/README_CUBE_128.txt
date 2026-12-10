Perfect trimagic cube of order 128 (K. Rahim Taylor, 2026)

File: KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_128.txt
  16,384 lines (128 x 128), each with 128 integers separated by one space.
  The integers are 1 to 2,097,152 (= 128^3), each used once.
  SHA-256: 33b1b6d6cf3cbb8ee8b40ff7e02dfd7592cd0f2f387dfbae6158bdb275037d02

Layout: with coordinates x, y, z from 0 to 127, the cell C(x, y, z) is the
(z+1)-th number on line 128*x + y + 1. So the first 128 lines are the plane
x = 0, the next 128 lines the plane x = 1, and so on.

Lines checked (49,924 = 3n^2 + 6n + 4): all rows, columns and pillars, both
diagonals of every plane parallel to a face, and the 4 space diagonals.
Magic sums:
  S1 = 134,217,792
  S2 = 187,650,118,691,520
  S3 = 295,148,186,654,396,645,376

Construction: C(x, y, z) = 1 + sum over r = 0..20 of b_r * 2^r, where
b_r = parity of (w_r AND v), v = x + 128*y + 16384*z, and w_0 .. w_20 are
  1724188 596796 1924003 1046603 930743 876208 52534
  1441621 1483476 2056358 1651803 1244495 1175965 945192
  153076 1161838 356521 406705 1955635 73793 1076961

check_cube_txt.py (included) reads only the text file and checks all of the
above with exact integers:  python3 check_cube_txt.py KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_128.txt

Lean 4 proof: https://github.com/k-rahim-taylor/perfect-trimagic-cube-128-lean
