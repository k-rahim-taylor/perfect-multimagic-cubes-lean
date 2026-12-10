Perfect trimagic cube of order 64 (K. Rahim Taylor, 9 December 2026)

File: KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_64.txt
  4,096 lines (64 x 64), each with 64 integers separated by one space.
  The integers are 1 to 262,144 (= 64^3), each used once.
  SHA-256: 293861a9cc7a3b1370d5056e0d5bc1012222b7d4266f9521755e955c60e45cec

Layout: with coordinates x, y, z from 0 to 63, the cell C(x, y, z) is the
(z+1)-th number on line 64*x + y + 1. So the first 64 lines are the plane
x = 0, the next 64 lines the plane x = 1, and so on.

Lines checked (12,676 = 3n^2 + 6n + 4): all rows, columns and pillars, both
diagonals of every plane parallel to a face, and the 4 space diagonals.
Magic sums:
  S1 = 8,388,640
  S2 = 1,466,023,892,320
  S3 = 288,232,575,179,161,600

Construction: C(x, y, z) = 1 + (u XOR 49221), where u = sum over r = 0..17
of b_r * 2^r, b_r = parity of (w_r AND v), v = x + 64*y + 4096*z, and
w_0 .. w_17 are
  189415 142293 98131 216091 119597 253259
  192697 59469 32655 14699 242241 99834
  203507 69727 177390 199897 36551 115199

How it differs from the order-128 cube: there, all seven line directions
(x, y, z, the three planar-diagonal directions and the space-diagonal
direction) are trimagic for every line of the direction. Here six directions
are, and in the seventh only the 4 space diagonals themselves are trimagic,
which is all the definition asks for. So this cube is perfect in the sense of
the 3n^2 + 6n + 4 lines above; the broken space diagonals are not all magic.

check_cube_txt.py (included) reads only the text file and checks all of the
above with exact integers:  python3 check_cube_txt.py KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_64.txt

Lean 4 proof (theorem perfect_trimagic_cube_64, file ultra/Ultra/T64.lean):
https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean
