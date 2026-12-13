# A magic hexagon of order 11

The 331 cells of the centred hexagon of side 11 hold the integers -165, ..., 165, each exactly once, and all 63 rows
(21 in each of the 3 directions) sum to 0. Cells are given in axial coordinates (q, r) with |q|, |r|, |q + r| <= 10;
the rows are r = const, q = const and q + r = const.

Order 11 is beyond the largest order in the published list of magic hexagons (Wikipedia, "Magic hexagon": order 10,
Louis K. Hoelbling, 2026-09-28). Nothing more is claimed: not that no larger one exists anywhere, and nothing about other orders.

How it was found: four independent searches all stopped at the same place, six rows each off by one. The assumption
"every cell is free" was replaced by point antisymmetry, v(-q, -r) = -v(q, r) with 0 in the centre: the 3 rows through
the centre then cancel by themselves and every other row has a mirror row that is its exact negative, so 30 constraints
remain instead of 63. The order-11 hexagon was then found in 98 seconds.

| File | What it is |
|---|---|
| `MAGIC_HEXAGON_ORDER11_M0.txt` | the 331 cells, one per line: `q r value` (first line: search parameters) |
| `check.py` | a short checker: cell set, each value once, every row sum |
| `MagicHexagonOrder11.lean` | Lean 4 proof, theorem `magic_hexagon_order_eleven` (no Mathlib; Lean v4.37.0-rc2) |
| `MagicHexagonOrder11.v` | the same statement in Rocq, theorem `magic_hexagon_order_eleven` (Rocq 9.0) |

## Check it

    python3 check.py MAGIC_HEXAGON_ORDER11_M0.txt
    # order 11: 331 cells, values -165..165, 63 rows, row sums [0] -> MAGIC

    lean MagicHexagonOrder11.lean
    # 'magic_hexagon_order_eleven' depends on axioms: [propext, Classical.choice, Quot.sound]

    coqc MagicHexagonOrder11.v
    # Closed under the global context

The Lean file needs only Lean itself (about a minute, about 2.5 GB of memory); no sorry, admit, native_decide or new axiom.
Each proof file opens with the proof retold as an Alice in Wonderland joke whose punch line is the theorem.

## sha256
- MagicHexagonOrder11.lean: `9cc386f00c362da55138312d1d87e2e2c3b5202b21a61a3c6d137f60b86c9044`
- MagicHexagonOrder11.v: `2fdd81129260c5d2d588c1faa735133ff58b85dfdc094504b5460e51b99b38bd`
- MAGIC_HEXAGON_ORDER11_M0.txt: `fa4dd54fc971f7737199727e74ede34d5f90ab8d497f0a480658d5e2647fb9c6`
