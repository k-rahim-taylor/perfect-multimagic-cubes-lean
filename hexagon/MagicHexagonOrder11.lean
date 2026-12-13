/-!
The proof, as a joke (Alice in Wonderland metaphorologicalaughter; Contrary Rigor, rule 6)

Alice found the Hexagon in the Queen's garden, eleven cells on every side, three hundred and thirty-one
cells in all, and every one of them shouting a number.
"We must each make our rows come out to nothing," said the Hexagon, "in all three directions at once,
sixty-three rows, and we have been trying since the year two thousand and four. We always end with six
rows that are wrong by one. Always six. Always one."
Alice laughed, which was rude, but it was the kind of laugh that goes off when something cannot possibly
be true: four different gardeners, four different shovels, and every one of them stuck at exactly six.
"You keep saying 'every cell is free'," said Alice. "Who told you that?"
"Nobody told us," said the Hexagon. "We assumed it."
"Then change the word," said the Cheshire Cat, arriving grin first. "Let every cell have a twin on the
far side of the middle, holding the same number with the opposite sign. The middle holds Nothing."
"Then the three rows through the middle cancel all by themselves," said Alice, counting, "and every row
has a twin row that is its exact opposite, so you only have to mend thirty of them, not sixty-three."
The gardeners tried it. In a minute and a half the last row came out to nothing.
"But which of us is the answer?" cried the Hexagon.
"Every row," said the Cat, "and the PUNCH LINE is: magic_hexagon_order_eleven."

Plainly: this file proves that the listed arrangement of -165..165 on the order-11 centred hexagon has
every one of its 63 rows (21 in each of 3 directions) summing to 0, that each value is used exactly once
and that the cells are exactly the order-11 hexagon. What is NOT claimed: that no larger magic hexagon
is known anywhere (we compared only with the published list ending at order 10, 2026-09-28), nor
anything about orders other than 11. No Mathlib, no sorry, no native_decide, no axiom added.
-/

set_option maxRecDepth 100000

/-- The order-11 magic hexagon, cells (q, r, value) in grid order (r ascending, then q). Found 2026-12-13 by
    an antisymmetric search (v(-q,-r) = -v(q,r)); checked by an independent program before this file. -/
def hex11 : List (Int × Int × Int) := [(0, -10, 89), (1, -10, 50), (2, -10, -161), (3, -10, -21), (4, -10, 45), (5, -10, 49), (6, -10, -159), (7, -10, 59), (8, -10, -151), (9, -10, 119), (10, -10, 81), (-1, -9, -28), (0, -9, 82), (1, -9, 17), (2, -9, -11), (3, -9, -146), (4, -9, 135), (5, -9, 157), (6, -9, 107), (7, -9, -147), (8, -9, 3), (9, -9, -19), (10, -9, -150), (-2, -8, -98), (-1, -8, -105), (0, -8, 46), (1, -8, -6), (2, -8, -35), (3, -8, 148), (4, -8, -123), (5, -8, 20), (6, -8, -137), (7, -8, 80), (8, -8, 96), (9, -8, -42), (10, -8, 156), (-3, -7, -142), (-2, -7, -58), (-1, -7, 79), (0, -7, 99), (1, -7, 145), (2, -7, -95), (3, -7, 62), (4, -7, -120), (5, -7, 124), (6, -7, 16), (7, -7, 117), (8, -7, -36), (9, -7, -26), (10, -7, -165), (-4, -6, 78), (-3, -6, -132), (-2, -6, 153), (-1, -6, -23), (0, -6, -83), (1, -6, -74), (2, -6, -38), (3, -6, -118), (4, -6, 61), (5, -6, 32), (6, -6, -40), (7, -6, 158), (8, -6, -70), (9, -6, 103), (10, -6, -7), (-5, -5, 31), (-4, -5, 27), (-3, -5, 111), (-2, -5, 64), (-1, -5, -154), (0, -5, -71), (1, -5, -149), (2, -5, 140), (3, -5, 104), (4, -5, -56), (5, -5, -138), (6, -5, 4), (7, -5, 108), (8, -5, 66), (9, -5, -130), (10, -5, 43), (-6, -4, -84), (-5, -4, 92), (-4, -4, -162), (-3, -4, 94), (-2, -4, -55), (-1, -4, -8), (0, -4, 91), (1, -4, 13), (2, -4, -63), (3, -4, 85), (4, -4, -101), (5, -4, -77), (6, -4, 18), (7, -4, 122), (8, -4, 134), (9, -4, -128), (10, -4, 29), (-7, -3, 102), (-6, -3, -164), (-5, -3, 57), (-4, -3, 163), (-3, -3, 5), (-2, -3, -136), (-1, -3, 2), (0, -3, 65), (1, -3, 100), (2, -3, 75), (3, -3, -90), (4, -3, 106), (5, -3, -109), (6, -3, -129), (7, -3, -72), (8, -3, 73), (9, -3, -33), (10, -3, -15), (-8, -2, 51), (-7, -2, 60), (-6, -2, -125), (-5, -2, 24), (-4, -2, -10), (-3, -2, 47), (-2, -2, 48), (-1, -2, -88), (0, -2, -69), (1, -2, -97), (2, -2, 37), (3, -2, 155), (4, -2, 112), (5, -2, 22), (6, -2, -114), (7, -2, -115), (8, -2, -152), (9, -2, 160), (10, -2, 54), (-9, -1, 68), (-8, -1, 131), (-7, -1, 113), (-6, -1, -139), (-5, -1, 44), (-4, -1, 30), (-3, -1, -41), (-2, -1, -127), (-1, -1, 141), (0, -1, -126), (1, -1, -144), (2, -1, 52), (3, -1, -116), (4, -1, 53), (5, -1, 25), (6, -1, 9), (7, -1, -1), (8, -1, 133), (9, -1, -12), (10, -1, -93), (-10, 0, -67), (-9, 0, -76), (-8, 0, -86), (-7, 0, 34), (-6, 0, 87), (-5, 0, -143), (-4, 0, -14), (-3, 0, 121), (-2, 0, 110), (-1, 0, 39), (0, 0, 0), (1, 0, -39), (2, 0, -110), (3, 0, -121), (4, 0, 14), (5, 0, 143), (6, 0, -87), (7, 0, -34), (8, 0, 86), (9, 0, 76), (10, 0, 67), (-10, 1, 93), (-9, 1, 12), (-8, 1, -133), (-7, 1, 1), (-6, 1, -9), (-5, 1, -25), (-4, 1, -53), (-3, 1, 116), (-2, 1, -52), (-1, 1, 144), (0, 1, 126), (1, 1, -141), (2, 1, 127), (3, 1, 41), (4, 1, -30), (5, 1, -44), (6, 1, 139), (7, 1, -113), (8, 1, -131), (9, 1, -68), (-10, 2, -54), (-9, 2, -160), (-8, 2, 152), (-7, 2, 115), (-6, 2, 114), (-5, 2, -22), (-4, 2, -112), (-3, 2, -155), (-2, 2, -37), (-1, 2, 97), (0, 2, 69), (1, 2, 88), (2, 2, -48), (3, 2, -47), (4, 2, 10), (5, 2, -24), (6, 2, 125), (7, 2, -60), (8, 2, -51), (-10, 3, 15), (-9, 3, 33), (-8, 3, -73), (-7, 3, 72), (-6, 3, 129), (-5, 3, 109), (-4, 3, -106), (-3, 3, 90), (-2, 3, -75), (-1, 3, -100), (0, 3, -65), (1, 3, -2), (2, 3, 136), (3, 3, -5), (4, 3, -163), (5, 3, -57), (6, 3, 164), (7, 3, -102), (-10, 4, -29), (-9, 4, 128), (-8, 4, -134), (-7, 4, -122), (-6, 4, -18), (-5, 4, 77), (-4, 4, 101), (-3, 4, -85), (-2, 4, 63), (-1, 4, -13), (0, 4, -91), (1, 4, 8), (2, 4, 55), (3, 4, -94), (4, 4, 162), (5, 4, -92), (6, 4, 84), (-10, 5, -43), (-9, 5, 130), (-8, 5, -66), (-7, 5, -108), (-6, 5, -4), (-5, 5, 138), (-4, 5, 56), (-3, 5, -104), (-2, 5, -140), (-1, 5, 149), (0, 5, 71), (1, 5, 154), (2, 5, -64), (3, 5, -111), (4, 5, -27), (5, 5, -31), (-10, 6, 7), (-9, 6, -103), (-8, 6, 70), (-7, 6, -158), (-6, 6, 40), (-5, 6, -32), (-4, 6, -61), (-3, 6, 118), (-2, 6, 38), (-1, 6, 74), (0, 6, 83), (1, 6, 23), (2, 6, -153), (3, 6, 132), (4, 6, -78), (-10, 7, 165), (-9, 7, 26), (-8, 7, 36), (-7, 7, -117), (-6, 7, -16), (-5, 7, -124), (-4, 7, 120), (-3, 7, -62), (-2, 7, 95), (-1, 7, -145), (0, 7, -99), (1, 7, -79), (2, 7, 58), (3, 7, 142), (-10, 8, -156), (-9, 8, 42), (-8, 8, -96), (-7, 8, -80), (-6, 8, 137), (-5, 8, -20), (-4, 8, 123), (-3, 8, -148), (-2, 8, 35), (-1, 8, 6), (0, 8, -46), (1, 8, 105), (2, 8, 98), (-10, 9, 150), (-9, 9, 19), (-8, 9, -3), (-7, 9, 147), (-6, 9, -107), (-5, 9, -157), (-4, 9, -135), (-3, 9, 146), (-2, 9, 11), (-1, 9, -17), (0, 9, -82), (1, 9, 28), (-10, 10, -81), (-9, 10, -119), (-8, 10, 151), (-7, 10, -59), (-6, 10, 159), (-5, 10, -49), (-4, 10, -45), (-3, 10, 21), (-2, 10, 161), (-1, 10, -50), (0, 10, -89)]

/-- The order-11 hexagon's cells in grid order. -/
def grid11 : List (Int × Int) :=
  ((List.range 21).map (fun (i : Nat) => (i : Int) - 10)).flatMap (fun r =>
    ((List.range 21).map (fun (i : Nat) => (i : Int) - 10)).filter (fun q => -10 ≤ q + r ∧ q + r ≤ 10) |>.map (fun q => (q, r)))

/-- Row index of a cell in direction d: 0 = (r fixed), 1 = (q fixed), 2 = (q + r fixed). -/
def lineOf (d : Nat) (c : Int × Int × Int) : Int := if d = 0 then c.2.1 else if d = 1 then c.1 else c.1 + c.2.1

/-- Sum of the values in row k of direction d. -/
def rowSum (d : Nat) (k : Int) : Int := ((hex11.filter (fun c => lineOf d c == k)).map (fun c => c.2.2)).sum

/-- The cells are exactly the order-11 hexagon, in grid order. -/
theorem hex11_cells : hex11.map (fun c => (c.1, c.2.1)) = grid11 := by rfl

/-- Every value -165..165 occurs exactly once (331 cells, 331 values). -/
theorem hex11_values : hex11.length = 331 ∧ ((List.range 331).map (fun (i : Nat) => (i : Int) - 165)).all (fun v => (hex11.map (fun c => c.2.2)).count v == 1) = true := by
  exact ⟨by rfl, by rfl⟩

/-- All 63 rows sum to 0, as one Boolean evaluation. -/
theorem hex11_rows_bool : ((List.range 3).all fun d => (List.range 21).all fun (i : Nat) => rowSum d ((i : Int) - 10) == 0) = true := by rfl

/-- PUNCH LINE: the order-11 centred hexagon with -165..165 is magic, M = 0, in all three directions. -/
theorem magic_hexagon_order_eleven :
    hex11.map (fun c => (c.1, c.2.1)) = grid11 ∧ hex11.length = 331 ∧
    ((List.range 331).map (fun (i : Nat) => (i : Int) - 165)).all (fun v => (hex11.map (fun c => c.2.2)).count v == 1) = true ∧
    ∀ d : Nat, d < 3 → ∀ i : Nat, i < 21 → rowSum d ((i : Int) - 10) = 0 := by
  refine ⟨hex11_cells, hex11_values.1, hex11_values.2, ?_⟩
  intro d hd i hi
  have h := hex11_rows_bool
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h d hd i hi

#print axioms magic_hexagon_order_eleven
