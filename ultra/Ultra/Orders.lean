/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The White Knight's multiplication machine (see Ultra.Product) had always come with a warning
label: "Works only if you bring your own cubes of sides 2^7 and 2^8." Nobody had ever brought them.
Now the Mock Turtle arrived with 128, the Cheshire Cat with 256, 512 and 1024, and the Hatter
with his tetramagic tables of 2048 and 4096, which, with the fourth power politely ignored,
are perfectly trimagic too.
The Knight took the label off. Every power of two from 2^42 upward came running, as before, but
now for real; and so did every 2^d with d = 0, or d from 7 to 12.
"What about 2^13?" asked Alice.
"Thirteen," said the Knight, "used to be the one guest nobody could bring. Now it has brought
itself (see Ultra.T8192), and once 13 is in, 14 and everything after it follow by adding 7."
And the guest list had no hole left above 7.
Last of all came the Queen's croquet lawn (see Ultra.T64), 64 hoops a side, one size smaller than
the Turtle. It could not make all seven directions strict, so it made six strict and kept honest
books on the seventh; the kernel audited the books. The list now starts at 6.

PUNCH LINE: perfect_trimagic_pow_spectrum. The machine works without the warning label, and
without a gap.
(The joke claims only the theorems below: every 2^d with d = 0 or d >= 6; it says nothing about
2^1 .. 2^5 or about orders that are not powers of two.)
-/

import Ultra.T128
import Ultra.T256
import Ultra.T512
import Ultra.T1024
import Ultra.Product
import Ultra.Tetra2048
import Ultra.Tetra4096
import Ultra.T2048
import Ultra.T8192
import Ultra.T64

/-! # Ultra.Orders (hand-written, 2026-12-09)

The product theorem of Ultra.Product (`prodCube_isPerfectTrimagicCube`, `perfect_pow_of_ge_42`,
`perfect_pow_seven_eight`) instantiated UNCONDITIONALLY with the verified cubes of orders
2^7 = 128 (Ultra.T128) and 2^8 = 256 (Ultra.T256), and, for the wider spectrum, also 2^9, 2^10
(Ultra.T512, Ultra.T1024) and the perfect tetramagic cubes 2^11, 2^12 (Ultra.Tetra2048,
Ultra.Tetra4096), read as perfect trimagic through `isPerfectTrimagicCube_of_tetramagic`,
plus the F2-linear cubes 2^11 (Ultra.T2048) and 2^13 (Ultra.T8192) of the order-generic engine
Ultra.PowCube (2026-12-09: 2^13 closes the last gap), and the order 2^6 = 64 of Ultra.T64
(2026-12-09: six directions by strength 3, the four space diagonals by kernel computation).
All statements use the one shared vocabulary of Ultra.Defs. -/

namespace UltraOrders

open PerfectTrimagicCube128

theorem cube_pow6 : ∃ C : Cube (2 ^ 6), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num]
  exact PerfectTrimagicCube64.perfect_trimagic_cube_64

theorem cube_pow7 : ∃ C : Cube (2 ^ 7), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 7 = 128 by norm_num]
  exact ⟨C128, C128_isPerfectTrimagicCube⟩

theorem cube_pow8 : ∃ C : Cube (2 ^ 8), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 8 = 256 by norm_num]
  exact PerfectTrimagicCube256.perfect_trimagic_cube_256

theorem cube_pow9 : ∃ C : Cube (2 ^ 9), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 9 = 512 by norm_num]
  exact PerfectTrimagicCube512.perfect_trimagic_cube_512

theorem cube_pow10 : ∃ C : Cube (2 ^ 10), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 10 = 1024 by norm_num]
  exact PerfectTrimagicCube1024.perfect_trimagic_cube_1024

theorem cube_pow11 : ∃ C : Cube (2 ^ 11), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 11 = 2048 by norm_num]
  exact ⟨PerfectTetramagicCube2048.C2048, PerfectTetramagic.isPerfectTrimagicCube_of_tetramagic
    PerfectTetramagicCube2048.C2048_isPerfectTetramagicCube⟩

theorem cube_pow12 : ∃ C : Cube (2 ^ 12), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]
  exact ⟨PerfectTetramagicCube4096.C4096, PerfectTetramagic.isPerfectTrimagicCube_of_tetramagic
    PerfectTetramagicCube4096.C4096_isPerfectTetramagicCube⟩

/-- Order 2^11 again, now also as a directly trimagic F2-linear cube (Ultra.T2048). -/
theorem cube_pow11_linear : ∃ C : Cube (2 ^ 11), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 11 = 2048 by norm_num]
  exact PerfectTrimagicCube2048.perfect_trimagic_cube_2048

theorem cube_pow13 : ∃ C : Cube (2 ^ 13), IsPerfectTrimagicCube C := by
  rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]
  exact PerfectTrimagicCube8192.perfect_trimagic_cube_8192

/-- UNCONDITIONAL: perfect trimagic cubes of every order 2^(7a + 8b). -/
theorem perfect_trimagic_pow_seven_eight (a b : ℕ) :
    ∃ C : Cube (2 ^ (7 * a + 8 * b)), IsPerfectTrimagicCube C :=
  perfect_pow_seven_eight cube_pow7 cube_pow8 a b

/-- UNCONDITIONAL: perfect trimagic cubes of every order 2^d with d >= 42. -/
theorem perfect_trimagic_pow_ge_42 (d : ℕ) (hd : 42 ≤ d) :
    ∃ C : Cube (2 ^ d), IsPerfectTrimagicCube C :=
  perfect_pow_of_ge_42 cube_pow7 cube_pow8 d hd

/-- UNCONDITIONAL, gapless: perfect trimagic cubes of order 2^d for d = 0 and for EVERY d >= 6
(from the orders 2^6 .. 2^13 and the product theorem). -/
theorem perfect_trimagic_pow_spectrum (d : ℕ) (hd : d = 0 ∨ 6 ≤ d) :
    ∃ C : Cube (2 ^ d), IsPerfectTrimagicCube C := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases hd with rfl | h6
    · simpa using exists_perfect_one
    · by_cases hsmall : d ≤ 13
      · interval_cases d
        · exact cube_pow6
        · exact cube_pow7
        · exact cube_pow8
        · exact cube_pow9
        · exact cube_pow10
        · exact cube_pow11
        · exact cube_pow12
        · exact cube_pow13
      · have h := perfect_pow_add (ih (d - 7) (by omega) (Or.inr (by omega))) cube_pow7
        rwa [Nat.sub_add_cancel (by omega : 7 ≤ d)] at h

end UltraOrders

#print axioms UltraOrders.perfect_trimagic_pow_seven_eight
#print axioms UltraOrders.perfect_trimagic_pow_ge_42
#print axioms UltraOrders.perfect_trimagic_pow_spectrum
#print axioms UltraOrders.cube_pow11_linear
#print axioms UltraOrders.cube_pow13
#print axioms UltraOrders.cube_pow6
