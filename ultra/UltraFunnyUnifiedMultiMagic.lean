/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

THE TRIAL OF THE MULTIMAGIC CUBES. The King of Hearts presided, wearing his crown over his wig;
the White Rabbit read the charge: "That the Cubes did, on a summer day, claim to be perfectly
magic, at the first, second and third powers, and some at the fourth, all the way along every line."
"Consider your verdict," said the King.
"Not yet, not yet!" said the Rabbit. "There are witnesses."

First witness, the Mock Turtle: a cube of 128, perfect trimagic, smaller than 256.
Second witness, the Cheshire Cat, appearing three times: 256, 512 and 1024, its grin balanced
at every power up to three.
Third witness, the Hatter, with a teacup in each hand: perfect tetramagic cubes of 2048 and 4096.
Fourth witness, Tweedledum and Tweedledee, together: the product of two perfect trimagic cubes is
perfect trimagic. With the first two witnesses in court, every order 2^(7a + 8b) and every 2^d
with d of 42 or more.
Late witness, not on the list: a comic envelope, addressed to the court, with a stamp that licks
itself. The Knave said it must be a forgery, since nobody had posted it. The kernel opened it.
Inside, 39 rows of zeros and ones (a cube of 8192 = 2^13, the one order the court had been
missing), a left inverse on the back, and the stamp: seven integer checks, one per direction, that
no one, two or three rows XOR to zero. The stamp was licked by arithmetic, so no tongue was needed
and no word was taken on trust. And with 13 sealed in, the Knight's spectrum sealed itself: every
2^d with d = 0 or d of 7 or more, with no gap left to post anything through.
Very late witness, carried in on a flamingo: the Queen's own croquet lawn, 64 hoops a side, smaller
than the Turtle. Six directions strict; the seventh, four lines long, with its books balanced to
the last hoop. The spectrum's door moved down one step: every 2^d with d = 0 or d of 6 or more.
Fifth witness, the Cube that laughed and changed its word: the hexagonal prism of side 64, whose
four directions have strength three.
Sixth witness, Alice, back from the Looking-Glass with the certificates of a pentamagic cube,
a tetramagic tesseract, a trimagic gasket and tetrahedron, and a harmonic sphere.

"Sentence first, verdict afterwards!" cried the Queen.
"No," said the kernel, which had read every line of every witness, "verdict first, and
the verdict is a conjunction." Nobody could shout "Off with its proof!", because no sorry,
no new axiom and no native_decide had been brought into court.

PUNCH LINE: ultra_funny_unified_multimagic. The verdict: every one of them is exactly what it says,
and not one word more.
(The joke claims only the conjuncts of the theorem below; 2^1 .. 2^5, orders that are not powers
of two, and the full objects behind the Looking-Glass certificates are not claimed.)
-/

import Ultra.Orders
import Ultra.Hexprism
import Ultra.Unified

/-! # UltraFunnyUnifiedMultiMagic (hand-written, 2026-12-09)

ONE master theorem: the conjunction of the verified multimagic results of the package, each with
the statement it was proved with (all cube statements over the single vocabulary of Ultra.Defs,
which is the published Challenge.lean word for word). -/

namespace UltraFunnyUnifiedMultiMagic

open UnifiedMultimagic

theorem ultra_funny_unified_multimagic :
    -- (1) Order 128, the published statement (Challenge.lean), and its witness cube
    (∃ n : ℕ, 1 < n ∧ n < 256 ∧ ∃ C : PerfectTrimagicCube128.Cube n,
      PerfectTrimagicCube128.IsPerfectTrimagicCube C) ∧
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube128.C128 ∧
    -- (2) Orders 256, 512, 1024
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube256.C256 ∧
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube512.C512 ∧
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube1024.C1024 ∧
    -- (3) Perfect tetramagic cubes of orders 2048 and 4096
    PerfectTetramagic.IsPerfectTetramagicCube PerfectTetramagicCube2048.C2048 ∧
    (∃ n : ℕ, 1 < n ∧ n < 4096 ∧ ∃ C : PerfectTrimagicCube128.Cube n,
      PerfectTetramagic.IsPerfectTetramagicCube C) ∧
    PerfectTetramagic.IsPerfectTetramagicCube PerfectTetramagicCube4096.C4096 ∧
    -- (3b) The F2-linear perfect trimagic cubes of orders 2048 and 8192 (Ultra.PowCube engine)
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube2048.C2048 ∧
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube8192.C8192 ∧
    -- (3c) The perfect trimagic cube of order 64 (Ultra.T64: six directions + four space diagonals)
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube64.C64 ∧
    -- (4) The product theorem, and its unconditional corollaries
    (∀ {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) {A : PerfectTrimagicCube128.Cube m}
      {B : PerfectTrimagicCube128.Cube n},
      PerfectTrimagicCube128.IsPerfectTrimagicCube A →
      PerfectTrimagicCube128.IsPerfectTrimagicCube B →
      PerfectTrimagicCube128.IsPerfectTrimagicCube (PerfectTrimagicCube128.prodCube hm A B)) ∧
    (∀ a b : ℕ, ∃ C : PerfectTrimagicCube128.Cube (2 ^ (7 * a + 8 * b)),
      PerfectTrimagicCube128.IsPerfectTrimagicCube C) ∧
    (∀ d : ℕ, 42 ≤ d → ∃ C : PerfectTrimagicCube128.Cube (2 ^ d),
      PerfectTrimagicCube128.IsPerfectTrimagicCube C) ∧
    (∀ d : ℕ, (d = 0 ∨ 6 ≤ d) → ∃ C : PerfectTrimagicCube128.Cube (2 ^ d),
      PerfectTrimagicCube128.IsPerfectTrimagicCube C) ∧
    -- (5) The Funny Magic Hexagonal Prism (laugh_then_change_the_word)
    (∃ M Minv : List Nat, M.length = 18 ∧
      (List.range 18).all (fun j =>
        LaughThenChangeTheWord.apply M (LaughThenChangeTheWord.apply Minv (2 ^ j)) == 2 ^ j) = true ∧
      [1, 2, 4, 6].all (fun d =>
        LaughThenChangeTheWord.strength3 (M.map (LaughThenChangeTheWord.dirRow d))) = true) ∧
    -- (6) UnifiedMultimagic (unified_multimagic_master_theorem, statement verbatim)
    (FField.rowIndep A_p5c3 ∧
    (∀ m : Fin 7, FField.hasDualMinDist (H_p5c3 (mask3 m)) 6) ∧
    FField.rowIndep A_t4d ∧
    (∀ m : Fin 15, FField.hasDualMinDist (H_t4d (mask4 m)) 5) ∧
    FField.rowIndep A_s8 ∧
    (∀ {k : Nat} (cols : Fin k → Fin 4), (∀ a b, cols a = cols b → a = b) →
      FField.hasDualMinDist (flatLift redF9 (fun u j => A_s8_tilde u (cols j))) (k + 1)) ∧
    (∀ L k : Nat, 1 ≤ L → ¬ (6 ∣ (2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1))) ∧
    FField.rowIndep A_tet12 ∧
    (∀ m : Fin 3, FField.hasDualMinDist (H_tet12 (mask2 m)) 4) ∧
    FField.rowIndep A_s11 ∧
    (∀ {k : Nat} (cols : Fin k → Fin 6), (∀ a b, cols a = cols b → a = b) →
      FField.hasDualMinDist (fun u j => A_s11 u (cols j)) (k + 1)) ∧
    (∀ (c m : Fin 6 → F13),
      FField.hammingWeight c ≤ 3 →
      FField.hammingWeight m ≤ 3 →
      (∃ i0 : Fin 6, m i0 ≠ FField.zero) →
      ∀ (off : F13) (χ : F13 → Int),
        sumListInt (finList 13) χ = 0 →
        sumListInt (FField.allVecs (finList 13) 6) (fun k =>
          χ (FField.add (FField.sumFin (fun j => FField.mul (s11CombinedFreq c m j) (k j))) off)) = 0) ∧
    (∀ (c : Fin 6 → Int) (ρ2 : Int),
      sumListInt (finList 6) c = 0 → sumListInt (finList 6) (fun a => c a * ρ2) = 0)) :=
  ⟨PerfectTrimagicCube128.perfect_trimagic_cube_lt_256,
   PerfectTrimagicCube128.C128_isPerfectTrimagicCube,
   PerfectTrimagicCube256.C256_isPerfectTrimagicCube,
   PerfectTrimagicCube512.C512_isPerfectTrimagicCube,
   PerfectTrimagicCube1024.C1024_isPerfectTrimagicCube,
   PerfectTetramagicCube2048.C2048_isPerfectTetramagicCube,
   PerfectTetramagicCube2048.perfect_tetramagic_cube_lt_4096,
   PerfectTetramagicCube4096.C4096_isPerfectTetramagicCube,
   PerfectTrimagicCube2048.C2048_isPerfectTrimagicCube,
   PerfectTrimagicCube8192.C8192_isPerfectTrimagicCube,
   PerfectTrimagicCube64.C64_isPerfectTrimagicCube,
   PerfectTrimagicCube128.prodCube_isPerfectTrimagicCube,
   UltraOrders.perfect_trimagic_pow_seven_eight,
   UltraOrders.perfect_trimagic_pow_ge_42,
   UltraOrders.perfect_trimagic_pow_spectrum,
   LaughThenChangeTheWord.laugh_then_change_the_word,
   unified_multimagic_master_theorem⟩

end UltraFunnyUnifiedMultiMagic

#print axioms PerfectTrimagicCube128.perfect_trimagic_cube_lt_256
#print axioms PerfectTrimagicCube128.C128_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube256.perfect_trimagic_cube_256
#print axioms PerfectTrimagicCube256.C256_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube512.perfect_trimagic_cube_512
#print axioms PerfectTrimagicCube512.C512_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube1024.perfect_trimagic_cube_1024
#print axioms PerfectTrimagicCube1024.C1024_isPerfectTrimagicCube
#print axioms PerfectTetramagicCube2048.C2048_isPerfectTetramagicCube
#print axioms PerfectTetramagicCube2048.perfect_tetramagic_cube_lt_4096
#print axioms PerfectTetramagicCube2048.perfect_tetramagic_cube_lt_8192
#print axioms PerfectTetramagicCube4096.C4096_isPerfectTetramagicCube
#print axioms PerfectTetramagicCube4096.perfect_tetramagic_cube_lt_8192
#print axioms PerfectTetramagic.isPerfectTrimagicCube_of_tetramagic
#print axioms PerfectTrimagicPow.cubeOf_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube2048.C2048_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube8192.C8192_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube8192.perfect_trimagic_cube_8192
#print axioms PerfectTrimagicCube64.C64_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube64.perfect_trimagic_cube_64
#print axioms PerfectTrimagicCube128.prodCube_isPerfectTrimagicCube
#print axioms PerfectTrimagicCube128.perfect_pow_seven_eight
#print axioms PerfectTrimagicCube128.perfect_pow_of_ge_42
#print axioms UltraOrders.perfect_trimagic_pow_seven_eight
#print axioms UltraOrders.perfect_trimagic_pow_ge_42
#print axioms UltraOrders.perfect_trimagic_pow_spectrum
#print axioms LaughThenChangeTheWord.laugh_then_change_the_word
#print axioms UnifiedMultimagic.unified_multimagic_master_theorem
#print axioms UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic
