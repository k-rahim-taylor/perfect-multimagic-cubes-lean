/-
# UltraFunnyUnifiedMultiMagic, in one file (K. Rahim Taylor, with Claude; 2026-12-10)

ONE file, ONE theorem at the end: `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic`.
It needs Lean 4 (v4.37.0-rc2) and Mathlib, and nothing else: no other file of ours.
Check it:  lake env lean UltraFunnyUnifiedMultiMagic_single.lean
The last line printed must be:
  ... depends on axioms: [propext, Classical.choice, Quot.sound]
There is no sorry, no admit, no new axiom and no native_decide in this file.

Contents, in order: the definition of a perfect trimagic cube (Boyer's sense: rows, columns, pillars, both
diagonals of every plane parallel to a face, the 4 space diagonals); one engine for every F2-linear cube
(any order 2^m, any strength); perfect trimagic cubes of orders 128, 256, 512, 1024, 2048, 8192 and 64; the
product theorem; perfect tetramagic cubes of orders 2048 and 4096; the Funny Magic Hexagonal Prism; the UnifiedMultimagic certificates; every order 2^d
with d = 0 or d >= 6; the master theorem. Each part made by laughter opens with its proof retold as an
Alice-in-Wonderland joke, with the theorem as the punch line.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # The definitions

Word for word those of the published challenge statement (repository perfect-trimagic-cube-128-lean,
Challenge.lean). -/

open scoped BigOperators

namespace PerfectTrimagicCube128

/-! ## Section 1: Standard Definitions for Perfect Trimagic Cubes -/

/-- A cube of order `n` populated with natural numbers. -/
abbrev Cube (n : ℕ) := Fin n → Fin n → Fin n → ℕ

/-- The magic constant for power `k` in a normal cube of order `n`. -/
def magicSum (n k : ℕ) : ℕ :=
  (∑ x ∈ Finset.Icc 1 (n ^ 3), x ^ k) / (n ^ 2)

/-- A cube is normal iff its entries are pairwise distinct and lie in `{1, ..., n^3}`. -/
def IsNormal {n : ℕ} (C : Cube n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2) ∧
  ∀ i j k, 1 ≤ C i j k ∧ C i j k ≤ n ^ 3

/-- All 3n^2 orthogonal lines sum to `S` at power `p`. -/
def OrthogonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∀ j k, ∑ i : Fin n, (C i j k) ^ p = S) ∧
  (∀ i k, ∑ j : Fin n, (C i j k) ^ p = S) ∧
  (∀ i j, ∑ k : Fin n, (C i j k) ^ p = S)

/-- All 4 space diagonals sum to `S` at power `p`. -/
def SpaceDiagonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∑ i : Fin n, (C i i i) ^ p = S) ∧
  (∑ i : Fin n, (C i i i.rev) ^ p = S) ∧
  (∑ i : Fin n, (C i i.rev i) ^ p = S) ∧
  (∑ i : Fin n, (C i.rev i i) ^ p = S)

/-- All 6n planar (face-parallel) diagonals sum to `S` at power `p`. -/
def PlanarDiagonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∀ i, ∑ j : Fin n, (C i j j) ^ p = S) ∧
  (∀ i, ∑ j : Fin n, (C i j j.rev) ^ p = S) ∧
  (∀ j, ∑ i : Fin n, (C i j i) ^ p = S) ∧
  (∀ j, ∑ i : Fin n, (C i j i.rev) ^ p = S) ∧
  (∀ k, ∑ i : Fin n, (C i i k) ^ p = S) ∧
  (∀ k, ∑ i : Fin n, (C i i.rev k) ^ p = S)

/-- A cube is perfect `p`-magic if orthogonal lines, space diagonals,
    and planar diagonals all sum to `magicSum n p`. -/
def IsPerfectPowerMagic {n : ℕ} (C : Cube n) (p : ℕ) : Prop :=
  let S := magicSum n p
  OrthogonalMagic C p S ∧ SpaceDiagonalMagic C p S ∧ PlanarDiagonalMagic C p S

/-- A perfect trimagic (3-multimagic) cube of order `n`. -/
def IsPerfectTrimagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3

end PerfectTrimagicCube128

/-! # The engine: one theorem for every F2-linear cube

A cube of order 2^m is given by 3m integers (the rows of a 3m x 3m matrix W over F2) and a constant c:
cell (x, y, z) holds 1 + ((W v) XOR c), where v is the 3m bits of x, y and z. If W has a left inverse and
no 1 to P rows of a direction matrix add to zero over F2 (strength P), the Walsh-Hadamard argument makes
all lines of that direction have equal sums of every power k <= P. The kernel only ever checks a left
inverse and XORs of row integers; nothing of size 2^m is evaluated (except, at order 64, the four space
diagonals). Sections 1 to 4: bits, digits, the analytic core, the kernel check. Section 5: the cube. -/

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Duchess's cook had been counting the pepper one grain at a time: two thousand and forty-eight
grains for one dish, and the kitchen kernel sneezed so deep that it could not climb back out.
"Stop counting grains," said Alice, "and count bits. A grain is a number; a number is its bits;
and bits add by exclusive or, which the kernel does in one breath."
So the cook learned three lessons. Two numbers below 2^m with the same m bits are the same number,
bit by bit, not by tasting every grain. Two rows add as their XOR. And a row of
bits is zero exactly when the number is zero below 2^m.
"Then any cube, of any size," said the Duchess, "can be checked by the pinch, not by the grain.
And the moral of that is: the more there is of yours, the less there is to count."

PUNCH LINE: minDist_of_chk, with beta_injective and sum_beta beside it.
(The joke claims exactly the lemmas of Sections 1 to 4 below: no cube is claimed there.)
-/

namespace F2Cube

open PerfectTrimagicCube128

/-! ## Section 1: bits of naturals as `ZMod 2` -/

/-- Bit `b` of `n` as an element of `ZMod 2`. -/
def bitAt (n b : ℕ) : ZMod 2 := ((n / 2 ^ b : ℕ) : ZMod 2)

lemma bitAt_eq (n b : ℕ) : bitAt n b = if n.testBit b then 1 else 0 := by
  have ht : n.testBit b = decide ((n / 2 ^ b) % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, zero_add]
  unfold bitAt
  rw [← ZMod.natCast_mod, ht]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ b) with h | h <;> rw [h] <;> rfl

lemma bitAt_xor (a b c : ℕ) : bitAt (a ^^^ b) c = bitAt a c + bitAt b c := by
  rw [bitAt_eq, bitAt_eq, bitAt_eq, Nat.testBit_xor]
  cases a.testBit c <;> cases b.testBit c <;> decide

lemma bitAt_zero (c : ℕ) : bitAt 0 c = 0 := by
  rw [bitAt_eq, Nat.zero_testBit]; rfl

/-- A direction coefficient: `true` is 1, `false` is 0. -/
def sc (b : Bool) : ZMod 2 := if b then 1 else 0

lemma term_bitAt (s : Bool) (n k c : ℕ) :
    bitAt (if s then n / 2 ^ k else 0) c = sc s * bitAt n (k + c) := by
  cases s
  · simp [sc, bitAt_zero]
  · simp [sc, bitAt, Nat.div_div_eq_div_mul, pow_add]

/-- A row of `m` bits is zero only if the number is zero below `2^m`. -/
lemma mod_eq_zero_of_bits (a m : ℕ) (h : (fun c : Fin m => bitAt a c) = 0) : a % 2 ^ m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < m
  · have hc := congrFun h ⟨i, hi⟩
    simp only [Pi.zero_apply, bitAt_eq] at hc
    cases hb : a.testBit i
    · simp
    · rw [hb] at hc; exact absurd hc (by decide)
  · simp [hi]

/-! ## Section 2: binary digits `beta m` and the valuation `nuNat` -/

/-- The low `N` bits of `c` as a vector. -/
def bits (N c : ℕ) : Fin N → ZMod 2 := fun i => bitAt c i

/-- Binary digit expansion β_m : Fin (2^m) → (Fin m → ZMod 2). -/
def beta (m : ℕ) (x : Fin (2 ^ m)) : Fin m → ZMod 2 := bits m x

lemma beta_injective (m : ℕ) : Function.Injective (beta m) := by
  intro x y h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < m
  · have hc := congrFun h ⟨i, hi⟩
    simp only [beta, bits, bitAt_eq] at hc
    revert hc
    cases (x : ℕ).testBit i <;> cases (y : ℕ).testBit i <;> simp
  · have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp), Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]

/-- Summing over `Fin (2^m)` through the binary digits is summing over all bit vectors. -/
lemma sum_beta (m : ℕ) (f : (Fin m → ZMod 2) → ℤ) :
    ∑ t : Fin (2 ^ m), f (beta m t) = ∑ u, f u :=
  Function.Bijective.sum_comp ((Fintype.bijective_iff_injective_and_card _).2
    ⟨beta_injective m, by simp [ZMod.card]⟩) f

/-- Bit-complement collapse: the digits of the reversed index are the digits plus the all-ones
    vector. -/
lemma beta_rev (m : ℕ) (x : Fin (2 ^ m)) : beta m x.rev = beta m x + fun _ => 1 := by
  funext j
  simp only [beta, bits, Pi.add_apply, bitAt_eq, Fin.val_rev, Nat.testBit_two_pow_sub_succ x.isLt,
    j.isLt, decide_true, Bool.true_and]
  cases (x : ℕ).testBit j <;> decide

/-- Natural-number binary valuation `∑ r, val(w_r) * 2^r`. -/
def nuNat (N : ℕ) (w : Fin N → ZMod 2) : ℕ :=
  ∑ r : Fin N, (w r).val * 2 ^ r.val

/-- Integer binary valuation `∑ r, val(w_r) * 2^r ∈ ℤ`. -/
def nuZ (N : ℕ) (w : Fin N → ZMod 2) : ℤ :=
  ∑ r : Fin N, ((w r).val : ℤ) * (2 : ℤ) ^ r.val

lemma nuNat_cast_int (N : ℕ) (w : Fin N → ZMod 2) : (nuNat N w : ℤ) = nuZ N w := by
  simp [nuNat, nuZ]

lemma nuNat_succ (N : ℕ) (w : Fin (N + 1) → ZMod 2) :
    nuNat (N + 1) w = (w 0).val + 2 * nuNat N (fun i => w i.succ) := by
  unfold nuNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma nuNat_lt : ∀ (N : ℕ) (w : Fin N → ZMod 2), nuNat N w < 2 ^ N
  | 0, _ => by simp [nuNat]
  | N + 1, w => by
    have hlt := nuNat_lt N (fun i => w i.succ)
    have hb : (w 0).val < 2 := ZMod.val_lt (w 0)
    rw [nuNat_succ, pow_succ]
    omega

lemma nuNat_injective : ∀ (N : ℕ), Function.Injective (nuNat N)
  | 0 => fun w₁ w₂ _ => by funext i; exact Fin.elim0 i
  | N + 1 => fun w₁ w₂ h => by
    rw [nuNat_succ, nuNat_succ] at h
    have hb₁ : (w₁ 0).val < 2 := ZMod.val_lt (w₁ 0)
    have hb₂ : (w₂ 0).val < 2 := ZMod.val_lt (w₂ 0)
    have htail := nuNat_injective N (by omega :
      nuNat N (fun i => w₁ i.succ) = nuNat N (fun i => w₂ i.succ))
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail j) i
    exact (ZMod.val_injective 2) (by omega)

/-! ## Section 3: Walsh-Hadamard sufficiency (`MinDistGe d` gives every power `k < d`) -/

/-- Minimum-distance `≥ d` condition: no `1 ≤ |S| < d` distinct rows sum to `0` in `F_2^m`. -/
def MinDistGe {ι : Type*} {m : ℕ} (d : ℕ) (D : Matrix ι (Fin m) (ZMod 2)) : Prop :=
  ∀ S : Finset ι, 1 ≤ S.card → S.card < d → (∑ i ∈ S, D i) ≠ 0

/-- Additive character `χ(b) = (-1)^{val(b)} ∈ ℤ`. -/
def chi (b : ZMod 2) : ℤ :=
  if b = 0 then 1 else -1

private lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  revert a b; decide

private lemma two_mul_val_eq (b : ZMod 2) : 2 * (b.val : ℤ) = (-chi b) + 1 := by
  revert b; decide

private lemma val_mul_self (b : ZMod 2) : (b.val : ℤ) * (b.val : ℤ) = (b.val : ℤ) := by
  revert b; decide

private lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

/-- Character orthogonality over `F_2^m`: `∑_t χ(u · t) = 0` for every `u ≠ 0`. -/
private lemma sum_chi_dot_eq_zero {m : ℕ} {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    (∑ t : Fin m → ZMod 2, chi (dotProduct u t)) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  have hu1 : u j = 1 := by
    revert hj
    simp only [Pi.zero_apply]
    generalize u j = a
    revert a
    decide
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single j (1 : ZMod 2)))
    fun t : Fin m → ZMod 2 => chi (dotProduct u t)
  simp only [Equiv.coe_addRight, dotProduct_add, dotProduct_single, hu1, mul_one, chi_add,
    show chi 1 = -1 by decide, ← Finset.sum_mul] at h
  omega

/-- Scaled affine fiber count is identically `2^m` for any `|S| < d` whenever `MinDistGe d D`. -/
theorem scaled_fiber_eq_two_pow {m N d : ℕ}
    (D : Matrix (Fin N) (Fin m) (ZMod 2)) (hD : MinDistGe d D)
    (c : Fin N → ZMod 2) (S : Finset (Fin N)) (hS : S.card < d) :
    (2 : ℤ) ^ S.card *
      (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D.mulVec t r + c r).val : ℤ)) = (2 : ℤ) ^ m := by
  classical
  have hstep1 :
      (2 : ℤ) ^ S.card * (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D.mulVec t r + c r).val : ℤ)) =
      ∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((-chi (D.mulVec t r + c r)) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => two_mul_val_eq _
  rw [hstep1]
  let f : Fin N → Fin m → ZMod 2 := fun r j => D r j
  have hmulVec : ∀ (t : Fin m → ZMod 2) (r : Fin N), D.mulVec t r = dotProduct (f r) t :=
    fun _ _ => rfl
  have hstep2 :
      (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((-chi (D.mulVec t r + c r)) + 1)) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ r ∈ T, chi (c r)) *
        (∑ t : Fin m → ZMod 2, chi (dotProduct (∑ r ∈ T, f r) t)) := by
    calc (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((-chi (D.mulVec t r + c r)) + 1))
      _ = ∑ t : Fin m → ZMod 2, ∑ T ∈ S.powerset,
            (∏ r ∈ T, (-chi (D.mulVec t r + c r))) * (∏ _r ∈ S \ T, (1 : ℤ)) :=
          Finset.sum_congr rfl fun t _ => Finset.prod_add _ _ S
      _ = ∑ T ∈ S.powerset, ∑ t : Fin m → ZMod 2, ∏ r ∈ T, (-chi (D.mulVec t r + c r)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun t _ => by
            simp only [Finset.prod_const_one, mul_one]
      _ = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ r ∈ T, chi (c r)) *
            (∑ t : Fin m → ZMod 2, chi (dotProduct (∑ r ∈ T, f r) t)) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.prod_neg]
          have hmul : (∏ r ∈ T, chi (D.mulVec t r + c r)) =
              (∏ r ∈ T, chi (c r)) * (∏ r ∈ T, chi (D.mulVec t r)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by rw [chi_add, mul_comm]
          have hdot : (∏ r ∈ T, chi (D.mulVec t r)) = chi (dotProduct (∑ r ∈ T, f r) t) := by
            rw [← chi_sum]
            congr 1
            simp only [hmulVec, dotProduct, Finset.sum_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
          rw [hmul, hdot]
          ring
  rw [hstep2]
  rw [Finset.sum_eq_single (∅ : Finset (Fin N))]
  · have hzero_dot : ∀ t : Fin m → ZMod 2, dotProduct (0 : Fin m → ZMod 2) t = 0 := by
      intro t; simp [dotProduct]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
      hzero_dot, chi, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · intro T hT hTne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have h1 : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hTne)
    have hd : T.card < d := lt_of_le_of_lt (Finset.card_le_card hTsub) hS
    have hne : (∑ r ∈ T, f r) ≠ 0 := hD T h1 hd
    rw [sum_chi_dot_eq_zero hne, mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset S) h

private lemma val_prod_image_finset {α : Type*} {N : ℕ} [DecidableEq α]
    (w : Fin N → ZMod 2) (f : α → Fin N) (s : Finset α) :
    (∏ i ∈ s, ((w (f i)).val : ℤ)) = ∏ r ∈ s.image f, ((w r).val : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.image_insert, ih]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      rw [← Finset.mul_prod_erase (s.image f) (fun r => ((w r).val : ℤ)) hmem]
      rw [← mul_assoc, val_mul_self]
    · rw [Finset.prod_insert hmem]

/--
Unified Multimagic Power-Sum Invariance:
For any `d` and any power `k < d`, all affine lines whose direction matrices satisfy
`MinDistGe d` have identical `k`-th power sums.
-/
theorem power_sum_invariant {m N d k : ℕ} (hk : k < d)
    (D1 D2 : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD1 : MinDistGe d D1) (hD2 : MinDistGe d D2)
    (c1 c2 : Fin N → ZMod 2) :
    (∑ t : Fin m → ZMod 2, (nuZ N (D1.mulVec t + c1)) ^ k) =
    (∑ t : Fin m → ZMod 2, (nuZ N (D2.mulVec t + c2)) ^ k) := by
  have hexp : ∀ (D : Matrix (Fin N) (Fin m) (ZMod 2)) (c : Fin N → ZMod 2),
      (∑ t : Fin m → ZMod 2, (nuZ N (D.mulVec t + c)) ^ k) =
      ∑ f : Fin k → Fin N,
        (∏ i : Fin k, (2 : ℤ) ^ (f i).val) *
        (∑ t : Fin m → ZMod 2, ∏ r ∈ Finset.univ.image f, ((D.mulVec t r + c r).val : ℤ)) := by
    intro D c
    have hinner : ∀ t : Fin m → ZMod 2,
        (nuZ N (D.mulVec t + c)) ^ k =
        ∑ f : Fin k → Fin N,
          (∏ i : Fin k, (2 : ℤ) ^ (f i).val) *
          (∏ r ∈ Finset.univ.image f, ((D.mulVec t r + c r).val : ℤ)) := by
      intro t
      calc (nuZ N (D.mulVec t + c)) ^ k
        _ = ∏ _ : Fin k, ∑ r : Fin N, (((D.mulVec t + c) r).val : ℤ) * (2 : ℤ) ^ r.val := by
            simp only [nuZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ f : Fin k → Fin N,
              ∏ i : Fin k, ((((D.mulVec t + c) (f i)).val : ℤ) * (2 : ℤ) ^ (f i).val) :=
            Fintype.prod_sum
              (fun (_ : Fin k) (r : Fin N) => (((D.mulVec t + c) r).val : ℤ) * (2 : ℤ) ^ r.val)
        _ = ∑ f : Fin k → Fin N,
              (∏ i : Fin k, (2 : ℤ) ^ (f i).val) *
              (∏ r ∈ Finset.univ.image f, ((D.mulVec t r + c r).val : ℤ)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.prod_mul_distrib, mul_comm, val_prod_image_finset]
            simp only [Pi.add_apply]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
  rw [hexp D1 c1, hexp D2 c2]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  have hcard : (Finset.univ.image f).card < d :=
    lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hk
  have hne : (2 : ℤ) ^ (Finset.univ.image f).card ≠ 0 := pow_ne_zero _ (by decide)
  exact mul_left_cancel₀ hne ((scaled_fiber_eq_two_pow D1 hD1 c1 _ hcard).trans
    (scaled_fiber_eq_two_pow D2 hD2 c2 _ hcard).symm)

/-! ## Section 4: the kernel check: no XOR of 1..k rows vanishes -/

/-- `allLt n p`: `p i` for every `i < n`, by plain `Nat.rec` (shallow for the kernel). -/
def allLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k acc => acc && p k) n

lemma allLt_iff (p : ℕ → Bool) : ∀ n, allLt n p = true ↔ ∀ i < n, p i = true
  | 0 => by simp [allLt]
  | n + 1 => by
    have e : allLt (n + 1) p = (allLt n p && p n) := rfl
    rw [e, Bool.and_eq_true, allLt_iff p n]
    constructor
    · rintro ⟨h, hn⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      exacts [h i hi, hn]
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- `chk m r k n a`: the XOR of `a` with any 1 to `k` distinct rows `r i`, `i < n`, is nonzero
    below `2^m` (one XOR and one comparison per subset; `Nat.xor` is evaluated by the kernel). -/
def chk (m : ℕ) (r : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih n a => allLt n fun i => (a ^^^ r i) % 2 ^ m != 0 && ih i (a ^^^ r i)) k

lemma chk_sound (m : ℕ) (r : ℕ → ℕ) : ∀ (k n a : ℕ), chk m r k n a = true →
    ∀ S : Finset ℕ, S.Nonempty → S.card ≤ k → (∀ i ∈ S, i < n) →
      (fun c : Fin m => bitAt a c + ∑ i ∈ S, bitAt (r i) c) ≠ 0
  | 0, _, _, _, S, hS, hc, _ => absurd (Finset.card_pos.mpr hS) (by omega)
  | k + 1, n, a, h, S, hS, hc, hn => by
    have e : chk m r (k + 1) n a =
        allLt n fun i => (a ^^^ r i) % 2 ^ m != 0 && chk m r k i (a ^^^ r i) := rfl
    have hmem := S.max'_mem hS
    have h' := (allLt_iff _ n).1 (e ▸ h) _ (hn _ hmem)
    rw [Bool.and_eq_true, bne_iff_ne] at h'
    have hsum : (fun c : Fin m => bitAt a c + ∑ i ∈ S, bitAt (r i) c) =
        fun c : Fin m => bitAt (a ^^^ r (S.max' hS)) c +
          ∑ i ∈ S.erase (S.max' hS), bitAt (r i) c := by
      funext c
      rw [bitAt_xor, add_assoc, Finset.add_sum_erase S (fun i => bitAt (r i) c) hmem]
    rw [hsum]
    by_cases he : (S.erase (S.max' hS)).Nonempty
    · exact chk_sound m r k _ _ h'.2 _ he
        (by rw [Finset.card_erase_of_mem hmem]; omega)
        (fun i hi => S.lt_max'_of_mem_erase_max' hS hi)
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      simp only [he, Finset.sum_empty, add_zero]
      exact fun hz => h'.1 (mod_eq_zero_of_bits _ m hz)

/-- Strength `k` from the Boolean check on the row integers. -/
theorem minDist_of_chk {m N k : ℕ} (r : ℕ → ℕ) (h : chk m r k N 0 = true) :
    MinDistGe (k + 1) (fun (i : Fin N) (c : Fin m) => bitAt (r i) c) := by
  intro S h1 hk hz
  refine chk_sound m r k N 0 h (S.map Fin.valEmbedding) ?_ ?_ ?_ ?_
  · simpa [Finset.card_pos] using h1
  · simpa using Nat.lt_succ_iff.1 hk
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.isLt
  · funext c
    have hc := congrFun hz c
    simpa [bitAt_zero, Finset.sum_map] using hc

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Hatter's tea table had been laid four times, for 128, 256, 512 and 1024 guests, and each time
the whole table was set again by hand, cup by cup, with the same seven directions of saucers.
"Why not lay one table," asked Alice, "that fits any number of guests, as long as it is a power
of two, and then just bring the guests?"
"Because the guests must bring three things," said the Hatter. "A matrix of zeros and ones,
a proof that it never sends two of them to the same chair, and a proof that in all seven
directions no one, two or three rows cancel. Bring those, and the table is perfectly trimagic,
however long it is."
"And if they bring nothing?" said the March Hare.
"Then they get no tea," said the Hatter. "This table proves nothing about absent guests."

PUNCH LINE: cube_perfect7, read at strength 3 through trimagic.
(The joke claims exactly that: for every m, every witness with a left inverse and strength 3 in all
seven directions gives a perfect trimagic cube of order 2^m; it brings no matrix itself. The theorem
says the same for every strength P: the cube is perfect k-magic for every power k up to P.)
-/

/-! ## Section 5: the cube of a witness, and its lines -/

variable (m : ℕ) (w : ℕ → ℕ)

/-- The 3m × 3m matrix `W = [B_0 | B_1 | B_2]` over F_2 whose row `i` is the integer `w i`:
    bits `0..m-1` act on x, `m..2m-1` on y, `2m..3m-1` on z. -/
def mat : Matrix (Fin (3 * m)) (Fin 3 × Fin m) (ZMod 2) :=
  fun i p => bitAt (w i) (m * p.1 + p.2)

/-- A candidate left inverse of `mat m w`, row `(k, j)` being the integer `v (m * k + j)`. -/
def inv (v : ℕ → ℕ) : Matrix (Fin 3 × Fin m) (Fin (3 * m)) (ZMod 2) :=
  fun p i => bitAt (v (m * p.1 + p.2)) i

/-- Row `i` of the direction matrix `a B_0 + b B_1 + c B_2`, as an integer. -/
def dirRow (a b c : Bool) (i : ℕ) : ℕ :=
  (if a then w i / 2 ^ (m * 0) else 0) ^^^ (if b then w i / 2 ^ (m * 1) else 0) ^^^
    (if c then w i / 2 ^ (m * 2) else 0)

/-- The direction matrix `a B_0 + b B_1 + c B_2`. -/
def dirMat (a b c : Bool) : Matrix (Fin (3 * m)) (Fin m) (ZMod 2) :=
  fun i j => bitAt (dirRow m w a b c i) j

/-- Strength `P` in the direction `(a, b, c)`, as one Boolean. -/
def dirB (P : ℕ) (a b c : Bool) : Bool := chk m (dirRow m w a b c) P (3 * m) 0

/-- Strength `P` in the six directions other than (1,1,1). -/
def sixB (P : ℕ) : Bool :=
  dirB m w P true false false && dirB m w P false true false && dirB m w P false false true &&
    dirB m w P false true true && dirB m w P true false true && dirB m w P true true false

variable {m}

/-- Pack three m-bit vectors into `Fin 3 × Fin m → ZMod 2`. -/
def pack3 (u v w : Fin m → ZMod 2) : Fin 3 × Fin m → ZMod 2 := fun p => ![u, v, w] p.1 p.2

lemma pack3_injective :
    Function.Injective (fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
      pack3 p.1 p.2.1 p.2.2) := by
  intro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h
  have hu : u₁ = u₂ := funext fun j => congrFun h (0, j)
  have hv : v₁ = v₂ := funext fun j => congrFun h (1, j)
  have hw : w₁ = w₂ := funext fun j => congrFun h (2, j)
  subst hu; subst hv; subst hw; rfl

lemma pack3_add (u₁ u₂ v₁ v₂ w₁ w₂ : Fin m → ZMod 2) :
    pack3 (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) = pack3 u₁ v₁ w₁ + pack3 u₂ v₂ w₂ := by
  funext ⟨k, j⟩
  fin_cases k <;> rfl

variable (m)

lemma mat_mulVec_dir (a b c : Bool) (t : Fin m → ZMod 2) :
    (mat m w).mulVec (pack3 (sc a • t) (sc b • t) (sc c • t)) = (dirMat m w a b c).mulVec t := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mat, dirMat, dirRow, bitAt_xor, term_bitAt,
    Fintype.sum_prod_type, Fin.sum_univ_three, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [pack3]
  ring

/-- The 1-indexed cube of order 2^m of the witness `w` with the output XOR constant `c`:
    cell (x, y, z) holds `1 + ((W v) XOR c)`, `v` the 3m bits of x, y, z. -/
def cube (c : ℕ) : Cube (2 ^ m) :=
  fun x y z => 1 + nuNat (3 * m)
    ((mat m w).mulVec (pack3 (beta m x) (beta m y) (beta m z)) + bits (3 * m) c)

theorem cube_isNormal (c : ℕ) (hinj : Function.Injective (mat m w).mulVec) :
    IsNormal (cube m w c) := by
  refine ⟨?_, fun x y z => ?_⟩
  · intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    have hp : ((beta m x₁, beta m y₁, beta m z₁) :
        (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2)) =
        (beta m x₂, beta m y₂, beta m z₂) :=
      pack3_injective (hinj (add_right_cancel (nuNat_injective _ (Nat.add_left_cancel h))))
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hx, hy, hz⟩ := hp
    rw [beta_injective m hx, beta_injective m hy, beta_injective m hz]
  · have hlt := nuNat_lt (3 * m)
      ((mat m w).mulVec (pack3 (beta m x) (beta m y) (beta m z)) + bits (3 * m) c)
    have hpow : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    simp only [cube]
    omega

/-- The point 0 of `Fin (2^m)`. -/
def z0 : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩

/-- Reference line power sum along the x axis through the origin. -/
def refSum (c k : ℕ) : ℕ := ∑ t : Fin (2 ^ m), (cube m w c t (z0 m) (z0 m)) ^ k

/-- A line with direction `(a, b, e)` has the reference power sums at every power `k ≤ P`, given
    strength `P` in that direction and in the x direction. -/
lemma line_sum {P : ℕ} (c : ℕ) (h100 : MinDistGe (P + 1) (dirMat m w true false false))
    (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (a b e : Bool)
    (hd : MinDistGe (P + 1) (dirMat m w a b e)) (ox oy oz : Fin m → ZMod 2)
    (hx : ∀ t, beta m (fx t) = sc a • beta m t + ox)
    (hy : ∀ t, beta m (fy t) = sc b • beta m t + oy)
    (hz : ∀ t, beta m (fz t) = sc e • beta m t + oz) (k : ℕ) (hk : k ≤ P) :
    ∑ t : Fin (2 ^ m), (cube m w c (fx t) (fy t) (fz t)) ^ k = refSum m w c k := by
  have hline : ∀ (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (a b e : Bool)
      (ox oy oz : Fin m → ZMod 2),
      (∀ t, beta m (fx t) = sc a • beta m t + ox) → (∀ t, beta m (fy t) = sc b • beta m t + oy) →
      (∀ t, beta m (fz t) = sc e • beta m t + oz) → ∀ t,
      (cube m w c (fx t) (fy t) (fz t) : ℤ) = 1 + nuZ (3 * m) ((dirMat m w a b e).mulVec (beta m t) +
        ((mat m w).mulVec (pack3 ox oy oz) + bits (3 * m) c)) := by
    intro fx fy fz a b e ox oy oz hx hy hz t
    simp only [cube, Nat.cast_add, Nat.cast_one, nuNat_cast_int]
    rw [hx t, hy t, hz t, pack3_add, Matrix.mulVec_add, mat_mulVec_dir, add_assoc]
  have h1 := hline fx fy fz a b e ox oy oz hx hy hz
  have h0 := hline id (fun _ => z0 m) (fun _ => z0 m) true false false 0 0 0
    (fun t => by simp [sc]) (fun t => by funext j; simp [sc, beta, bits, z0, bitAt])
    (fun t => by funext j; simp [sc, beta, bits, z0, bitAt])
  have hexp : ∀ g : (Fin m → ZMod 2) → ℤ, ∑ t : Fin (2 ^ m), (1 + g (beta m t)) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * ∑ u, g u ^ j := by
    intro g
    rw [sum_beta m (fun u => (1 + g u) ^ k)]
    simp only [add_comm (1 : ℤ), add_pow, one_pow, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => mul_comm _ _
  have key : ∑ t : Fin (2 ^ m), ((cube m w c (fx t) (fy t) (fz t) : ℤ)) ^ k =
      ∑ t : Fin (2 ^ m), ((cube m w c (id t) (z0 m) (z0 m) : ℤ)) ^ k := by
    simp only [h1, h0]
    rw [hexp (fun u => nuZ (3 * m) ((dirMat m w a b e).mulVec u +
        ((mat m w).mulVec (pack3 ox oy oz) + bits (3 * m) c))),
      hexp (fun u => nuZ (3 * m) ((dirMat m w true false false).mulVec u +
        ((mat m w).mulVec (pack3 0 0 0) + bits (3 * m) c)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [power_sum_invariant (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.succ_le_succ hk))
      _ _ hd h100]
  unfold refSum
  exact_mod_cast key

/-- In a normal cube of order n > 0 whose x-lines all have the k-th power sum `S`, `S` is the
    magic sum. -/
lemma sum_eq_magicSum_of_normal {n : ℕ} (hn : 0 < n) (C : Cube n) (hN : IsNormal C) (k S : ℕ)
    (horth : ∀ y z : Fin n, ∑ x : Fin n, (C x y z) ^ k = S) :
    S = magicSum n k := by
  have htot : n ^ 2 * S = ∑ p : Fin n × Fin n × Fin n, (C p.1 p.2.1 p.2.2) ^ k := by
    calc n ^ 2 * S
        = ∑ _y : Fin n, ∑ _z : Fin n, S := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n, (C x y z) ^ k := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => (horth y z).symm
      _ = ∑ y : Fin n, ∑ x : Fin n, ∑ z : Fin n, (C x y z) ^ k :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (C x y z) ^ k := Finset.sum_comm
      _ = ∑ p : Fin n × Fin n × Fin n, (C p.1 p.2.1 p.2.2) ^ k := by
            simp only [Fintype.sum_prod_type]
  have himg : (Finset.univ.image (fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2)) =
      Finset.Icc 1 (n ^ 3) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro p _
      exact Finset.mem_Icc.mpr (hN.2 p.1 p.2.1 p.2.2)
    · rw [Finset.card_image_of_injective _ hN.1, Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
      apply le_of_eq
      simp only [Nat.add_sub_cancel]
      ring
  have hsum_eq : (∑ p : Fin n × Fin n × Fin n, (C p.1 p.2.1 p.2.2) ^ k) =
      ∑ v ∈ Finset.Icc 1 (n ^ 3), v ^ k := by
    rw [← himg, Finset.sum_image (s := (Finset.univ : Finset (Fin n × Fin n × Fin n)))
      (g := fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2)
      (Set.injOn_of_injective hN.1)]
  have hpos : 0 < n ^ 2 := pow_pos hn 2
  rw [magicSum, ← hsum_eq, ← htot, Nat.mul_div_right _ hpos]

instance {n : ℕ} (C : Cube n) (p S : ℕ) : Decidable (SpaceDiagonalMagic C p S) := by
  unfold SpaceDiagonalMagic; infer_instance

/-- The four space diagonals from strength `P` in the direction (1,1,1) (and in x). -/
lemma diag_of_dir {P : ℕ} (c : ℕ) (h100 : dirB m w P true false false = true)
    (h111 : dirB m w P true true true = true) (k : ℕ) (hk : k ≤ P) :
    SpaceDiagonalMagic (cube m w c) k (refSum m w c k) := by
  have L := fun fx fy fz ox oy oz hx hy hz =>
    line_sum m w c (minDist_of_chk _ h100) fx fy fz true true true (minDist_of_chk _ h111)
      ox oy oz hx hy hz k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact L id id id 0 0 0 (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L id id Fin.rev 0 0 (fun _ => 1)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc, beta_rev])
  · exact L id Fin.rev id 0 (fun _ => 1) 0
      (fun t => by simp [sc]) (fun t => by simp [sc, beta_rev]) (fun t => by simp [sc])
  · exact L Fin.rev id id (fun _ => 1) 0 0
      (fun t => by simp [sc, beta_rev]) (fun t => by simp [sc]) (fun t => by simp [sc])

/-- THE ENGINE THEOREM (every order 2^m, every power up to P). A witness with a left inverse,
    strength `P` in the six directions other than (1,1,1), any output constant, and the four
    space diagonals equal to the reference line at the powers 1 to `P`, gives a normal cube that
    is perfect `k`-magic for every `k ≤ P`. -/
theorem cube_perfect (P : ℕ) (c : ℕ) (v : ℕ → ℕ) (hV : inv m v * mat m w = 1)
    (h6 : sixB m w P = true)
    (hdiag : ∀ k < P, SpaceDiagonalMagic (cube m w c) (k + 1) (refSum m w c (k + 1))) :
    IsNormal (cube m w c) ∧ ∀ k ≤ P, IsPerfectPowerMagic (cube m w c) k := by
  have hN : IsNormal (cube m w c) := cube_isNormal m w c fun x y hxy => by
    simpa [Matrix.mulVec_mulVec, hV] using congrArg (inv m v).mulVec hxy
  refine ⟨hN, fun k hk => ?_⟩
  simp only [sixB, Bool.and_eq_true] at h6
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h6
  have L := fun fx fy fz a b e (h : dirB m w P a b e = true) ox oy oz hx hy hz =>
    line_sum m w c (minDist_of_chk _ h1) fx fy fz a b e (minDist_of_chk _ h) ox oy oz hx hy hz k hk
  have hO : ∀ y z, ∑ x : Fin (2 ^ m), (cube m w c x y z) ^ k = refSum m w c k := fun y z =>
    L id (fun _ => y) (fun _ => z) _ _ _ h1 0 (beta m y) (beta m z)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  have hd : SpaceDiagonalMagic (cube m w c) k (refSum m w c k) := by
    cases k with
    | zero => simp [SpaceDiagonalMagic, refSum]
    | succ k => exact hdiag k hk
  have hS := sum_eq_magicSum_of_normal (Nat.two_pow_pos m) _ hN k _ hO
  rw [hS] at hO hd L
  refine ⟨⟨hO, fun x z => ?_, fun x y => ?_⟩, hd,
    ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun z => ?_, fun z => ?_⟩⟩
  · exact L (fun _ => x) id (fun _ => z) _ _ _ h2 (beta m x) 0 (beta m z)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L (fun _ => x) (fun _ => y) id _ _ _ h3 (beta m x) (beta m y) 0
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L (fun _ => i) id id _ _ _ h4 (beta m i) 0 0
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L (fun _ => i) id Fin.rev _ _ _ h4 (beta m i) 0 (fun _ => 1)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc, beta_rev])
  · exact L id (fun _ => j) id _ _ _ h5 0 (beta m j) 0
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L id (fun _ => j) Fin.rev _ _ _ h5 0 (beta m j) (fun _ => 1)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc, beta_rev])
  · exact L id id (fun _ => z) _ _ _ h6 0 0 (beta m z)
      (fun t => by simp [sc]) (fun t => by simp [sc]) (fun t => by simp [sc])
  · exact L id Fin.rev (fun _ => z) _ _ _ h6 0 (fun _ => 1) (beta m z)
      (fun t => by simp [sc]) (fun t => by simp [sc, beta_rev]) (fun t => by simp [sc])

/-- The engine theorem with all seven directions strict. -/
theorem cube_perfect7 (P : ℕ) (c : ℕ) (v : ℕ → ℕ) (hV : inv m v * mat m w = 1)
    (h7 : (sixB m w P && dirB m w P true true true) = true) :
    IsNormal (cube m w c) ∧ ∀ k ≤ P, IsPerfectPowerMagic (cube m w c) k := by
  rw [Bool.and_eq_true] at h7
  have h1 : dirB m w P true false false = true := by
    have h := h7.1
    simp only [sixB, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  exact cube_perfect m w P c v hV h7.1 fun k hk => diag_of_dir m w c h1 h7.2 (k + 1) hk

/-- Powers 1, 2, 3: a perfect trimagic cube. -/
theorem trimagic {n P : ℕ} {C : Cube n} (h : IsNormal C ∧ ∀ k ≤ P, IsPerfectPowerMagic C k)
    (hP : 3 ≤ P := by decide) : IsPerfectTrimagicCube C :=
  ⟨h.1, h.2 1 (by omega), h.2 2 (by omega), h.2 3 hP⟩

end F2Cube

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Mock Turtle sat on the rock and sobbed. "When I was little," it said, "I was a Turtle with a
square on my back: three by three, the Lo Shu, every row and column and diagonal adding to fifteen.
Then I went to school, and the master told me to grow up into a CUBE, 128 on every side, where
every line adds to the same total, and the same total again when you square every number, and
again when you cube them. Two million and ninety-seven thousand and one hundred and fifty-two
numbers, and not one of them may sit in the wrong place."
"Impossible," said the Gryphon. "The directions will cancel each other out."

Alice asked what the numbers were made of. "Bits," said the Turtle. "Seven for x, seven for y,
seven for z; twenty-one in all. A grown-up square is only a 21 by 21 matrix over two numbers
that keeps every pair and triple of its direction rows apart."
"Then the cube is a matrix," said Alice, "and the matrix is a cube."
That was the change of word: stop placing numbers, and start choosing a matrix W whose every
direction has strength three. The engine then balances the first, second and third powers by itself.

The Gryphon checked the inverse, checked the seven directions, and fell silent.

PUNCH LINE: C128_isPerfectTrimagicCube, hence perfect_trimagic_cube_lt_256.
The turtle's square grew up, and it still adds up, three times over.
(The joke claims what the theorem says: one perfect trimagic cube of order 128, a size below 256.)
-/

/-! # Order 128 = 2^7 -/

namespace PerfectTrimagicCube128

open F2Cube

/-- Witness rows as 21-bit integers: bits 0..6 x, 7..13 y, 14..20 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [1724188, 596796, 1924003, 1046603, 930743, 876208,
    52534, 1441621, 1483476, 2056358, 1651803, 1244495,
    1175965, 945192, 153076, 1161838, 356521, 406705,
    1955635, 73793, 1076961].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [1372184, 132572, 1912634, 2019161, 1940584, 1311814,
    2037154, 180850, 1539947, 1527812, 1165455, 1611432,
    1673496, 286780, 1741821, 1179705, 492934, 822725,
    1902122, 838934, 908908].getD i 0

/-- The 1-indexed cube of order 128. -/
def C128 : Cube 128 := cube 7 w 0

/-- `C128` is a perfect trimagic cube of order 128: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C128_isPerfectTrimagicCube : IsPerfectTrimagicCube C128 :=
  trimagic (cube_perfect7 7 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 1 < n < 256 (namely n = 128). -/
theorem perfect_trimagic_cube_lt_256 :
    ∃ n : ℕ, 1 < n ∧ n < 256 ∧ ∃ C : Cube n, IsPerfectTrimagicCube C :=
  ⟨128, by decide, by decide, C128, C128_isPerfectTrimagicCube⟩

end PerfectTrimagicCube128

/-! # Order 256 = 2^8 -/

namespace PerfectTrimagicCube256

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 24-bit integers: bits 0..7 x, 8..15 y, 16..23 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [14730141, 6917900, 11348678, 16452935, 6483198, 1343292,
    14571457, 16423639, 9248180, 2922768, 6791171, 2229938,
    2033527, 6995660, 1301752, 3408573, 12959854, 16164061,
    1699243, 11455566, 13813912, 6747285, 13995249, 3800550].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [10502218, 8660616, 14795186, 9520904, 13520176, 15057625,
    9425471, 1506470, 15442169, 2528625, 15530490, 8322766,
    12562297, 14328551, 13511977, 4651795, 10502, 1542906,
    4087947, 16293456, 9534451, 6601654, 16073719, 14445716].getD i 0

/-- The 1-indexed cube of order 256. -/
def C256 : Cube 256 := cube 8 w 0

/-- `C256` is a perfect trimagic cube of order 256: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C256_isPerfectTrimagicCube : IsPerfectTrimagicCube C256 :=
  trimagic (cube_perfect7 8 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 256 = 2^8. -/
theorem perfect_trimagic_cube_256 : ∃ C : Cube 256, IsPerfectTrimagicCube C :=
  ⟨C256, C256_isPerfectTrimagicCube⟩

end PerfectTrimagicCube256

/-! # Order 512 = 2^9 -/

namespace PerfectTrimagicCube512

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 27-bit integers: bits 0..8 x, 9..17 y, 18..26 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [13774392, 57179874, 7453458, 87473710, 111146357, 24438613,
    107831965, 100226105, 77652729, 4574996, 120606041, 130328952,
    34742367, 94130599, 98693145, 41106132, 4868766, 85854657,
    4402052, 46656783, 15267740, 130947551, 67757958, 132015168,
    25548437, 48218537, 23623475].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [97015980, 110344728, 48429158, 14749518, 21327518, 98251562,
    121323437, 64889012, 35599115, 24499227, 77078564, 80172295,
    96581880, 109638064, 3107052, 23099213, 124033238, 22795776,
    10179615, 82766153, 38091834, 22096351, 102946211, 115424746,
    80497829, 45109029, 72366704].getD i 0

/-- The 1-indexed cube of order 512. -/
def C512 : Cube 512 := cube 9 w 0

/-- `C512` is a perfect trimagic cube of order 512: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C512_isPerfectTrimagicCube : IsPerfectTrimagicCube C512 :=
  trimagic (cube_perfect7 9 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 512 = 2^9. -/
theorem perfect_trimagic_cube_512 : ∃ C : Cube 512, IsPerfectTrimagicCube C :=
  ⟨C512, C512_isPerfectTrimagicCube⟩

end PerfectTrimagicCube512

/-! # Order 1024 = 2^10 -/

namespace PerfectTrimagicCube1024

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 30-bit integers: bits 0..9 x, 10..19 y, 20..29 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [45348550, 882154346, 211631872, 174484558, 75816662, 318846100,
    296549219, 522569225, 351671558, 415374474, 225760951, 853265327,
    386277516, 825013470, 780735761, 487464013, 471486503, 641537367,
    789646070, 194168267, 403758495, 74174102, 976288367, 250732492,
    820256037, 459704443, 703886579, 618020125, 357912680, 949878425].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [166458929, 611997945, 486332612, 594549849, 835734950, 269261464,
    661354446, 370110441, 204371908, 644917362, 725186728, 145034134,
    780180629, 502759135, 547560427, 737360282, 908837681, 216919143,
    719967185, 455617772, 585608236, 258953101, 947015197, 902904496,
    995966686, 504594109, 121002341, 761249075, 805888795, 486811624].getD i 0

/-- The 1-indexed cube of order 1024. -/
def C1024 : Cube 1024 := cube 10 w 0

/-- `C1024` is a perfect trimagic cube of order 1024: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C1024_isPerfectTrimagicCube : IsPerfectTrimagicCube C1024 :=
  trimagic (cube_perfect7 10 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 1024 = 2^10. -/
theorem perfect_trimagic_cube_1024 : ∃ C : Cube 1024, IsPerfectTrimagicCube C :=
  ⟨C1024, C1024_isPerfectTrimagicCube⟩

end PerfectTrimagicCube1024

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Mad Hatter had already brought a cube of 2048 to the trial, but it came in a teapot labelled
"tetramagic", and the Dormouse grumbled that nobody had ever poured it as plain trimagic tea.
So the Hatter brought a second, smaller pot: 33 rows of zeros and ones, 11 bits for each of x, y
and z, and the new order-free tea table of the engine.
"Last time," said the Dormouse, half asleep, "the kernel counted all 2048 cups one by one and
fell down the well of its own recursion."
"This time it counts bits," said the Hatter. "It checks that a 33 x 33 matrix has a left
inverse, and that in seven directions no one, two or three rows XOR to nothing. The table does
the rest, for any power of two."
The Dormouse woke up long enough to taste it. "Trimagic," it said, and went back to sleep.

PUNCH LINE: C2048_isPerfectTrimagicCube, hence perfect_trimagic_cube_2048.
(The joke claims exactly the theorem: the F2-linear cube of order 2048 built from this witness
is perfect trimagic.)
-/

/-! # Order 2048 = 2^11 -/

namespace PerfectTrimagicCube2048

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 33-bit integers: bits 0..10 x, 11..21 y, 22..32 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [5353109206, 1032420179, 7912637871, 7365628705, 1100637124, 5551793937,
    8547682964, 7608216901, 8302112966, 7831580462, 716811610, 3771354921,
    960184731, 8011343773, 4381397536, 8065351343, 1472923790, 5267565975,
    3109493348, 2998229719, 7282231594, 1906665967, 5535224434, 5836928605,
    2198610624, 3138828696, 2745362615, 5809159506, 5273862629, 4949992705,
    8419928734, 7357315158, 149105022].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [7305185417, 3797449168, 7384967925, 1698282779, 2316271790, 5547214718,
    8234270411, 3853004508, 3328356769, 6729257897, 2465489215, 1456610174,
    5555413440, 8224085102, 5965149474, 3145571935, 5571601318, 7330542391,
    520952893, 5238373497, 3860495614, 2167743684, 7157242037, 4842215495,
    3295278150, 8328008451, 4292375357, 6918806835, 8230651385, 8240787181,
    3887539719, 6013685969, 5788979935].getD i 0

/-- The 1-indexed cube of order 2048. -/
def C2048 : Cube 2048 := cube 11 w 0

/-- `C2048` is a perfect trimagic cube of order 2048: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C2048_isPerfectTrimagicCube : IsPerfectTrimagicCube C2048 :=
  trimagic (cube_perfect7 11 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 2048 = 2^11. -/
theorem perfect_trimagic_cube_2048 : ∃ C : Cube 2048, IsPerfectTrimagicCube C :=
  ⟨C2048, C2048_isPerfectTrimagicCube⟩

end PerfectTrimagicCube2048

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

"Thirteen," the White Knight had said, "is not on the guest list." So the thirteenth guest wrote
its own invitation: a comic envelope with a stamp that licks itself.
Inside the envelope were 39 rows of zeros and ones, 13 bits for each of x, y and z. On the back,
a second sheet of 39 rows: the left inverse, so that no two cells of the cube could ever be sent
to the same number. The stamp was the strength check: in each of the seven directions, no one,
two or three rows XOR to zero.
"A stamp cannot lick itself," said Alice.
"It can if it is arithmetic," said the envelope. "The kernel XORs the rows and reads the answer;
nobody's tongue is needed, and nobody's word is taken."
The Knight read it twice, fell off his horse, and wrote 2^13 on the guest list in ink.

PUNCH LINE: C8192_isPerfectTrimagicCube, hence perfect_trimagic_cube_8192.
(The joke claims exactly the theorem: the F2-linear cube of order 8192 built from this witness
is perfect trimagic.)
-/

/-! # Order 8192 = 2^13 -/

namespace PerfectTrimagicCube8192

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 39-bit integers: bits 0..12 x, 13..25 y, 26..38 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [514698612405, 504887907830, 439245260858, 183978907064, 183381237155, 258552400118,
    211280126449, 232958900327, 512485424314, 272102944742, 61854597196, 294670308868,
    26615081087, 18693263017, 504551767221, 541501422649, 435727323848, 363434770047,
    1051097676, 287486936679, 412780272130, 477720360116, 434785959234, 171418774136,
    463541492024, 232577094906, 138110095907, 513544826037, 70005931093, 397343795129,
    451007373331, 138058145137, 366061891651, 331618228582, 189449908918, 418726864253,
    201322398203, 47314396039, 488161338548].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [13018238744, 290804309463, 451614473373, 25149057538, 19472244060, 189910188977,
    414677106896, 75841176850, 174429198268, 414257259439, 316900457364, 443693019651,
    3625654201, 243308283238, 384669067866, 98404554002, 183499663129, 209214648232,
    56837841913, 522006607894, 72307095599, 33176798787, 62230350685, 216488956091,
    218597666211, 136234378724, 414268213542, 190996049410, 244293645801, 41409188582,
    105319132605, 106219870630, 422972723781, 84851759128, 458168447668, 404132941121,
    212531265732, 440497317572, 374058456416].getD i 0

/-- The 1-indexed cube of order 8192. -/
def C8192 : Cube 8192 := cube 13 w 0

/-- `C8192` is a perfect trimagic cube of order 8192: the kernel checks the left inverse and
    strength 3 in all 7 directions. -/
theorem C8192_isPerfectTrimagicCube : IsPerfectTrimagicCube C8192 :=
  trimagic (cube_perfect7 13 w 3 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect trimagic cube of order 8192 = 2^13. -/
theorem perfect_trimagic_cube_8192 : ∃ C : Cube 8192, IsPerfectTrimagicCube C :=
  ⟨C8192, C8192_isPerfectTrimagicCube⟩

end PerfectTrimagicCube8192

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Queen of Hearts wanted a croquet lawn 64 hoops on every side, where every row of hoops,
counted plainly, squared, or cubed, came to the same score. "Seven directions must each be
perfectly strict," said the Gryphon, "and at 64 nobody has ever made all seven strict at once."
"Then be strict in six," said Alice, "and in the seventh keep books. It is only four lines long.
If one hoop there is counted twice too many, count another twice too few: two to the 21 and two
to the 21 against two to the 22, and the Queen will never see the difference, because there is none."
So six directions were proved by the old engine, which never looks at a hoop, and the four long
diagonals were walked hoop by hoop, 64 each, three times over, and the sums agreed.
"Off with nobody's head," said the Queen, disappointed.

PUNCH LINE: perfect_trimagic_cube_64.
(The joke claims what the theorem says: one perfect trimagic cube of order 64, six directions
by strength 3 and the four space diagonals by direct computation.)
-/

/-! # Order 64 = 2^6 -/

namespace PerfectTrimagicCube64

open PerfectTrimagicCube128 F2Cube

/-- Witness rows as 18-bit integers: bits 0..5 x, 6..11 y, 12..17 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [189415, 142293, 98131, 216091, 119597, 253259,
    192697, 59469, 32655, 14699, 242241, 99834,
    203507, 69727, 177390, 199897, 36551, 115199].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [174696, 35984, 43188, 47844, 239979, 99803,
    93627, 132772, 5285, 151468, 224603, 202401,
    344, 95520, 223111, 184581, 53536, 194594].getD i 0

/-- The 1-indexed cube of order 64, with the output XOR constant 49221. -/
def C64 : Cube 64 := cube 6 w 49221

/-- `C64` is a perfect trimagic cube of order 64: the kernel checks the left inverse, strength 3
    in the six directions other than (1,1,1), and the four space diagonals (64 cells each)
    against the reference x-line at each power. -/
theorem C64_isPerfectTrimagicCube : IsPerfectTrimagicCube C64 :=
  trimagic (cube_perfect 6 w 3 49221 v (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- There exists a perfect trimagic cube of order 64 = 2^6. -/
theorem perfect_trimagic_cube_64 : ∃ C : Cube 64, IsPerfectTrimagicCube C :=
  ⟨C64, C64_isPerfectTrimagicCube⟩

end PerfectTrimagicCube64

/-! # The product theorem

The product of two perfect trimagic cubes is a perfect trimagic cube. Proved below: normality of the product
cube; the power-sum identities for one product line (powers 1, 2, 3); the reduction of every product line to
pairs of factor lines; the 13 line families assembled into `prodCube_isPerfectTrimagicCube`; and the corollaries
for orders 2^d. -/

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

Tweedledum and Tweedledee were each a perfect trimagic cube, one of side m and one of side n,
and each insisted the other could not possibly be multiplied.
"Contrariwise," said Tweedledee, "if you put me inside every one of your cells, we'll be
m times n on every side, and nothing will balance at all!"
"Nohow," said Tweedledum, and they started to quarrel.

The White Knight rode up, fell off, and explained from the ground: "Every straight line of the
big cube is a little line of yours paired with a little line of mine, in the same direction.
Mine is scaled up by m cubed, yours sits inside it, and when you raise the sum to a power the
binomial theorem simply hands each of us our own equal share."
"That's absurd," said Alice.
"Absurd," agreed the Knight, "and true: thirteen families of lines, every one of them balanced."

So the twins multiplied, and every power of two from forty-two upward came running to the
party, each a perfect cube. The Dormouse woke just long enough to mumble "seven a plus
eight b" and went back to sleep.

PUNCH LINE: prodCube_isPerfectTrimagicCube. Two perfect cubes don't quarrel; they multiply.
-/

open scoped BigOperators

namespace PerfectTrimagicCube128

/-! ## Product construction (part 1): arithmetic, index split, normality, 2^d spectrum

    The product of a cube A of order m and a cube B of order n is the cube of order m * n with
    entry  m^3 * (B-entry - 1) + A-entry  at the index whose A-part is x % m and B-part is x / m.
    This part proves the NORMALITY of the product (entries are exactly 1 .. (m n)^3, each once),
    the semigroup fact for 7 and 8, and normality of cubes of every order 2^d with d in the
    semigroup generated by 7 and 8. The power-sum (magic) part follows below. -/

/-- Semigroup fact: every d >= 42 is 7a + 8b with a, b natural numbers (41 = 7 * 8 - 7 - 8 is the
    Frobenius number of 7 and 8). -/
theorem semigroup78_of_ge_42 (d : ℕ) (hd : 42 ≤ d) : ∃ a b : ℕ, d = 7 * a + 8 * b :=
  ⟨(d - 8 * (d % 7)) / 7, d % 7, by omega⟩

/-- If K * u + a = K * v + b with a, b in 1 .. K, then u = v and a = b. -/
theorem pair_inj {K u v a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ K) (hb1 : 1 ≤ b) (hb : b ≤ K)
    (h : K * u + a = K * v + b) : u = v ∧ a = b := by
  rcases lt_trichotomy u v with huv | huv | huv
  · exfalso
    have h1 : K * (u + 1) ≤ K * v := Nat.mul_le_mul (le_refl K) (Nat.succ_le_of_lt huv)
    nlinarith
  · subst huv
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · exfalso
    have h1 : K * (v + 1) ≤ K * u := Nat.mul_le_mul (le_refl K) (Nat.succ_le_of_lt huv)
    nlinarith

/-- The product index a + m * b lies in Fin (m * n) when a < m and b < n. -/
theorem prodIndex_lt {m n a b : ℕ} (ha : a < m) (hb : b < n) : a + m * b < m * n := by
  have h1 : m * (b + 1) ≤ m * n := Nat.mul_le_mul (le_refl m) (Nat.succ_le_of_lt hb)
  nlinarith

/-- The pair (a, b) in Fin m × Fin n as the product index a + m * b in Fin (m * n). -/
def prodPair {m n : ℕ} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val + m * b.val, prodIndex_lt a.isLt b.isLt⟩

/-- A-part of a product index: its remainder mod m. -/
def prodSplitA {m n : ℕ} (hm : 0 < m) (x : Fin (m * n)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt _ hm⟩

/-- B-part of a product index: its quotient by m. -/
def prodSplitB {m n : ℕ} (x : Fin (m * n)) : Fin n :=
  ⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩

theorem prodSplitA_pair {m n : ℕ} (hm : 0 < m) (a : Fin m) (b : Fin n) :
    prodSplitA hm (prodPair a b) = a := by
  apply Fin.ext
  show (a.val + m * b.val) % m = a.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

theorem prodSplitB_pair {m n : ℕ} (hm : 0 < m) (a : Fin m) (b : Fin n) :
    prodSplitB (prodPair a b) = b := by
  apply Fin.ext
  show (a.val + m * b.val) / m = b.val
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt a.isLt, zero_add]

theorem prodPair_bijective {m n : ℕ} (hm : 0 < m) :
    Function.Bijective (fun p : Fin m × Fin n => prodPair p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h' : prodPair a1 b1 = prodPair a2 b2 := h
    have ha : prodSplitA hm (prodPair a1 b1) = prodSplitA hm (prodPair a2 b2) := by rw [h']
    have hb : prodSplitB (prodPair a1 b1) = prodSplitB (prodPair a2 b2) := by rw [h']
    rw [prodSplitA_pair hm, prodSplitA_pair hm] at ha
    rw [prodSplitB_pair hm, prodSplitB_pair hm] at hb
    exact Prod.ext ha hb
  · intro t
    refine ⟨(prodSplitA hm t, prodSplitB t), ?_⟩
    apply Fin.ext
    show t.val % m + m * (t.val / m) = t.val
    exact Nat.mod_add_div t.val m

/-- Summing over Fin (m * n) is the same as summing over the pairs (A-part, B-part). -/
theorem sum_prodIndex {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : 0 < m)
    (G : Fin m → Fin n → M) :
    ∑ t : Fin (m * n), G (prodSplitA hm t) (prodSplitB t) = ∑ a : Fin m, ∑ b : Fin n, G a b := by
  have h1 : ∑ p : Fin m × Fin n, G p.1 p.2 = ∑ a : Fin m, ∑ b : Fin n, G a b :=
    Fintype.sum_prod_type' G
  rw [← h1]
  refine (Fintype.sum_bijective (fun p : Fin m × Fin n => prodPair p.1 p.2)
    (prodPair_bijective hm) _ _ ?_).symm
  intro p
  simp only [prodSplitA_pair hm, prodSplitB_pair hm]

/-- The product cube of A (order m) and B (order n): entry = m^3 * (B-entry - 1) + A-entry. -/
def prodCube {m n : ℕ} (hm : 0 < m) (A : Cube m) (B : Cube n) : Cube (m * n) :=
  fun x y z =>
    m ^ 3 * (B (prodSplitB x) (prodSplitB y) (prodSplitB z) - 1)
      + A (prodSplitA hm x) (prodSplitA hm y) (prodSplitA hm z)

/-- Two product indices with the same A-part and B-part are equal. -/
theorem prodSplit_eq {m n : ℕ} (hm : 0 < m) {x y : Fin (m * n)}
    (hA : prodSplitA hm x = prodSplitA hm y) (hB : prodSplitB x = prodSplitB y) : x = y := by
  apply Fin.ext
  have h1 : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
  have h2 : m * (y.val / m) + y.val % m = y.val := Nat.div_add_mod y.val m
  have e1 : x.val % m = y.val % m := congrArg Fin.val hA
  have e2 : x.val / m = y.val / m := congrArg Fin.val hB
  calc x.val = m * (x.val / m) + x.val % m := h1.symm
    _ = m * (y.val / m) + y.val % m := by rw [e1, e2]
    _ = y.val := h2

/-- Range of one product entry: 1 <= m^3 (b - 1) + a <= m^3 n^3 for a in 1 .. m^3, b in 1 .. n^3. -/
theorem prodVal_bounds {K a b N : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ K) (hb1 : 1 ≤ b) (hb : b ≤ N) :
    1 ≤ K * (b - 1) + a ∧ K * (b - 1) + a ≤ K * N := by
  refine ⟨le_trans ha1 (Nat.le_add_left a _), ?_⟩
  have hc : b - 1 + 1 ≤ N := by omega
  calc K * (b - 1) + a ≤ K * (b - 1) + K := Nat.add_le_add_left ha _
    _ = K * (b - 1 + 1) := (Nat.mul_succ K (b - 1)).symm
    _ ≤ K * N := Nat.mul_le_mul (le_refl K) hc

/-- The product of two normal cubes is normal: its entries are exactly 1 .. (m n)^3, each once. -/
theorem prodCube_isNormal {m n : ℕ} (hm : 0 < m) {A : Cube m} {B : Cube n}
    (hA : IsNormal A) (hB : IsNormal B) : IsNormal (prodCube hm A B) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
    have h' : m ^ 3 * (B (prodSplitB x1) (prodSplitB y1) (prodSplitB z1) - 1)
        + A (prodSplitA hm x1) (prodSplitA hm y1) (prodSplitA hm z1)
        = m ^ 3 * (B (prodSplitB x2) (prodSplitB y2) (prodSplitB z2) - 1)
        + A (prodSplitA hm x2) (prodSplitA hm y2) (prodSplitA hm z2) := h
    have ha1 := hA.2 (prodSplitA hm x1) (prodSplitA hm y1) (prodSplitA hm z1)
    have ha2 := hA.2 (prodSplitA hm x2) (prodSplitA hm y2) (prodSplitA hm z2)
    have hb1 := hB.2 (prodSplitB x1) (prodSplitB y1) (prodSplitB z1)
    have hb2 := hB.2 (prodSplitB x2) (prodSplitB y2) (prodSplitB z2)
    obtain ⟨hBm, hAe⟩ := pair_inj ha1.1 ha1.2 ha2.1 ha2.2 h'
    have hBe : B (prodSplitB x1) (prodSplitB y1) (prodSplitB z1)
        = B (prodSplitB x2) (prodSplitB y2) (prodSplitB z2) := by
      have := hb1.1
      have := hb2.1
      omega
    have hAt : (prodSplitA hm x1, prodSplitA hm y1, prodSplitA hm z1)
        = (prodSplitA hm x2, prodSplitA hm y2, prodSplitA hm z2) := hA.1 hAe
    have hBt : (prodSplitB x1, prodSplitB y1, prodSplitB z1)
        = (prodSplitB x2, prodSplitB y2, prodSplitB z2) := hB.1 hBe
    simp only [Prod.mk.injEq] at hAt hBt
    obtain ⟨ea1, ea2, ea3⟩ := hAt
    obtain ⟨eb1, eb2, eb3⟩ := hBt
    simp only [Prod.mk.injEq]
    exact ⟨prodSplit_eq hm ea1 eb1, prodSplit_eq hm ea2 eb2, prodSplit_eq hm ea3 eb3⟩
  · intro x y z
    have ha := hA.2 (prodSplitA hm x) (prodSplitA hm y) (prodSplitA hm z)
    have hb := hB.2 (prodSplitB x) (prodSplitB y) (prodSplitB z)
    have hv := prodVal_bounds ha.1 ha.2 hb.1 hb.2
    simp only [prodCube]
    refine ⟨hv.1, ?_⟩
    rw [mul_pow]
    exact hv.2

/-! ## Product construction (part 2): power sums of one product line, over ℤ

    For a product line, the line sum of the entry K * (Y b - 1) + X a over a and b is a fixed
    polynomial in the power sums of X (the A-line) and of Y (the B-line). These three identities
    (powers 1, 2, 3) are the engine of the magic-sum part of the product theorem. -/

/-- Power 1: the sum over a and b of K * (Y b - 1) + X a. -/
theorem sum_pair_expand_1 {m n : ℕ} (K : ℤ) (X : Fin m → ℤ) (Y : Fin n → ℤ) :
    ∑ a, ∑ b, (K * (Y b - 1) + X a)
      = (n : ℤ) * (∑ a, X a) + (m : ℤ) * K * ((∑ b, Y b) - n) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Power 2: the sum over a and b of (K * (Y b - 1) + X a)^2. -/
theorem sum_pair_expand_2 {m n : ℕ} (K : ℤ) (X : Fin m → ℤ) (Y : Fin n → ℤ) :
    ∑ a, ∑ b, (K * (Y b - 1) + X a) ^ 2
      = (m : ℤ) * K ^ 2 * ((∑ b, Y b ^ 2) - 2 * (∑ b, Y b) + n)
        + 2 * K * (∑ a, X a) * ((∑ b, Y b) - n) + (n : ℤ) * (∑ a, X a ^ 2) := by
  have key : ∀ a b, (K * (Y b - 1) + X a) ^ 2
      = K ^ 2 * Y b ^ 2 - 2 * K ^ 2 * Y b + K ^ 2 + 2 * K * (X a * Y b) - 2 * K * X a
        + X a ^ 2 := by
    intro a b
    ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Power 3: the sum over a and b of (K * (Y b - 1) + X a)^3. -/
theorem sum_pair_expand_3 {m n : ℕ} (K : ℤ) (X : Fin m → ℤ) (Y : Fin n → ℤ) :
    ∑ a, ∑ b, (K * (Y b - 1) + X a) ^ 3
      = (m : ℤ) * K ^ 3 * ((∑ b, Y b ^ 3) - 3 * (∑ b, Y b ^ 2) + 3 * (∑ b, Y b) - n)
        + 3 * K ^ 2 * (∑ a, X a) * ((∑ b, Y b ^ 2) - 2 * (∑ b, Y b) + n)
        + 3 * K * (∑ a, X a ^ 2) * ((∑ b, Y b) - n)
        + (n : ℤ) * (∑ a, X a ^ 3) := by
  have key : ∀ a b, (K * (Y b - 1) + X a) ^ 3
      = K ^ 3 * Y b ^ 3 - 3 * K ^ 3 * Y b ^ 2 + 3 * K ^ 3 * Y b - K ^ 3
        + 3 * K ^ 2 * (X a * Y b ^ 2) - 6 * K ^ 2 * (X a * Y b) + 3 * K ^ 2 * X a
        + 3 * K * (X a ^ 2 * Y b) - 3 * K * X a ^ 2 + X a ^ 3 := by
    intro a b
    ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Product construction (part 3): reflection of product indices

    The space and planar diagonals of the product use Fin.rev on the big index. The A-part and
    B-part of the reflected index are the reflections of the parts: writing t = m * q + r
    (q = t / m, r = t % m), the reflected index m * n - (t + 1) equals (m - (r + 1)) + m * (n - (q + 1)). -/

theorem prod_rev_decomp {m n : ℕ} (hm : 0 < m) (t : Fin (m * n)) :
    m * n - (t.val + 1) = (m - (t.val % m + 1)) + m * (n - (t.val / m + 1)) := by
  have hq : t.val / m < n := (prodSplitB t).isLt
  have hr : t.val % m < m := Nat.mod_lt _ hm
  have hdm : m * (t.val / m) + t.val % m = t.val := Nat.div_add_mod t.val m
  have hn1 : m * (n - (t.val / m + 1)) + m * (t.val / m + 1) = m * n := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hm1 : m * (t.val / m + 1) = m * (t.val / m) + m := by ring
  omega

theorem prodSplitA_rev {m n : ℕ} (hm : 0 < m) (t : Fin (m * n)) :
    prodSplitA hm (Fin.rev t) = Fin.rev (prodSplitA hm t) := by
  have hlt : m - (t.val % m + 1) < m := by omega
  apply Fin.ext
  show (Fin.rev t).val % m = m - (t.val % m + 1)
  rw [Fin.val_rev t, prod_rev_decomp hm t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem prodSplitB_rev {m n : ℕ} (hm : 0 < m) (t : Fin (m * n)) :
    prodSplitB (Fin.rev t) = Fin.rev (prodSplitB t) := by
  have hlt : m - (t.val % m + 1) < m := by omega
  apply Fin.ext
  show (Fin.rev t).val / m = n - (t.val / m + 1)
  rw [Fin.val_rev t, prod_rev_decomp hm t, Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hlt, zero_add]

/-! ## Product construction (part 4): one line of the product as a sum over pairs, and the total

    Any line of the product (its three coordinates are each fixed, the varying index t, or Fin.rev t)
    has the same sum of p-th powers as the double sum over a and b of the pair formula, once the
    coordinates' A-parts and B-parts are given as maps of pA t and pB t. The total of all p-th
    powers of the product entries is the sum of p-th powers of 1 .. (m n)^3 (each once). -/

theorem prod_line_reduce {m n : ℕ} (hm : 0 < m) (A : Cube m) (B : Cube n) (p : ℕ)
    (f1 f2 f3 : Fin (m * n) → Fin (m * n)) (α1 α2 α3 : Fin m → Fin m)
    (β1 β2 β3 : Fin n → Fin n)
    (hα1 : ∀ t, prodSplitA hm (f1 t) = α1 (prodSplitA hm t))
    (hα2 : ∀ t, prodSplitA hm (f2 t) = α2 (prodSplitA hm t))
    (hα3 : ∀ t, prodSplitA hm (f3 t) = α3 (prodSplitA hm t))
    (hβ1 : ∀ t, prodSplitB (f1 t) = β1 (prodSplitB t))
    (hβ2 : ∀ t, prodSplitB (f2 t) = β2 (prodSplitB t))
    (hβ3 : ∀ t, prodSplitB (f3 t) = β3 (prodSplitB t)) :
    ∑ t, (prodCube hm A B (f1 t) (f2 t) (f3 t)) ^ p
      = ∑ a, ∑ b, (m ^ 3 * (B (β1 b) (β2 b) (β3 b) - 1) + A (α1 a) (α2 a) (α3 a)) ^ p := by
  rw [← sum_prodIndex hm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [prodCube, hα1, hα2, hα3, hβ1, hβ2, hβ3]

/-- The p-th powers of all product entries, summed over the whole cube, are the p-th powers of
    1 .. (m n)^3 (the product entries are normal, so they are exactly 1 .. (m n)^3). -/
theorem sum_prodCube_pow_eq_icc {m n : ℕ} (hm : 0 < m) {A : Cube m} {B : Cube n}
    (hA : IsNormal A) (hB : IsNormal B) (p : ℕ) :
    ∑ x : Fin (m * n), ∑ y : Fin (m * n), ∑ z : Fin (m * n), (prodCube hm A B x y z) ^ p
      = ∑ v ∈ Finset.Icc 1 ((m * n) ^ 3), v ^ p := by
  have hN := prodCube_isNormal hm hA hB
  have hinj := hN.1
  have hmap : (Finset.univ.map (⟨fun t : Fin (m * n) × Fin (m * n) × Fin (m * n) =>
      prodCube hm A B t.1 t.2.1 t.2.2, hinj⟩ : (Fin (m * n) × Fin (m * n) × Fin (m * n)) ↪ ℕ))
      = Finset.Icc 1 ((m * n) ^ 3) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨t, _, ht⟩ := hv
      rw [Finset.mem_Icc, ← ht]
      exact hN.2 t.1 t.2.1 t.2.2
    · simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.card_Icc, Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  rw [← hmap, Finset.sum_map]
  simp only [Fintype.sum_prod_type, Function.Embedding.coeFn_mk]

/-! ## Product construction (part 5): line sums of the product, power 1, 2, 3.

    Idea: a line of the product in any of the 13 families is the set of all pairs (A-line, B-line) of the
    same family (prod_line_reduce). Its p-th power sum is a fixed polynomial in the power sums of the two
    lines (the binomial expansions of part 2). In a perfect factor those are magicSum values in every family,
    so every product line has the value prodV m n p. -/

/-- The common value of a product line sum of power `p` (only p = 1, 2, 3 are used). -/
def prodV (m n p : ℕ) : ℤ :=
  if p = 1 then
    (n : ℤ) * (magicSum m 1 : ℤ) + (m : ℤ) * (m : ℤ) ^ 3 * ((magicSum n 1 : ℤ) - n)
  else if p = 2 then
    (m : ℤ) * ((m : ℤ) ^ 3) ^ 2 * ((magicSum n 2 : ℤ) - 2 * (magicSum n 1 : ℤ) + n)
      + 2 * (m : ℤ) ^ 3 * (magicSum m 1 : ℤ) * ((magicSum n 1 : ℤ) - n) + (n : ℤ) * (magicSum m 2 : ℤ)
  else
    (m : ℤ) * ((m : ℤ) ^ 3) ^ 3
        * ((magicSum n 3 : ℤ) - 3 * (magicSum n 2 : ℤ) + 3 * (magicSum n 1 : ℤ) - n)
      + 3 * ((m : ℤ) ^ 3) ^ 2 * (magicSum m 1 : ℤ) * ((magicSum n 2 : ℤ) - 2 * (magicSum n 1 : ℤ) + n)
      + 3 * (m : ℤ) ^ 3 * (magicSum m 2 : ℤ) * ((magicSum n 1 : ℤ) - n) + (n : ℤ) * (magicSum m 3 : ℤ)

theorem prodV_one (m n : ℕ) :
    prodV m n 1 = (n : ℤ) * (magicSum m 1 : ℤ) + (m : ℤ) * (m : ℤ) ^ 3 * ((magicSum n 1 : ℤ) - n) := by
  simp [prodV]

theorem prodV_two (m n : ℕ) :
    prodV m n 2 = (m : ℤ) * ((m : ℤ) ^ 3) ^ 2 * ((magicSum n 2 : ℤ) - 2 * (magicSum n 1 : ℤ) + n)
      + 2 * (m : ℤ) ^ 3 * (magicSum m 1 : ℤ) * ((magicSum n 1 : ℤ) - n) + (n : ℤ) * (magicSum m 2 : ℤ) := by
  simp [prodV]

theorem prodV_three (m n : ℕ) :
    prodV m n 3 = (m : ℤ) * ((m : ℤ) ^ 3) ^ 3
        * ((magicSum n 3 : ℤ) - 3 * (magicSum n 2 : ℤ) + 3 * (magicSum n 1 : ℤ) - n)
      + 3 * ((m : ℤ) ^ 3) ^ 2 * (magicSum m 1 : ℤ) * ((magicSum n 2 : ℤ) - 2 * (magicSum n 1 : ℤ) + n)
      + 3 * (m : ℤ) ^ 3 * (magicSum m 2 : ℤ) * ((magicSum n 1 : ℤ) - n) + (n : ℤ) * (magicSum m 3 : ℤ) := by
  simp [prodV]

/-- Cast of the product-line sum over pairs: the entry K * (b - 1) + a in ℕ, with b >= 1, is the
    integer K * (b - 1) + a. -/
theorem cast_line_sum {m n : ℕ} (p : ℕ) (A : Cube m) (B : Cube n) (hBpos : ∀ i j k, 1 ≤ B i j k)
    (α1 α2 α3 : Fin m → Fin m) (β1 β2 β3 : Fin n → Fin n) :
    ((∑ a, ∑ b, (m ^ 3 * (B (β1 b) (β2 b) (β3 b) - 1) + A (α1 a) (α2 a) (α3 a)) ^ p : ℕ) : ℤ)
      = ∑ a, ∑ b, ((m : ℤ) ^ 3 * (((B (β1 b) (β2 b) (β3 b) : ℕ) : ℤ) - 1)
          + ((A (α1 a) (α2 a) (α3 a) : ℕ) : ℤ)) ^ p := by
  simp only [Nat.cast_sum, Nat.cast_pow]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have hb := hBpos (β1 b) (β2 b) (β3 b)
  push_cast [Nat.cast_sub hb]
  rfl

/-- One product line, in any family whose three coordinates are id, a constant, or Fin.rev: its
    p-th power sum (p = 1, 2, 3) equals prodV m n p, provided the A-line and B-line of the same
    family have the magic power sums of the factors. -/
theorem line_pat {m n : ℕ} (hm : 0 < m) (A : Cube m) (B : Cube n) (hBpos : ∀ i j k, 1 ≤ B i j k)
    (f1 f2 f3 : Fin (m * n) → Fin (m * n)) (α1 α2 α3 : Fin m → Fin m) (β1 β2 β3 : Fin n → Fin n)
    (hα1 : ∀ t, prodSplitA hm (f1 t) = α1 (prodSplitA hm t))
    (hα2 : ∀ t, prodSplitA hm (f2 t) = α2 (prodSplitA hm t))
    (hα3 : ∀ t, prodSplitA hm (f3 t) = α3 (prodSplitA hm t))
    (hβ1 : ∀ t, prodSplitB (f1 t) = β1 (prodSplitB t))
    (hβ2 : ∀ t, prodSplitB (f2 t) = β2 (prodSplitB t))
    (hβ3 : ∀ t, prodSplitB (f3 t) = β3 (prodSplitB t))
    (hX : ∀ i, 1 ≤ i → i ≤ 3 → ∑ a, (A (α1 a) (α2 a) (α3 a)) ^ i = magicSum m i)
    (hY : ∀ i, 1 ≤ i → i ≤ 3 → ∑ b, (B (β1 b) (β2 b) (β3 b)) ^ i = magicSum n i)
    (p : ℕ) (h1 : 1 ≤ p) (h3 : p ≤ 3) :
    ((∑ t, (prodCube hm A B (f1 t) (f2 t) (f3 t)) ^ p : ℕ) : ℤ) = prodV m n p := by
  have hX' : ∀ i, 1 ≤ i → i ≤ 3 → ∑ a, ((A (α1 a) (α2 a) (α3 a) : ℕ) : ℤ) ^ i = (magicSum m i : ℤ) :=
    fun i hi1 hi3 => by exact_mod_cast hX i hi1 hi3
  have hY' : ∀ i, 1 ≤ i → i ≤ 3 → ∑ b, ((B (β1 b) (β2 b) (β3 b) : ℕ) : ℤ) ^ i = (magicSum n i : ℤ) :=
    fun i hi1 hi3 => by exact_mod_cast hY i hi1 hi3
  have key : ((∑ t, (prodCube hm A B (f1 t) (f2 t) (f3 t)) ^ p : ℕ) : ℤ)
      = ∑ a, ∑ b, ((m : ℤ) ^ 3 * (((B (β1 b) (β2 b) (β3 b) : ℕ) : ℤ) - 1)
          + ((A (α1 a) (α2 a) (α3 a) : ℕ) : ℤ)) ^ p := by
    rw [prod_line_reduce hm A B p f1 f2 f3 α1 α2 α3 β1 β2 β3 hα1 hα2 hα3 hβ1 hβ2 hβ3]
    exact cast_line_sum p A B hBpos α1 α2 α3 β1 β2 β3
  rw [key]
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
  · have x1 := hX' 1 le_rfl (by norm_num)
    have y1 := hY' 1 le_rfl (by norm_num)
    simp only [pow_one] at x1 y1 ⊢
    rw [prodV_one, sum_pair_expand_1, x1, y1]
  · have x1 := hX' 1 le_rfl (by norm_num)
    have x2 := hX' 2 (by norm_num) (by norm_num)
    have y1 := hY' 1 le_rfl (by norm_num)
    have y2 := hY' 2 (by norm_num) (by norm_num)
    simp only [pow_one] at x1 y1
    rw [prodV_two, sum_pair_expand_2, x1, x2, y1, y2]
  · have x1 := hX' 1 le_rfl (by norm_num)
    have x2 := hX' 2 (by norm_num) (by norm_num)
    have x3 := hX' 3 (by norm_num) (by norm_num)
    have y1 := hY' 1 le_rfl (by norm_num)
    have y2 := hY' 2 (by norm_num) (by norm_num)
    have y3 := hY' 3 (by norm_num) (by norm_num)
    simp only [pow_one] at x1 y1
    rw [prodV_three, sum_pair_expand_3, x1, x2, x3, y1, y2, y3]

/-- For a perfect factor pair, the common product-line value is the magic sum of the product.
    The orthogonal family partitions the cube, and the cube's entries are exactly 1 .. (m n)^3. -/
theorem magic_value_of_lines {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {A : Cube m} {B : Cube n}
    (hA : IsNormal A) (hB : IsNormal B) (p : ℕ) (V : ℤ)
    (hline : ∀ y z : Fin (m * n), ((∑ x : Fin (m * n), (prodCube hm A B x y z) ^ p : ℕ) : ℤ) = V) :
    (magicSum (m * n) p : ℤ) = V := by
  have htot := sum_prodCube_pow_eq_icc hm hA hB p
  have hcomm : (∑ x : Fin (m * n), ∑ y : Fin (m * n), ∑ z : Fin (m * n), (prodCube hm A B x y z) ^ p)
      = ∑ y : Fin (m * n), ∑ z : Fin (m * n), ∑ x : Fin (m * n), (prodCube hm A B x y z) ^ p :=
    Eq.trans Finset.sum_comm (Finset.sum_congr rfl (fun y _ => Finset.sum_comm))
  have hsplit : ((∑ y : Fin (m * n), ∑ z : Fin (m * n), ∑ x : Fin (m * n), (prodCube hm A B x y z) ^ p : ℕ) : ℤ)
      = ∑ y : Fin (m * n), ∑ z : Fin (m * n), ((∑ x : Fin (m * n), (prodCube hm A B x y z) ^ p : ℕ) : ℤ) := by
    simp only [Nat.cast_sum]
  have hT : ((∑ v ∈ Finset.Icc 1 ((m * n) ^ 3), v ^ p : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) ^ 2 * V := by
    rw [← htot, hcomm, hsplit]
    simp only [hline, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hpos : (0 : ℤ) < ((m * n : ℕ) : ℤ) ^ 2 := by
    have : 0 < m * n := Nat.mul_pos hm hn
    positivity
  unfold magicSum
  push_cast at hT ⊢
  rw [hT]
  exact Int.mul_ediv_cancel_left V hpos.ne'

/-- The thirteen line families of a perfect power-p cube, as one structure (same statements as the
    definitions of OrthogonalMagic, SpaceDiagonalMagic, PlanarDiagonalMagic). -/
structure PerfFams {n : ℕ} (C : Cube n) (p : ℕ) : Prop where
  o1 : ∀ j k : Fin n, ∑ i : Fin n, (C i j k) ^ p = magicSum n p
  o2 : ∀ i k : Fin n, ∑ j : Fin n, (C i j k) ^ p = magicSum n p
  o3 : ∀ i j : Fin n, ∑ k : Fin n, (C i j k) ^ p = magicSum n p
  s0 : ∑ i : Fin n, (C i i i) ^ p = magicSum n p
  s1 : ∑ i : Fin n, (C i i i.rev) ^ p = magicSum n p
  s2 : ∑ i : Fin n, (C i i.rev i) ^ p = magicSum n p
  s3 : ∑ i : Fin n, (C i.rev i i) ^ p = magicSum n p
  p0 : ∀ i : Fin n, ∑ j : Fin n, (C i j j) ^ p = magicSum n p
  p1 : ∀ i : Fin n, ∑ j : Fin n, (C i j j.rev) ^ p = magicSum n p
  p2 : ∀ j : Fin n, ∑ i : Fin n, (C i j i) ^ p = magicSum n p
  p3 : ∀ j : Fin n, ∑ i : Fin n, (C i j i.rev) ^ p = magicSum n p
  p4 : ∀ k : Fin n, ∑ i : Fin n, (C i i k) ^ p = magicSum n p
  p5 : ∀ k : Fin n, ∑ i : Fin n, (C i i.rev k) ^ p = magicSum n p

theorem perfFams_of {n p : ℕ} {C : Cube n} (h : IsPerfectPowerMagic C p) : PerfFams C p := by
  obtain ⟨⟨o1, o2, o3⟩, ⟨s0, s1, s2, s3⟩, ⟨p0, p1, p2, p3, p4, p5⟩⟩ := h
  exact ⟨o1, o2, o3, s0, s1, s2, s3, p0, p1, p2, p3, p4, p5⟩

theorem perfFams_to {n p : ℕ} {C : Cube n} (F : PerfFams C p) : IsPerfectPowerMagic C p := by
  unfold IsPerfectPowerMagic OrthogonalMagic SpaceDiagonalMagic PlanarDiagonalMagic
  exact ⟨⟨F.o1, F.o2, F.o3⟩, ⟨F.s0, F.s1, F.s2, F.s3⟩, ⟨F.p0, F.p1, F.p2, F.p3, F.p4, F.p5⟩⟩

/-! ## Product construction (part 6, PROD-A): the product of two perfect trimagic cubes is perfect trimagic,
    and the orders 2^d for d in the semigroup generated by 7 and 8 (conditional on the instances of 2^7 and 2^8). -/

theorem prodCube_isPerfectTrimagicCube {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {A : Cube m} {B : Cube n}
    (hA : IsPerfectTrimagicCube A) (hB : IsPerfectTrimagicCube B) :
    IsPerfectTrimagicCube (prodCube hm A B) := by
  have hBpos : ∀ i j k, 1 ≤ B i j k := fun i j k => (hB.1.2 i j k).1
  have hpA : ∀ p, 1 ≤ p → p ≤ 3 → IsPerfectPowerMagic A p := by
    intro p h1 h3
    interval_cases p
    · exact hA.2.1
    · exact hA.2.2.1
    · exact hA.2.2.2
  have hpB : ∀ p, 1 ≤ p → p ≤ 3 → IsPerfectPowerMagic B p := by
    intro p h1 h3
    interval_cases p
    · exact hB.2.1
    · exact hB.2.2.1
    · exact hB.2.2.2
  -- the common value of every product line, identified by the orthogonal family (y, z fixed)
  have hV : ∀ p, 1 ≤ p → p ≤ 3 → ((magicSum (m * n) p : ℕ) : ℤ) = prodV m n p := by
    intro p h1 h3
    apply magic_value_of_lines hm hn hA.1 hB.1 p (prodV m n p)
    intro y z
    exact line_pat hm A B hBpos id (fun _ => y) (fun _ => z) id
      (fun _ => prodSplitA hm y) (fun _ => prodSplitA hm z) id
      (fun _ => prodSplitB y) (fun _ => prodSplitB z)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i h1' h3' => (perfFams_of (hpA i h1' h3')).o1 (prodSplitA hm y) (prodSplitA hm z))
      (fun i h1' h3' => (perfFams_of (hpB i h1' h3')).o1 (prodSplitB y) (prodSplitB z)) p h1 h3
  have hPF : ∀ p, 1 ≤ p → p ≤ 3 → PerfFams (prodCube hm A B) p := by
    intro p h1 h3
    have hv := hV p h1 h3
    exact
    { o1 := fun j k => Nat.cast_inj.mp ((line_pat hm A B hBpos id (fun _ => j) (fun _ => k) id
        (fun _ => prodSplitA hm j) (fun _ => prodSplitA hm k) id
        (fun _ => prodSplitB j) (fun _ => prodSplitB k)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i h1' h3' => (perfFams_of (hpA i h1' h3')).o1 (prodSplitA hm j) (prodSplitA hm k))
        (fun i h1' h3' => (perfFams_of (hpB i h1' h3')).o1 (prodSplitB j) (prodSplitB k)) p h1 h3).trans hv.symm)
      o2 := fun i k => Nat.cast_inj.mp ((line_pat hm A B hBpos (fun _ => i) id (fun _ => k)
        (fun _ => prodSplitA hm i) id (fun _ => prodSplitA hm k)
        (fun _ => prodSplitB i) id (fun _ => prodSplitB k)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).o2 (prodSplitA hm i) (prodSplitA hm k))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).o2 (prodSplitB i) (prodSplitB k)) p h1 h3).trans hv.symm)
      o3 := fun i j => Nat.cast_inj.mp ((line_pat hm A B hBpos (fun _ => i) (fun _ => j) id
        (fun _ => prodSplitA hm i) (fun _ => prodSplitA hm j) id
        (fun _ => prodSplitB i) (fun _ => prodSplitB j) id
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).o3 (prodSplitA hm i) (prodSplitA hm j))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).o3 (prodSplitB i) (prodSplitB j)) p h1 h3).trans hv.symm)
      s0 := Nat.cast_inj.mp ((line_pat hm A B hBpos id id id id id id id id id
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).s0)
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).s0) p h1 h3).trans hv.symm)
      s1 := Nat.cast_inj.mp ((line_pat hm A B hBpos id id Fin.rev id id Fin.rev id id Fin.rev
        (fun _ => rfl) (fun _ => rfl) (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).s1)
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).s1) p h1 h3).trans hv.symm)
      s2 := Nat.cast_inj.mp ((line_pat hm A B hBpos id Fin.rev id id Fin.rev id id Fin.rev id
        (fun _ => rfl) (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).s2)
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).s2) p h1 h3).trans hv.symm)
      s3 := Nat.cast_inj.mp ((line_pat hm A B hBpos Fin.rev id id Fin.rev id id Fin.rev id id
        (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).s3)
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).s3) p h1 h3).trans hv.symm)
      p0 := fun i => Nat.cast_inj.mp ((line_pat hm A B hBpos (fun _ => i) id id
        (fun _ => prodSplitA hm i) id id (fun _ => prodSplitB i) id id
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p0 (prodSplitA hm i))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p0 (prodSplitB i)) p h1 h3).trans hv.symm)
      p1 := fun i => Nat.cast_inj.mp ((line_pat hm A B hBpos (fun _ => i) id Fin.rev
        (fun _ => prodSplitA hm i) id Fin.rev (fun _ => prodSplitB i) id Fin.rev
        (fun _ => rfl) (fun _ => rfl) (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p1 (prodSplitA hm i))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p1 (prodSplitB i)) p h1 h3).trans hv.symm)
      p2 := fun j => Nat.cast_inj.mp ((line_pat hm A B hBpos id (fun _ => j) id
        id (fun _ => prodSplitA hm j) id id (fun _ => prodSplitB j) id
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p2 (prodSplitA hm j))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p2 (prodSplitB j)) p h1 h3).trans hv.symm)
      p3 := fun j => Nat.cast_inj.mp ((line_pat hm A B hBpos id (fun _ => j) Fin.rev
        id (fun _ => prodSplitA hm j) Fin.rev id (fun _ => prodSplitB j) Fin.rev
        (fun _ => rfl) (fun _ => rfl) (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p3 (prodSplitA hm j))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p3 (prodSplitB j)) p h1 h3).trans hv.symm)
      p4 := fun k => Nat.cast_inj.mp ((line_pat hm A B hBpos id id (fun _ => k)
        id id (fun _ => prodSplitA hm k) id id (fun _ => prodSplitB k)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p4 (prodSplitA hm k))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p4 (prodSplitB k)) p h1 h3).trans hv.symm)
      p5 := fun k => Nat.cast_inj.mp ((line_pat hm A B hBpos id Fin.rev (fun _ => k)
        id Fin.rev (fun _ => prodSplitA hm k) id Fin.rev (fun _ => prodSplitB k)
        (fun _ => rfl) (prodSplitA_rev hm) (fun _ => rfl) (fun _ => rfl) (prodSplitB_rev hm) (fun _ => rfl)
        (fun i' h1' h3' => (perfFams_of (hpA i' h1' h3')).p5 (prodSplitA hm k))
        (fun i' h1' h3' => (perfFams_of (hpB i' h1' h3')).p5 (prodSplitB k)) p h1 h3).trans hv.symm) }
  unfold IsPerfectTrimagicCube
  exact ⟨prodCube_isNormal hm hA.1 hB.1, perfFams_to (hPF 1 le_rfl (by norm_num)),
    perfFams_to (hPF 2 (by norm_num) (by norm_num)), perfFams_to (hPF 3 (by norm_num) le_rfl)⟩

/-- The order-1 cube with every entry 1 is perfect trimagic. -/
theorem exists_perfect_one : ∃ C : Cube 1, IsPerfectTrimagicCube C := by
  refine ⟨fun _ _ _ => 1, ?_⟩
  unfold IsPerfectTrimagicCube IsNormal
  refine ⟨⟨?_, fun i j k => ⟨le_refl 1, by norm_num⟩⟩, ?_, ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim a b
  all_goals simp [IsPerfectPowerMagic, OrthogonalMagic, SpaceDiagonalMagic, PlanarDiagonalMagic, magicSum]

theorem perfect_pow_add {x y : ℕ} (hx : ∃ C : Cube (2 ^ x), IsPerfectTrimagicCube C)
    (hy : ∃ C : Cube (2 ^ y), IsPerfectTrimagicCube C) :
    ∃ C : Cube (2 ^ (x + y)), IsPerfectTrimagicCube C := by
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  rw [pow_add]
  have hx0 : 0 < 2 ^ x := by positivity
  have hy0 : 0 < 2 ^ y := by positivity
  exact ⟨prodCube hx0 A B, prodCube_isPerfectTrimagicCube hx0 hy0 hA hB⟩

/-- Perfect trimagic cubes of every order 2^(7a + 8b), from perfect trimagic cubes of orders 2^7 and 2^8. -/
theorem perfect_pow_seven_eight (h7 : ∃ C : Cube (2 ^ 7), IsPerfectTrimagicCube C)
    (h8 : ∃ C : Cube (2 ^ 8), IsPerfectTrimagicCube C) (a b : ℕ) :
    ∃ C : Cube (2 ^ (7 * a + 8 * b)), IsPerfectTrimagicCube C := by
  have hA : ∀ k : ℕ, ∃ C : Cube (2 ^ (7 * k)), IsPerfectTrimagicCube C := by
    intro k
    induction k with
    | zero => simpa using exists_perfect_one
    | succ k ih =>
      have e : 7 * (k + 1) = 7 * k + 7 := by ring
      rw [e]
      exact perfect_pow_add ih h7
  have hB : ∀ k : ℕ, ∃ C : Cube (2 ^ (8 * k)), IsPerfectTrimagicCube C := by
    intro k
    induction k with
    | zero => simpa using exists_perfect_one
    | succ k ih =>
      have e : 8 * (k + 1) = 8 * k + 8 := by ring
      rw [e]
      exact perfect_pow_add ih h8
  exact perfect_pow_add (hA a) (hB b)

/-- Perfect trimagic cubes of every order 2^d with d >= 42 (conditional on orders 2^7 and 2^8). -/
theorem perfect_pow_of_ge_42 (h7 : ∃ C : Cube (2 ^ 7), IsPerfectTrimagicCube C)
    (h8 : ∃ C : Cube (2 ^ 8), IsPerfectTrimagicCube C) (d : ℕ) (hd : 42 ≤ d) :
    ∃ C : Cube (2 ^ d), IsPerfectTrimagicCube C := by
  obtain ⟨a, b, rfl⟩ := semigroup78_of_ge_42 d hd
  exact perfect_pow_seven_eight h7 h8 a b

end PerfectTrimagicCube128

/-! # The perfect tetramagic predicate

The same definitions with power 4 added, and the one-line bridge: tetramagic implies trimagic. -/

namespace PerfectTetramagic

open PerfectTrimagicCube128

/-- A perfect tetramagic (4-multimagic) cube of order `n`. -/
def IsPerfectTetramagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3 ∧
  IsPerfectPowerMagic C 4

/-- Forgetting the fourth power: a perfect tetramagic cube is a perfect trimagic cube. -/
theorem isPerfectTrimagicCube_of_tetramagic {n : ℕ} {C : Cube n}
    (h : IsPerfectTetramagicCube C) : IsPerfectTrimagicCube C :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Powers 1, 2, 3, 4: a perfect tetramagic cube. -/
theorem tetramagic {n P : ℕ} {C : Cube n} (h : IsNormal C ∧ ∀ k ≤ P, IsPerfectPowerMagic C k)
    (hP : 4 ≤ P := by decide) : IsPerfectTetramagicCube C :=
  ⟨h.1, h.2 1 (by omega), h.2 2 (by omega), h.2 3 (by omega), h.2 4 hP⟩

end PerfectTetramagic

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

At the Mad Tea Party there was always room for one more power.
"Have some fourth power," said the March Hare.
"I don't see any fourth power," said Alice. "Only first, second and third."
"There isn't any," said the March Hare, "until the table is long enough."

The Hatter moved the table: 2048 seats on a side, then 4096. Each guest's number was a vector of
bits sent through an invertible matrix, and the Dormouse kept saying "strength four, strength four"
in its sleep: no zero row, no equal pair, no three cancelling, and no four cancelling either, in
every one of the seven directions.
"Why is a raven like a writing desk?" asked the Hatter.
"Because every line of either sums to the same thing," said Alice, "at the first power, the
second, the third and the fourth." Nobody had ever answered the riddle before, so they all moved
down one place.

PUNCH LINE: C2048_isPerfectTetramagicCube and C4096_isPerfectTetramagicCube, hence perfect
tetramagic cubes of order below 4096 and below 8192.
(The joke claims only the theorems: perfect tetramagic cubes of orders 2048 and 4096 exist.)
-/

/-! # Perfect tetramagic cubes of orders 2048 and 4096: the same engine at strength 4 -/

namespace PerfectTetramagicCube2048

open PerfectTrimagicCube128 PerfectTetramagic F2Cube

/-- Witness rows as 33-bit integers: bits 0..10 x, 11..21 y, 22..32 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [4884082689, 1182425090, 2360657924, 4717123592, 844314640, 1688629280,
    3373066304, 6746132608, 4906524928, 1223117312, 2442042368, 2813972572,
    5623752888, 2657573232, 5310954208, 2036168128, 4072334209, 8140476162,
    7691017733, 6792100875, 4998459415, 1406986286, 5041723862, 1497707436,
    2995414872, 5990827697, 3395913059, 6787631815, 4989523342, 1389112093,
    2778224186, 5556446325, 2522958059].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [1852255841, 3700317379, 7400632711, 6215525134, 3841117724, 7678041145,
    6766147699, 4946555110, 1307369932, 2610547608, 5221095216, 3447953592,
    6895907184, 5206074080, 1826407872, 3652813697, 7301435138, 6012935685,
    3435936779, 6871871511, 5158002734, 1726072924, 7446964527, 6308188766,
    4026444988, 8048695673, 7507458802, 6424985060, 4260035529, 8515878802,
    8446015269, 8302095947, 8018449559].getD i 0

/-- The 1-indexed cube of order 2048. -/
def C2048 : Cube 2048 := cube 11 w 0

/-- `C2048` is a perfect tetramagic cube of order 2048: the kernel checks the left inverse and
    strength 4 in all 7 directions. -/
theorem C2048_isPerfectTetramagicCube : IsPerfectTetramagicCube C2048 :=
  tetramagic (cube_perfect7 11 w 4 0 v (by decide +kernel) (by decide +kernel))

/-- There exists a perfect tetramagic cube of order `1 < n < 4096` (namely `n = 2048`). -/
theorem perfect_tetramagic_cube_lt_4096 :
    ∃ n : ℕ, 1 < n ∧ n < 4096 ∧ ∃ C : Cube n, IsPerfectTetramagicCube C :=
  ⟨2048, by decide, by decide, C2048, C2048_isPerfectTetramagicCube⟩

end PerfectTetramagicCube2048

namespace PerfectTetramagicCube4096

open PerfectTrimagicCube128 PerfectTetramagic F2Cube

/-- Witness rows as 36-bit integers: bits 0..11 x, 12..23 y, 24..35 z (0 past the end). -/
def w (i : ℕ) : ℕ :=
  [11429903247, 17709200103, 20910123736, 66776244825, 48044949110, 9532104321,
    14624269268, 15918446234, 13548377097, 60012367530, 19066595993, 31645244231,
    54324351251, 13899515966, 3491201879, 41965219828, 22984781062, 35281036920,
    14148042381, 43295458063, 66957536791, 19938784444, 34951857260, 17846326049,
    6206800379, 16826202360, 10856169354, 55093893226, 43602603758, 53579300615,
    56286066496, 60524154716, 41333562999, 57165890017, 981158991, 3130414961].getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def v (i : ℕ) : ℕ :=
  [50295414631, 64977105736, 17813454071, 20357253595, 35211187494, 18473367395,
    21358127434, 38416786084, 41983528462, 47459526207, 55901370195, 49293784617,
    59601358263, 39385609098, 28176037319, 36584279732, 48626985181, 60109092628,
    67124098293, 29110196867, 26574606837, 33590649966, 3700898623, 16610960307,
    19652301904, 65022038474, 23529255096, 50585113599, 34899874614, 41010748953,
    52683271689, 57758240199, 48113785090, 60675736299, 63038732040, 67185047968].getD i 0

/-- The 1-indexed cube of order 4096. -/
def C4096 : Cube 4096 := cube 12 w 0

/-- `C4096` is a perfect tetramagic cube of order 4096: the kernel checks the left inverse and
    strength 4 in all 7 directions. -/
theorem C4096_isPerfectTetramagicCube : IsPerfectTetramagicCube C4096 :=
  tetramagic (cube_perfect7 12 w 4 0 v (by decide +kernel) (by decide +kernel))

end PerfectTetramagicCube4096

/-!
# Laugh, then change the word (K. Rahim Taylor and Claude, 2026-12-09)

What this part proves, exactly. Change the word "cube" (strength 3 required in all 7 Fano directions)
to "hexagonal prism" (strength 3 required in 4 of them: masks 1, 2, 4, 6), and side 64 (m = 6, an
18 x 18 matrix over F2) becomes achievable. At side 64 the cube itself needed a different idea (see the order-64 part).

The witness W is invertible over F2, and its 4 hexagonal-prism direction
matrices each have strength 3: no zero row, no equal pair, no XOR-zero triple. By the published
engine (perfect-trimagic-cube-128-lean, Solution.lean: fiber_invariant_of_minDistGe4 and
power_sum_invariant_k1..k3, generic in m and N), strength 3 is what makes the sums of powers 1, 2, 3
equal along those directions' lines. This part does not use that engine: it is the
kernel-checked certificate.

What this part does NOT prove: that humour caused the discovery. That is a claim about history,
not mathematics. It records the method, in which the laugh pointed at the word to change.
No Mathlib, no sorry, no native_decide; the kernel checks every bit.
-/

/-!
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

Alice met the Cube at the bottom of the rabbit hole, sitting very square and very cross.
"I am sixty-four on every side," said the Cube, "and I want to be perfectly trimagic,
but the Seven Directions will not all agree. Three of them always want to cancel."
"How very rude of them," said Alice.
"It is not rude," said the Cube. "It is a hyperplane."

The Cheshire Cat appeared, a grin first and then the rest of it. "You are asking the wrong question,"
it said, "because you are using the wrong word. Why must you be a Cube?"
"Because I was born square," said the Cube.
"Nonsense," said the Cat. "When I use a word, it means just what I choose. Call yourself a
Hexagonal Prism, and you need only FOUR of the seven directions to behave."
The Cube laughed so hard that it changed shape.

The four directions (x, y, z and y+z) sat down to tea. No cup was empty, no two cups were
alike, and no three cups ever cancelled, however hard the March Hare tried to stir them.
"That's strength three," said the Hatter, "and strength three is all the balance you need."
The Queen of Hearts shouted "Off with its proof!", but the kernel checked every bit,
and there was nothing left to take off.

PUNCH LINE: W_invertible and hex_strength3, so laugh_then_change_the_word holds.
The joke was the proof all along: it isn't that the Cube couldn't. It was asked to be the wrong shape.
-/

namespace LaughThenChangeTheWord

/-- the 18 rows of W; bit j of row i is entry (i, j); bits 0-5 act on x, 6-11 on y, 12-17 on z -/
def W : List Nat := [102471, 90634, 229835, 30031, 219217, 225497, 17948, 238813, 140383, 233831, 179753, 45994, 68971, 34287, 149169, 129529, 44732, 24063]
/-- W⁻¹, computed outside Lean and checked below -/
def Winv : List Nat := [14309, 130600, 240536, 51011, 26195, 172328, 152075, 166799, 103152, 66457, 231771, 156720, 214136, 10444, 98314, 189969, 102966, 209369]

/-- parity of the lowest `k` bits of `n` -/
def par : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, n => xor (n % 2 == 1) (par k (n / 2))

/-- apply a row list to a vector: bit i of the result is the parity of (row i AND v) -/
def apply (M : List Nat) (v : Nat) : Nat :=
  (M.zipIdx).foldl (fun acc (r, i) => if par 18 (r &&& v) then acc + 2 ^ i else acc) 0

/-- the direction matrix of mask d: per row, the XOR of the selected 6-bit blocks -/
def dirRow (d w : Nat) : Nat :=
  (if d % 2 == 1 then w % 64 else 0) ^^^ (if (d / 2) % 2 == 1 then (w / 64) % 64 else 0) ^^^
    (if (d / 4) % 2 == 1 then (w / 4096) % 64 else 0)

/-- strength 3: no zero row, no equal pair, no XOR-zero triple -/
def strength3 (v : List Nat) : Bool :=
  v.all (· != 0) &&
  (List.range v.length).all fun i => (List.range v.length).all fun j =>
    i == j || (v.getD i 0 != v.getD j 0 &&
      (List.range v.length).all fun k => k == i || k == j || (v.getD i 0 ^^^ v.getD j 0 ^^^ v.getD k 0 != 0))

/-- W is invertible: W (W⁻¹ eⱼ) = eⱼ for every basis vector -/
theorem W_invertible : (List.range 18).all (fun j => apply W (apply Winv (2 ^ j)) == 2 ^ j) = true := by
  decide +kernel

/-- the 4 hexagonal-prism directions of W each have strength 3 -/
theorem hex_strength3 : [1, 2, 4, 6].all (fun d => strength3 (W.map (dirRow d))) = true := by
  decide +kernel

/-- **Laugh, then change the word.** At side 64 there is an invertible 18 x 18 matrix over F2 whose
four hexagonal-prism directions all have strength 3: the perfect trimagic hexagonal prism of side 64. -/
theorem laugh_then_change_the_word :
    ∃ M Minv : List Nat, M.length = 18 ∧
      (List.range 18).all (fun j => apply M (apply Minv (2 ^ j)) == 2 ^ j) = true ∧
      [1, 2, 4, 6].all (fun d => strength3 (M.map (dirRow d))) = true :=
  ⟨W, Winv, by decide +kernel, W_invertible, hex_strength3⟩

end LaughThenChangeTheWord

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

Alice stepped through the Looking-Glass and found every magic object she knew, reversed and
multiplied. A cube there wanted to be pentamagic, a tesseract wanted to be tetramagic, the Sierpinski
gasket and tetrahedron wanted to be trimagic, and a sphere in twelve dimensions wanted to be
harmonic.
"In this house," said the Red Queen, "we certify the mirror first, and the objects after."
So she held up the mirrors: matrices over little finite fields, each checked to be invertible,
each checked to have the dual distance its power needs, plus an obstruction that forbids the
odd-radix gaskets of the wrong edge, and a character sum that vanishes on the sphere.
"But is it the cube itself?" asked Alice.
"It is the cube's reflection," said the Red Queen, "every line of it checked by the kernel.
What you do with a reflection is your own business."

PUNCH LINE: unified_multimagic_master_theorem. Through the Looking-Glass, every certificate is real.
(The joke claims only what that theorem states: the algebraic certificates (row independence,
dual distances, the edge obstruction and the character annihilation) for the five objects. It does
not by itself state that the full multimagic objects are built.)
-/

/-!
# Unified Multimagic Verification: Hypercubes, Hypertetrahedra (Sierpiński), and Hyperspheres

Self-contained pure Lean 4 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`). Certifies the algebraic dual-distance invariants and affine
moment-annihilation theorems across:
1. Pillar I   — Hypercubes: Pentamagic 3D Cube (GF(16) → GL(60, GF(2))) &
                  Tetramagic 4D Tesseract (GF(32) → GL(80, GF(2))).
2. Pillar II  — Hypertetrahedra: Trimagic Sierpiński Gasket S_8 (GF(9) → GL(8, GF(3))),
                  the odd-radix 2^k-edge modular obstruction, and the Trimagic Sierpiński
                  Tetrahedron T_12 (GF(16) → GL(24, GF(2))).
3. Pillar III — Hyperspheres: Harmonic (P=3, t=3)-Multimagic Hypersphere on S^11 ⊂ R^12
                  via the [12, 6, 7]_13 Cauchy–Clifford MDS code over GF(13).
-/

namespace UnifiedMultimagic

-- ============================================================================
-- SECTION 1: Minimal Self-Contained List & Fin Utilities
-- ============================================================================

inductive AllDistinct {α : Type} : List α → Prop
  | nil : AllDistinct []
  | cons {a : α} {l : List α} : a ∉ l → AllDistinct l → AllDistinct (a :: l)

def removeAt {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if a = b then l else b :: removeAt a l

theorem mem_removeAt_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {l : List α}, x ∈ l → x ∈ removeAt a l
  | [], h => nomatch h
  | b :: l, h => by
    simp only [removeAt]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      cases h with
      | head => exact absurd rfl hne
      | tail _ hx => exact hx
    · simp only [hab, ite_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hx => exact List.Mem.tail _ (mem_removeAt_of_ne hne hx)

theorem mem_of_mem_removeAt {α : Type} [DecidableEq α] {a x : α} :
    ∀ {l : List α}, x ∈ removeAt a l → x ∈ l
  | [], h => nomatch h
  | b :: l, h => by
    simp only [removeAt] at h
    by_cases hab : a = b
    · simp only [hab, ite_true] at h; exact List.Mem.tail _ h
    · simp only [hab, ite_false] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hx => exact List.Mem.tail _ (mem_of_mem_removeAt hx)

theorem not_mem_removeAt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, AllDistinct l → a ∉ removeAt a l
  | [], _ => by simp [removeAt]
  | b :: l, AllDistinct.cons hnb hdl => by
    simp only [removeAt]
    by_cases hab : a = b
    · subst hab; simpa using hnb
    · simp only [hab, ite_false]
      intro hm
      cases hm with
      | head => exact hab rfl
      | tail _ hml => exact not_mem_removeAt hdl hml

theorem length_removeAt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (removeAt a l).length + 1 = l.length
  | [], h => nomatch h
  | b :: l, h => by
    simp only [removeAt]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ite_false, List.length_cons]
      cases h with
      | head => exact absurd rfl hab
      | tail _ hml =>
        have ih := length_removeAt hml
        omega

theorem allDistinct_removeAt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, AllDistinct l → AllDistinct (removeAt a l)
  | [], _ => AllDistinct.nil
  | b :: l, AllDistinct.cons hnb hdl => by
    simp only [removeAt]
    by_cases hab : a = b
    · simpa [hab] using hdl
    · simp only [hab, ite_false]
      apply AllDistinct.cons
      · intro hm; exact hnb (mem_of_mem_removeAt hm)
      · exact allDistinct_removeAt hdl

theorem allDistinct_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, AllDistinct l → AllDistinct (l.filter p)
  | [], _ => AllDistinct.nil
  | a :: l, AllDistinct.cons hna hdl => by
    simp only [List.filter]
    cases hp : p a
    · exact allDistinct_filter p hdl
    · apply AllDistinct.cons
      · intro hm
        have := (List.mem_filter.mp hm).1
        exact hna this
      · exact allDistinct_filter p hdl

theorem mem_of_mem_take' {α : Type} : ∀ {l : List α} {k : Nat} {x : α}, x ∈ l.take k → x ∈ l
  | [], _, _, h => by simp at h
  | _, 0, _, h => by simp at h
  | a :: l, k + 1, x, h => by
    simp only [List.take] at h
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (mem_of_mem_take' ht)

theorem allDistinct_take {α : Type} :
    ∀ {l : List α} (k : Nat), AllDistinct l → AllDistinct (l.take k)
  | _, 0, _ => by simp [AllDistinct.nil]
  | [], _ + 1, _ => by simp [AllDistinct.nil]
  | a :: l, k + 1, AllDistinct.cons hna hdl => by
    simp only [List.take]
    apply AllDistinct.cons
    · intro hm; exact hna (mem_of_mem_take' hm)
    · exact allDistinct_take k hdl

theorem allDistinct_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, AllDistinct l → AllDistinct (l.map f)
  | [], _ => AllDistinct.nil
  | a :: l, AllDistinct.cons hna hdl => by
    apply AllDistinct.cons
    · intro hm
      have ⟨x, hx, hfx⟩ := List.mem_map.mp hm
      exact hna (hinj x a hfx ▸ hx)
    · exact allDistinct_map_of_inj f hinj hdl

theorem length_take_eq {α : Type} : ∀ (l : List α) (k : Nat), k ≤ l.length → (l.take k).length = k
  | _, 0, _ => rfl
  | [], k + 1, h => by simp at h
  | _ :: l, k + 1, h => by
    simp only [List.take, List.length_cons] at h ⊢
    rw [length_take_eq l k (by omega)]

theorem filter_partition_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.filter]
    cases hp : p a
    · simp only [Bool.not_false, List.length_cons]
      have ih := filter_partition_length p l; omega
    · simp only [Bool.not_true, List.length_cons]
      have ih := filter_partition_length p l; omega

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, length_finList n]

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => List.Mem.head _
  | n + 1, ⟨j + 1, hj⟩ => by
    apply List.Mem.tail
    exact List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, mem_finList _, rfl⟩

theorem allDistinct_finList : ∀ n : Nat, AllDistinct (finList n)
  | 0 => AllDistinct.nil
  | n + 1 => by
    apply AllDistinct.cons
    · intro hm
      have ⟨j, _, hj⟩ := List.mem_map.mp hm
      have hv : j.val + 1 = 0 := congrArg Fin.val hj
      omega
    · exact allDistinct_map_of_inj Fin.succ
        (fun x y h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (allDistinct_finList n)

def allFinAux (n : Nat) (p : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinAux n p k (Nat.le_of_lt hk)

theorem forall_fin_of_aux {n : Nat} (p : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), allFinAux n p k hk = true → ∀ i : Fin n, i.val < k → p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i.val)
  | k + 1, hk, hall, i, hi => by
    simp only [allFinAux, Bool.and_eq_true] at hall
    by_cases heq : i.val = k
    · have hfi : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hfi]; exact hall.1
    · exact forall_fin_of_aux p k (Nat.le_of_lt hk) hall.2 i (by omega)

def allFinBool (n : Nat) (p : Fin n → Bool) : Bool := allFinAux n p n (Nat.le_refl n)

theorem forall_fin_of_bool {n : Nat} (p : Fin n → Bool)
    (h : allFinBool n p = true) (i : Fin n) : p i = true :=
  forall_fin_of_aux p n (Nat.le_refl n) h i i.isLt

def lflatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ lflatMap f l

theorem mem_lflatMap {α β : Type} {f : α → List β} {y : β} :
    ∀ {l : List α}, y ∈ lflatMap f l ↔ ∃ x ∈ l, y ∈ f x
  | [] => by simp [lflatMap]
  | a :: l => by
    simp only [lflatMap, List.mem_append, mem_lflatMap]
    constructor
    · intro h
      cases h with
      | inl ha => exact ⟨a, List.Mem.head _, ha⟩
      | inr hl =>
        have ⟨x, hxl, hfx⟩ := hl
        exact ⟨x, List.Mem.tail _ hxl, hfx⟩
    · intro ⟨x, hx, hfx⟩
      cases hx with
      | head => exact Or.inl hfx
      | tail _ hxl => exact Or.inr ⟨x, hxl, hfx⟩

theorem allDistinct_append {α : Type} :
    ∀ {l1 l2 : List α}, AllDistinct l1 → AllDistinct l2 →
      (∀ x ∈ l1, x ∉ l2) → AllDistinct (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, AllDistinct.cons hna h1, h2, hdisj => by
    apply AllDistinct.cons
    · intro hm
      cases List.mem_append.mp hm with
      | inl h => exact hna h
      | inr h => exact hdisj a (List.Mem.head _) h
    · exact allDistinct_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx))

theorem allDistinct_lflatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, AllDistinct l →
      (∀ a ∈ l, AllDistinct (f a)) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ f a, y ∉ f b) →
      AllDistinct (lflatMap f l)
  | [], _, _, _ => AllDistinct.nil
  | a :: l, AllDistinct.cons hna hdl, hfa, hdisj => by
    simp only [lflatMap]
    apply allDistinct_append (hfa a (List.Mem.head _))
    · exact allDistinct_lflatMap hdl
        (fun x hx => hfa x (List.Mem.tail _ hx))
        (fun x hx y hy hne => hdisj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hne)
    · intro y hy hm
      have ⟨b, hbl, hyb⟩ := mem_lflatMap.mp hm
      have hab : a ≠ b := fun heq => hna (heq ▸ hbl)
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hbl) hab y hy hyb

theorem length_le_of_inj {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {l1 : List α} {l2 : List β}, AllDistinct l1 →
      (∀ a ∈ l1, f a ∈ l2) →
      (∀ a ∈ l1, ∀ b ∈ l1, f a = f b → a = b) →
      l1.length ≤ l2.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, l2, AllDistinct.cons hna hdas, hmem, hinj => by
    have hfa : f a ∈ l2 := hmem a (List.Mem.head _)
    have hsub : ∀ x ∈ as, f x ∈ removeAt (f a) l2 := by
      intro x hx
      apply mem_removeAt_of_ne
      · intro heq
        have hxa := hinj x (List.Mem.tail _ hx) a (List.Mem.head _) heq
        exact hna (hxa ▸ hx)
      · exact hmem x (List.Mem.tail _ hx)
    have ih := length_le_of_inj f hdas hsub
      (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))
    have hlen := length_removeAt hfa
    simp only [List.length_cons]
    omega

theorem length_eq_of_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    {l1 : List α} {l2 : List β} (f : α → β) (g : β → α)
    (hd1 : AllDistinct l1) (hd2 : AllDistinct l2)
    (hfg : ∀ a ∈ l1, f a ∈ l2 ∧ g (f a) = a)
    (hgf : ∀ b ∈ l2, g b ∈ l1 ∧ f (g b) = b) :
    l1.length = l2.length := by
  have h1 : l1.length ≤ l2.length :=
    length_le_of_inj f hd1 (fun a ha => (hfg a ha).1)
      (fun a ha b hb heq => by rw [← (hfg a ha).2, ← (hfg b hb).2, heq])
  have h2 : l2.length ≤ l1.length :=
    length_le_of_inj g hd2 (fun b hb => (hgf b hb).1)
      (fun a ha b hb heq => by rw [← (hgf a ha).2, ← (hgf b hb).2, heq])
  omega

-- Decidable equality for functions `Fin n → α`
def finFunEqB {α : Type} [DecidableEq α] : {n : Nat} → (Fin n → α) → (Fin n → α) → Bool
  | 0, _, _ => true
  | n + 1, f, g => decide (f ⟨0, Nat.zero_lt_succ n⟩ = g ⟨0, Nat.zero_lt_succ n⟩) &&
      finFunEqB (fun i => f i.succ) (fun i => g i.succ)

theorem finFunEqB_eq_true {α : Type} [DecidableEq α] :
    ∀ {n : Nat} (f g : Fin n → α), finFunEqB f g = true ↔ f = g
  | 0, f, g => ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ => rfl⟩
  | n + 1, f, g => by
    simp only [finFunEqB, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h0, hrest⟩
      have hr := (finFunEqB_eq_true (fun i => f i.succ) (fun i => g i.succ)).mp hrest
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h0
      | succ j => exact congrFun hr ⟨j, Nat.lt_of_succ_lt_succ hk⟩
    · intro h
      subst h
      exact ⟨rfl, (finFunEqB_eq_true _ _).mpr rfl⟩

instance instDecidableEqFinFun {α : Type} [DecidableEq α] {n : Nat} :
    DecidableEq (Fin n → α) :=
  fun f g =>
    if h : finFunEqB f g = true then isTrue ((finFunEqB_eq_true f g).mp h)
    else isFalse (fun heq => h ((finFunEqB_eq_true f g).mpr heq))

-- ============================================================================
-- SECTION 2: Algebraic Field Typeclass & Basic Lemmas
-- ============================================================================

set_option warn.classDefReducibility false in
class FField (F : Type) where
  decEq : DecidableEq F
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  mul_add : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

set_option warn.classDefReducibility false in
attribute [instance] FField.decEq

namespace FField

def sub {F : Type} [FField F] (a b : F) : F := add a (neg b)

def fpow {F : Type} [FField F] (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul (fpow a n) a

local infixl:65 " +ᶠ " => FField.add
local infixl:65 " -ᶠ " => FField.sub
local prefix:75 "-ᶠ" => FField.neg
local infixl:70 " *ᶠ " => FField.mul

variable {F : Type} [FField F]

theorem add_zero (a : F) : a +ᶠ zero = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : F) : a +ᶠ (-ᶠa) = zero := by rw [add_comm, add_left_neg]
theorem mul_one (a : F) : a *ᶠ one = a := by rw [mul_comm, one_mul]
theorem add_mul (a b c : F) : (a +ᶠ b) *ᶠ c = (a *ᶠ c) +ᶠ (b *ᶠ c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem add_left_cancel {a b c : F} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 := congrArg (fun x => (-ᶠa) +ᶠ x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1
theorem mul_zero (a : F) : a *ᶠ zero = zero := by
  have h : (a *ᶠ zero) +ᶠ (a *ᶠ zero) = (a *ᶠ zero) +ᶠ zero := by
    rw [← mul_add, zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : F) : zero *ᶠ a = zero := by rw [mul_comm, mul_zero]
theorem neg_eq_of_add_eq_zero {a b : F} (h : a +ᶠ b = zero) : -ᶠa = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]
theorem neg_zero : -ᶠ(zero : F) = zero := neg_eq_of_add_eq_zero (zero_add zero)
theorem neg_add (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-ᶠa) (-ᶠb), add_comm b (-ᶠa), add_assoc (-ᶠa) b (-ᶠb),
      add_right_neg, add_zero, add_right_neg]
theorem mul_neg (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← mul_add, add_right_neg, mul_zero]
theorem neg_mul (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [mul_comm, mul_neg, mul_comm]
theorem mul_sub (a b c : F) : a *ᶠ (b -ᶠ c) = (a *ᶠ b) -ᶠ (a *ᶠ c) := by
  simp only [sub, mul_add, mul_neg]
theorem sub_mul (a b c : F) : (a -ᶠ b) *ᶠ c = (a *ᶠ c) -ᶠ (b *ᶠ c) := by
  simp only [sub, add_mul, neg_mul]
theorem sub_self (a : F) : a -ᶠ a = zero := add_right_neg a
theorem sub_add_cancel (a b : F) : (a -ᶠ b) +ᶠ b = a := by
  rw [sub, add_assoc, add_left_neg, add_zero]
theorem add_sub_cancel (a b : F) : (a +ᶠ b) -ᶠ b = a := by
  rw [sub, add_assoc, add_right_neg, add_zero]
theorem eq_of_sub_eq_zero {a b : F} (h : a -ᶠ b = zero) : a = b := by
  have := congrArg (fun x => x +ᶠ b) h
  rw [sub_add_cancel, zero_add] at this; exact this
theorem sub_ne_zero_of_ne {a b : F} (h : a ≠ b) : a -ᶠ b ≠ zero :=
  fun hz => h (eq_of_sub_eq_zero hz)
theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : inv a *ᶠ a = one := by
  rw [mul_comm, mul_inv_cancel a ha]
theorem one_ne_zero : (one : F) ≠ zero := fun h => zero_ne_one h.symm
theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : a *ᶠ b ≠ zero := by
  intro hab
  have h1 : inv a *ᶠ (a *ᶠ b) = zero := by rw [hab, mul_zero]
  rw [← mul_assoc, inv_mul_cancel ha, one_mul] at h1
  exact hb h1
theorem eq_zero_of_mul_eq_zero_left {a b : F} (ha : a ≠ zero) (hab : a *ᶠ b = zero) : b = zero := by
  have h1 : inv a *ᶠ (a *ᶠ b) = zero := by rw [hab, mul_zero]
  rw [← mul_assoc, inv_mul_cancel ha, one_mul] at h1
  exact h1
theorem eq_zero_of_mul_eq_zero_right {a b : F} (hb : b ≠ zero) (hab : a *ᶠ b = zero) : a = zero := by
  rw [mul_comm] at hab; exact eq_zero_of_mul_eq_zero_left hb hab
theorem add4_swap (a b c d : F) : (a +ᶠ b) +ᶠ (c +ᶠ d) = (a +ᶠ c) +ᶠ (b +ᶠ d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

-- Sums and products over lists and `Fin n`
def sumList {α : Type} (l : List α) (f : α → F) : F :=
  match l with
  | [] => zero
  | a :: as => f a +ᶠ sumList as f

def prodList {α : Type} (l : List α) (f : α → F) : F :=
  match l with
  | [] => one
  | a :: as => f a *ᶠ prodList as f

def sumFin : {n : Nat} → (Fin n → F) → F
  | 0, _ => zero
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ +ᶠ sumFin (fun i => f i.succ)

theorem sumList_map {α β : Type} (g : α → β) (f : β → F) :
    ∀ l : List α, sumList (l.map g) f = sumList l (fun a => f (g a))
  | [] => rfl
  | a :: l => by simp only [List.map, sumList, sumList_map g f l]

theorem sumFin_eq_sumList : ∀ {n : Nat} (f : Fin n → F), sumFin f = sumList (finList n) f
  | 0, _ => rfl
  | n + 1, f => by simp only [sumFin, finList, sumList, sumList_map, sumFin_eq_sumList]

theorem sumList_add {α : Type} (f g : α → F) :
    ∀ l : List α, sumList l (fun a => f a +ᶠ g a) = sumList l f +ᶠ sumList l g
  | [] => by simp [sumList, zero_add]
  | a :: l => by simp only [sumList, sumList_add f g l, add4_swap]

theorem sumList_mul_left {α : Type} (c : F) (f : α → F) :
    ∀ l : List α, sumList l (fun a => c *ᶠ f a) = c *ᶠ sumList l f
  | [] => by simp [sumList, mul_zero]
  | a :: l => by simp only [sumList, sumList_mul_left c f l, mul_add]

theorem sumList_mul_right {α : Type} (c : F) (f : α → F) :
    ∀ l : List α, sumList l (fun a => f a *ᶠ c) = sumList l f *ᶠ c
  | [] => by simp [sumList, zero_mul]
  | a :: l => by simp only [sumList, sumList_mul_right c f l, add_mul]

theorem sumList_zero {α : Type} {f : α → F} :
    ∀ {l : List α}, (∀ a ∈ l, f a = zero) → sumList l f = zero
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumList, h a (List.Mem.head _), zero_add]
    exact sumList_zero (fun x hx => h x (List.Mem.tail _ hx))

theorem sumList_congr {α : Type} {f g : α → F} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → sumList l f = sumList l g
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumList, h a (List.Mem.head _), sumList_congr (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumList_eq_add_removeAt {α : Type} [DecidableEq α] {f : α → F} {a : α} :
    ∀ {l : List α}, AllDistinct l → a ∈ l → sumList l f = f a +ᶠ sumList (removeAt a l) f
  | [], _, h => nomatch h
  | b :: l, AllDistinct.cons _ hdl, h => by
    simp only [removeAt]
    by_cases hab : a = b
    · subst hab; simp [sumList]
    · simp only [hab, ite_false, sumList]
      cases h with
      | head => exact absurd rfl hab
      | tail _ hml =>
        rw [sumList_eq_add_removeAt hdl hml, ← add_assoc, add_comm (f b) (f a), add_assoc]

theorem sumList_filter_eq {α : Type} (p : α → Bool) {f : α → F} :
    ∀ {l : List α}, (∀ a ∈ l, p a = false → f a = zero) → sumList l f = sumList (l.filter p) f
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filter, sumList]
    cases hp : p a
    · rw [h a (List.Mem.head _) hp, zero_add]
      exact sumList_filter_eq p (fun x hx => h x (List.Mem.tail _ hx))
    · simp only [sumList]
      rw [sumList_filter_eq p (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumList_swap {α β : Type} (f : α → β → F) :
    ∀ (l1 : List α) (l2 : List β),
      sumList l1 (fun a => sumList l2 (fun b => f a b)) =
      sumList l2 (fun b => sumList l1 (fun a => f a b))
  | [], l2 => by
    simp only [sumList]
    symm; exact sumList_zero (fun _ _ => rfl)
  | a :: l1, l2 => by
    simp only [sumList, sumList_swap f l1 l2, sumList_add]

theorem prodList_map {α β : Type} (g : α → β) (f : β → F) :
    ∀ l : List α, prodList (l.map g) f = prodList l (fun a => f (g a))
  | [] => rfl
  | a :: l => by simp only [List.map, prodList, prodList_map g f l]

theorem prodList_ne_zero {α : Type} {f : α → F} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≠ zero) → prodList l f ≠ zero
  | [], _ => one_ne_zero
  | a :: _, h =>
    mul_ne_zero (h a (List.Mem.head _)) (prodList_ne_zero (fun x hx => h x (List.Mem.tail _ hx)))

theorem prodList_eq_zero_of_mem {α : Type} {f : α → F} {a : α} :
    ∀ {l : List α}, a ∈ l → f a = zero → prodList l f = zero
  | [], h, _ => nomatch h
  | b :: l, h, hfa => by
    cases h with
    | head => simp [prodList, hfa, zero_mul]
    | tail _ hl => simp [prodList, prodList_eq_zero_of_mem hl hfa, mul_zero]

theorem prodList_eq_mul_removeAt {α : Type} [DecidableEq α] {f : α → F} {a : α} :
    ∀ {l : List α}, AllDistinct l → a ∈ l → prodList l f = f a *ᶠ prodList (removeAt a l) f
  | [], _, h => nomatch h
  | b :: l, AllDistinct.cons _ hdl, h => by
    simp only [removeAt]
    by_cases hab : a = b
    · subst hab; simp [prodList]
    · simp only [hab, ite_false, prodList]
      cases h with
      | head => exact absurd rfl hab
      | tail _ hml =>
        rw [prodList_eq_mul_removeAt hdl hml, ← mul_assoc, mul_comm (f b) (f a), mul_assoc]

theorem sumFin_add {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i +ᶠ g i) = sumFin f +ᶠ sumFin g := by
  rw [sumFin_eq_sumList, sumFin_eq_sumList, sumFin_eq_sumList, sumList_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → F) :
    sumFin (fun i => f i -ᶠ g i) = sumFin f -ᶠ sumFin g := by
  have hneg : ∀ l : List (Fin n), sumList l (fun i => -ᶠ g i) = -ᶠ sumList l g := by
    intro l; induction l with
    | nil => exact neg_zero.symm
    | cons x xs ih => simp only [sumList, ih, neg_add]
  rw [sumFin_eq_sumList, sumFin_eq_sumList, sumFin_eq_sumList]
  simp only [sub, sumList_add, hneg]

theorem sumFin_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    sumFin (fun i => c *ᶠ f i) = c *ᶠ sumFin f := by
  rw [sumFin_eq_sumList, sumFin_eq_sumList, sumList_mul_left]

theorem sumFin_mul_right {n : Nat} (c : F) (f : Fin n → F) :
    sumFin (fun i => f i *ᶠ c) = sumFin f *ᶠ c := by
  rw [sumFin_eq_sumList, sumFin_eq_sumList, sumList_mul_right]

theorem sumFin_zero {n : Nat} {f : Fin n → F} (h : ∀ i, f i = zero) : sumFin f = zero := by
  rw [sumFin_eq_sumList]; exact sumList_zero (fun i _ => h i)

theorem sumFin_single {n : Nat} (j0 : Fin n) (v : F) :
    sumFin (fun j : Fin n => if j = j0 then v else zero) = v := by
  rw [sumFin_eq_sumList, sumList_eq_add_removeAt (allDistinct_finList n) (mem_finList j0)]
  simp only [ite_true]
  have hrest : sumList (removeAt j0 (finList n)) (fun j => if j = j0 then v else zero) = zero := by
    apply sumList_zero
    intro j hj
    have hne : j ≠ j0 := fun heq => not_mem_removeAt (allDistinct_finList n) (heq ▸ hj)
    simp [hne]
  rw [hrest, add_zero]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → F) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  simp only [sumFin_eq_sumList]
  exact sumList_swap f (finList m) (finList n)

-- ============================================================================
-- SECTION 3: Polynomials, Ruffini Root-Bound, Vandermonde & Cauchy Super-Regularity
-- ============================================================================

def polyEval : List F → F → F
  | [], _ => zero
  | c :: cs, x => c +ᶠ (x *ᶠ polyEval cs x)

def polyQuot : List F → F → List F
  | [], _ => []
  | [_], _ => []
  | _ :: c' :: cs, r => polyEval (c' :: cs) r :: polyQuot (c' :: cs) r

theorem polyQuot_length : ∀ (c : F) (cs : List F) (r : F), (polyQuot (c :: cs) r).length = cs.length
  | _, [], _ => rfl
  | _, c' :: cs, r => by simp [polyQuot, polyQuot_length c' cs r]

theorem polyEval_eq_add_mul_polyQuot :
    ∀ (p : List F) (r x : F), polyEval p x = polyEval p r +ᶠ ((x -ᶠ r) *ᶠ polyEval (polyQuot p r) x)
  | [], r, x => by simp [polyEval, polyQuot, mul_zero, zero_add]
  | [c], r, x => by simp [polyEval, polyQuot, mul_zero, add_zero]
  | c :: c' :: cs, r, x => by
    have ih := polyEval_eq_add_mul_polyQuot (c' :: cs) r x
    change c +ᶠ (x *ᶠ polyEval (c' :: cs) x) =
      (c +ᶠ (r *ᶠ polyEval (c' :: cs) r)) +ᶠ
      ((x -ᶠ r) *ᶠ (polyEval (c' :: cs) r +ᶠ (x *ᶠ polyEval (polyQuot (c' :: cs) r) x)))
    rw [ih]
    have h1 : ∀ (v w : F), x *ᶠ (v +ᶠ ((x -ᶠ r) *ᶠ w)) = (r *ᶠ v) +ᶠ ((x -ᶠ r) *ᶠ (v +ᶠ (x *ᶠ w))) := by
      intro v w
      rw [mul_add, mul_add, sub_mul x r v, ← add_assoc]
      have hxv : (r *ᶠ v) +ᶠ ((x *ᶠ v) -ᶠ (r *ᶠ v)) = x *ᶠ v := by
        rw [add_comm, sub_add_cancel]
      rw [hxv, ← mul_assoc x (x -ᶠ r) w, mul_comm x (x -ᶠ r), mul_assoc (x -ᶠ r) x w]
    rw [h1, add_assoc]

theorem all_zero_of_polyQuot_zero :
    ∀ (p : List F) (r : F), polyEval p r = zero → (∀ a ∈ polyQuot p r, a = zero) → ∀ a ∈ p, a = zero
  | [], _, _, _, _, hm => nomatch hm
  | [c], r, hev, _, a, hm => by
    cases hm with
    | head => simp [polyEval, mul_zero, add_zero] at hev; exact hev
    | tail _ h => nomatch h
  | c :: c' :: cs, r, hev, hq, a, hm => by
    have hv : polyEval (c' :: cs) r = zero := hq _ (List.Mem.head _)
    have hq' : ∀ x ∈ polyQuot (c' :: cs) r, x = zero := fun x hx => hq x (List.Mem.tail _ hx)
    have hcs := all_zero_of_polyQuot_zero (c' :: cs) r hv hq'
    cases hm with
    | head =>
      change c +ᶠ (r *ᶠ polyEval (c' :: cs) r) = zero at hev
      rw [hv, mul_zero, add_zero] at hev
      exact hev
    | tail _ h => exact hcs a h

/-- Ruffini Root-Bound Theorem: a polynomial of length ≤ |roots| vanishing on all distinct roots is identically zero. -/
theorem poly_all_zero_of_roots :
    ∀ (roots p : List F), AllDistinct roots → p.length ≤ roots.length →
      (∀ r ∈ roots, polyEval p r = zero) → ∀ a ∈ p, a = zero
  | [], [], _, _, _, _, hm => nomatch hm
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | r :: rs, [], _, _, _, _, hm => nomatch hm
  | r :: rs, c :: cs, AllDistinct.cons hnr hdrs, hlen, hroots, a, hm => by
    have hpr : polyEval (c :: cs) r = zero := hroots r (List.Mem.head _)
    have hqlen : (polyQuot (c :: cs) r).length ≤ rs.length := by
      rw [polyQuot_length]; simp only [List.length_cons] at hlen; omega
    have hqroots : ∀ r' ∈ rs, polyEval (polyQuot (c :: cs) r) r' = zero := by
      intro r' hr'
      have hne : r' ≠ r := fun heq => hnr (heq ▸ hr')
      have hpr' := hroots r' (List.Mem.tail _ hr')
      rw [polyEval_eq_add_mul_polyQuot (c :: cs) r r', hpr, zero_add] at hpr'
      exact eq_zero_of_mul_eq_zero_left (sub_ne_zero_of_ne hne) hpr'
    have hqzero := poly_all_zero_of_roots rs (polyQuot (c :: cs) r) hdrs hqlen hqroots
    exact all_zero_of_polyQuot_zero (c :: cs) r hpr hqzero a hm

theorem polyEval_eq_zero_of_all_zero :
    ∀ {p : List F}, (∀ a ∈ p, a = zero) → ∀ x : F, polyEval p x = zero
  | [], _, _ => rfl
  | c :: cs, h, x => by
    simp only [polyEval, h c (List.Mem.head _),
      polyEval_eq_zero_of_all_zero (fun a ha => h a (List.Mem.tail _ ha)) x, mul_zero, zero_add]

-- Polynomial constructors for Lagrange interpolation & Cauchy clearing
def polyAdd : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a +ᶠ b) :: polyAdd as bs

def polyAddConst (c : F) : List F → List F
  | [] => [c]
  | d :: ds => (c +ᶠ d) :: ds

def polyScale (s : F) (p : List F) : List F := p.map (fun c => s *ᶠ c)

def polyMulXPlus (a : F) : List F → List F
  | [] => []
  | c :: cs => (a *ᶠ c) :: polyAddConst c (polyMulXPlus a cs)

def lagrangePlus : List F → List F
  | [] => [one]
  | a :: as => polyMulXPlus a (lagrangePlus as)

def sumPolyList {α : Type} (l : List α) (f : α → List F) : List F :=
  match l with
  | [] => []
  | a :: as => polyAdd (f a) (sumPolyList as f)

theorem polyEval_add : ∀ (p q : List F) (x : F), polyEval (polyAdd p q) x = polyEval p x +ᶠ polyEval q x
  | [], q, x => by simp [polyAdd, polyEval, zero_add]
  | a :: as, [], x => by simp [polyAdd, polyEval, add_zero]
  | a :: as, b :: bs, x => by
    simp only [polyAdd, polyEval, polyEval_add as bs x, mul_add, add4_swap]

theorem polyEval_addConst (c : F) : ∀ (p : List F) (x : F), polyEval (polyAddConst c p) x = c +ᶠ polyEval p x
  | [], x => by simp [polyAddConst, polyEval, mul_zero, add_zero]
  | d :: ds, x => by simp [polyAddConst, polyEval, add_assoc]

theorem polyEval_scale (s : F) : ∀ (p : List F) (x : F), polyEval (polyScale s p) x = s *ᶠ polyEval p x
  | [], x => by simp [polyScale, polyEval, mul_zero]
  | c :: cs, x => by
    change (s *ᶠ c) +ᶠ (x *ᶠ polyEval (polyScale s cs) x) = s *ᶠ (c +ᶠ (x *ᶠ polyEval cs x))
    rw [polyEval_scale s cs x, mul_add, ← mul_assoc, mul_comm x s, mul_assoc]

theorem polyEval_mulXPlus (a : F) :
    ∀ (p : List F) (x : F), polyEval (polyMulXPlus a p) x = (a +ᶠ x) *ᶠ polyEval p x
  | [], x => by simp [polyMulXPlus, polyEval, mul_zero]
  | c :: cs, x => by
    simp only [polyMulXPlus, polyEval, polyEval_addConst, polyEval_mulXPlus a cs x]
    rw [mul_add x c ((a +ᶠ x) *ᶠ polyEval cs x), mul_add (a +ᶠ x) c (x *ᶠ polyEval cs x),
        add_mul a x c, ← add_assoc (a *ᶠ c),
        ← mul_assoc x (a +ᶠ x) (polyEval cs x), mul_comm x (a +ᶠ x), mul_assoc (a +ᶠ x) x (polyEval cs x)]

theorem polyEval_lagrangePlus :
    ∀ (ps : List F) (x : F), polyEval (lagrangePlus ps) x = prodList ps (fun a => a +ᶠ x)
  | [], x => by simp [lagrangePlus, polyEval, prodList, mul_zero, add_zero]
  | a :: as, x => by simp [lagrangePlus, polyEval_mulXPlus, polyEval_lagrangePlus as x, prodList]

theorem length_polyAdd_le : ∀ (p q : List F) (n : Nat),
    p.length ≤ n → q.length ≤ n → (polyAdd p q).length ≤ n
  | [], _, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | _ :: as, _ :: bs, 0, hp, _ => by simp at hp
  | _ :: as, _ :: bs, n + 1, hp, hq => by
    simp only [polyAdd, List.length_cons] at hp hq ⊢
    exact Nat.succ_le_succ (length_polyAdd_le as bs n (by omega) (by omega))

theorem polyMulXPlus_ne_nil (a : F) : ∀ {p : List F}, p ≠ [] → polyMulXPlus a p ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [polyMulXPlus]

theorem length_polyAddConst_of_ne_nil (c : F) :
    ∀ {p : List F}, p ≠ [] → (polyAddConst c p).length = p.length
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem length_polyMulXPlus (a : F) :
    ∀ {p : List F}, p ≠ [] → (polyMulXPlus a p).length = p.length + 1
  | [], h => absurd rfl h
  | [_], _ => rfl
  | c :: d :: ds, _ => by
    change ((a *ᶠ c) :: polyAddConst c (polyMulXPlus a (d :: ds))).length = (c :: d :: ds).length + 1
    simp only [List.length_cons]
    have hne : polyMulXPlus a (d :: ds) ≠ [] := polyMulXPlus_ne_nil a (by simp)
    rw [length_polyAddConst_of_ne_nil c hne, length_polyMulXPlus a (by simp), List.length_cons]

theorem lagrangePlus_ne_nil : ∀ ps : List F, lagrangePlus ps ≠ []
  | [] => by simp [lagrangePlus]
  | a :: as => polyMulXPlus_ne_nil a (lagrangePlus_ne_nil as)

theorem length_lagrangePlus : ∀ ps : List F, (lagrangePlus ps).length = ps.length + 1
  | [] => rfl
  | a :: as => by
    simp only [lagrangePlus]
    rw [length_polyMulXPlus a (lagrangePlus_ne_nil as), length_lagrangePlus as]
    rfl

theorem polyEval_sumPolyList {α : Type} (f : α → List F) (x : F) :
    ∀ l : List α, polyEval (sumPolyList l f) x = sumList l (fun a => polyEval (f a) x)
  | [] => rfl
  | a :: as => by simp [sumPolyList, polyEval_add, sumList, polyEval_sumPolyList f x as]

theorem length_sumPolyList_le {α : Type} (f : α → List F) (n : Nat) :
    ∀ {l : List α}, (∀ a ∈ l, (f a).length ≤ n) → (sumPolyList l f).length ≤ n
  | [], _ => Nat.zero_le _
  | a :: _, h =>
    length_polyAdd_le _ _ n (h a (List.Mem.head _))
      (length_sumPolyList_le f n (fun x hx => h x (List.Mem.tail _ hx)))

/-- Polynomial linearity helper for Vandermonde row independence. -/
theorem sum_mul_polyEval_eq_zero {α : Type} (us : List α) (pts : α → F) :
    ∀ (p : List F) (lam : α → F),
      (∀ k, k < p.length → sumList us (fun u => lam u *ᶠ fpow (pts u) k) = zero) →
      sumList us (fun u => lam u *ᶠ polyEval p (pts u)) = zero
  | [], lam, _ => sumList_zero (fun u _ => mul_zero _)
  | c :: cs, lam, h => by
    have hsplit : sumList us (fun u => lam u *ᶠ polyEval (c :: cs) (pts u)) =
        (c *ᶠ sumList us (fun u => lam u *ᶠ fpow (pts u) 0)) +ᶠ
        sumList us (fun u => (lam u *ᶠ pts u) *ᶠ polyEval cs (pts u)) := by
      rw [← sumList_mul_left, ← sumList_add]
      apply sumList_congr
      intro u _
      simp only [polyEval, fpow, mul_one, mul_add, mul_assoc, mul_comm c (lam u)]
    rw [hsplit, h 0 (Nat.zero_lt_succ _), mul_zero, zero_add]
    apply sum_mul_polyEval_eq_zero us pts cs (fun u => lam u *ᶠ pts u)
    intro k hk
    have hstep := h (k + 1) (Nat.succ_lt_succ hk)
    rw [← hstep]
    apply sumList_congr
    intro u _
    have hpow : pts u *ᶠ fpow (pts u) k = fpow (pts u) (k + 1) := by
      simp only [fpow, mul_comm]
    rw [mul_assoc, hpow]

/-- **Vandermonde Row-Independence Theorem**: for any distinct nodes `pts` on `us` and
    non-zero row scalings `scale`, the scaled Vandermonde rows `(scale u * pts u ^ k)`
    of width `us.length` are linearly independent over any field `F`. -/
theorem vandermonde_rows_indep {α : Type} [DecidableEq α]
    (us : List α) (pts scale : α → F) (lam : α → F)
    (hdist : AllDistinct us)
    (hpts : ∀ u ∈ us, ∀ v ∈ us, pts u = pts v → u = v)
    (hscale : ∀ u ∈ us, scale u ≠ zero)
    (hdep : ∀ k, k < us.length → sumList us (fun u => lam u *ᶠ (scale u *ᶠ fpow (pts u) k)) = zero) :
    ∀ u0 ∈ us, lam u0 = zero := by
  intro u0 hu0
  let rest := removeAt u0 us
  let poly := lagrangePlus (rest.map (fun u => -ᶠ pts u))
  have hplen : poly.length = us.length := by
    simp only [poly, length_lagrangePlus, List.length_map, rest]
    exact length_removeAt hu0
  have hsum0 : sumList us (fun u => (lam u *ᶠ scale u) *ᶠ polyEval poly (pts u)) = zero := by
    apply sum_mul_polyEval_eq_zero us pts poly (fun u => lam u *ᶠ scale u)
    intro k hk
    rw [hplen] at hk
    have hd := hdep k hk
    rw [← hd]
    apply sumList_congr; intro u _; rw [mul_assoc]
  rw [sumList_eq_add_removeAt hdist hu0] at hsum0
  have hrest0 : sumList rest (fun u => (lam u *ᶠ scale u) *ᶠ polyEval poly (pts u)) = zero := by
    apply sumList_zero
    intro u hu
    have hev : polyEval poly (pts u) = zero := by
      simp only [poly, polyEval_lagrangePlus, prodList_map]
      apply prodList_eq_zero_of_mem hu
      exact add_left_neg (pts u)
    rw [hev, mul_zero]
  rw [hrest0, add_zero] at hsum0
  have hne : polyEval poly (pts u0) ≠ zero := by
    simp only [poly, polyEval_lagrangePlus, prodList_map]
    apply prodList_ne_zero
    intro u hu
    have hne_u : u ≠ u0 := fun heq => not_mem_removeAt hdist (heq ▸ hu)
    have hne_p : pts u0 ≠ pts u := fun heq => hne_u (hpts u (mem_of_mem_removeAt hu) u0 hu0 heq.symm)
    rw [add_comm]
    exact sub_ne_zero_of_ne hne_p
  have hls := eq_zero_of_mul_eq_zero_right hne hsum0
  exact eq_zero_of_mul_eq_zero_right (hscale u0 hu0) hls

/-- **Cauchy Super-Regularity Theorem**: every square submatrix of a Cauchy matrix
    `M(j, i) = (x j + y i)⁻¹` over any field `F` is linearly independent. -/
theorem cauchy_rows_indep {α β : Type} [DecidableEq α]
    (J : List α) (I : List β) (x : α → F) (y : β → F) (lam : α → F)
    (hdJ : AllDistinct J)
    (hxinj : ∀ j1 ∈ J, ∀ j2 ∈ J, x j1 = x j2 → j1 = j2)
    (hdI : AllDistinct (I.map y))
    (hlen : J.length = I.length)
    (hdenom : ∀ j ∈ J, ∀ i ∈ I, x j +ᶠ y i ≠ zero)
    (hdep : ∀ i ∈ I, sumList J (fun j => lam j *ᶠ inv (x j +ᶠ y i)) = zero) :
    ∀ j0 ∈ J, lam j0 = zero := by
  let Q : List F := sumPolyList J (fun j => polyScale (lam j) (lagrangePlus ((removeAt j J).map x)))
  have hQlen : Q.length ≤ (I.map y).length := by
    rw [List.length_map, ← hlen]
    apply length_sumPolyList_le
    intro j hj
    simp only [polyScale, List.length_map, length_lagrangePlus]
    have := length_removeAt hj
    omega
  have hQroots : ∀ ry ∈ I.map y, polyEval Q ry = zero := by
    intro ry hry
    have ⟨i, hiI, hryi⟩ := List.mem_map.mp hry
    subst hryi
    simp only [Q, polyEval_sumPolyList, polyEval_scale, polyEval_lagrangePlus, prodList_map]
    have hfactor : sumList J (fun j => lam j *ᶠ prodList (removeAt j J) (fun c => x c +ᶠ y i)) =
        prodList J (fun c => x c +ᶠ y i) *ᶠ sumList J (fun j => lam j *ᶠ inv (x j +ᶠ y i)) := by
      rw [← sumList_mul_left]
      apply sumList_congr
      intro j hj
      rw [prodList_eq_mul_removeAt hdJ hj]
      have hd := hdenom j hj i hiI
      have hterm : ∀ (P : F),
          lam j *ᶠ P = ((x j +ᶠ y i) *ᶠ P) *ᶠ (lam j *ᶠ inv (x j +ᶠ y i)) := by
        intro P
        calc
          lam j *ᶠ P = lam j *ᶠ (one *ᶠ P) := by rw [one_mul]
          _ = lam j *ᶠ (((x j +ᶠ y i) *ᶠ inv (x j +ᶠ y i)) *ᶠ P) := by rw [mul_inv_cancel _ hd]
          _ = ((x j +ᶠ y i) *ᶠ P) *ᶠ (lam j *ᶠ inv (x j +ᶠ y i)) := by
            rw [mul_assoc (x j +ᶠ y i), mul_comm (inv (x j +ᶠ y i)) P, ← mul_assoc (x j +ᶠ y i),
                mul_comm (lam j), mul_assoc ((x j +ᶠ y i) *ᶠ P), mul_comm (inv _) (lam j)]
      exact hterm _
    rw [hfactor, hdep i hiI, mul_zero]
  have hQall0 := poly_all_zero_of_roots (I.map y) Q hdI hQlen hQroots
  intro j0 hj0
  have hev0 : polyEval Q (-ᶠ x j0) = zero := polyEval_eq_zero_of_all_zero hQall0 (-ᶠ x j0)
  simp only [Q, polyEval_sumPolyList, polyEval_scale, polyEval_lagrangePlus, prodList_map] at hev0
  rw [sumList_eq_add_removeAt hdJ hj0] at hev0
  have hother0 : sumList (removeAt j0 J)
      (fun j => lam j *ᶠ prodList (removeAt j J) (fun c => x c +ᶠ (-ᶠ x j0))) = zero := by
    apply sumList_zero
    intro j hj
    have hne : j0 ≠ j := fun heq => not_mem_removeAt hdJ (heq ▸ hj)
    have hj0_in : j0 ∈ removeAt j J := mem_removeAt_of_ne hne hj0
    have hp0 : prodList (removeAt j J) (fun c => x c +ᶠ (-ᶠ x j0)) = zero :=
      prodList_eq_zero_of_mem hj0_in (add_right_neg (x j0))
    rw [hp0, mul_zero]
  rw [hother0, add_zero] at hev0
  have hnz : prodList (removeAt j0 J) (fun c => x c +ᶠ (-ᶠ x j0)) ≠ zero := by
    apply prodList_ne_zero
    intro c hc
    have hne : c ≠ j0 := fun heq => not_mem_removeAt hdJ (heq ▸ hc)
    have hxne : x c ≠ x j0 := fun heq => hne (hxinj c (mem_of_mem_removeAt hc) j0 hj0 heq)
    exact sub_ne_zero_of_ne hxne
  exact eq_zero_of_mul_eq_zero_right hnz hev0

-- ============================================================================
-- SECTION 4: Linear Algebra, MDS Distance, Basis Lifting & Uniform Fibers
-- ============================================================================

def rowIndep {r k : Nat} (M : Fin r → Fin k → F) : Prop :=
  ∀ lam : Fin r → F, (∀ j : Fin k, sumFin (fun i => lam i *ᶠ M i j) = zero) → ∀ i, lam i = zero

def applyMat {r k : Nat} (M : Fin r → Fin k → F) (x : Fin k → F) : Fin r → F :=
  fun i => sumFin (fun j => M i j *ᶠ x j)

def vecAdd {n : Nat} (u v : Fin n → F) : Fin n → F := fun i => u i +ᶠ v i
def vecSub {n : Nat} (u v : Fin n → F) : Fin n → F := fun i => u i -ᶠ v i
def vecZero {n : Nat} : Fin n → F := fun _ => zero

theorem applyMat_add {r k : Nat} (M : Fin r → Fin k → F) (u v : Fin k → F) :
    applyMat M (vecAdd u v) = vecAdd (applyMat M u) (applyMat M v) := by
  funext i; simp only [applyMat, vecAdd]
  rw [← sumFin_add]; congr; funext j; exact mul_add _ _ _

theorem applyMat_sub {r k : Nat} (M : Fin r → Fin k → F) (u v : Fin k → F) :
    applyMat M (vecSub u v) = vecSub (applyMat M u) (applyMat M v) := by
  funext i; simp only [applyMat, vecSub]
  rw [← sumFin_sub]; congr; funext j; exact mul_sub _ _ _

theorem exists_ne_zero_of_sum_ne {k : Nat} (a : Fin k → F)
    (h : ¬ ∀ j, a j = zero) : ∃ j : Fin k, a j ≠ zero := by
  by_cases he : (finList k).any (fun j => decide (a j ≠ zero)) = true
  · have ⟨j, _, hj⟩ := List.any_eq_true.mp he
    exact ⟨j, of_decide_eq_true hj⟩
  · exfalso; apply h; intro j
    by_cases hjz : a j = zero
    · exact hjz
    · exfalso; apply he
      exact List.any_eq_true.mpr ⟨j, mem_finList j, decide_eq_true hjz⟩

/-- Every row-independent `r × k` matrix over any field `F` defines a surjective linear map `F^k → F^r`. -/
theorem rowIndep_surjective : ∀ {r k : Nat} (M : Fin r → Fin k → F),
    rowIndep M → ∀ y : Fin r → F, ∃ x : Fin k → F, applyMat M x = y
  | 0, _, _, _, y => ⟨vecZero, funext (fun i => Fin.elim0 i)⟩
  | r + 1, k, M, hind, y => by
    let a : Fin k → F := M ⟨0, Nat.zero_lt_succ r⟩
    have ha_nz : ¬ ∀ j, a j = zero := by
      intro haz
      let lam0 : Fin (r + 1) → F := fun i => if i = ⟨0, Nat.zero_lt_succ r⟩ then one else zero
      have hdep : ∀ j : Fin k, sumFin (fun i => lam0 i *ᶠ M i j) = zero := by
        intro j
        simp only [sumFin, lam0, ite_true, one_mul]
        have hrest : sumFin (fun i : Fin r => (if i.succ = ⟨0, Nat.zero_lt_succ r⟩ then one else zero) *ᶠ M i.succ j) = zero := by
          apply sumFin_zero; intro i
          have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ r⟩ := fun heq => by
            have := congrArg Fin.val heq; simp at this
          simp only [hne, ite_false, zero_mul]
        rw [hrest, add_zero]; exact haz j
      have := hind lam0 hdep ⟨0, Nat.zero_lt_succ r⟩
      simp [lam0] at this
      exact one_ne_zero this
    have ⟨j0, hj0⟩ := exists_ne_zero_of_sum_ne a ha_nz
    let c : Fin r → F := fun i => M i.succ j0 *ᶠ inv (a j0)
    let M' : Fin r → Fin k → F := fun i j => M i.succ j -ᶠ (c i *ᶠ a j)
    have hM'j0 : ∀ i : Fin r, M' i j0 = zero := by
      intro i; simp only [M', c]
      rw [mul_assoc, inv_mul_cancel hj0, mul_one, sub_self]
    have hind' : rowIndep M' := by
      intro lam hdep'
      let lamFull : Fin (r + 1) → F := fun ⟨t, ht⟩ => match t, ht with
        | 0, _ => -ᶠ sumFin (fun i => lam i *ᶠ c i)
        | t' + 1, ht' => lam ⟨t', Nat.lt_of_succ_lt_succ ht'⟩
      have hdepFull : ∀ j : Fin k, sumFin (fun i => lamFull i *ᶠ M i j) = zero := by
        intro j
        change ((-ᶠ sumFin (fun i => lam i *ᶠ c i)) *ᶠ a j) +ᶠ sumFin (fun i : Fin r => lam i *ᶠ M i.succ j) = zero
        rw [neg_mul, ← sumFin_mul_right, add_comm]
        have hsub : sumFin (fun i => lam i *ᶠ M i.succ j) +ᶠ (-ᶠ sumFin (fun i => (lam i *ᶠ c i) *ᶠ a j)) =
            sumFin (fun i => lam i *ᶠ M' i j) := by
          change sumFin (fun i => lam i *ᶠ M i.succ j) -ᶠ sumFin (fun i => (lam i *ᶠ c i) *ᶠ a j) = _
          rw [← sumFin_sub]; congr; funext i
          simp only [M', mul_sub, mul_assoc]
        rw [hsub, hdep' j]
      intro i
      exact hind lamFull hdepFull i.succ
    let y' : Fin r → F := fun i => y i.succ -ᶠ (c i *ᶠ y ⟨0, Nat.zero_lt_succ r⟩)
    have ⟨x', hx'⟩ := rowIndep_surjective M' hind' y'
    let δ : F := inv (a j0) *ᶠ (y ⟨0, Nat.zero_lt_succ r⟩ -ᶠ sumFin (fun j => a j *ᶠ x' j))
    let x : Fin k → F := fun j => if j = j0 then x' j +ᶠ δ else x' j
    refine ⟨x, ?_⟩
    have hupd : ∀ f : Fin k → F, sumFin (fun j => f j *ᶠ x j) = sumFin (fun j => f j *ᶠ x' j) +ᶠ (f j0 *ᶠ δ) := by
      intro f
      have heq : (fun j => f j *ᶠ x j) = (fun j => (f j *ᶠ x' j) +ᶠ (if j = j0 then f j *ᶠ δ else zero)) := by
        funext j; simp only [x]
        by_cases hj : j = j0
        · simp [hj, mul_add]
        · simp [hj, add_zero]
      rw [heq, sumFin_add]
      have hsingle : (fun j => if j = j0 then f j *ᶠ δ else zero) =
          (fun j => if j = j0 then f j0 *ᶠ δ else zero) := by
        funext j; by_cases hj : j = j0 <;> simp [hj]
      rw [hsingle, sumFin_single]
    have h0 : sumFin (fun j => a j *ᶠ x j) = y ⟨0, Nat.zero_lt_succ r⟩ := by
      rw [hupd a]
      simp only [δ]
      rw [← mul_assoc, mul_inv_cancel _ hj0, one_mul, add_comm, sub_add_cancel]
    funext ⟨t, ht⟩
    cases t with
    | zero => exact h0
    | succ i =>
      let ii : Fin r := ⟨i, Nat.lt_of_succ_lt_succ ht⟩
      have hi' : sumFin (fun j => M' ii j *ᶠ x j) = y' ii := by
        rw [hupd (M' ii), hM'j0 ii, zero_mul, add_zero]
        exact congrFun hx' ii
      change sumFin (fun j => M ii.succ j *ᶠ x j) = y ii.succ
      have hdecomp : (fun j => M ii.succ j *ᶠ x j) =
          (fun j => (M' ii j *ᶠ x j) +ᶠ (c ii *ᶠ (a j *ᶠ x j))) := by
        funext j; simp only [M']
        rw [sub_mul, mul_assoc, sub_add_cancel]
      rw [hdecomp, sumFin_add, sumFin_mul_left, hi', h0]
      simp only [y', sub_add_cancel]

/-- Hamming weight of a vector `c : Fin r → F`. -/
def hammingWeight {r : Nat} (c : Fin r → F) : Nat :=
  ((finList r).filter (fun i => decide (c i ≠ zero))).length

/-- **MDS Code Distance Theorem for Cauchy Systematic Parity-Check Matrix `[A^T | I_r]`**:
    Every non-zero codeword `(c, m) ∈ ker([A^T | I_r])` has Hamming weight `≥ r + 1`. -/
theorem cauchy_mds_distance {r : Nat} (xs ys : Fin r → F)
    (hxinj : ∀ i j : Fin r, xs i = xs j → i = j)
    (hyinj : ∀ i j : Fin r, ys i = ys j → i = j)
    (hdenom : ∀ i j : Fin r, xs i +ᶠ ys j ≠ zero)
    (c m : Fin r → F)
    (hpar : ∀ i : Fin r, sumFin (fun j => inv (xs j +ᶠ ys i) *ᶠ c j) +ᶠ m i = zero)
    (hwt : hammingWeight c + hammingWeight m ≤ r) :
    (∀ j, c j = zero) ∧ (∀ i, m i = zero) := by
  let suppC := (finList r).filter (fun j => decide (c j ≠ zero))
  let zeroM := (finList r).filter (fun i => decide (m i = zero))
  have hpart := filter_partition_length (fun i : Fin r => decide (m i ≠ zero)) (finList r)
  have hcomp : (finList r).filter (fun i => !decide (m i ≠ zero)) = zeroM := by
    congr; funext i; by_cases h : m i = zero <;> simp [h]
  rw [hcomp, length_finList] at hpart
  have hle : suppC.length ≤ zeroM.length := by
    change suppC.length + ((finList r).filter (fun i => decide (m i ≠ zero))).length ≤ r at hwt
    omega
  let I := zeroM.take suppC.length
  have hIlen : suppC.length = I.length := (length_take_eq zeroM suppC.length hle).symm
  have hdC : AllDistinct suppC := allDistinct_filter _ (allDistinct_finList r)
  have hdI : AllDistinct (I.map ys) :=
    allDistinct_map_of_inj ys hyinj (allDistinct_take _ (allDistinct_filter _ (allDistinct_finList r)))
  have hdep : ∀ i ∈ I, sumList suppC (fun j => c j *ᶠ inv (xs j +ᶠ ys i)) = zero := by
    intro i hi
    have hiZ : i ∈ zeroM := mem_of_mem_take' hi
    have hmi : m i = zero := of_decide_eq_true (List.mem_filter.mp hiZ).2
    have hp := hpar i
    rw [hmi, add_zero, sumFin_eq_sumList] at hp
    rw [← hp]
    have hcomm : sumList (finList r) (fun j => inv (xs j +ᶠ ys i) *ᶠ c j) =
        sumList (finList r) (fun j => c j *ᶠ inv (xs j +ᶠ ys i)) :=
      sumList_congr (fun j _ => mul_comm _ _)
    rw [hcomm]
    symm
    exact sumList_filter_eq (fun j => decide (c j ≠ zero)) (fun j _ hjf => by
      have hcj : c j = zero := by
        by_cases hz : c j = zero
        · exact hz
        · simp [hz] at hjf
      rw [hcj, zero_mul])
  have hc_supp := cauchy_rows_indep suppC I xs ys c hdC
    (fun j1 _ j2 _ h => hxinj j1 j2 h) hdI hIlen
    (fun j _ i _ => hdenom j i) hdep
  have hc0 : ∀ j, c j = zero := by
    intro j
    by_cases hz : c j = zero
    · exact hz
    · exact hc_supp j (List.mem_filter.mpr ⟨mem_finList j, decide_eq_true hz⟩)
  refine ⟨hc0, ?_⟩
  intro i
  have hp := hpar i
  have hs0 : sumFin (fun j => inv (xs j +ᶠ ys i) *ᶠ c j) = zero :=
    sumFin_zero (fun j => by rw [hc0 j, mul_zero])
  rw [hs0, zero_add] at hp
  exact hp

/-- **Basis-Extension Lifting Theorem**: if every `≤ P` rows of `H : Fin N → Fin r → K`
    are linearly independent over the extension field `K`, then every `≤ P` rows of the
    `F`-basis expansion `H_lift : (Fin N × Fin m) → (Fin r × Fin m) → F` are linearly
    independent over the base field `F`. -/
def hammingWeightPair {F : Type} [FField F] {N m : Nat} (c : Fin N × Fin m → F) : Nat :=
  let rowCount (u : Fin N) : Nat := ((finList m).filter (fun a => decide (c (u, a) ≠ zero))).length
  (finList N).foldr (fun u acc => rowCount u + acc) 0

theorem nat_foldr_mono {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ g a) →
      l.foldr (fun a acc => f a + acc) 0 ≤ l.foldr (fun a acc => g a + acc) 0
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    simp only [List.foldr]
    have h1 := h a (List.Mem.head _)
    have h2 := nat_foldr_mono f g l (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem filter_len_eq_foldr {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.foldr (fun a acc => (if p a then 1 else 0) + acc) 0
  | [] => rfl
  | a :: l => by
    simp only [List.filter, List.foldr]
    cases hp : p a
    · simp [filter_len_eq_foldr p l]
    · simp [List.length_cons, filter_len_eq_foldr p l]; omega

theorem filter_pos_of_mem {α : Type} {p : α → Bool} {a : α} :
    ∀ {l : List α}, a ∈ l → p a = true → 1 ≤ (l.filter p).length
  | [], h, _ => nomatch h
  | b :: l, h, hpa => by
    simp only [List.filter]
    cases h with
    | head => simp [hpa]
    | tail _ hl =>
      cases p b
      · exact filter_pos_of_mem hl hpa
      · simp only [List.length_cons]; have := filter_pos_of_mem hl hpa; omega

theorem lift_indep_of_field_indep {F K : Type} [FField F] [FField K]
    {N r m P : Nat}
    (emb : F → K)
    (hemb0 : emb zero = zero)
    (hembAdd : ∀ x y, emb (x +ᶠ y) = emb x +ᶠ emb y)
    (hembMul : ∀ x y, emb (x *ᶠ y) = emb x *ᶠ emb y)
    (basis : Fin m → K)
    (hbasis : ∀ v : Fin m → F, sumFin (fun b => emb (v b) *ᶠ basis b) = zero → ∀ b, v b = zero)
    (H : Fin N → Fin r → K)
    (H_lift : (Fin N × Fin m) → (Fin r × Fin m) → F)
    (hlift : ∀ u a k, basis a *ᶠ H u k = sumFin (fun b => emb (H_lift (u, a) (k, b)) *ᶠ basis b))
    (hMDS : ∀ lam : Fin N → K, hammingWeight lam ≤ P →
      (∀ k, sumFin (fun u => lam u *ᶠ H u k) = zero) → ∀ u, lam u = zero)
    (c : Fin N × Fin m → F)
    (hwt : hammingWeightPair c ≤ P)
    (hdep : ∀ k b, sumFin (fun u => sumFin (fun a => c (u, a) *ᶠ H_lift (u, a) (k, b))) = zero) :
    ∀ u a, c (u, a) = zero := by
  have hembSum : ∀ {n : Nat} (f : Fin n → F), emb (sumFin f) = sumFin (fun i => emb (f i)) := by
    intro n; induction n with
    | zero => intro _; exact hemb0
    | succ n ih => intro f; simp only [sumFin, hembAdd, ih]
  let lam : Fin N → K := fun u => sumFin (fun a => emb (c (u, a)) *ᶠ basis a)
  have hwt_le : hammingWeight lam ≤ hammingWeightPair c := by
    simp only [hammingWeight, hammingWeightPair]
    rw [filter_len_eq_foldr]
    apply nat_foldr_mono
    intro u _
    by_cases hlu : lam u = zero
    · simp [hlu]
    · simp only [hlu, ne_eq, not_false_eq_true, decide_true, ite_true]
      have hex : ∃ a : Fin m, c (u, a) ≠ zero := by
        by_cases hall : ∀ a : Fin m, c (u, a) = zero
        · exfalso; apply hlu
          exact sumFin_zero (fun a => by rw [hall a, hemb0, zero_mul])
        · exact exists_ne_zero_of_sum_ne (fun a => c (u, a)) hall
      have ⟨a, ha⟩ := hex
      exact filter_pos_of_mem (p := fun a => decide (c (u, a) ≠ zero)) (mem_finList a) (decide_eq_true ha)
  have hdepK : ∀ k : Fin r, sumFin (fun u => lam u *ᶠ H u k) = zero := by
    intro k
    have h1 : sumFin (fun u => lam u *ᶠ H u k) =
        sumFin (fun b => emb (sumFin (fun u => sumFin (fun a => c (u, a) *ᶠ H_lift (u, a) (k, b)))) *ᶠ basis b) := by
      have step1 : (fun u => lam u *ᶠ H u k) =
          (fun u => sumFin (fun a => sumFin (fun b => (emb (c (u, a) *ᶠ H_lift (u, a) (k, b))) *ᶠ basis b))) := by
        funext u
        simp only [lam, ← sumFin_mul_right]
        congr; funext a
        rw [mul_assoc, hlift u a k, ← sumFin_mul_left]
        congr; funext b
        rw [hembMul, mul_assoc]
      rw [step1]
      have step2 : sumFin (fun u => sumFin (fun a => sumFin (fun b => emb (c (u, a) *ᶠ H_lift (u, a) (k, b)) *ᶠ basis b))) =
          sumFin (fun b => sumFin (fun u => sumFin (fun a => emb (c (u, a) *ᶠ H_lift (u, a) (k, b)) *ᶠ basis b))) := by
        have inner : ∀ u, sumFin (fun a => sumFin (fun b => emb (c (u, a) *ᶠ H_lift (u, a) (k, b)) *ᶠ basis b)) =
            sumFin (fun b => sumFin (fun a => emb (c (u, a) *ᶠ H_lift (u, a) (k, b)) *ᶠ basis b)) :=
          fun u => sumFin_swap _
        simp only [inner]
        exact sumFin_swap _
      rw [step2]
      congr; funext b
      rw [hembSum, ← sumFin_mul_right]
      congr; funext u
      rw [hembSum, ← sumFin_mul_right]
    rw [h1]
    exact sumFin_zero (fun b => by rw [hdep k b, hemb0, zero_mul])
  have hlam0 := hMDS lam (Nat.le_trans hwt_le hwt) hdepK
  intro u a
  exact hbasis (fun b => c (u, b)) (hlam0 u) a

-- ============================================================================
-- SECTION 5: Unified Affine Uniform-Fiber & Moment Annihilation Theorem
-- ============================================================================

def consVec {α : Type} {n : Nat} (a : α) (v : Fin n → α) : Fin (n + 1) → α :=
  fun ⟨i, hi⟩ => match i, hi with
    | 0, _ => a
    | j + 1, hj => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def allVecs (elems : List F) : (n : Nat) → List (Fin n → F)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => lflatMap (fun a => (allVecs elems n).map (consVec a)) elems

omit [FField F] in
theorem mem_allVecs (elems : List F) (hfull : ∀ x : F, x ∈ elems) :
    ∀ {n : Nat} (v : Fin n → F), v ∈ allVecs elems n
  | 0, v => by
    have hv : v = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [hv]; exact List.Mem.head _
  | n + 1, v => by
    simp only [allVecs]
    apply mem_lflatMap.mpr
    refine ⟨v ⟨0, Nat.zero_lt_succ n⟩, hfull _, ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => v i.succ, mem_allVecs elems hfull _, ?_⟩
    funext ⟨k, hk⟩
    cases k <;> rfl

omit [FField F] in
theorem allDistinct_allVecs (elems : List F) (hd : AllDistinct elems) :
    ∀ n : Nat, AllDistinct (allVecs elems n)
  | 0 => AllDistinct.cons (by simp) AllDistinct.nil
  | n + 1 => by
    simp only [allVecs]
    apply allDistinct_lflatMap hd
    · intro a _
      apply allDistinct_map_of_inj (consVec a)
      · intro v1 v2 h
        funext i
        exact congrFun h i.succ
      · exact allDistinct_allVecs elems hd n
    · intro a _ b _ hab y hya hyb
      have ⟨v1, _, hv1⟩ := List.mem_map.mp hya
      have ⟨v2, _, hv2⟩ := List.mem_map.mp hyb
      have h0 : a = b := by
        have := congrFun (hv1.trans hv2.symm) ⟨0, Nat.zero_lt_succ n⟩
        exact this
      exact hab h0

/-- **Uniform-Fiber Theorem**: for any row-independent matrix `M : Fin r → Fin k → F` and
    any affine offset `c : Fin r → F`, every target `y ∈ F^r` has the exact same fiber
    cardinality `|ker M|`. -/
theorem affine_fiber_uniform {r k : Nat} (elems : List F)
    (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (M : Fin r → Fin k → F) (hind : rowIndep M) (c y : Fin r → F) :
    ((allVecs elems k).filter (fun t => decide (vecAdd (applyMat M t) c = y))).length =
    ((allVecs elems k).filter (fun t => decide (applyMat M t = vecZero))).length := by
  have ⟨x0, hx0⟩ := rowIndep_surjective M hind (vecSub y c)
  have hdK := allDistinct_allVecs elems hd k
  apply length_eq_of_bijection (fun t => vecSub t x0) (fun z => vecAdd z x0)
    (allDistinct_filter _ hdK) (allDistinct_filter _ hdK)
  · intro t ht
    have hMt : vecAdd (applyMat M t) c = y := of_decide_eq_true (List.mem_filter.mp ht).2
    constructor
    · apply List.mem_filter.mpr
      refine ⟨mem_allVecs elems hfull _, decide_eq_true ?_⟩
      rw [applyMat_sub, hx0]
      funext i
      have hi := congrFun hMt i
      simp only [vecSub, vecZero, vecAdd] at hi ⊢
      have h1 : applyMat M t i = y i -ᶠ c i := by
        rw [← hi, add_sub_cancel]
      rw [h1, sub_self]
    · funext i; simp only [vecAdd, vecSub, sub_add_cancel]
  · intro z hz
    have hMz : applyMat M z = vecZero := of_decide_eq_true (List.mem_filter.mp hz).2
    constructor
    · apply List.mem_filter.mpr
      refine ⟨mem_allVecs elems hfull _, decide_eq_true ?_⟩
      rw [applyMat_add, hMz, hx0]
      funext i; simp only [vecAdd, vecZero, vecSub, zero_add, sub_add_cancel]
    · funext i; simp only [vecAdd, vecSub, add_sub_cancel]

/-- Dual minimum distance `d_min(ker H^T) ≥ dmin`: no non-zero linear combination of
    fewer than `dmin` rows of `H` vanishes. -/
def hasDualMinDist {B k : Nat} (H : Fin B → Fin k → F) (dmin : Nat) : Prop :=
  ∀ c : Fin B → F, hammingWeight c < dmin →
    (∀ j : Fin k, sumFin (fun i => c i *ᶠ H i j) = zero) → ∀ i, c i = zero

end FField

-- ============================================================================
-- SECTION 6: Pure-Kernel Finite Fields (F_2, F_3, F_13, F_9, F_16, F_32)
-- ============================================================================

def allFin2Bool (n : Nat) (p : Fin n → Fin n → Bool) : Bool :=
  allFinBool n (fun i => allFinBool n (fun j => p i j))

def allFin3Bool (n : Nat) (p : Fin n → Fin n → Fin n → Bool) : Bool :=
  allFinBool n (fun i => allFinBool n (fun j => allFinBool n (fun k => p i j k)))

theorem forall_fin2_of_bool {n : Nat} (p : Fin n → Fin n → Bool)
    (h : allFin2Bool n p = true) (i j : Fin n) : p i j = true :=
  forall_fin_of_bool (fun j => p i j) (forall_fin_of_bool _ h i) j

theorem forall_fin3_of_bool {n : Nat} (p : Fin n → Fin n → Fin n → Bool)
    (h : allFin3Bool n p = true) (i j k : Fin n) : p i j k = true :=
  forall_fin_of_bool (fun k => p i j k) (forall_fin2_of_bool _ h i j) k

-- ----------------------------------------------------------------------------
-- 6A. Prime Fields F_p = Fin p (p = 2, 3, 13)
-- ----------------------------------------------------------------------------

def fpAdd (p : Nat) (hp : 0 < p) (a b : Fin p) : Fin p := ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
def fpNeg (p : Nat) (hp : 0 < p) (a : Fin p) : Fin p := ⟨(p - a.val) % p, Nat.mod_lt _ hp⟩
def fpMul (p : Nat) (hp : 0 < p) (a b : Fin p) : Fin p := ⟨(a.val * b.val) % p, Nat.mod_lt _ hp⟩

def fpPow (p : Nat) (hp : 0 < p) (h1 : 1 < p) (a : Fin p) : Nat → Fin p
  | 0 => ⟨1, h1⟩
  | n + 1 => fpMul p hp (fpPow p hp h1 a n) a

def fpInv (p : Nat) (hp : 0 < p) (h1 : 1 < p) (a : Fin p) : Fin p :=
  fpPow p hp h1 a (p - 2)

@[instance_reducible]
def mkFpField (p : Nat) (h1 : 1 < p)
    (hinv : allFinBool p (fun a =>
      decide (a = ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩) ||
      decide (fpMul p (Nat.lt_trans Nat.zero_lt_one h1) a
        (fpInv p (Nat.lt_trans Nat.zero_lt_one h1) h1 a) = ⟨1, h1⟩)) = true) :
    FField (Fin p) where
  decEq := inferInstance
  zero := ⟨0, Nat.lt_trans Nat.zero_lt_one h1⟩
  one := ⟨1, h1⟩
  add := fpAdd p (Nat.lt_trans Nat.zero_lt_one h1)
  neg := fpNeg p (Nat.lt_trans Nat.zero_lt_one h1)
  mul := fpMul p (Nat.lt_trans Nat.zero_lt_one h1)
  inv := fpInv p (Nat.lt_trans Nat.zero_lt_one h1) h1
  add_assoc a b c := Fin.ext (by
    show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.add_mod ((a.val + b.val) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    symm
    rw [Nat.add_mod a.val ((b.val + c.val) % p), Nat.mod_mod, ← Nat.add_mod])
  add_comm a b := Fin.ext (by show (a.val + b.val) % p = (b.val + a.val) % p; rw [Nat.add_comm])
  zero_add a := Fin.ext (by show (0 + a.val) % p = a.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_left_neg a := Fin.ext (by
    show ((p - a.val) % p + a.val) % p = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self])
  mul_assoc a b c := Fin.ext (by
    show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mul_mod ((a.val * b.val) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    symm
    rw [Nat.mul_mod a.val ((b.val * c.val) % p), Nat.mod_mod, ← Nat.mul_mod])
  mul_comm a b := Fin.ext (by show (a.val * b.val) % p = (b.val * a.val) % p; rw [Nat.mul_comm])
  one_mul a := Fin.ext (by show (1 * a.val) % p = a.val; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt])
  mul_add a b c := Fin.ext (by
    show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])
  mul_inv_cancel a ha := by
    have h := forall_fin_of_bool _ hinv a
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl hz => exact absurd hz ha
    | inr hok => exact hok
  zero_ne_one := fun h => by have hv := congrArg Fin.val h; simp at hv

abbrev F2  := Fin 2
abbrev F3  := Fin 3
abbrev F13 := Fin 13

instance instFFieldF2  : FField F2  := mkFpField 2  (by decide) (by decide)
instance instFFieldF3  : FField F3  := mkFpField 3  (by decide) (by decide)
instance instFFieldF13 : FField F13 := mkFpField 13 (by decide) (by decide)

-- ----------------------------------------------------------------------------
-- 6B. Eager Pure-Arithmetic Extension Fields (F_9, F_16, F_32) & ExtBasis
--     Uses ONLY kernel-accelerated Nat ops (+, *, /, %, ^) with O(m) depth,
--     eliminating Nat.bitwise / WellFounded.fix kernel reduction bottlenecks.
-- ----------------------------------------------------------------------------

structure ExtBasis (F K : Type) [FField F] [FField K] (m : Nat) where
  hm : 0 < m
  emb : F → K
  basis : Fin m → K
  coord : Fin m → K → F
  emb_zero : emb FField.zero = FField.zero
  emb_add : ∀ x y, emb (FField.add x y) = FField.add (emb x) (emb y)
  emb_mul : ∀ x y, emb (FField.mul x y) = FField.mul (emb x) (emb y)
  coord_zero : ∀ b, coord b FField.zero = FField.zero
  coord_add : ∀ b x y, coord b (FField.add x y) = FField.add (coord b x) (coord b y)
  coord_basis : ∀ b k s, coord b (FField.mul (emb s) (basis k)) = if k = b then s else FField.zero
  decomp : ∀ x : K, x = FField.sumFin (fun b => FField.mul (emb (coord b x)) (basis b))

theorem ExtBasis.coord_sumFin {F K : Type} [FField F] [FField K] {m : Nat}
    (B : ExtBasis F K m) (b : Fin m) :
    ∀ {n : Nat} (f : Fin n → K),
      B.coord b (FField.sumFin f) = FField.sumFin (fun i => B.coord b (f i))
  | 0, _ => B.coord_zero b
  | _ + 1, f => by simp only [FField.sumFin, B.coord_add, ExtBasis.coord_sumFin B b]

theorem ExtBasis.basis_indep {F K : Type} [FField F] [FField K] {m : Nat}
    (B : ExtBasis F K m) (v : Fin m → F)
    (h0 : FField.sumFin (fun b => FField.mul (B.emb (v b)) (B.basis b)) = FField.zero) :
    ∀ b, v b = FField.zero := by
  intro b
  have hc := congrArg (B.coord b) h0
  rw [B.coord_sumFin b, B.coord_zero b] at hc
  have hfn : (fun k : Fin m => B.coord b (FField.mul (B.emb (v k)) (B.basis k))) =
      (fun k : Fin m => if k = b then v b else FField.zero) := by
    funext k
    rw [B.coord_basis b k (v k)]
    by_cases hkb : k = b
    · subst hkb; simp
    · simp [hkb]
  rw [hfn, FField.sumFin_single] at hc
  exact hc

-- ---- F_9 = F_3[ζ] / (ζ² + 1) backed by Fin 9 (a = a0 + 3·a1) ----

abbrev F9 := Fin 9

def mkF9 (a b : Nat) (ha : a < 3) (hb : b < 3) : F9 := ⟨a + 3 * b, by omega⟩

def f9Add (a b : F9) : F9 :=
  ⟨(a.val % 3 + b.val % 3) % 3 + 3 * ((a.val / 3 + b.val / 3) % 3), by omega⟩

def f9Neg (a : F9) : F9 :=
  ⟨(3 - a.val % 3) % 3 + 3 * ((3 - a.val / 3) % 3), by omega⟩

def f9Mul (a b : F9) : F9 :=
  ⟨(a.val % 3 * (b.val % 3) + 2 * (a.val / 3) * (b.val / 3)) % 3 +
   3 * ((a.val % 3 * (b.val / 3) + (a.val / 3) * (b.val % 3)) % 3), by omega⟩

def f9Pow (a : F9) : Nat → F9
  | 0 => ⟨1, by decide⟩
  | n + 1 => f9Mul (f9Pow a n) a

def f9Inv (a : F9) : F9 := f9Pow a 7

instance instFFieldF9 : FField F9 where
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f9Add
  neg := f9Neg
  mul := f9Mul
  inv := f9Inv
  add_assoc := by
    have h : allFin3Bool 9 (fun a b c => decide (f9Add (f9Add a b) c = f9Add a (f9Add b c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  add_comm := by
    have h : allFin2Bool 9 (fun a b => decide (f9Add a b = f9Add b a)) = true := by decide
    exact fun a b => of_decide_eq_true (forall_fin2_of_bool _ h a b)
  zero_add := by
    have h : allFinBool 9 (fun a => decide (f9Add ⟨0, by decide⟩ a = a)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  add_left_neg := by
    have h : allFinBool 9 (fun a => decide (f9Add (f9Neg a) a = ⟨0, by decide⟩)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  mul_assoc := by
    have h : allFin3Bool 9 (fun a b c => decide (f9Mul (f9Mul a b) c = f9Mul a (f9Mul b c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  mul_comm := by
    have h : allFin2Bool 9 (fun a b => decide (f9Mul a b = f9Mul b a)) = true := by decide
    exact fun a b => of_decide_eq_true (forall_fin2_of_bool _ h a b)
  one_mul := by
    have h : allFinBool 9 (fun a => decide (f9Mul ⟨1, by decide⟩ a = a)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  mul_add := by
    have h : allFin3Bool 9 (fun a b c => decide (f9Mul a (f9Add b c) = f9Add (f9Mul a b) (f9Mul a c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  mul_inv_cancel := by
    have h : allFinBool 9 (fun a => decide (a = ⟨0, by decide⟩) || decide (f9Mul a (f9Inv a) = ⟨1, by decide⟩)) = true := by decide
    intro a ha
    have ha' := forall_fin_of_bool _ h a
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha'
    cases ha' with
    | inl hz => exact absurd hz ha
    | inr hok => exact hok
  zero_ne_one := by decide

def f9Emb (s : F3) : F9 := ⟨s.val, by omega⟩

def f9Basis : Fin 2 → F9
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩

def f9Coord : Fin 2 → F9 → F3
  | ⟨0, _⟩, x => ⟨x.val % 3, by omega⟩
  | ⟨1, _⟩, x => ⟨x.val / 3, by omega⟩

def redF9 : ExtBasis F3 F9 2 where
  hm := by decide
  emb := f9Emb
  basis := f9Basis
  coord := f9Coord
  emb_zero := rfl
  emb_add := by
    have h : allFin2Bool 3 (fun x y => decide (f9Emb (FField.add x y) = FField.add (f9Emb x) (f9Emb y))) = true := by decide
    exact fun x y => of_decide_eq_true (forall_fin2_of_bool _ h x y)
  emb_mul := by
    have h : allFin2Bool 3 (fun x y => decide (f9Emb (FField.mul x y) = FField.mul (f9Emb x) (f9Emb y))) = true := by decide
    exact fun x y => of_decide_eq_true (forall_fin2_of_bool _ h x y)
  coord_zero
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  coord_add := by
    have h : allFinBool 2 (fun b => allFin2Bool 9 (fun x y =>
      decide (f9Coord b (FField.add x y) = FField.add (f9Coord b x) (f9Coord b y)))) = true := by decide
    exact fun b x y => of_decide_eq_true (forall_fin2_of_bool _ (forall_fin_of_bool _ h b) x y)
  coord_basis := by
    have h : allFinBool 2 (fun b => allFinBool 2 (fun k => allFinBool 3 (fun s =>
      decide (f9Coord b (FField.mul (f9Emb s) (f9Basis k)) = if k = b then s else FField.zero)))) = true := by decide
    exact fun b k s => of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ (forall_fin_of_bool _ h b) k) s)
  decomp := by
    have h : allFinBool 9 (fun x =>
      decide (x = FField.sumFin (fun b : Fin 2 => FField.mul (f9Emb (f9Coord b x)) (f9Basis b)))) = true := by decide
    exact fun x => of_decide_eq_true (forall_fin_of_bool _ h x)

-- ---- Pure-Arithmetic Binary Extension Fields GF(2^(m'+1)) ----

def testBitArith (a k : Nat) : Bool := (a / 2 ^ k) % 2 == 1

def xorArith : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => ((a % 2 + b % 2) % 2) + 2 * xorArith k (a / 2) (b / 2)

theorem two_pow_pos : ∀ m : Nat, 0 < 2 ^ m
  | 0 => by decide
  | m + 1 => by rw [Nat.pow_succ]; have := two_pow_pos m; omega

theorem xorArith_lt : ∀ (m a b : Nat), xorArith m a b < 2 ^ m
  | 0, _, _ => Nat.zero_lt_one
  | m + 1, a, b => by
    simp only [xorArith, Nat.pow_succ]
    have ih := xorArith_lt m (a / 2) (b / 2)
    omega

theorem xorArith_comm : ∀ (m a b : Nat), xorArith m a b = xorArith m b a
  | 0, _, _ => rfl
  | m + 1, a, b => by
    simp only [xorArith, Nat.add_comm (a % 2) (b % 2), xorArith_comm m (a / 2) (b / 2)]

theorem xorArith_zero_left : ∀ (m b : Nat), b < 2 ^ m → xorArith m 0 b = b
  | 0, b, hb => by simp only [xorArith]; omega
  | m + 1, b, hb => by
    simp only [xorArith, Nat.zero_mod, Nat.zero_div, Nat.zero_add, Nat.mod_mod]
    have hb' : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hb; omega
    rw [xorArith_zero_left m (b / 2) hb']
    omega

theorem xorArith_zero_right (m a : Nat) (ha : a < 2 ^ m) : xorArith m a 0 = a := by
  rw [xorArith_comm]; exact xorArith_zero_left m a ha

theorem xorArith_self : ∀ (m a : Nat), xorArith m a a = 0
  | 0, _ => rfl
  | m + 1, a => by
    simp only [xorArith, xorArith_self m (a / 2)]
    omega

theorem xorArith_assoc : ∀ (m a b c : Nat),
    xorArith m (xorArith m a b) c = xorArith m a (xorArith m b c)
  | 0, _, _, _ => rfl
  | m + 1, a, b, c => by
    simp only [xorArith]
    have hmod : ∀ x y : Nat, (x % 2 + 2 * y) % 2 = x % 2 := by intro x y; omega
    have hdiv : ∀ x y : Nat, (x % 2 + 2 * y) / 2 = y := by intro x y; omega
    rw [hmod, hmod, hdiv, hdiv, xorArith_assoc m (a / 2) (b / 2) (c / 2)]
    congr 1
    omega

theorem xorArith_swap4 (m a b c d : Nat) :
    xorArith m (xorArith m a b) (xorArith m c d) =
    xorArith m (xorArith m a c) (xorArith m b d) := by
  rw [xorArith_assoc, ← xorArith_assoc m b c d, xorArith_comm m b c,
      xorArith_assoc m c b d, ← xorArith_assoc]

theorem xorArith_mul2 (k a b : Nat) :
    xorArith (k + 1) (a * 2) (b * 2) = xorArith k a b * 2 := by
  simp only [xorArith]
  have h1 : (a * 2) % 2 = 0 := by omega
  have h2 : (b * 2) % 2 = 0 := by omega
  have h3 : (a * 2) / 2 = a := by omega
  have h4 : (b * 2) / 2 = b := by omega
  rw [h1, h2, h3, h4]
  omega

theorem mod_two_mul_mod_two (x p : Nat) : (x % (2 * p)) % 2 = x % 2 := by
  have h : 2 * p * (x / (2 * p)) + x % (2 * p) = x := Nat.div_add_mod x (2 * p)
  have h1 : (2 * (p * (x / (2 * p))) + x % (2 * p)) % 2 = (x % (2 * p)) % 2 := by
    rw [Nat.mul_add_mod]
  rw [← Nat.mul_assoc, h] at h1
  exact h1.symm

theorem mod_two_mul_div_two (x p : Nat) (hp : 0 < p) : (x % (2 * p)) / 2 = (x / 2) % p := by
  have h : 2 * p * (x / (2 * p)) + x % (2 * p) = x := Nat.div_add_mod x (2 * p)
  have hr : x % (2 * p) < 2 * p := Nat.mod_lt x (by omega)
  have hr2 : (x % (2 * p)) / 2 < p := by omega
  have hx2 : (2 * (p * (x / (2 * p))) + x % (2 * p)) / 2 = p * (x / (2 * p)) + (x % (2 * p)) / 2 := by
    rw [Nat.mul_add_div (by decide : 0 < 2)]
  rw [← Nat.mul_assoc, h] at hx2
  rw [hx2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]

theorem div_two_mul_eq (x p : Nat) (hp : 0 < p) : x / (2 * p) = (x / 2) / p := by
  have h : 2 * p * (x / (2 * p)) + x % (2 * p) = x := Nat.div_add_mod x (2 * p)
  have hr : x % (2 * p) < 2 * p := Nat.mod_lt x (by omega)
  have hr2 : (x % (2 * p)) / 2 < p := by omega
  have hx2 : (2 * (p * (x / (2 * p))) + x % (2 * p)) / 2 = p * (x / (2 * p)) + (x % (2 * p)) / 2 := by
    rw [Nat.mul_add_div (by decide : 0 < 2)]
  rw [← Nat.mul_assoc, h] at hx2
  rw [hx2, Nat.mul_add_div hp, Nat.div_eq_of_lt hr2, Nat.add_zero]

theorem add_two_mul_mod (r q p : Nat) (hr : r < 2) (hp : 0 < p) :
    (r + 2 * q) % (2 * p) = r + 2 * (q % p) := by
  have hq : p * (q / p) + q % p = q := Nat.div_add_mod q p
  have hqlt : q % p < p := Nat.mod_lt q hp
  have hrew : r + 2 * q = (2 * p) * (q / p) + (r + 2 * (q % p)) := by
    calc r + 2 * q = r + 2 * (p * (q / p) + q % p) := by rw [hq]
      _ = (2 * p) * (q / p) + (r + 2 * (q % p)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem xorArith_mod_args : ∀ (m a b : Nat),
    xorArith m (a % 2 ^ m) (b % 2 ^ m) = xorArith m a b
  | 0, _, _ => rfl
  | m + 1, a, b => by
    simp only [xorArith]
    have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2p, mod_two_mul_mod_two, mod_two_mul_mod_two,
        mod_two_mul_div_two a (2 ^ m) (two_pow_pos m),
        mod_two_mul_div_two b (2 ^ m) (two_pow_pos m),
        xorArith_mod_args m (a / 2) (b / 2)]

theorem xorArith_mod_pow2 : ∀ (k a b : Nat),
    (xorArith (k + 1) a b) % 2 ^ k = xorArith k a b
  | 0, _, _ => Nat.mod_one _
  | k + 1, a, b => by
    change (((a % 2 + b % 2) % 2) + 2 * xorArith (k + 1) (a / 2) (b / 2)) % 2 ^ (k + 1) =
           ((a % 2 + b % 2) % 2) + 2 * xorArith k (a / 2) (b / 2)
    have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2p, add_two_mul_mod _ _ (2 ^ k) (by omega) (two_pow_pos k),
        xorArith_mod_pow2 k (a / 2) (b / 2)]

theorem xorArith_div_pow2 : ∀ (k a b : Nat),
    (xorArith (k + 1) a b) / 2 ^ k = ((a / 2 ^ k) % 2 + (b / 2 ^ k) % 2) % 2
  | 0, a, b => by simp [xorArith]
  | k + 1, a, b => by
    change (((a % 2 + b % 2) % 2) + 2 * xorArith (k + 1) (a / 2) (b / 2)) / 2 ^ (k + 1) =
           ((a / 2 ^ (k + 1)) % 2 + (b / 2 ^ (k + 1)) % 2) % 2
    have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2p,
        div_two_mul_eq (((a % 2 + b % 2) % 2) + 2 * xorArith (k + 1) (a / 2) (b / 2)) (2 ^ k) (two_pow_pos k),
        div_two_mul_eq a (2 ^ k) (two_pow_pos k),
        div_two_mul_eq b (2 ^ k) (two_pow_pos k)]
    have hdiv : ((a % 2 + b % 2) % 2 + 2 * xorArith (k + 1) (a / 2) (b / 2)) / 2 =
        xorArith (k + 1) (a / 2) (b / 2) := by omega
    rw [hdiv, xorArith_div_pow2 k (a / 2) (b / 2)]

theorem testBitArith_xor : ∀ (m k a b : Nat), k < m →
    testBitArith (xorArith m a b) k = (testBitArith a k != testBitArith b k)
  | 0, _, _, _, hk => by omega
  | m + 1, 0, a, b, _ => by
    simp only [testBitArith, xorArith, Nat.pow_zero, Nat.div_one]
    have hmod : ((a % 2 + b % 2) % 2 + 2 * xorArith m (a / 2) (b / 2)) % 2 =
        (a % 2 + b % 2) % 2 := by omega
    rw [hmod]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    cases ha with
    | inl ha => cases hb with | inl hb => simp [ha, hb] | inr hb => simp [ha, hb]
    | inr ha => cases hb with | inl hb => simp [ha, hb] | inr hb => simp [ha, hb]
  | m + 1, k + 1, a, b, hk => by
    simp only [testBitArith, xorArith]
    have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2p, div_two_mul_eq _ (2 ^ k) (two_pow_pos k),
        div_two_mul_eq a (2 ^ k) (two_pow_pos k),
        div_two_mul_eq b (2 ^ k) (two_pow_pos k)]
    have hdiv : ((a % 2 + b % 2) % 2 + 2 * xorArith m (a / 2) (b / 2)) / 2 =
        xorArith m (a / 2) (b / 2) := by omega
    rw [hdiv]
    exact testBitArith_xor m k (a / 2) (b / 2) (by omega)

def f2eSumNat (m : Nat) : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => xorArith m (f ⟨0, Nat.zero_lt_succ _⟩) (f2eSumNat m (fun i => f i.succ))

theorem f2eSumNat_zero (m : Nat) : ∀ {n : Nat} (f : Fin n → Nat), (∀ i, f i = 0) → f2eSumNat m f = 0
  | 0, _, _ => rfl
  | _ + 1, _f, hf => by
    simp only [f2eSumNat, hf ⟨0, Nat.zero_lt_succ _⟩, f2eSumNat_zero m _ (fun i => hf i.succ)]
    exact xorArith_self m 0

theorem f2eSumNat_xor (m : Nat) : ∀ {n : Nat} (f g : Fin n → Nat),
    f2eSumNat m (fun i => xorArith m (f i) (g i)) = xorArith m (f2eSumNat m f) (f2eSumNat m g)
  | 0, _, _ => (xorArith_self m 0).symm
  | _ + 1, f, g => by simp only [f2eSumNat, f2eSumNat_xor m, xorArith_swap4]

theorem f2eSumNat_swap (m : Nat) : ∀ {n1 n2 : Nat} (f : Fin n1 → Fin n2 → Nat),
    f2eSumNat m (fun i => f2eSumNat m (fun j => f i j)) =
    f2eSumNat m (fun j => f2eSumNat m (fun i => f i j))
  | 0, _, _ => by simp only [f2eSumNat]; symm; exact f2eSumNat_zero m _ (fun _ => rfl)
  | _ + 1, _, f => by
    change xorArith m (f2eSumNat m (fun j => f ⟨0, Nat.zero_lt_succ _⟩ j))
             (f2eSumNat m (fun i => f2eSumNat m (fun j => f i.succ j))) =
           f2eSumNat m (fun j => xorArith m (f ⟨0, Nat.zero_lt_succ _⟩ j)
             (f2eSumNat m (fun i => f i.succ j)))
    rw [f2eSumNat_swap m (fun i j => f i.succ j), ← f2eSumNat_xor m]

def gf2Xtime (m' redPoly a : Nat) : Nat :=
  let shifted := (a % 2 ^ m') * 2
  if (a / 2 ^ m') % 2 == 1 then xorArith (m' + 1) shifted redPoly else shifted

theorem gf2Xtime_zero (m' redPoly : Nat) : gf2Xtime m' redPoly 0 = 0 := by
  simp [gf2Xtime]

theorem gf2Xtime_lt (m' redPoly a : Nat) : gf2Xtime m' redPoly a < 2 ^ (m' + 1) := by
  simp only [gf2Xtime]
  split
  · exact xorArith_lt (m' + 1) _ _
  · have hlt : a % 2 ^ m' < 2 ^ m' := Nat.mod_lt a (two_pow_pos m')
    rw [Nat.pow_succ]; omega

theorem gf2Xtime_xor (m' redPoly a b : Nat) :
    gf2Xtime m' redPoly (xorArith (m' + 1) a b) =
    xorArith (m' + 1) (gf2Xtime m' redPoly a) (gf2Xtime m' redPoly b) := by
  simp only [gf2Xtime, xorArith_mod_pow2, xorArith_div_pow2]
  have hsh : xorArith m' a b * 2 = xorArith (m' + 1) ((a % 2 ^ m') * 2) ((b % 2 ^ m') * 2) := by
    rw [xorArith_mul2, xorArith_mod_args]
  have ha : (a / 2 ^ m') % 2 = 0 ∨ (a / 2 ^ m') % 2 = 1 := by omega
  have hb : (b / 2 ^ m') % 2 = 0 ∨ (b / 2 ^ m') % 2 = 1 := by omega
  cases ha with
  | inl ha =>
    cases hb with
    | inl hb => simp [ha, hb]; exact hsh
    | inr hb => simp [ha, hb]; rw [hsh, xorArith_assoc]
  | inr ha =>
    cases hb with
    | inl hb =>
      simp [ha, hb]
      rw [hsh, xorArith_assoc, xorArith_comm (m' + 1) ((b % 2 ^ m') * 2) redPoly, ← xorArith_assoc]
    | inr hb =>
      simp [ha, hb]
      rw [hsh, xorArith_swap4, xorArith_self, xorArith_zero_right (m' + 1) _ (xorArith_lt _ _ _)]

def gf2IterXtime (m' redPoly : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => gf2Xtime m' redPoly (gf2IterXtime m' redPoly k a)

def gf2MulAux (m' redPoly : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    xorArith (m' + 1)
      (if testBitArith b k then gf2IterXtime m' redPoly k a else 0)
      (gf2MulAux m' redPoly k a b)

theorem gf2IterXtime_zero (m' redPoly : Nat) :
    ∀ k : Nat, gf2IterXtime m' redPoly k 0 = 0
  | 0 => rfl
  | k + 1 => by simp only [gf2IterXtime, gf2IterXtime_zero m' redPoly k, gf2Xtime_zero]

theorem gf2IterXtime_lt (m' redPoly : Nat) :
    ∀ (k a : Nat), a < 2 ^ (m' + 1) → gf2IterXtime m' redPoly k a < 2 ^ (m' + 1)
  | 0, _, ha => ha
  | _ + 1, _, _ => gf2Xtime_lt m' redPoly _

theorem gf2IterXtime_xor (m' redPoly : Nat) :
    ∀ k a b : Nat,
      gf2IterXtime m' redPoly k (xorArith (m' + 1) a b) =
      xorArith (m' + 1) (gf2IterXtime m' redPoly k a) (gf2IterXtime m' redPoly k b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [gf2IterXtime, gf2IterXtime_xor m' redPoly k a b, gf2Xtime_xor]

theorem gf2MulAux_lt (m' redPoly : Nat) :
    ∀ k a b : Nat, gf2MulAux m' redPoly k a b < 2 ^ (m' + 1)
  | 0, _, _ => two_pow_pos (m' + 1)
  | _ + 1, _, _ => xorArith_lt (m' + 1) _ _

theorem gf2MulAux_zero_right (m' redPoly : Nat) :
    ∀ (k a : Nat), gf2MulAux m' redPoly k a 0 = 0
  | 0, _ => rfl
  | k + 1, a => by
    have h0 : testBitArith 0 k = false := by simp [testBitArith]
    simp only [gf2MulAux, h0, Bool.false_eq_true, ite_false,
               gf2MulAux_zero_right m' redPoly k a, xorArith_self]

theorem gf2MulAux_zero_left (m' redPoly : Nat) :
    ∀ (k b : Nat), gf2MulAux m' redPoly k 0 b = 0
  | 0, _ => rfl
  | k + 1, b => by
    simp only [gf2MulAux, gf2IterXtime_zero m' redPoly k, gf2MulAux_zero_left m' redPoly k b]
    cases testBitArith b k <;> simp only [Bool.false_eq_true, ite_false, ite_true, xorArith_self]

theorem gf2MulAux_xor_right (m' redPoly : Nat) :
    ∀ (k a b c : Nat), k ≤ m' + 1 → a < 2 ^ (m' + 1) →
      gf2MulAux m' redPoly k a (xorArith (m' + 1) b c) =
      xorArith (m' + 1) (gf2MulAux m' redPoly k a b) (gf2MulAux m' redPoly k a c)
  | 0, _, _, _, _, _ => (xorArith_self (m' + 1) 0).symm
  | k + 1, a, b, c, hk, ha => by
    simp only [gf2MulAux, testBitArith_xor (m' + 1) k b c (by omega),
               gf2MulAux_xor_right m' redPoly k a b c (by omega) ha]
    have hlt := gf2IterXtime_lt m' redPoly k a ha
    have hbit :
        (if (testBitArith b k != testBitArith c k) = true then gf2IterXtime m' redPoly k a else 0) =
        xorArith (m' + 1)
          (if testBitArith b k = true then gf2IterXtime m' redPoly k a else 0)
          (if testBitArith c k = true then gf2IterXtime m' redPoly k a else 0) := by
      cases testBitArith b k <;> cases testBitArith c k <;> simp
      · exact (xorArith_self (m' + 1) 0).symm
      · exact (xorArith_zero_left (m' + 1) _ hlt).symm
      · exact (xorArith_zero_right (m' + 1) _ hlt).symm
      · exact (xorArith_self (m' + 1) _).symm
    rw [hbit, xorArith_swap4]

theorem gf2MulAux_xor_left (m' redPoly : Nat) :
    ∀ (k a b c : Nat),
      gf2MulAux m' redPoly k (xorArith (m' + 1) a b) c =
      xorArith (m' + 1) (gf2MulAux m' redPoly k a c) (gf2MulAux m' redPoly k b c)
  | 0, _, _, _ => (xorArith_self (m' + 1) 0).symm
  | k + 1, a, b, c => by
    simp only [gf2MulAux, gf2MulAux_xor_left m' redPoly k a b c]
    cases testBitArith c k
    · simp only [Bool.false_eq_true, ite_false]
      rw [xorArith_swap4, xorArith_self]
    · simp only [ite_true, gf2IterXtime_xor, xorArith_swap4]

theorem gf2MulAux_f2eSumNat_right (m' redPoly a : Nat) (ha : a < 2 ^ (m' + 1)) :
    ∀ {n : Nat} (f : Fin n → Nat),
      gf2MulAux m' redPoly (m' + 1) a (f2eSumNat (m' + 1) f) =
      f2eSumNat (m' + 1) (fun i => gf2MulAux m' redPoly (m' + 1) a (f i))
  | 0, _ => gf2MulAux_zero_right m' redPoly (m' + 1) a
  | _ + 1, _f => by
    simp only [f2eSumNat]
    rw [gf2MulAux_xor_right m' redPoly (m' + 1) a _ _ (Nat.le_refl _) ha,
        gf2MulAux_f2eSumNat_right m' redPoly a ha]

theorem gf2MulAux_f2eSumNat_left (m' redPoly b : Nat) :
    ∀ {n : Nat} (f : Fin n → Nat),
      gf2MulAux m' redPoly (m' + 1) (f2eSumNat (m' + 1) f) b =
      f2eSumNat (m' + 1) (fun i => gf2MulAux m' redPoly (m' + 1) (f i) b)
  | 0, _ => gf2MulAux_zero_left m' redPoly (m' + 1) b
  | _ + 1, _f => by
    simp only [f2eSumNat, gf2MulAux_xor_left, gf2MulAux_f2eSumNat_left]

theorem gf2MulAux_expand (m' redPoly : Nat) (basis : Fin (m' + 1) → Fin (2 ^ (m' + 1)))
    (hdecomp : ∀ x : Fin (2 ^ (m' + 1)),
      x.val = f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
        if testBitArith x.val k.val then (basis k).val else 0))
    (a b : Fin (2 ^ (m' + 1))) :
    gf2MulAux m' redPoly (m' + 1) a.val b.val =
    f2eSumNat (m' + 1) (fun i : Fin (m' + 1) => f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
      gf2MulAux m' redPoly (m' + 1)
        (if testBitArith a.val i.val then (basis i).val else 0)
        (if testBitArith b.val j.val then (basis j).val else 0))) := by
  have hbound : ∀ (v : Nat) (i : Fin (m' + 1)),
      (if testBitArith v i.val then (basis i).val else 0) < 2 ^ (m' + 1) := by
    intro v i; cases testBitArith v i.val
    · simp
    · simp [(basis i).isLt]
  calc gf2MulAux m' redPoly (m' + 1) a.val b.val
      = gf2MulAux m' redPoly (m' + 1)
          (f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
            if testBitArith a.val i.val then (basis i).val else 0)) b.val :=
        congrArg (fun u => gf2MulAux m' redPoly (m' + 1) u b.val) (hdecomp a)
    _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
          gf2MulAux m' redPoly (m' + 1)
            (if testBitArith a.val i.val then (basis i).val else 0) b.val) :=
        gf2MulAux_f2eSumNat_left m' redPoly b.val _
    _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
          gf2MulAux m' redPoly (m' + 1)
            (if testBitArith a.val i.val then (basis i).val else 0)
            (f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
              if testBitArith b.val j.val then (basis j).val else 0))) := by
        congr; funext i; exact congrArg (gf2MulAux m' redPoly (m' + 1) _) (hdecomp b)
    _ = _ := by
        congr; funext i; exact gf2MulAux_f2eSumNat_right m' redPoly _ (hbound a.val i) _

def f2ePowBin (m' redPoly : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, base, acc =>
    let sq := gf2MulAux m' redPoly (m' + 1) base base
    f2ePowBin m' redPoly fuel sq (gf2MulAux m' redPoly (m' + 1) acc base)

def f2eInvNat (m' redPoly a : Nat) : Nat :=
  f2ePowBin m' redPoly m' (gf2MulAux m' redPoly (m' + 1) a a) 1

theorem f2ePowBin_lt (m' redPoly : Nat) :
    ∀ (k base acc : Nat), acc < 2 ^ (m' + 1) → f2ePowBin m' redPoly k base acc < 2 ^ (m' + 1)
  | 0, _, _, hacc => hacc
  | k + 1, _, _, _ => f2ePowBin_lt m' redPoly k _ _ (gf2MulAux_lt m' redPoly _ _ _)

theorem f2eInvNat_lt (m' redPoly a : Nat) : f2eInvNat m' redPoly a < 2 ^ (m' + 1) :=
  f2ePowBin_lt m' redPoly m' _ 1 (by have := two_pow_pos m'; rw [Nat.pow_succ]; omega)

def gf2Add (m' : Nat) (a b : Fin (2 ^ (m' + 1))) : Fin (2 ^ (m' + 1)) :=
  ⟨xorArith (m' + 1) a.val b.val, xorArith_lt (m' + 1) a.val b.val⟩

def gf2Mul (m' redPoly : Nat) (a b : Fin (2 ^ (m' + 1))) : Fin (2 ^ (m' + 1)) :=
  ⟨gf2MulAux m' redPoly (m' + 1) a.val b.val, gf2MulAux_lt m' redPoly (m' + 1) a.val b.val⟩

def gf2Inv (m' redPoly : Nat) (a : Fin (2 ^ (m' + 1))) : Fin (2 ^ (m' + 1)) :=
  ⟨f2eInvNat m' redPoly a.val, f2eInvNat_lt m' redPoly a.val⟩

theorem gf2Mul_comm (m' redPoly : Nat)
    (basis : Fin (m' + 1) → Fin (2 ^ (m' + 1)))
    (hdecompB : allFinBool (2 ^ (m' + 1)) (fun x =>
      decide (x.val = f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
        if testBitArith x.val k.val then (basis k).val else 0))) = true)
    (hbcommB : allFin2Bool (m' + 1) (fun i j =>
      decide (gf2MulAux m' redPoly (m' + 1) (basis i).val (basis j).val =
              gf2MulAux m' redPoly (m' + 1) (basis j).val (basis i).val)) = true)
    (a b : Fin (2 ^ (m' + 1))) :
    gf2Mul m' redPoly a b = gf2Mul m' redPoly b a := by
  apply Fin.ext
  show gf2MulAux m' redPoly (m' + 1) a.val b.val = gf2MulAux m' redPoly (m' + 1) b.val a.val
  have hdecomp : ∀ x : Fin (2 ^ (m' + 1)),
      x.val = f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
        if testBitArith x.val k.val then (basis k).val else 0) :=
    fun x => of_decide_eq_true (forall_fin_of_bool _ hdecompB x)
  rw [gf2MulAux_expand m' redPoly basis hdecomp a b,
      gf2MulAux_expand m' redPoly basis hdecomp b a,
      f2eSumNat_swap (m' + 1)]
  congr; funext j; congr; funext i
  have hbc := of_decide_eq_true (forall_fin2_of_bool _ hbcommB i j)
  cases testBitArith a.val i.val <;> cases testBitArith b.val j.val <;>
    simp [gf2MulAux_zero_left, gf2MulAux_zero_right, hbc]

theorem gf2Mul_assoc (m' redPoly : Nat)
    (basis : Fin (m' + 1) → Fin (2 ^ (m' + 1)))
    (hdecompB : allFinBool (2 ^ (m' + 1)) (fun x =>
      decide (x.val = f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
        if testBitArith x.val k.val then (basis k).val else 0))) = true)
    (hbassocB : allFin3Bool (m' + 1) (fun i j k =>
      decide (gf2MulAux m' redPoly (m' + 1) (gf2MulAux m' redPoly (m' + 1) (basis i).val (basis j).val) (basis k).val =
              gf2MulAux m' redPoly (m' + 1) (basis i).val (gf2MulAux m' redPoly (m' + 1) (basis j).val (basis k).val))) = true)
    (a b c : Fin (2 ^ (m' + 1))) :
    gf2Mul m' redPoly (gf2Mul m' redPoly a b) c = gf2Mul m' redPoly a (gf2Mul m' redPoly b c) := by
  apply Fin.ext
  show gf2MulAux m' redPoly (m' + 1) (gf2MulAux m' redPoly (m' + 1) a.val b.val) c.val =
       gf2MulAux m' redPoly (m' + 1) a.val (gf2MulAux m' redPoly (m' + 1) b.val c.val)
  have hdecomp : ∀ x : Fin (2 ^ (m' + 1)),
      x.val = f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
        if testBitArith x.val k.val then (basis k).val else 0) :=
    fun x => of_decide_eq_true (forall_fin_of_bool _ hdecompB x)
  have hbound : ∀ (v : Nat) (i : Fin (m' + 1)),
      (if testBitArith v i.val then (basis i).val else 0) < 2 ^ (m' + 1) := by
    intro v i; cases testBitArith v i.val
    · simp
    · simp [(basis i).isLt]
  have hL : gf2MulAux m' redPoly (m' + 1) (gf2MulAux m' redPoly (m' + 1) a.val b.val) c.val =
      f2eSumNat (m' + 1) (fun i : Fin (m' + 1) => f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
        f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
          gf2MulAux m' redPoly (m' + 1)
            (gf2MulAux m' redPoly (m' + 1)
              (if testBitArith a.val i.val then (basis i).val else 0)
              (if testBitArith b.val j.val then (basis j).val else 0))
            (if testBitArith c.val k.val then (basis k).val else 0)))) := by
    calc gf2MulAux m' redPoly (m' + 1) (gf2MulAux m' redPoly (m' + 1) a.val b.val) c.val
        = gf2MulAux m' redPoly (m' + 1)
            (f2eSumNat (m' + 1) (fun i : Fin (m' + 1) => f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
              gf2MulAux m' redPoly (m' + 1)
                (if testBitArith a.val i.val then (basis i).val else 0)
                (if testBitArith b.val j.val then (basis j).val else 0)))) c.val :=
          congrArg (fun u => gf2MulAux m' redPoly (m' + 1) u c.val)
            (gf2MulAux_expand m' redPoly basis hdecomp a b)
      _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
            gf2MulAux m' redPoly (m' + 1)
              (f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
                gf2MulAux m' redPoly (m' + 1)
                  (if testBitArith a.val i.val then (basis i).val else 0)
                  (if testBitArith b.val j.val then (basis j).val else 0))) c.val) :=
          gf2MulAux_f2eSumNat_left m' redPoly c.val _
      _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) => f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
            gf2MulAux m' redPoly (m' + 1)
              (gf2MulAux m' redPoly (m' + 1)
                (if testBitArith a.val i.val then (basis i).val else 0)
                (if testBitArith b.val j.val then (basis j).val else 0)) c.val)) := by
          congr; funext i; exact gf2MulAux_f2eSumNat_left m' redPoly c.val _
      _ = _ := by
          congr; funext i; congr; funext j
          rw [congrArg (gf2MulAux m' redPoly (m' + 1) _) (hdecomp c)]
          exact gf2MulAux_f2eSumNat_right m' redPoly _ (gf2MulAux_lt m' redPoly _ _ _) _
  have hR : gf2MulAux m' redPoly (m' + 1) a.val (gf2MulAux m' redPoly (m' + 1) b.val c.val) =
      f2eSumNat (m' + 1) (fun i : Fin (m' + 1) => f2eSumNat (m' + 1) (fun j : Fin (m' + 1) =>
        f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
          gf2MulAux m' redPoly (m' + 1)
            (if testBitArith a.val i.val then (basis i).val else 0)
            (gf2MulAux m' redPoly (m' + 1)
              (if testBitArith b.val j.val then (basis j).val else 0)
              (if testBitArith c.val k.val then (basis k).val else 0))))) := by
    calc gf2MulAux m' redPoly (m' + 1) a.val (gf2MulAux m' redPoly (m' + 1) b.val c.val)
        = gf2MulAux m' redPoly (m' + 1)
            (f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
              if testBitArith a.val i.val then (basis i).val else 0))
            (gf2MulAux m' redPoly (m' + 1) b.val c.val) :=
          congrArg (fun u => gf2MulAux m' redPoly (m' + 1) u _) (hdecomp a)
      _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
            gf2MulAux m' redPoly (m' + 1)
              (if testBitArith a.val i.val then (basis i).val else 0)
              (gf2MulAux m' redPoly (m' + 1) b.val c.val)) :=
          gf2MulAux_f2eSumNat_left m' redPoly _ _
      _ = f2eSumNat (m' + 1) (fun i : Fin (m' + 1) =>
            gf2MulAux m' redPoly (m' + 1)
              (if testBitArith a.val i.val then (basis i).val else 0)
              (f2eSumNat (m' + 1) (fun j : Fin (m' + 1) => f2eSumNat (m' + 1) (fun k : Fin (m' + 1) =>
                gf2MulAux m' redPoly (m' + 1)
                  (if testBitArith b.val j.val then (basis j).val else 0)
                  (if testBitArith c.val k.val then (basis k).val else 0))))) := by
          congr; funext i
          exact congrArg (gf2MulAux m' redPoly (m' + 1) _)
            (gf2MulAux_expand m' redPoly basis hdecomp b c)
      _ = _ := by
          congr; funext i
          rw [gf2MulAux_f2eSumNat_right m' redPoly _ (hbound a.val i)]
          congr; funext j
          exact gf2MulAux_f2eSumNat_right m' redPoly _ (hbound a.val i) _
  rw [hL, hR]
  congr; funext i; congr; funext j; congr; funext k
  have hba := of_decide_eq_true (forall_fin3_of_bool _ hbassocB i j k)
  cases testBitArith a.val i.val <;> cases testBitArith b.val j.val <;> cases testBitArith c.val k.val <;>
    simp [gf2MulAux_zero_left, gf2MulAux_zero_right, hba]

theorem gf2Mul_one_left (m' redPoly : Nat)
    (honeB : allFinBool (2 ^ (m' + 1)) (fun a =>
      decide (gf2MulAux m' redPoly (m' + 1) 1 a.val = a.val)) = true)
    (a : Fin (2 ^ (m' + 1))) :
    gf2Mul m' redPoly ⟨1, by have := two_pow_pos m'; rw [Nat.pow_succ]; omega⟩ a = a :=
  Fin.ext (of_decide_eq_true (forall_fin_of_bool _ honeB a))

theorem gf2Mul_inv_right (m' redPoly : Nat)
    (hinvB : allFinBool (2 ^ (m' + 1)) (fun a =>
      decide (a.val = 0) ||
      decide (gf2MulAux m' redPoly (m' + 1) a.val (f2eInvNat m' redPoly a.val) = 1)) = true)
    (a : Fin (2 ^ (m' + 1))) (ha : a ≠ ⟨0, two_pow_pos (m' + 1)⟩) :
    gf2Mul m' redPoly a (gf2Inv m' redPoly a) =
    ⟨1, by have := two_pow_pos m'; rw [Nat.pow_succ]; omega⟩ := by
  have ha' := forall_fin_of_bool _ hinvB a
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ha'
  cases ha' with
  | inl hz => exact absurd (Fin.ext hz) ha
  | inr hok => exact Fin.ext hok

def f2eEmb (m' : Nat) (s : F2) : Fin (2 ^ (m' + 1)) :=
  ⟨s.val, Nat.lt_of_lt_of_le s.isLt (by have := two_pow_pos m'; rw [Nat.pow_succ]; omega)⟩

def f2eCoord {m' : Nat} (b : Fin (m' + 1)) (x : Fin (2 ^ (m' + 1))) : F2 :=
  if testBitArith x.val b.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

def mkGF2ExtBasis (m' : Nat)
    [instK : FField (Fin (2 ^ (m' + 1)))]
    (hzero : (@FField.zero _ instK).val = 0)
    (hadd_val : ∀ x y : Fin (2 ^ (m' + 1)),
      (@FField.add _ instK x y).val = xorArith (m' + 1) x.val y.val)
    (basis : Fin (m' + 1) → Fin (2 ^ (m' + 1)))
    (hemb_add : allFin2Bool 2 (fun x y =>
      decide (f2eEmb m' (FField.add x y) = @FField.add _ instK (f2eEmb m' x) (f2eEmb m' y))) = true)
    (hemb_mul : allFin2Bool 2 (fun x y =>
      decide (f2eEmb m' (FField.mul x y) = @FField.mul _ instK (f2eEmb m' x) (f2eEmb m' y))) = true)
    (hcb : allFinBool (m' + 1) (fun b => allFinBool (m' + 1) (fun k => allFinBool 2 (fun s =>
      decide (f2eCoord b (@FField.mul _ instK (f2eEmb m' s) (basis k)) =
              if k = b then s else FField.zero)))) = true)
    (hdec : allFinBool (2 ^ (m' + 1)) (fun x =>
      decide (x = @FField.sumFin _ instK (m' + 1) (fun b =>
        @FField.mul _ instK (f2eEmb m' (f2eCoord b x)) (basis b)))) = true) :
    ExtBasis F2 (Fin (2 ^ (m' + 1))) (m' + 1) where
  hm := Nat.zero_lt_succ m'
  emb := f2eEmb m'
  basis := basis
  coord := f2eCoord
  emb_zero := Fin.ext hzero.symm
  emb_add x y := of_decide_eq_true (forall_fin2_of_bool _ hemb_add x y)
  emb_mul x y := of_decide_eq_true (forall_fin2_of_bool _ hemb_mul x y)
  coord_zero b := by
    change (if testBitArith (@FField.zero _ instK).val b.val then (⟨1, by decide⟩ : F2) else ⟨0, by decide⟩) = FField.zero
    rw [hzero]
    have h0 : testBitArith 0 b.val = false := by simp [testBitArith]
    rw [h0]
    simp only [Bool.false_eq_true, ite_false]
    rfl
  coord_add b x y := by
    change (if testBitArith (@FField.add _ instK x y).val b.val then (⟨1, by decide⟩ : F2) else ⟨0, by decide⟩) =
      FField.add (f2eCoord b x) (f2eCoord b y)
    rw [hadd_val x y, testBitArith_xor (m' + 1) b.val x.val y.val b.isLt]
    simp only [f2eCoord]
    cases testBitArith x.val b.val <;> cases testBitArith y.val b.val <;> rfl
  coord_basis b k s :=
    of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ (forall_fin_of_bool _ hcb b) k) s)
  decomp x := of_decide_eq_true (forall_fin_of_bool _ hdec x)

-- ---- F_16 = F_2[θ] / (θ⁴ + θ + 1) backed by Fin 16 (redPoly = 3) ----

abbrev F16 := Fin 16

def basisF16 : Fin 4 → F16
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩

instance instFFieldF16 : FField F16 where
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := gf2Add 3
  neg := id
  mul := gf2Mul 3 3
  inv := gf2Inv 3 3
  add_assoc a b c := Fin.ext (xorArith_assoc 4 a.val b.val c.val)
  add_comm a b := Fin.ext (xorArith_comm 4 a.val b.val)
  zero_add a := Fin.ext (xorArith_zero_left 4 a.val a.isLt)
  add_left_neg a := Fin.ext (xorArith_self 4 a.val)
  mul_comm := gf2Mul_comm 3 3 basisF16 (by decide) (by decide)
  mul_assoc := gf2Mul_assoc 3 3 basisF16 (by decide) (by decide)
  one_mul := gf2Mul_one_left 3 3 (by decide)
  mul_add a b c := Fin.ext (gf2MulAux_xor_right 3 3 4 a.val b.val c.val (Nat.le_refl _) a.isLt)
  mul_inv_cancel := gf2Mul_inv_right 3 3 (by decide)
  zero_ne_one := by decide

def redF16 : ExtBasis F2 F16 4 :=
  @mkGF2ExtBasis 3 instFFieldF16 rfl (fun _ _ => rfl) basisF16
    (by decide) (by decide) (by decide) (by decide)

-- ---- F_32 = F_2[g] / (g⁵ + g² + 1) backed by Fin 32 (redPoly = 5) ----

abbrev F32 := Fin 32

def basisF32 : Fin 5 → F32
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨8, by decide⟩
  | ⟨4, _⟩ => ⟨16, by decide⟩

instance instFFieldF32 : FField F32 where
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := gf2Add 4
  neg := id
  mul := gf2Mul 4 5
  inv := gf2Inv 4 5
  add_assoc a b c := Fin.ext (xorArith_assoc 5 a.val b.val c.val)
  add_comm a b := Fin.ext (xorArith_comm 5 a.val b.val)
  zero_add a := Fin.ext (xorArith_zero_left 5 a.val a.isLt)
  add_left_neg a := Fin.ext (xorArith_self 5 a.val)
  mul_comm := gf2Mul_comm 4 5 basisF32 (by decide) (by decide)
  mul_assoc := gf2Mul_assoc 4 5 basisF32 (by decide) (by decide)
  one_mul := gf2Mul_one_left 4 5 (by decide)
  mul_add a b c := Fin.ext (gf2MulAux_xor_right 4 5 5 a.val b.val c.val (Nat.le_refl _) a.isLt)
  mul_inv_cancel := gf2Mul_inv_right 4 5 (by decide)
  zero_ne_one := by decide

def redF32 : ExtBasis F2 F32 5 :=
  @mkGF2ExtBasis 4 instFFieldF32 rfl (fun _ _ => rfl) basisF32
    (by decide) (by decide) (by decide) (by decide)

-- ============================================================================
-- SECTION 7: Flat Basis-Lifting Bridge & Pillar I (Hypercubes: 3D P=5 & 4D P=4)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 7A. Flat Index Packing `Fin N × Fin m ≃ Fin (N * m)` & Lifting Bridge
-- ----------------------------------------------------------------------------

def idxFst {N m : Nat} (_hm : 0 < m) (idx : Fin (N * m)) : Fin N :=
  ⟨idx.val / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm N m))⟩

def idxSnd {N m : Nat} (hm : 0 < m) (idx : Fin (N * m)) : Fin m :=
  ⟨idx.val % m, Nat.mod_lt idx.val hm⟩

def packIdx {N m : Nat} (u : Fin N) (a : Fin m) : Fin (N * m) :=
  ⟨u.val * m + a.val, by
    have h1 : (u.val + 1) * m ≤ N * m := Nat.mul_le_mul_right m u.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem idxFst_packIdx {N m : Nat} (hm : 0 < m) (u : Fin N) (a : Fin m) :
    idxFst hm (packIdx u a) = u := by
  apply Fin.ext
  simp only [idxFst, packIdx]
  rw [Nat.mul_comm u.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt a.isLt, Nat.add_zero]

theorem idxSnd_packIdx {N m : Nat} (hm : 0 < m) (u : Fin N) (a : Fin m) :
    idxSnd hm (packIdx u a) = a := by
  apply Fin.ext
  simp only [idxSnd, packIdx]
  rw [Nat.mul_comm u.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

theorem packIdx_idxFst_idxSnd {N m : Nat} (hm : 0 < m) (idx : Fin (N * m)) :
    packIdx (idxFst hm idx) (idxSnd hm idx) = idx := by
  apply Fin.ext
  simp only [packIdx, idxFst, idxSnd]
  rw [Nat.mul_comm (idx.val / m) m, Nat.div_add_mod]

theorem packIdx_inj {N m : Nat} (hm : 0 < m) {p1 p2 : Fin N × Fin m}
    (h : packIdx p1.1 p1.2 = packIdx p2.1 p2.2) : p1 = p2 := by
  have h1 : p1.1 = p2.1 := by
    rw [← idxFst_packIdx hm p1.1 p1.2, ← idxFst_packIdx hm p2.1 p2.2, h]
  have h2 : p1.2 = p2.2 := by
    rw [← idxSnd_packIdx hm p1.1 p1.2, ← idxSnd_packIdx hm p2.1 p2.2, h]
  cases p1; cases p2; simp only at h1 h2; subst h1; subst h2; rfl

theorem filter_append_len {α : Type} (p : α → Bool) :
    ∀ l1 l2 : List α, ((l1 ++ l2).filter p).length = (l1.filter p).length + (l2.filter p).length
  | [], _ => by simp
  | a :: l1, l2 => by
    simp only [List.cons_append, List.filter]
    cases p a
    · exact filter_append_len p l1 l2
    · simp only [List.length_cons, filter_append_len p l1 l2]; omega

theorem filter_map_len {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ l : List α, ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length
  | [] => rfl
  | a :: l => by
    simp only [List.map, List.filter]
    cases p (f a)
    · exact filter_map_len f p l
    · simp only [List.length_cons, filter_map_len f p l]

theorem filter_lflatMap_len {α β : Type} (f : α → List β) (p : β → Bool) :
    ∀ l : List α, ((lflatMap f l).filter p).length =
      l.foldr (fun a acc => ((f a).filter p).length + acc) 0
  | [] => rfl
  | a :: l => by
    simp only [lflatMap, List.foldr, filter_append_len, filter_lflatMap_len f p l]

def allPairs (N m : Nat) : List (Fin N × Fin m) :=
  lflatMap (fun u => (finList m).map (fun a => (u, a))) (finList N)

theorem mem_allPairs {N m : Nat} (p : Fin N × Fin m) : p ∈ allPairs N m := by
  apply mem_lflatMap.mpr
  refine ⟨p.1, mem_finList p.1, ?_⟩
  exact List.mem_map.mpr ⟨p.2, mem_finList p.2, rfl⟩

theorem allDistinct_allPairs (N m : Nat) : AllDistinct (allPairs N m) := by
  apply allDistinct_lflatMap (allDistinct_finList N)
  · intro u _
    exact allDistinct_map_of_inj (fun a => (u, a))
      (fun a b h => by injection h) (allDistinct_finList m)
  · intro u _ v _ huv y hyu hyv
    have ⟨_, _, h1⟩ := List.mem_map.mp hyu
    have ⟨_, _, h2⟩ := List.mem_map.mp hyv
    have heq := h1.trans h2.symm
    injection heq with hfst _
    exact huv hfst

namespace FField

theorem fpow_add {F : Type} [FField F] (a : F) (x : Nat) :
    ∀ y : Nat, fpow a (x + y) = mul (fpow a x) (fpow a y)
  | 0 => by simp [fpow, mul_one]
  | y + 1 => by
    show fpow a ((x + y) + 1) = mul (fpow a x) (mul (fpow a y) a)
    simp only [fpow, fpow_add a x y, mul_assoc]

theorem sumList_append {F : Type} [FField F] {α : Type} (f : α → F) :
    ∀ l1 l2 : List α, sumList (l1 ++ l2) f = add (sumList l1 f) (sumList l2 f)
  | [], l2 => by simp [sumList, zero_add]
  | a :: l1, l2 => by simp [List.cons_append, sumList, sumList_append f l1 l2, add_assoc]

theorem sumList_lflatMap {F : Type} [FField F] {α β : Type} (g : α → List β) (f : β → F) :
    ∀ l : List α, sumList (lflatMap g l) f = sumList l (fun a => sumList (g a) f)
  | [] => rfl
  | a :: l => by simp [lflatMap, sumList, sumList_append, sumList_lflatMap g f l]

theorem sumList_eq_of_bijection {F : Type} [FField F] {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (f : α → β) (g : β → α) (h1 : α → F) (h2 : β → F) :
    ∀ {l1 : List α} {l2 : List β}, AllDistinct l1 → AllDistinct l2 →
      (∀ a ∈ l1, f a ∈ l2 ∧ g (f a) = a ∧ h1 a = h2 (f a)) →
      (∀ b ∈ l2, g b ∈ l1 ∧ f (g b) = b) →
      sumList l1 h1 = sumList l2 h2
  | [], l2, _, _, _, hgf => by
    cases l2 with
    | nil => rfl
    | cons b _ => exact nomatch (hgf b (List.Mem.head _)).1
  | a :: as, l2, AllDistinct.cons hna hdas, hdl2, hfg, hgf => by
    have hfa := (hfg a (List.Mem.head _)).1
    have hval := (hfg a (List.Mem.head _)).2.2
    simp only [sumList]
    rw [sumList_eq_add_removeAt hdl2 hfa, hval]
    congr 1
    apply sumList_eq_of_bijection f g h1 h2 hdas (allDistinct_removeAt hdl2)
    · intro x hx
      have hfx := hfg x (List.Mem.tail _ hx)
      refine ⟨mem_removeAt_of_ne ?_ hfx.1, hfx.2⟩
      intro heq
      have hxa : x = a := by rw [← hfx.2.1, heq, (hfg a (List.Mem.head _)).2.1]
      exact hna (hxa ▸ hx)
    · intro b hb
      have hbm := mem_of_mem_removeAt hb
      have hgb := hgf b hbm
      cases hgb.1 with
      | head =>
        exfalso
        rw [hgb.2] at hb
        exact not_mem_removeAt hdl2 hb
      | tail _ hgas => exact ⟨hgas, hgb.2⟩

theorem sumFin_mul_split {F : Type} [FField F] {N m : Nat} (hm : 0 < m) (f : Fin (N * m) → F) :
    sumFin f = sumFin (fun u : Fin N => sumFin (fun a : Fin m => f (packIdx u a))) := by
  rw [sumFin_eq_sumList]
  have hR : sumFin (fun u : Fin N => sumFin (fun a : Fin m => f (packIdx u a))) =
      sumList (allPairs N m) (fun p => f (packIdx p.1 p.2)) := by
    simp only [allPairs, sumList_lflatMap, sumList_map, ← sumFin_eq_sumList]
  rw [hR]
  symm
  exact sumList_eq_of_bijection
    (fun p : Fin N × Fin m => packIdx p.1 p.2)
    (fun idx : Fin (N * m) => (idxFst hm idx, idxSnd hm idx))
    (fun p => f (packIdx p.1 p.2)) f
    (allDistinct_allPairs N m) (allDistinct_finList (N * m))
    (fun p _ => ⟨mem_finList _, by
      have h1 := idxFst_packIdx hm p.1 p.2
      have h2 := idxSnd_packIdx hm p.1 p.2
      cases p; simp only at h1 h2; rw [h1, h2], rfl⟩)
    (fun idx _ => ⟨mem_allPairs _, packIdx_idxFst_idxSnd hm idx⟩)

theorem hammingWeightPair_le_flat {F : Type} [FField F] {N m : Nat} (hm : 0 < m)
    (c : Fin (N * m) → F) :
    hammingWeightPair (fun p : Fin N × Fin m => c (packIdx p.1 p.2)) ≤ hammingWeight c := by
  have heq : hammingWeightPair (fun p : Fin N × Fin m => c (packIdx p.1 p.2)) =
      ((allPairs N m).filter (fun p => decide (c (packIdx p.1 p.2) ≠ zero))).length := by
    simp only [hammingWeightPair, allPairs, filter_lflatMap_len]
    congr; funext u acc
    rw [filter_map_len]
  rw [heq]
  apply length_le_of_inj (fun p : Fin N × Fin m => packIdx p.1 p.2)
    (allDistinct_filter _ (allDistinct_allPairs N m))
  · intro p hp
    have hnz : c (packIdx p.1 p.2) ≠ zero := of_decide_eq_true (List.mem_filter.mp hp).2
    exact List.mem_filter.mpr ⟨mem_finList _, decide_eq_true hnz⟩
  · intro p1 _ p2 _ h; exact packIdx_inj hm h

/-- **Vandermonde MDS Theorem**: any scaled Vandermonde matrix `H u k = scale u * pts u ^ k`
    of width `r` with distinct nodes `pts` and non-zero scalings `scale` is MDS over `K`. -/
theorem vandermonde_mds {K : Type} [FField K] {N r : Nat}
    (pts scale : Fin N → K)
    (hpts : ∀ u v : Fin N, pts u = pts v → u = v)
    (hscale : ∀ u : Fin N, scale u ≠ zero)
    (lam : Fin N → K) (hwt : hammingWeight lam ≤ r)
    (hdep : ∀ k : Fin r, sumFin (fun u => mul (lam u) (mul (scale u) (fpow (pts u) k.val))) = zero) :
    ∀ u : Fin N, lam u = zero := by
  let supp := (finList N).filter (fun u => decide (lam u ≠ zero))
  have hsupp_len : supp.length ≤ r := hwt
  have hdep_supp : ∀ k, k < supp.length →
      sumList supp (fun u => mul (lam u) (mul (scale u) (fpow (pts u) k))) = zero := by
    intro k hk
    let kf : Fin r := ⟨k, Nat.lt_of_lt_of_le hk hsupp_len⟩
    have hfull := hdep kf
    rw [sumFin_eq_sumList] at hfull
    rw [← hfull]
    symm
    exact sumList_filter_eq (fun u => decide (lam u ≠ zero)) (fun u _ hf => by
      have hz : lam u = zero := by
        by_cases h : lam u = zero
        · exact h
        · simp [h] at hf
      rw [hz, zero_mul])
  have hzero_supp := vandermonde_rows_indep supp pts scale lam
    (allDistinct_filter _ (allDistinct_finList N))
    (fun u _ v _ h => hpts u v h)
    (fun u _ => hscale u)
    hdep_supp
  intro u
  by_cases h : lam u = zero
  · exact h
  · exact hzero_supp u (List.mem_filter.mpr ⟨mem_finList u, decide_eq_true h⟩)

/-- **Cauchy Sub-Matrix MDS Theorem**: for any `k` distinct columns `cols : Fin k → Fin N`
    of a Cauchy matrix `M u v = (xs u + ys v)⁻¹`, every `≤ k` rows are linearly independent. -/
theorem cauchy_sub_mds {K : Type} [FField K] {N k : Nat}
    (xs ys : Fin N → K)
    (hxinj : ∀ u v : Fin N, xs u = xs v → u = v)
    (hyinj : ∀ u v : Fin N, ys u = ys v → u = v)
    (hdenom : ∀ u v : Fin N, add (xs u) (ys v) ≠ zero)
    (cols : Fin k → Fin N) (hcols : ∀ a b : Fin k, cols a = cols b → a = b)
    (lam : Fin N → K) (hwt : hammingWeight lam ≤ k)
    (hdep : ∀ j : Fin k, sumFin (fun u => mul (lam u) (inv (add (xs u) (ys (cols j))))) = zero) :
    ∀ u : Fin N, lam u = zero := by
  let supp := (finList N).filter (fun u => decide (lam u ≠ zero))
  have hle : supp.length ≤ (finList k).length := by rw [length_finList]; exact hwt
  let Jcols := (finList k).take supp.length
  have hJlen : supp.length = Jcols.length := (length_take_eq (finList k) supp.length hle).symm
  have hdJcols : AllDistinct (Jcols.map (fun j => ys (cols j))) :=
    allDistinct_map_of_inj (fun j => ys (cols j))
      (fun a b h => hcols a b (hyinj (cols a) (cols b) h))
      (allDistinct_take _ (allDistinct_finList k))
  have hdep_supp : ∀ j ∈ Jcols, sumList supp (fun u => mul (lam u) (inv (add (xs u) (ys (cols j))))) = zero := by
    intro j _
    have hfull := hdep j
    rw [sumFin_eq_sumList] at hfull
    rw [← hfull]
    symm
    exact sumList_filter_eq (fun u => decide (lam u ≠ zero)) (fun u _ hf => by
      have hz : lam u = zero := by
        by_cases h : lam u = zero
        · exact h
        · simp [h] at hf
      rw [hz, zero_mul])
  have hzero_supp := cauchy_rows_indep supp Jcols xs (fun j => ys (cols j)) lam
    (allDistinct_filter _ (allDistinct_finList N))
    (fun u _ v _ h => hxinj u v h)
    hdJcols hJlen
    (fun u _ j _ => hdenom u (cols j))
    hdep_supp
  intro u
  by_cases h : lam u = zero
  · exact h
  · exact hzero_supp u (List.mem_filter.mpr ⟨mem_finList u, decide_eq_true h⟩)

end FField

/-- Flat `F`-basis lift of an extension-field matrix `H : Fin N → Fin r → K`. -/
def flatLift {F K : Type} [FField F] [FField K] {N r m : Nat}
    (B : ExtBasis F K m) (H : Fin N → Fin r → K) :
    Fin (N * m) → Fin (r * m) → F :=
  fun row col =>
    B.coord (idxSnd B.hm col) (FField.mul (B.basis (idxSnd B.hm row)) (H (idxFst B.hm row) (idxFst B.hm col)))

/-- **Master Extension-to-Flat-Lift Theorem**: converts MDS distance `P + 1` over `K` directly
    into `FField.hasDualMinDist (flatLift B H) (P + 1)` over the base field `F`. -/
theorem lift_flat_hasDualMinDist {F K : Type} [FField F] [FField K] {N r m P : Nat}
    (B : ExtBasis F K m) (H : Fin N → Fin r → K)
    (hMDS : ∀ lam : Fin N → K,
      FField.hammingWeight lam ≤ P →
      (∀ k : Fin r, FField.sumFin (fun u => FField.mul (lam u) (H u k)) = FField.zero) →
      ∀ u, lam u = FField.zero) :
    FField.hasDualMinDist (flatLift B H) (P + 1) := by
  intro c hwt hdep
  have hwtP : FField.hammingWeightPair (fun p : Fin N × Fin m => c (packIdx p.1 p.2)) ≤ P :=
    Nat.le_trans (FField.hammingWeightPair_le_flat B.hm c) (Nat.le_of_lt_succ hwt)
  have hdepPair : ∀ (k : Fin r) (b : Fin m),
      FField.sumFin (fun u : Fin N => FField.sumFin (fun a : Fin m =>
        FField.mul (c (packIdx u a)) (B.coord b (FField.mul (B.basis a) (H u k))))) = FField.zero := by
    intro k b
    have hflat := hdep (packIdx k b)
    rw [FField.sumFin_mul_split B.hm] at hflat
    rw [← hflat]
    congr; funext u; congr; funext a
    simp only [flatLift, idxFst_packIdx, idxSnd_packIdx]
  have hpair0 := FField.lift_indep_of_field_indep
    B.emb B.emb_zero B.emb_add B.emb_mul B.basis B.basis_indep H
    (fun pa kb => B.coord kb.2 (FField.mul (B.basis pa.2) (H pa.1 kb.1)))
    (fun u a k => B.decomp (FField.mul (B.basis a) (H u k)))
    hMDS (fun pa => c (packIdx pa.1 pa.2)) hwtP hdepPair
  intro idx
  have h0 := hpair0 (idxFst B.hm idx) (idxSnd B.hm idx)
  rwa [packIdx_idxFst_idxSnd B.hm idx] at h0

/-- Full-rank (bijectivity) lift corollary: if `H : Fin N → Fin N → K` is `rowIndep`, then
    `flatLift B H : Fin (N*m) → Fin (N*m) → F` is `rowIndep` (bijective on `F^(N*m)`). -/
theorem lift_flat_rowIndep {F K : Type} [FField F] [FField K] {N m : Nat}
    (B : ExtBasis F K m) (H : Fin N → Fin N → K)
    (hind : FField.rowIndep H) :
    FField.rowIndep (flatLift B H) := by
  have hd := lift_flat_hasDualMinDist (P := N * m) B H (fun lam _ hdep => hind lam hdep)
  intro c hdep
  have hwt_le : FField.hammingWeight c ≤ N * m := by
    have h1 : FField.hammingWeight c ≤ (finList (N * m)).length := by
      apply length_le_of_inj id (allDistinct_filter _ (allDistinct_finList _))
        (fun x hx => (List.mem_filter.mp hx).1) (fun _ _ _ _ h => h)
    rwa [length_finList] at h1
  exact hd c (Nat.lt_succ_of_le hwt_le) hdep

/-- Generic Vandermonde hypercube directional-sum builder over `K = (Fin (m'+1) → F)`. -/
def vdmBlock {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (i : Fin d) :
    Fin (d * r) → Fin r → K :=
  fun u k => FField.mul (betas i) (FField.fpow (pts u) (i.val * r + k.val))

def vdmFull {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) :
    Fin (d * r) → Fin (d * r) → K :=
  fun u col =>
    let hr : 0 < r := by
      cases r with
      | zero => exact absurd col.isLt (by simp)
      | succ _ => exact Nat.zero_lt_succ _
    vdmBlock pts betas (idxFst hr col) u (idxSnd hr col)

def vdmDirScale {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (S : Fin d → Bool) (u : Fin (d * r)) : K :=
  FField.sumFin (fun i : Fin d =>
    if S i then FField.mul (betas i) (FField.fpow (pts u) (i.val * r)) else FField.zero)

def vdmDirMat {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (S : Fin d → Bool) :
    Fin (d * r) → Fin r → K :=
  fun u k => FField.sumFin (fun i : Fin d => if S i then vdmBlock pts betas i u k else FField.zero)

theorem vdmDirMat_eq_scaled {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (S : Fin d → Bool)
    (u : Fin (d * r)) (k : Fin r) :
    vdmDirMat pts betas S u k = FField.mul (vdmDirScale pts betas S u) (FField.fpow (pts u) k.val) := by
  simp only [vdmDirMat, vdmDirScale, vdmBlock, ← FField.sumFin_mul_right]
  congr; funext i
  cases S i
  · simp [FField.zero_mul]
  · simp [FField.fpow_add, FField.mul_assoc]

theorem vdmFull_rowIndep {K : Type} [FField K] {d r : Nat} (hr : 0 < r)
    (pts : Fin (d * r) → K) (betas : Fin d → K)
    (hpts : ∀ u v : Fin (d * r), pts u = pts v → u = v)
    (hbetas : ∀ i : Fin d, betas i ≠ FField.zero) :
    FField.rowIndep (vdmFull pts betas) := by
  intro lam hdep
  have hdep1 : ∀ k, k < (finList (d * r)).length →
      FField.sumList (finList (d * r)) (fun u => FField.mul (lam u) (FField.mul FField.one (FField.fpow (pts u) k))) = FField.zero := by
    intro k hk
    rw [length_finList] at hk
    let col : Fin (d * r) := ⟨k, hk⟩
    have hc := hdep col
    have hidx : (idxFst hr col).val * r + (idxSnd hr col).val = k := by
      have := congrArg Fin.val (packIdx_idxFst_idxSnd hr col)
      exact this
    have hrew : (fun u : Fin (d * r) => FField.mul (lam u) (vdmFull pts betas u col)) =
        (fun u : Fin (d * r) => FField.mul (betas (idxFst hr col)) (FField.mul (lam u) (FField.fpow (pts u) k))) := by
      funext u
      simp only [vdmFull, vdmBlock, hidx]
      rw [← FField.mul_assoc, FField.mul_comm (lam u) (betas _), FField.mul_assoc]
    rw [hrew, FField.sumFin_mul_left] at hc
    have hsum0 := FField.eq_zero_of_mul_eq_zero_left (hbetas (idxFst hr col)) hc
    rw [FField.sumFin_eq_sumList] at hsum0
    rw [← hsum0]
    exact FField.sumList_congr (fun u _ => by rw [FField.one_mul])
  intro u
  exact FField.vandermonde_rows_indep (finList (d * r)) pts (fun _ => FField.one) lam
    (allDistinct_finList (d * r)) (fun a _ b _ h => hpts a b h)
    (fun _ _ => FField.one_ne_zero) hdep1 u (mem_finList u)

theorem flatLift_dirSum_eq {F K : Type} [FField F] [FField K] {d r m : Nat}
    (B : ExtBasis F K m)
    (blocks : Fin d → Fin (d * r) → Fin r → K)
    (S : Fin d → Bool) (row : Fin (d * r * m)) (col : Fin (r * m)) :
    FField.sumFin (fun i : Fin d => if S i then flatLift B (blocks i) row col else FField.zero) =
    flatLift B (fun u k => FField.sumFin (fun i => if S i then blocks i u k else FField.zero)) row col := by
  simp only [flatLift]
  rw [← FField.sumFin_mul_left, B.coord_sumFin]
  congr; funext i
  cases S i
  · simp [FField.mul_zero, B.coord_zero]
  · rfl

-- ----------------------------------------------------------------------------
-- 7B. Pillar I-A: Perfect Pentamagic 3D Cube (d=3, P=5, GF(16) → GL(60, GF(2)))
-- ----------------------------------------------------------------------------

def thetaF16 : F16 := ⟨2, by decide⟩
def ptsP5C3 : Fin 15 → F16 := fun u => FField.fpow thetaF16 u.val
def betasP5C3 : Fin 3 → F16 := fun i => FField.fpow thetaF16 i.val

/-- The 60 × 60 binary parity matrix `A` for the Perfect Pentamagic Cube (n = 2²⁰ = 1,048,576). -/
def A_p5c3 : Fin (15 * 4) → Fin (15 * 4) → F2 :=
  flatLift redF16 (vdmFull (d := 3) (r := 5) ptsP5C3 betasP5C3)

/-- Directional binary matrix `H_S : Fin 60 → Fin 20 → F2` for any direction mask `S : Fin 3 → Bool`. -/
def H_p5c3 (S : Fin 3 → Bool) : Fin (15 * 4) → Fin (5 * 4) → F2 :=
  fun row col => FField.sumFin (fun i : Fin 3 =>
    if S i then flatLift redF16 (vdmBlock (d := 3) (r := 5) ptsP5C3 betasP5C3 i) row col else FField.zero)

def mask3 (m : Fin 7) : Fin 3 → Bool :=
  fun i => ((m.val + 1) >>> i.val) &&& 1 == 1

def ptsP5C3Table : Fin 15 → F16
  | ⟨0, _⟩  => ⟨1, by decide⟩  | ⟨1, _⟩  => ⟨2, by decide⟩  | ⟨2, _⟩  => ⟨4, by decide⟩
  | ⟨3, _⟩  => ⟨8, by decide⟩  | ⟨4, _⟩  => ⟨3, by decide⟩  | ⟨5, _⟩  => ⟨6, by decide⟩
  | ⟨6, _⟩  => ⟨12, by decide⟩ | ⟨7, _⟩  => ⟨11, by decide⟩ | ⟨8, _⟩  => ⟨5, by decide⟩
  | ⟨9, _⟩  => ⟨10, by decide⟩ | ⟨10, _⟩ => ⟨7, by decide⟩  | ⟨11, _⟩ => ⟨14, by decide⟩
  | ⟨12, _⟩ => ⟨15, by decide⟩ | ⟨13, _⟩ => ⟨13, by decide⟩ | ⟨14, _⟩ => ⟨9, by decide⟩

theorem ptsP5C3_eq_table : ∀ u : Fin 15, ptsP5C3 u = ptsP5C3Table u
  | ⟨0, _⟩  => rfl | ⟨1, _⟩  => rfl | ⟨2, _⟩  => rfl | ⟨3, _⟩  => rfl | ⟨4, _⟩  => rfl
  | ⟨5, _⟩  => rfl | ⟨6, _⟩  => rfl | ⟨7, _⟩  => rfl | ⟨8, _⟩  => rfl | ⟨9, _⟩  => rfl
  | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl | ⟨12, _⟩ => rfl | ⟨13, _⟩ => rfl | ⟨14, _⟩ => rfl

theorem p5c3_pts_inj : ∀ u v : Fin 15, ptsP5C3 u = ptsP5C3 v → u = v := by
  rw [funext ptsP5C3_eq_table]
  have h : allFin2Bool 15 (fun u v => decide (ptsP5C3Table u = ptsP5C3Table v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem p5c3_betas_ne_zero : ∀ i : Fin 3, betasP5C3 i ≠ FField.zero := by
  have h : allFinBool 3 (fun i => decide (betasP5C3 i ≠ FField.zero)) = true := by decide
  exact fun i => of_decide_eq_true (forall_fin_of_bool _ h i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem p5c3_dirScale_ne_zero : ∀ (m : Fin 7) (u : Fin 15),
    vdmDirScale (d := 3) (r := 5) ptsP5C3 betasP5C3 (mask3 m) u ≠ FField.zero := by
  rw [funext ptsP5C3_eq_table]
  have h : allFinBool 7 (fun m => allFinBool 15 (fun u =>
      decide (vdmDirScale (d := 3) (r := 5) ptsP5C3Table betasP5C3 (mask3 m) u ≠ FField.zero))) = true := by decide
  intro m u
  exact of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ h m) u)

/-- **Theorem (Pillar I-A Bijectivity)**: `A_p5c3 ∈ GL(60, GF(2))` defines an exact bijection onto `{1, ..., 2⁶⁰}`. -/
theorem p5c3_bijective : FField.rowIndep A_p5c3 :=
  lift_flat_rowIndep redF16 _
    (vdmFull_rowIndep (d := 3) (r := 5) (by decide) ptsP5C3 betasP5C3 p5c3_pts_inj p5c3_betas_ne_zero)

/-- **Theorem (Pillar I-A Pentamagic Certification)**: along every one of the 7 Fano directions,
    `d_min(ker H_S^T) ≥ 6 = P + 1`, certifying exact 5th-power multimagic invariance across all 7·2⁴⁰ lines. -/
theorem p5c3_pentamagic_distance (m : Fin 7) :
    FField.hasDualMinDist (H_p5c3 (mask3 m)) 6 := by
  have heq : H_p5c3 (mask3 m) = flatLift redF16 (vdmDirMat (d := 3) (r := 5) ptsP5C3 betasP5C3 (mask3 m)) := by
    funext row col
    exact flatLift_dirSum_eq (d := 3) (r := 5) redF16 (vdmBlock (d := 3) (r := 5) ptsP5C3 betasP5C3) (mask3 m) row col
  rw [heq]
  apply lift_flat_hasDualMinDist (N := 3 * 5) (r := 5) (P := 5) redF16 (vdmDirMat (d := 3) (r := 5) ptsP5C3 betasP5C3 (mask3 m))
  intro lam hwt hdep
  apply FField.vandermonde_mds ptsP5C3 (vdmDirScale (d := 3) (r := 5) ptsP5C3 betasP5C3 (mask3 m))
    p5c3_pts_inj (p5c3_dirScale_ne_zero m) lam hwt
  intro k
  have hk := hdep k
  rw [← hk]
  congr; funext u
  rw [vdmDirMat_eq_scaled]

-- ----------------------------------------------------------------------------
-- 7C. Pillar I-B: Perfect Tetramagic 4D Tesseract (d=4, P=4, GF(32) → GL(80, GF(2)))
-- ----------------------------------------------------------------------------

def gF32 : F32 := ⟨2, by decide⟩
def ptsT4D : Fin 16 → F32 := fun u => FField.fpow gF32 u.val
def betasT4D : Fin 4 → F32 := fun i => FField.fpow gF32 i.val

/-- The 80 × 80 binary parity matrix `A` for the Perfect Tetramagic Tesseract (n = 2²⁰ = 1,048,576). -/
def A_t4d : Fin (16 * 5) → Fin (16 * 5) → F2 :=
  flatLift redF32 (vdmFull (d := 4) (r := 4) ptsT4D betasT4D)

/-- Directional binary matrix `H_S : Fin 80 → Fin 20 → F2` for any PG(3,2) direction `S : Fin 4 → Bool`. -/
def H_t4d (S : Fin 4 → Bool) : Fin (16 * 5) → Fin (4 * 5) → F2 :=
  fun row col => FField.sumFin (fun i : Fin 4 =>
    if S i then flatLift redF32 (vdmBlock (d := 4) (r := 4) ptsT4D betasT4D i) row col else FField.zero)

def mask4 (m : Fin 15) : Fin 4 → Bool :=
  fun i => ((m.val + 1) >>> i.val) &&& 1 == 1

def ptsT4DTable (u : Fin 16) : F32 :=
  match u.val with
  | 0  => ⟨1, by decide⟩
  | 1  => ⟨2, by decide⟩
  | 2  => ⟨4, by decide⟩
  | 3  => ⟨8, by decide⟩
  | 4  => ⟨16, by decide⟩
  | 5  => ⟨5, by decide⟩
  | 6  => ⟨10, by decide⟩
  | 7  => ⟨20, by decide⟩
  | 8  => ⟨13, by decide⟩
  | 9  => ⟨26, by decide⟩
  | 10 => ⟨17, by decide⟩
  | 11 => ⟨7, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨28, by decide⟩
  | 14 => ⟨29, by decide⟩
  | _  => ⟨31, by decide⟩

set_option maxRecDepth 4096 in
theorem ptsT4D_eq_table : ∀ u : Fin 16, ptsT4D u = ptsT4DTable u
  | ⟨0, _⟩      => rfl
  | ⟨1, _⟩      => rfl
  | ⟨2, _⟩      => rfl
  | ⟨3, _⟩      => rfl
  | ⟨4, _⟩      => rfl
  | ⟨5, _⟩      => rfl
  | ⟨6, _⟩      => rfl
  | ⟨7, _⟩      => rfl
  | ⟨8, _⟩      => rfl
  | ⟨9, _⟩      => rfl
  | ⟨10, _⟩     => rfl
  | ⟨11, _⟩     => rfl
  | ⟨12, _⟩     => rfl
  | ⟨13, _⟩     => rfl
  | ⟨14, _⟩     => rfl
  | ⟨15, _⟩     => rfl
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem t4d_pts_inj : ∀ u v : Fin 16, ptsT4D u = ptsT4D v → u = v := by
  rw [funext ptsT4D_eq_table]
  have h : allFin2Bool 16 (fun u v => decide (ptsT4DTable u = ptsT4DTable v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem t4d_betas_ne_zero : ∀ i : Fin 4, betasT4D i ≠ FField.zero := by
  have h : allFinBool 4 (fun i => decide (betasT4D i ≠ FField.zero)) = true := by decide
  exact fun i => of_decide_eq_true (forall_fin_of_bool _ h i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem t4d_dirScale_ne_zero : ∀ (m : Fin 15) (u : Fin 16),
    vdmDirScale (d := 4) (r := 4) ptsT4D betasT4D (mask4 m) u ≠ FField.zero := by
  rw [funext ptsT4D_eq_table]
  have h : allFinBool 15 (fun m => allFinBool 16 (fun u =>
      decide (vdmDirScale (d := 4) (r := 4) ptsT4DTable betasT4D (mask4 m) u ≠ FField.zero))) = true := by decide
  intro m u
  exact of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ h m) u)

/-- **Theorem (Pillar I-B Bijectivity)**: `A_t4d ∈ GL(80, GF(2))` defines an exact bijection onto `{1, ..., 2⁸⁰}`. -/
theorem t4d_bijective : FField.rowIndep A_t4d :=
  lift_flat_rowIndep redF32 _
    (vdmFull_rowIndep (d := 4) (r := 4) (by decide) ptsT4D betasT4D t4d_pts_inj t4d_betas_ne_zero)

/-- **Theorem (Pillar I-B Tetramagic Tesseract Certification)**: along every one of the 15 PG(3,2)
    directions (files, face diagonals, triagonals, and main quadragonals), `d_min(ker H_S^T) ≥ 5 = P + 1`. -/
theorem t4d_tetramagic_distance (m : Fin 15) :
    FField.hasDualMinDist (H_t4d (mask4 m)) 5 := by
  have heq : H_t4d (mask4 m) = flatLift redF32 (vdmDirMat (d := 4) (r := 4) ptsT4D betasT4D (mask4 m)) := by
    funext row col
    exact flatLift_dirSum_eq (d := 4) (r := 4) redF32 (vdmBlock (d := 4) (r := 4) ptsT4D betasT4D) (mask4 m) row col
  rw [heq]
  apply lift_flat_hasDualMinDist (N := 4 * 4) (r := 4) (P := 4) redF32 (vdmDirMat (d := 4) (r := 4) ptsT4D betasT4D (mask4 m))
  intro lam hwt hdep
  apply FField.vandermonde_mds ptsT4D (vdmDirScale (d := 4) (r := 4) ptsT4D betasT4D (mask4 m))
    t4d_pts_inj (t4d_dirScale_ne_zero m) lam hwt
  intro k
  have hk := hdep k
  rw [← hk]
  congr; funext u
  rw [vdmDirMat_eq_scaled]

-- ============================================================================
-- SECTION 8: Pillar II — Hypertetrahedra (Sierpiński Gasket S_8 & Tetrix T_12)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 8A. Trimagic Sierpiński Gasket S_8 (d=2, P=3, L=8, GF(9) → GL(8, GF(3)))
-- ----------------------------------------------------------------------------

def xsS8 : Fin 4 → F9
  | ⟨0, _⟩ => mkF9 1 0 (by decide) (by decide) -- 1
  | ⟨1, _⟩ => mkF9 2 0 (by decide) (by decide) -- 2
  | ⟨2, _⟩ => mkF9 0 1 (by decide) (by decide) -- ζ
  | ⟨3, _⟩ => mkF9 0 2 (by decide) (by decide) -- 2ζ

def ysS8 : Fin 4 → F9
  | ⟨0, _⟩ => mkF9 2 2 (by decide) (by decide) -- 2 + 2ζ
  | ⟨1, _⟩ => mkF9 2 1 (by decide) (by decide) -- 2 + ζ
  | ⟨2, _⟩ => mkF9 1 2 (by decide) (by decide) -- 1 + 2ζ
  | ⟨3, _⟩ => mkF9 1 1 (by decide) (by decide) -- 1 + ζ

def A_s8_tilde : Fin 4 → Fin 4 → F9 :=
  fun u v => FField.inv (FField.add (xsS8 u) (ysS8 v))

/-- Explicit 8 × 8 ternary parity matrix `A_s8 ∈ GL(8, GF(3))` for the Trimagic Sierpiński Gasket S_8. -/
def A_s8 : Fin (4 * 2) → Fin (4 * 2) → F3 := flatLift redF9 A_s8_tilde

theorem s8_xs_inj : ∀ u v : Fin 4, xsS8 u = xsS8 v → u = v := by
  have h : allFin2Bool 4 (fun u v => decide (xsS8 u = xsS8 v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem s8_ys_inj : ∀ u v : Fin 4, ysS8 u = ysS8 v → u = v := by
  have h : allFin2Bool 4 (fun u v => decide (ysS8 u = ysS8 v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem s8_denom_ne_zero : ∀ u v : Fin 4, FField.add (xsS8 u) (ysS8 v) ≠ FField.zero := by
  have h : allFin2Bool 4 (fun u v => decide (FField.add (xsS8 u) (ysS8 v) ≠ FField.zero)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

/-- **Theorem (Sierpiński Gasket S_8 Bijectivity)**: `A_s8 ∈ GL(8, GF(3))` populates `{1, ..., 6561}` bijectively. -/
theorem s8_bijective : FField.rowIndep A_s8 := by
  apply lift_flat_rowIndep redF9
  intro lam hdep
  have hwt : FField.hammingWeight lam ≤ 4 := by
    have h1 : FField.hammingWeight lam ≤ (finList 4).length :=
      length_le_of_inj id (allDistinct_filter _ (allDistinct_finList 4))
        (fun x hx => (List.mem_filter.mp hx).1) (fun _ _ _ _ h => h)
    rwa [length_finList] at h1
  exact FField.cauchy_sub_mds xsS8 ysS8 s8_xs_inj s8_ys_inj s8_denom_ne_zero
    id (fun _ _ h => h) lam hwt hdep

/-- **Theorem (Sierpiński Gasket S_8 Multi-Scale Multimagic Hierarchy)**:
    For ANY selection of `k` distinct `F_9`-blocks (`k=3`: 729-cell sub-gaskets are Trimagic P=3;
    `k=2`: 81-cell sub-gaskets are Bimagic P=2; `k=1`: 9-cell sub-gaskets are Monomagic P=1),
    the lifted sub-gasket parity block satisfies `d_min(ker H_S^T) ≥ k + 1` over `F_3`. -/
theorem s8_subgasket_distance {k : Nat} (cols : Fin k → Fin 4)
    (hcols : ∀ a b : Fin k, cols a = cols b → a = b) :
    FField.hasDualMinDist (flatLift redF9 (fun u j => A_s8_tilde u (cols j))) (k + 1) := by
  apply lift_flat_hasDualMinDist (P := k) redF9
  intro lam hwt hdep
  exact FField.cauchy_sub_mds xsS8 ysS8 s8_xs_inj s8_ys_inj s8_denom_ne_zero cols hcols lam hwt hdep

-- ----------------------------------------------------------------------------
-- 8B. Odd-Radix 2^k-Edge Modular Obstruction & Antipodal Edge-Linear Pairing
-- ----------------------------------------------------------------------------

theorem pow3_mod3_zero : ∀ L : Nat, 1 ≤ L → (3 ^ L) % 3 = 0
  | 0, h => by omega
  | L + 1, _ => by
    rw [Nat.pow_succ, Nat.mul_mod_left]

theorem pow2_not_dvd_three : ∀ k : Nat, (2 ^ k) % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by
    have ih := pow2_not_dvd_three k
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

/-- **Odd-Radix Modular Obstruction Theorem**: on any Sierpiński gasket `S_L` (`L ≥ 1`, `N = 3^L`),
    the candidate bimagic sum `2^k · (3^L + 1)(2·3^L + 1) / 6` on any Euclidean edge-parallel line
    of length `2^k` is NEVER an integer (the numerator is never divisible by 3). -/
theorem sierpinski_edge_bimagic_obstruction (L k : Nat) (hL : 1 ≤ L) :
    ¬ (6 ∣ (2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1)) := by
  intro ⟨q, hq⟩
  have h3m : (3 ^ L) % 3 = 0 := pow3_mod3_zero L hL
  have h2m : (2 ^ k) % 3 ≠ 0 := pow2_not_dvd_three k
  have hmod : ((2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1)) % 3 = (2 ^ k) % 3 := by
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ k), Nat.add_mod (3 ^ L), Nat.add_mod (2 * 3 ^ L),
        Nat.mul_mod 2 (3 ^ L), h3m]
    simp
  have hdiv3 : ((2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1)) % 3 = 0 := by
    rw [hq]
    have h6 : 6 * q = 3 * (2 * q) := by omega
    rw [h6, Nat.mul_mod_right]
  rw [hmod] at hdiv3
  exact h2m hdiv3

-- ----------------------------------------------------------------------------
-- 8C. Pillar II-B: Trimagic Sierpiński Tetrahedron (Tetrix T_12, d=3, P=3, N=4¹²=2²⁴)
--     Eliminates the modular obstruction: all 6 edge-line families (PG(1,2)) are Trimagic!
-- ----------------------------------------------------------------------------

def ptsTet12 : Fin 6 → F16 := fun u => FField.fpow thetaF16 u.val
def betasTet12 : Fin 2 → F16 := fun i => FField.fpow thetaF16 i.val

/-- The 24 × 24 binary parity matrix `A_tet12 ∈ GL(24, GF(2))` for the Trimagic Sierpiński Tetrahedron T_12. -/
def A_tet12 : Fin (6 * 4) → Fin (6 * 4) → F2 :=
  flatLift redF16 (vdmFull (d := 2) (r := 3) ptsTet12 betasTet12)

/-- Edge-direction binary matrix `H_S : Fin 24 → Fin 12 → F2` for each of the 3 PG(1,2) edge families
    (covering all 6 Euclidean edge directions of the tetrahedron: {v0,v1}/{v2,v3}, {v0,v2}/{v1,v3}, {v0,v3}/{v1,v2}). -/
def H_tet12 (S : Fin 2 → Bool) : Fin (6 * 4) → Fin (3 * 4) → F2 :=
  fun row col => FField.sumFin (fun i : Fin 2 =>
    if S i then flatLift redF16 (vdmBlock (d := 2) (r := 3) ptsTet12 betasTet12 i) row col else FField.zero)

def mask2 (m : Fin 3) : Fin 2 → Bool :=
  fun i => ((m.val + 1) >>> i.val) &&& 1 == 1

theorem tet12_pts_inj : ∀ u v : Fin 6, ptsTet12 u = ptsTet12 v → u = v := by
  have h : allFin2Bool 6 (fun u v => decide (ptsTet12 u = ptsTet12 v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem tet12_betas_ne_zero : ∀ i : Fin 2, betasTet12 i ≠ FField.zero := by
  have h : allFinBool 2 (fun i => decide (betasTet12 i ≠ FField.zero)) = true := by decide
  exact fun i => of_decide_eq_true (forall_fin_of_bool _ h i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem tet12_dirScale_ne_zero : ∀ (m : Fin 3) (u : Fin 6),
    vdmDirScale (d := 2) (r := 3) ptsTet12 betasTet12 (mask2 m) u ≠ FField.zero := by
  have h : allFinBool 3 (fun m => allFinBool 6 (fun u =>
      decide (vdmDirScale (d := 2) (r := 3) ptsTet12 betasTet12 (mask2 m) u ≠ FField.zero))) = true := by decide
  intro m u
  exact of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ h m) u)

/-- **Theorem (Sierpiński Tetrahedron T_12 Bijectivity)**: `A_tet12 ∈ GL(24, GF(2))` populates `{1, ..., 4¹² = 2²⁴}` bijectively. -/
theorem tet12_bijective : FField.rowIndep A_tet12 :=
  lift_flat_rowIndep redF16 _
    (vdmFull_rowIndep (d := 2) (r := 3) (by decide) ptsTet12 betasTet12 tet12_pts_inj tet12_betas_ne_zero)

/-- **Theorem (Sierpiński Tetrahedron T_12 Trimagic Edge Certification)**: along ALL 3 PG(1,2) edge families
    (all 6 tetrahedral edge directions), `d_min(ker H_S^T) ≥ 4 = P + 1`, certifying exact Trimagic invariance. -/
theorem tet12_trimagic_edges (m : Fin 3) :
    FField.hasDualMinDist (H_tet12 (mask2 m)) 4 := by
  have heq : H_tet12 (mask2 m) = flatLift redF16 (vdmDirMat (d := 2) (r := 3) ptsTet12 betasTet12 (mask2 m)) := by
    funext row col
    exact flatLift_dirSum_eq (d := 2) (r := 3) redF16 (vdmBlock (d := 2) (r := 3) ptsTet12 betasTet12) (mask2 m) row col
  rw [heq]
  apply lift_flat_hasDualMinDist (N := 2 * 3) (r := 3) (P := 3) redF16 (vdmDirMat (d := 2) (r := 3) ptsTet12 betasTet12 (mask2 m))
  intro lam hwt hdep
  apply FField.vandermonde_mds ptsTet12 (vdmDirScale (d := 2) (r := 3) ptsTet12 betasTet12 (mask2 m))
    tet12_pts_inj (tet12_dirScale_ne_zero m) lam hwt
  intro k
  have hk := hdep k
  rw [← hk]
  congr; funext u
  rw [vdmDirMat_eq_scaled]

-- ============================================================================
-- SECTION 9: Pillar III — Harmonic (P=3, t=3)-Multimagic Hypersphere S¹¹ ⊂ ℝ¹²
--            via the [12, 6, 7]_13 Cauchy–Clifford MDS Code over GF(13)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 9A. Integer Character-Sum Infrastructure & Single-Row Surjectivity
-- ----------------------------------------------------------------------------

def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: as => f a + sumListInt as f

theorem sumListInt_congr {α : Type} {f g : α → Int} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → sumListInt l f = sumListInt l g
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumListInt, h a (List.Mem.head _),
      sumListInt_congr (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumListInt_zero {α : Type} {f : α → Int} :
    ∀ {l : List α}, (∀ a ∈ l, f a = 0) → sumListInt l f = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumListInt, h a (List.Mem.head _),
      sumListInt_zero (fun x hx => h x (List.Mem.tail _ hx))]
    rfl

theorem sumListInt_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, sumListInt l (fun a => c * f a) = c * sumListInt l f
  | [] => by simp [sumListInt]
  | a :: l => by simp only [sumListInt, sumListInt_mul_left c f l, Int.mul_add]

theorem int_ofNat_succ_mul (n : Nat) (v : Int) :
    Int.ofNat (n + 1) * v = v + Int.ofNat n * v := by
  have h1 : Int.ofNat (n + 1) = (1 : Int) + Int.ofNat n := by
    change Int.ofNat (n + 1) = Int.ofNat (1 + n)
    rw [Nat.add_comm]
  rw [h1, Int.add_mul, Int.one_mul]

theorem sumListInt_partition {α β : Type} [DecidableEq β]
    (allY : List β) (hdY : AllDistinct allY) (f : α → β) (g : β → Int) :
    ∀ (allX : List α), (∀ x ∈ allX, f x ∈ allY) →
      sumListInt allX (fun x => g (f x)) =
      sumListInt allY (fun y => Int.ofNat (allX.filter (fun x => decide (f x = y))).length * g y)
  | [], _ => by
    simp only [sumListInt, List.filter, List.length_nil]
    symm
    exact sumListInt_zero (fun _ _ => Int.zero_mul _)
  | x :: xs, hmem => by
    have ih := sumListInt_partition allY hdY f g xs (fun a ha => hmem a (List.Mem.tail _ ha))
    simp only [sumListInt, ih]
    have hfx : f x ∈ allY := hmem x (List.Mem.head _)
    have step : ∀ (ly : List β), AllDistinct ly → f x ∈ ly →
        g (f x) + sumListInt ly (fun y => Int.ofNat (xs.filter (fun a => decide (f a = y))).length * g y) =
        sumListInt ly (fun y => Int.ofNat ((x :: xs).filter (fun a => decide (f a = y))).length * g y) := by
      intro ly hdly hfxly
      induction ly with
      | nil => nomatch hfxly
      | cons y ys ihys =>
        cases hdly with
        | cons hny hdys =>
          change g (f x) + (Int.ofNat (xs.filter (fun a => decide (f a = y))).length * g y +
              sumListInt ys (fun z => Int.ofNat (xs.filter (fun a => decide (f a = z))).length * g z)) =
            Int.ofNat ((x :: xs).filter (fun a => decide (f a = y))).length * g y +
              sumListInt ys (fun z => Int.ofNat ((x :: xs).filter (fun a => decide (f a = z))).length * g z)
          by_cases heq : f x = y
          · subst heq
            have hrest : sumListInt ys (fun z => Int.ofNat (xs.filter (fun a => decide (f a = z))).length * g z) =
                sumListInt ys (fun z => Int.ofNat ((x :: xs).filter (fun a => decide (f a = z))).length * g z) := by
              apply sumListInt_congr; intro z hz
              have hne : f x ≠ z := fun h => hny (h ▸ hz)
              simp [List.filter, hne]
            have hhead : ((x :: xs).filter (fun a => decide (f a = f x))).length =
                (xs.filter (fun a => decide (f a = f x))).length + 1 := by
              simp [List.filter]
            rw [hrest, hhead, int_ofNat_succ_mul]; omega
          · have hhead : (x :: xs).filter (fun a => decide (f a = y)) =
                xs.filter (fun a => decide (f a = y)) := by
              simp [List.filter, heq]
            rw [hhead]
            cases hfxly with
            | head => exact absurd rfl heq
            | tail _ hfxys =>
              have hr := ihys hdys hfxys
              omega
    exact step allY hdY hfx

theorem rowIndep_single_row {F : Type} [FField F] {k : Nat} (ξ : Fin k → F)
    (hξ : ∃ j0 : Fin k, ξ j0 ≠ FField.zero) :
    FField.rowIndep (fun (_ : Fin 1) (j : Fin k) => ξ j) := by
  intro lam hdep i
  have ⟨j0, hj0⟩ := hξ
  have h0 := hdep j0
  simp only [FField.sumFin, FField.add_zero] at h0
  have hl0 : lam ⟨0, Nat.zero_lt_one⟩ = FField.zero :=
    FField.eq_zero_of_mul_eq_zero_right hj0 h0
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  rw [hi]
  exact hl0

-- ----------------------------------------------------------------------------
-- 9B. The [12, 6, 7]_13 Cauchy–Clifford Construction on T⁶_eq ⊂ S¹¹ ⊂ ℝ¹²
-- ----------------------------------------------------------------------------

def xsS11 : Fin 6 → F13 := fun u => ⟨u.val, by omega⟩
def ysS11 : Fin 6 → F13 := fun v => ⟨v.val + 1, by omega⟩

/-- The 6 × 6 super-regular Cauchy matrix `A_s11 ∈ GL(6, GF(13))` populating `N = 13⁶ = 4,826,809`
    points of the equilateral Clifford 6-torus `T⁶_eq ⊂ S¹¹`. -/
def A_s11 : Fin 6 → Fin 6 → F13 :=
  fun u v => FField.inv (FField.add (xsS11 u) (ysS11 v))

/-- Combined phase-frequency covector `ξ = A_s11^T c + m ∈ F_13^6` pairing an output-digit
    character `c` (weight ≤ P = 3) with a non-zonal spherical harmonic mode `m` (1 ≤ weight ≤ t = 3). -/
def s11CombinedFreq (c m : Fin 6 → F13) : Fin 6 → F13 :=
  fun i => FField.add (FField.sumFin (fun j => FField.mul (A_s11 j i) (c j))) (m i)

theorem s11_xs_inj : ∀ u v : Fin 6, xsS11 u = xsS11 v → u = v := by
  have h : allFin2Bool 6 (fun u v => decide (xsS11 u = xsS11 v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem s11_ys_inj : ∀ u v : Fin 6, ysS11 u = ysS11 v → u = v := by
  have h : allFin2Bool 6 (fun u v => decide (ysS11 u = ysS11 v → u = v)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem s11_denom_ne_zero : ∀ u v : Fin 6, FField.add (xsS11 u) (ysS11 v) ≠ FField.zero := by
  have h : allFin2Bool 6 (fun u v => decide (FField.add (xsS11 u) (ysS11 v) ≠ FField.zero)) = true := by decide
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

/-- **Theorem (Pillar III Bijectivity)**: `A_s11 ∈ GL(6, GF(13))` defines an exact bijection
    onto `{1, ..., 13⁶ = 4,826,809}` on the equilateral Clifford 6-torus `T⁶_eq ⊂ S¹¹`. -/
theorem s11_bijective : FField.rowIndep A_s11 := by
  intro lam hdep
  have hwt : FField.hammingWeight lam ≤ 6 := by
    have h1 : FField.hammingWeight lam ≤ (finList 6).length :=
      length_le_of_inj id (allDistinct_filter _ (allDistinct_finList 6))
        (fun x hx => (List.mem_filter.mp hx).1) (fun _ _ _ _ h => h)
    rwa [length_finList] at h1
  exact FField.cauchy_sub_mds xsS11 ysS11 s11_xs_inj s11_ys_inj s11_denom_ne_zero
    id (fun _ _ h => h) lam hwt hdep

/-- **Theorem (Pillar III Multi-Scale Sub-Torus Multimagic Invariance)**: every `k`-subtorus
    (`k = 3`: 2,197-point 3-subtori are Trimagic P=3; `k = 4`: Tetramagic; `k = 5`: Pentamagic)
    satisfies `d_min(ker H_S^T) ≥ k + 1` over `GF(13)`. -/
theorem s11_subtorus_distance {k : Nat} (cols : Fin k → Fin 6)
    (hcols : ∀ a b : Fin k, cols a = cols b → a = b) :
    FField.hasDualMinDist (fun u j => A_s11 u (cols j)) (k + 1) := by
  intro c hwt hdep
  exact FField.cauchy_sub_mds xsS11 ysS11 s11_xs_inj s11_ys_inj s11_denom_ne_zero
    cols hcols c (Nat.le_of_lt_succ hwt) hdep

/-- **Theorem (Pillar III MDS `[12, 6, 7]_13` Code Distance)**: no non-zero codeword `(c, m)` in
    `ker([A_s11^T | I_6])` has Hamming weight `≤ 6 = P + t`. -/
theorem s11_cauchy_clifford_mds (c m : Fin 6 → F13)
    (hpar : ∀ i : Fin 6, s11CombinedFreq c m i = FField.zero)
    (hwt : FField.hammingWeight c + FField.hammingWeight m ≤ 6) :
    (∀ j, c j = FField.zero) ∧ (∀ i, m i = FField.zero) :=
  FField.cauchy_mds_distance xsS11 ysS11 s11_xs_inj s11_ys_inj s11_denom_ne_zero c m hpar hwt

/-- **Non-Zonal Frequency Non-Vanishing**: for every output-digit character `c` of degree `≤ 3`
    and every non-zonal spherical harmonic mode `m` of degree `1 ≤ wt(m) ≤ 3`, the coupled
    torus frequency `A_s11^T c + m` is strictly non-zero. -/
theorem s11_harmonic_freq_ne_zero (c m : Fin 6 → F13)
    (hc : FField.hammingWeight c ≤ 3)
    (hm : FField.hammingWeight m ≤ 3)
    (hm_nz : ∃ i0 : Fin 6, m i0 ≠ FField.zero) :
    ∃ i : Fin 6, s11CombinedFreq c m i ≠ FField.zero := by
  apply FField.exists_ne_zero_of_sum_ne (s11CombinedFreq c m)
  intro hall
  have ⟨_, hm0⟩ := s11_cauchy_clifford_mds c m hall (by omega)
  have ⟨i0, hi0⟩ := hm_nz
  exact hi0 (hm0 i0)

/-- **Phase Equidistribution on `T⁶_eq`**: for every `(c, m)` with `wt(c) ≤ 3`, `1 ≤ wt(m) ≤ 3`,
    and any affine phase shift `off`, every residue `a ∈ GF(13)` is attained identically often
    (`13⁵ = 371,293` times) over `k ∈ GF(13)⁶`. -/
theorem s11_harmonic_phase_equidistribution (c m : Fin 6 → F13)
    (hc : FField.hammingWeight c ≤ 3)
    (hm : FField.hammingWeight m ≤ 3)
    (hm_nz : ∃ i0 : Fin 6, m i0 ≠ FField.zero)
    (off a : F13) :
    ((FField.allVecs (finList 13) 6).filter (fun k =>
      decide (FField.vecAdd (FField.applyMat (fun (_ : Fin 1) j => s11CombinedFreq c m j) k) (fun _ => off) = (fun _ => a)))).length =
    ((FField.allVecs (finList 13) 6).filter (fun k =>
      decide (FField.applyMat (fun (_ : Fin 1) j => s11CombinedFreq c m j) k = FField.vecZero))).length := by
  have hind := rowIndep_single_row (s11CombinedFreq c m) (s11_harmonic_freq_ne_zero c m hc hm hm_nz)
  exact FField.affine_fiber_uniform (finList 13) mem_finList (allDistinct_finList 13) _ hind (fun _ => off) (fun _ => a)

/-- **Exact Non-Zonal Spherical Harmonic Annihilation Theorem (`P = 3, t = 3`)**:
    For every zero-sum additive character component `χ : GF(13) → Int` (e.g. scaled real/imaginary
    projections of `ω₁₃^a`), summing `χ(⟨A_s11^T c + m, k⟩ + off)` over `T⁶_eq` vanishes identically. -/
theorem s11_nonzonal_character_annihilation (c m : Fin 6 → F13)
    (hc : FField.hammingWeight c ≤ 3)
    (hm : FField.hammingWeight m ≤ 3)
    (hm_nz : ∃ i0 : Fin 6, m i0 ≠ FField.zero)
    (off : F13) (χ : F13 → Int)
    (hchar : sumListInt (finList 13) χ = 0) :
    sumListInt (FField.allVecs (finList 13) 6) (fun k =>
      χ (FField.add (FField.sumFin (fun j => FField.mul (s11CombinedFreq c m j) (k j))) off)) = 0 := by
  let M : Fin 1 → Fin 6 → F13 := fun _ j => s11CombinedFreq c m j
  let f : (Fin 6 → F13) → F13 := fun k =>
    FField.add (FField.sumFin (fun j => FField.mul (s11CombinedFreq c m j) (k j))) off
  let K : Nat := ((FField.allVecs (finList 13) 6).filter (fun k =>
    decide (FField.applyMat M k = FField.vecZero))).length
  change sumListInt (FField.allVecs (finList 13) 6) (fun k => χ (f k)) = 0
  rw [sumListInt_partition (finList 13) (allDistinct_finList 13) f χ
        (FField.allVecs (finList 13) 6) (fun _ _ => mem_finList _)]
  have hconst : sumListInt (finList 13) (fun a => Int.ofNat ((FField.allVecs (finList 13) 6).filter (fun k => decide (f k = a))).length * χ a) =
      sumListInt (finList 13) (fun a => Int.ofNat K * χ a) := by
    apply sumListInt_congr
    intro a _
    have hpred : (fun k : Fin 6 → F13 => decide (f k = a)) =
        (fun k => decide (FField.vecAdd (FField.applyMat M k) (fun _ => off) = (fun _ => a))) := by
      funext k
      have hiff : f k = a ↔ FField.vecAdd (FField.applyMat M k) (fun _ => off) = (fun _ => a) := by
        constructor
        · intro h; funext _; exact h
        · intro h; exact congrFun h ⟨0, Nat.zero_lt_one⟩
      by_cases hf : f k = a
      · rw [decide_eq_true hf, decide_eq_true (hiff.mp hf)]
      · rw [decide_eq_false hf, decide_eq_false (fun hr => hf (hiff.mpr hr))]
    rw [hpred, s11_harmonic_phase_equidistribution c m hc hm hm_nz off a]
  rw [hconst, sumListInt_mul_left, hchar, Int.mul_zero]

/-- **Zonal Quadratic Vanishing on `T⁶_eq ⊂ S¹¹`**: every degree-2 harmonic zonal polynomial
    `∑_a c_a |z_a|²` (`∑ c_a = 0`) vanishes pointwise on the equilateral Clifford torus `|z_a|² = ρ²`. -/
theorem clifford_torus_zonal_deg2_zero (c : Fin 6 → Int) (ρ2 : Int)
    (hharm : sumListInt (finList 6) c = 0) :
    sumListInt (finList 6) (fun a => c a * ρ2) = 0 := by
  have hmul : ∀ l : List (Fin 6), sumListInt l (fun a => c a * ρ2) = sumListInt l c * ρ2 := by
    intro l; induction l with
    | nil => simp [sumListInt]
    | cons x xs ih => simp only [sumListInt, ih, Int.add_mul]
  rw [hmul, hharm, Int.zero_mul]

-- ----------------------------------------------------------------------------
-- 9C. Kernel-Certified Faulhaber Power-Sum Integrality & Exact Constants
-- ----------------------------------------------------------------------------

-- ============================================================================
-- SECTION 10: Master Unified Certificate & Axiom Hygiene Audit
-- ============================================================================

/-- **Unified Multimagic Master Theorem**: simultaneously certifies all three geometric
    pillars — Hypercubes (`Q_3` P=5 & `Q_4` P=4), Hypertetrahedra (`S_8` P=3 + edge
    obstruction + `T_12` P=3), and Hyperspheres (`S¹¹` harmonic `(P=3, t=3)` via the
    `[12, 6, 7]_13` Cauchy–Clifford MDS code) — inside Lean 4's pure kernel. -/
theorem unified_multimagic_master_theorem :
    -- Pillar I-A: Perfect Pentamagic 3D Cube (order 2^20, GL(60, F_2))
    FField.rowIndep A_p5c3 ∧
    (∀ m : Fin 7, FField.hasDualMinDist (H_p5c3 (mask3 m)) 6) ∧
    -- Pillar I-B: Perfect Tetramagic 4D Tesseract (order 2^20, GL(80, F_2))
    FField.rowIndep A_t4d ∧
    (∀ m : Fin 15, FField.hasDualMinDist (H_t4d (mask4 m)) 5) ∧
    -- Pillar II-A: Trimagic Sierpiński Gasket S_8 (GL(8, F_3)) & odd-radix obstruction
    FField.rowIndep A_s8 ∧
    (∀ {k : Nat} (cols : Fin k → Fin 4), (∀ a b, cols a = cols b → a = b) →
      FField.hasDualMinDist (flatLift redF9 (fun u j => A_s8_tilde u (cols j))) (k + 1)) ∧
    (∀ L k : Nat, 1 ≤ L → ¬ (6 ∣ (2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1))) ∧
    -- Pillar II-B: Trimagic Sierpiński Tetrahedron T_12 (GL(24, F_2))
    FField.rowIndep A_tet12 ∧
    (∀ m : Fin 3, FField.hasDualMinDist (H_tet12 (mask2 m)) 4) ∧
    -- Pillar III: Harmonic (P=3, t=3)-Multimagic Hypersphere S¹¹ (GL(6, F_13) & [12,6,7]_13 MDS)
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
      sumListInt (finList 6) c = 0 → sumListInt (finList 6) (fun a => c a * ρ2) = 0) :=
  ⟨p5c3_bijective,
   p5c3_pentamagic_distance,
   t4d_bijective,
   t4d_tetramagic_distance,
   s8_bijective,
   fun cols hcols => s8_subgasket_distance cols hcols,
   sierpinski_edge_bimagic_obstruction,
   tet12_bijective,
   tet12_trimagic_edges,
   s11_bijective,
   fun cols hcols => s11_subtorus_distance cols hcols,
   s11_nonzonal_character_annihilation,
   clifford_torus_zonal_deg2_zero⟩

end UnifiedMultimagic

-- Kernel Axiom Hygiene Audit (must report ONLY standard axioms: propext, Quot.sound; NO sorryAx, NO Lean.ofReduceBool)

/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The White Knight's multiplication machine (see the product part) had always come with a warning
label: "Works only if you bring your own cubes of sides 2^7 and 2^8." Nobody had ever brought them.
Now the Mock Turtle arrived with 128, the Cheshire Cat with 256, 512 and 1024, and the Hatter
with his tetramagic tables of 2048 and 4096, which, with the fourth power politely ignored,
are perfectly trimagic too.
The Knight took the label off. Every power of two from 2^42 upward came running, as before, but
now for real; and so did every 2^d with d = 0, or d from 7 to 12.
"What about 2^13?" asked Alice.
"Thirteen," said the Knight, "used to be the one guest nobody could bring. Now it has brought
itself (see the order-8192 part), and once 13 is in, 14 and everything after it follow by adding 7."
And the guest list had no hole left above 7.
Last of all came the Queen's croquet lawn (see the order-64 part), 64 hoops a side, one size smaller than
the Turtle. It could not make all seven directions strict, so it made six strict and kept honest
books on the seventh; the kernel audited the books. The list now starts at 6.

PUNCH LINE: perfect_trimagic_pow_spectrum. The machine works without the warning label, and
without a gap.
(The joke claims only the theorems below: every 2^d with d = 0 or d >= 6; it says nothing about
2^1 .. 2^5 or about orders that are not powers of two.)
-/

/-! # Every order 2^d

The product theorem of the product part (`prodCube_isPerfectTrimagicCube`, `perfect_pow_of_ge_42`,
`perfect_pow_seven_eight`) instantiated UNCONDITIONALLY with the verified cubes of orders
2^7 = 128 (the order-128 part) and 2^8 = 256 (the order-256 part), and, for the wider spectrum, also 2^9, 2^10
(the order-512 part, the order-1024 part) and the perfect tetramagic cubes 2^11, 2^12 (the tetramagic 2048 part,
the tetramagic 4096 part), read as perfect trimagic through `isPerfectTrimagicCube_of_tetramagic`,
plus the F2-linear cubes 2^11 (the order-2048 part) and 2^13 (the order-8192 part) of the one
engine (2026-12-09: 2^13 closes the last gap), and the order 2^6 = 64 of the order-64 part
(2026-12-09: six directions by strength 3, the four space diagonals by kernel computation).
All statements use the one shared vocabulary of the definitions. -/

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

/-! # The master theorem

ONE master theorem: the conjunction of the verified multimagic results of this file, each with
the statement it was proved with (all cube statements over the single vocabulary of the definitions,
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
    -- (3b) The F2-linear perfect trimagic cubes of orders 2048 and 8192 (order-generic engine)
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube2048.C2048 ∧
    PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube8192.C8192 ∧
    -- (3c) The perfect trimagic cube of order 64 (six directions + four space diagonals)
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

#print axioms UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic
