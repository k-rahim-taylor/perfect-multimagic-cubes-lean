/-
  PerfectTrimagic128.lean
  Lean 4 / Mathlib4 formalization of:
  1. Bit-complement collapse & Walsh-Hadamard d >= 4 power-sum invariance (k = 1, 2, 3).
  2. Multi-hyperplane exclusion for invertible 3m x 3m F_2-block matrices.
  3. Z/7Z-block-circulant impossibility at m = 7 via CRT over F_2 x F_8 x F_8.
  Port 2026-12-05 to Lean v4.35.0 + Mathlib v4.35.0 (56a005855): matrix rows are summed entrywise
  (proof helpers MinDistGe4, MinDistGe4Check and their proofs); the statement definitions are unchanged.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace PerfectTrimagic128

/-! ## Section 1: Binary Expansion and Bit-Complement Collapse -/

/-- Binary digit expansion β_m : Fin (2^m) → (Fin m → ZMod 2). -/
def beta (m : ℕ) (x : Fin (2 ^ m)) : Fin m → ZMod 2 :=
  fun j => ((x.val / 2 ^ j.val : ℕ) : ZMod 2)

/-- Bitwise complement x ↦ 2^m - 1 - x on Fin (2^m). -/
def bitComp (m : ℕ) (x : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1 - x.val, by
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    omega⟩

private lemma div_comp_add (m j x : ℕ) (hx : x < 2 ^ m) (hj : j < m) :
    (2 ^ m - 1 - x) / 2 ^ j + x / 2 ^ j = 2 ^ (m - j) - 1 := by
  have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hmod : (x / 2 ^ j) * 2 ^ j + x % 2 ^ j = x := by
    rw [mul_comm]
    exact Nat.div_add_mod x (2 ^ j)
  have hlt := Nat.mod_lt x hpos
  have hq : x / 2 ^ j < 2 ^ (m - j) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact hx
  have h1 : 1 ≤ 2 ^ (m - j) := Nat.one_le_pow _ _ (by decide)
  have hmul : (2 ^ (m - j) - 1 - x / 2 ^ j) * 2 ^ j + (x / 2 ^ j) * 2 ^ j =
      (2 ^ (m - j) - 1) * 2 ^ j := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hq)]
  have hmul2 : (2 ^ (m - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ m := by
    rw [hpow, Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ h1
  have hrew : 2 ^ m - 1 - x =
      (2 ^ j - 1 - x % 2 ^ j) + (2 ^ (m - j) - 1 - x / 2 ^ j) * 2 ^ j := by
    omega
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  omega

/-- Bit-complement collapse: β_m(2^m - 1 - x) = β_m(x) + 1_m in F_2^m. -/
theorem beta_bitComp (m : ℕ) (x : Fin (2 ^ m)) :
    beta m (bitComp m x) = beta m x + fun _ => 1 := by
  funext j
  simp only [beta, bitComp, Pi.add_apply]
  have hsum := div_comp_add m j.val x.val x.isLt j.isLt
  have hodd : (2 ^ (m - j.val) - 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt j.isLt)
    rw [hk, pow_succ]
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  have hcast : (((2 ^ m - 1 - x.val) / 2 ^ j.val : ℕ) : ZMod 2) +
      ((x.val / 2 ^ j.val : ℕ) : ZMod 2) = 1 := by
    rw [← Nat.cast_add, hsum, ← ZMod.natCast_mod, hodd]
    simp
  revert hcast
  generalize (((2 ^ m - 1 - x.val) / 2 ^ j.val : ℕ) : ZMod 2) = a
  generalize ((x.val / 2 ^ j.val : ℕ) : ZMod 2) = b
  revert a b
  decide

/-! ## Section 2: Walsh-Hadamard Proof of d >= 4 Sufficiency (k = 1, 2, 3) -/

/-- Minimum-distance >= 4 condition: no 1, 2, or 3 distinct rows sum to 0 in F_2^m. -/
def MinDistGe4 {ι : Type*} {m : ℕ} (D : Matrix ι (Fin m) (ZMod 2)) : Prop :=
  ∀ S : Finset ι, 1 ≤ S.card → S.card ≤ 3 → (fun j => ∑ i ∈ S, D i j) ≠ 0

/-- Binary integer valuation ν_N(w) = ∑ r, val(w_r) * 2^r ∈ ℤ. -/
def nuZ (N : ℕ) (w : Fin N → ZMod 2) : ℤ :=
  ∑ r : Fin N, ((w r).val : ℤ) * (2 : ℤ) ^ r.val

/-- Additive character χ(b) = (-1)^{val(b)} ∈ ℤ. -/
def chi (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  revert a b; decide

private lemma two_mul_val_eq (b : ZMod 2) : 2 * (b.val : ℤ) = (- chi b) + 1 := by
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

/-- Character orthogonality over F_2^m: ∑_t χ(u · t) = 0 for every u ≠ 0. -/
private lemma sum_chi_dot_eq_zero {m : ℕ} {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    (∑ t : Fin m → ZMod 2, chi (dotProduct u t)) = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  have hu1 : u j₀ = 1 := by
    have hne0 : u j₀ ≠ 0 := by simpa using hj₀
    revert hne0
    generalize u j₀ = a
    revert a
    decide
  let flip : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
    { toFun := fun t => Function.update t j₀ (t j₀ + 1)
      invFun := fun t => Function.update t j₀ (t j₀ + 1)
      left_inv := fun t => by
        funext j
        by_cases h : j = j₀
        · subst h
          simp only [Function.update_self]
          generalize t j = a
          revert a
          decide
        · simp [Function.update_of_ne h]
      right_inv := fun t => by
        funext j
        by_cases h : j = j₀
        · subst h
          simp only [Function.update_self]
          generalize t j = a
          revert a
          decide
        · simp [Function.update_of_ne h] }
  have hflip : ∀ t : Fin m → ZMod 2, chi (dotProduct u (flip t)) = - chi (dotProduct u t) := by
    intro t
    have hfj : flip t j₀ = t j₀ + 1 := by simp [flip]
    have hdot : dotProduct u (flip t) = dotProduct u t + 1 := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : ∑ x ∈ Finset.univ.erase j₀, u x * flip t x =
          ∑ x ∈ Finset.univ.erase j₀, u x * t x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ j₀ := (Finset.mem_erase.mp hx).1
        simp [flip, Function.update_of_ne hne]
      rw [hrest, hfj, hu1]
      ring
    rw [hdot, chi_add]
    have h1 : chi 1 = -1 := by decide
    rw [h1]; ring
  have heq : (∑ t : Fin m → ZMod 2, chi (dotProduct u t)) =
      - (∑ t : Fin m → ZMod 2, chi (dotProduct u t)) := by
    calc (∑ t : Fin m → ZMod 2, chi (dotProduct u t))
        = ∑ t : Fin m → ZMod 2, chi (dotProduct u (flip t)) := (Equiv.sum_comp flip _).symm
      _ = ∑ t : Fin m → ZMod 2, - chi (dotProduct u t) := by
          refine Finset.sum_congr rfl fun t _ => hflip t
      _ = - ∑ t : Fin m → ZMod 2, chi (dotProduct u t) := by
          rw [Finset.sum_neg_distrib]
  omega

/-- Scaled affine fiber count is identically 2^m for any |S| ≤ 3 whenever MinDistGe4 D holds. -/
theorem scaled_fiber_eq_two_pow {m N : ℕ}
    (D : Matrix (Fin N) (Fin m) (ZMod 2)) (hD : MinDistGe4 D)
    (c : Fin N → ZMod 2) (S : Finset (Fin N)) (hS : S.card ≤ 3) :
    (2 : ℤ) ^ S.card * (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D.mulVec t r + c r).val : ℤ)) =
      (2 : ℤ) ^ m := by
  classical
  have hstep1 :
      (2 : ℤ) ^ S.card * (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D.mulVec t r + c r).val : ℤ)) =
      ∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((- chi (D.mulVec t r + c r)) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => two_mul_val_eq _
  rw [hstep1]
  have hstep2 :
      (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((- chi (D.mulVec t r + c r)) + 1)) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ r ∈ T, chi (c r)) *
        (∑ t : Fin m → ZMod 2, chi (dotProduct (fun j => ∑ r ∈ T, D r j) t)) := by
    calc (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((- chi (D.mulVec t r + c r)) + 1))
        = ∑ t : Fin m → ZMod 2, ∑ T ∈ S.powerset,
            (∏ r ∈ T, - chi (D.mulVec t r + c r)) * (∏ _r ∈ S \ T, (1 : ℤ)) := by
          refine Finset.sum_congr rfl fun t _ => Finset.prod_add _ _ S
      _ = ∑ T ∈ S.powerset, ∑ t : Fin m → ZMod 2, ∏ r ∈ T, - chi (D.mulVec t r + c r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun t _ => by
            simp only [Finset.prod_const_one, mul_one]
      _ = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * (∏ r ∈ T, chi (c r)) *
            (∑ t : Fin m → ZMod 2, chi (dotProduct (fun j => ∑ r ∈ T, D r j) t)) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.prod_neg]
          have hmul : (∏ r ∈ T, chi (D.mulVec t r + c r)) =
              (∏ r ∈ T, chi (c r)) * (∏ r ∈ T, chi (D.mulVec t r)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by rw [chi_add, mul_comm]
          have hdot : (∏ r ∈ T, chi (D.mulVec t r)) = chi (dotProduct (fun j => ∑ r ∈ T, D r j) t) := by
            rw [← chi_sum]
            congr 1
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
          rw [hmul, hdot]
          ring
  rw [hstep2]
  rw [Finset.sum_eq_single (∅ : Finset (Fin N))]
  · have hzero_lam : ∀ t : Fin m → ZMod 2, dotProduct (fun _ : Fin m => (0 : ZMod 2)) t = 0 := by
      intro t; simp [dotProduct]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
      hzero_lam, chi, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin]
    all_goals norm_cast
  · intro T hT hTne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have h1 : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
    have h3 : T.card ≤ 3 := le_trans (Finset.card_le_card hTsub) hS
    rw [sum_chi_dot_eq_zero (hD T h1 h3), mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset S) h

/-- Equicardinality of affine fibers across any two d >= 4 direction matrices and offsets. -/
theorem fiber_invariant_of_minDistGe4 {m N : ℕ}
    (D₁ D₂ : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD₁ : MinDistGe4 D₁) (hD₂ : MinDistGe4 D₂)
    (c₁ c₂ : Fin N → ZMod 2) (S : Finset (Fin N)) (hS : S.card ≤ 3) :
    (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D₁.mulVec t r + c₁ r).val : ℤ)) =
      (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D₂.mulVec t r + c₂ r).val : ℤ)) := by
  have h1 := scaled_fiber_eq_two_pow D₁ hD₁ c₁ S hS
  have h2 := scaled_fiber_eq_two_pow D₂ hD₂ c₂ S hS
  have hne : (2 : ℤ) ^ S.card ≠ 0 := pow_ne_zero _ (by decide)
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma val_prod_pair {N : ℕ} (w : Fin N → ZMod 2) (r₁ r₂ : Fin N) :
    ((w r₁).val : ℤ) * ((w r₂).val : ℤ) =
      ∏ r ∈ ({r₁, r₂} : Finset (Fin N)), ((w r).val : ℤ) := by
  by_cases h : r₁ = r₂
  · rw [← h, Finset.insert_eq_of_mem (Finset.mem_singleton_self r₁), Finset.prod_singleton]
    exact val_mul_self (w r₁)
  · simp [h]

private lemma val_prod_triple {N : ℕ} (w : Fin N → ZMod 2) (r₁ r₂ r₃ : Fin N) :
    ((w r₁).val : ℤ) * ((w r₂).val : ℤ) * ((w r₃).val : ℤ) =
      ∏ r ∈ ({r₁, r₂, r₃} : Finset (Fin N)), ((w r).val : ℤ) := by
  by_cases h12 : r₁ = r₂ <;> by_cases h13 : r₁ = r₃ <;> by_cases h23 : r₂ = r₃
  · rw [← h12, ← h13, Finset.insert_eq_of_mem (Finset.mem_insert_self r₁ {r₁}),
      Finset.insert_eq_of_mem (Finset.mem_singleton_self r₁), Finset.prod_singleton,
      val_mul_self, val_mul_self]
  · exact absurd (h12.symm.trans h13) h23
  · exact absurd (h12.trans h23) h13
  · have hn : r₁ ∉ ({r₃} : Finset (Fin N)) := by
      rw [Finset.mem_singleton]; exact h13
    rw [← h12, Finset.insert_eq_of_mem (Finset.mem_insert_self r₁ {r₃}),
      Finset.prod_insert hn, Finset.prod_singleton, val_mul_self]
  · exact absurd (h13.trans h23.symm) h12
  · have hn : r₂ ∉ ({r₁} : Finset (Fin N)) := by
      rw [Finset.mem_singleton]; exact fun h => h12 h.symm
    rw [← h13, Finset.insert_eq_of_mem (show r₁ ∈ insert r₂ ({r₁} : Finset (Fin N)) from
        Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁)),
      Finset.prod_insert hn, Finset.prod_singleton]
    have hv := val_mul_self (w r₁)
    linear_combination ((w r₂).val : ℤ) * hv
  · have hn : r₁ ∉ ({r₂} : Finset (Fin N)) := by
      rw [Finset.mem_singleton]; exact h12
    rw [← h23, Finset.insert_eq_of_mem (Finset.mem_singleton_self r₂),
      Finset.prod_insert hn, Finset.prod_singleton, mul_assoc, val_mul_self]
  · simp [h12, h13, h23, mul_assoc]

/-- Trimagic Power-Sum Invariance (k = 1): identical 1st-power line sums across all d >= 4 lines. -/
theorem power_sum_invariant_k1 {m N : ℕ}
    (D₁ D₂ : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD₁ : MinDistGe4 D₁) (hD₂ : MinDistGe4 D₂) (c₁ c₂ : Fin N → ZMod 2) :
    (∑ t : Fin m → ZMod 2, nuZ N (D₁.mulVec t + c₁)) =
      (∑ t : Fin m → ZMod 2, nuZ N (D₂.mulVec t + c₂)) := by
  have hL : ∀ (D : Matrix (Fin N) (Fin m) (ZMod 2)) (c : Fin N → ZMod 2),
      (∑ t : Fin m → ZMod 2, nuZ N (D.mulVec t + c)) =
        ∑ r : Fin N, (2 : ℤ) ^ r.val *
          (∑ t : Fin m → ZMod 2, ((D.mulVec t r + c r).val : ℤ)) := by
    intro D c
    simp only [nuZ, Pi.add_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have key : ∀ r : Fin N,
      (∑ t : Fin m → ZMod 2, ((D₁.mulVec t r + c₁ r).val : ℤ)) =
        ∑ t : Fin m → ZMod 2, ((D₂.mulVec t r + c₂ r).val : ℤ) := by
    intro r
    have h := fiber_invariant_of_minDistGe4 D₁ D₂ hD₁ hD₂ c₁ c₂ {r}
      (by simp)
    simpa only [Finset.prod_singleton] using h
  rw [hL D₁ c₁, hL D₂ c₂]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [key r]

/-- Trimagic Power-Sum Invariance (k = 2): identical 2nd-power line sums across all d >= 4 lines. -/
theorem power_sum_invariant_k2 {m N : ℕ}
    (D₁ D₂ : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD₁ : MinDistGe4 D₁) (hD₂ : MinDistGe4 D₂) (c₁ c₂ : Fin N → ZMod 2) :
    (∑ t : Fin m → ZMod 2, (nuZ N (D₁.mulVec t + c₁)) ^ 2) =
      (∑ t : Fin m → ZMod 2, (nuZ N (D₂.mulVec t + c₂)) ^ 2) := by
  have hexp : ∀ (D : Matrix (Fin N) (Fin m) (ZMod 2)) (c : Fin N → ZMod 2),
      (∑ t : Fin m → ZMod 2, (nuZ N (D.mulVec t + c)) ^ 2) =
      ∑ r₁ : Fin N, ∑ r₂ : Fin N, (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val *
        (∑ t : Fin m → ZMod 2, ∏ r ∈ ({r₁, r₂} : Finset (Fin N)),
          ((D.mulVec t r + c r).val : ℤ)) := by
    intro D c
    simp only [sq, nuZ, Pi.add_apply]
    calc (∑ t : Fin m → ZMod 2,
            (∑ r₁ : Fin N, ((D.mulVec t r₁ + c r₁).val : ℤ) * (2 : ℤ) ^ r₁.val) *
            (∑ r₂ : Fin N, ((D.mulVec t r₂ + c r₂).val : ℤ) * (2 : ℤ) ^ r₂.val))
        = ∑ t : Fin m → ZMod 2, ∑ r₁ : Fin N, ∑ r₂ : Fin N,
            (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val *
            (∏ r ∈ ({r₁, r₂} : Finset (Fin N)), ((D.mulVec t r + c r).val : ℤ)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          have key : ((D.mulVec t r₁ + c r₁).val : ℤ) * ((D.mulVec t r₂ + c r₂).val : ℤ) =
              ∏ r ∈ ({r₁, r₂} : Finset (Fin N)), ((D.mulVec t r + c r).val : ℤ) :=
            val_prod_pair (D.mulVec t + c) r₁ r₂
          rw [← key]
          ring
      _ = ∑ r₁ : Fin N, ∑ r₂ : Fin N, (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val *
            (∑ t : Fin m → ZMod 2, ∏ r ∈ ({r₁, r₂} : Finset (Fin N)),
              ((D.mulVec t r + c r).val : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => (Finset.mul_sum _ _ _).symm
  rw [hexp D₁ c₁, hexp D₂ c₂]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1
  have hcard : ({r₁, r₂} : Finset (Fin N)).card ≤ 3 := by
    calc ({r₁, r₂} : Finset (Fin N)).card ≤ ({r₂} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by simp
  exact fiber_invariant_of_minDistGe4 D₁ D₂ hD₁ hD₂ c₁ c₂ {r₁, r₂} hcard

/-- Trimagic Power-Sum Invariance (k = 3): identical 3rd-power line sums across all d >= 4 lines. -/
theorem power_sum_invariant_k3 {m N : ℕ}
    (D₁ D₂ : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD₁ : MinDistGe4 D₁) (hD₂ : MinDistGe4 D₂) (c₁ c₂ : Fin N → ZMod 2) :
    (∑ t : Fin m → ZMod 2, (nuZ N (D₁.mulVec t + c₁)) ^ 3) =
      (∑ t : Fin m → ZMod 2, (nuZ N (D₂.mulVec t + c₂)) ^ 3) := by
  have hexp : ∀ (D : Matrix (Fin N) (Fin m) (ZMod 2)) (c : Fin N → ZMod 2),
      (∑ t : Fin m → ZMod 2, (nuZ N (D.mulVec t + c)) ^ 3) =
      ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
        (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val * (2 : ℤ) ^ r₃.val *
        (∑ t : Fin m → ZMod 2, ∏ r ∈ ({r₁, r₂, r₃} : Finset (Fin N)),
          ((D.mulVec t r + c r).val : ℤ)) := by
    intro D c
    have hpow3 : ∀ x : ℤ, x ^ 3 = x * x * x := fun x => by ring
    simp only [hpow3, nuZ, Pi.add_apply]
    calc (∑ t : Fin m → ZMod 2,
            (∑ r₁ : Fin N, ((D.mulVec t r₁ + c r₁).val : ℤ) * (2 : ℤ) ^ r₁.val) *
            (∑ r₂ : Fin N, ((D.mulVec t r₂ + c r₂).val : ℤ) * (2 : ℤ) ^ r₂.val) *
            (∑ r₃ : Fin N, ((D.mulVec t r₃ + c r₃).val : ℤ) * (2 : ℤ) ^ r₃.val))
        = ∑ t : Fin m → ZMod 2, ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
            (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val * (2 : ℤ) ^ r₃.val *
            (∏ r ∈ ({r₁, r₂, r₃} : Finset (Fin N)), ((D.mulVec t r + c r).val : ℤ)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₃ _ => ?_
          have key := val_prod_triple (D.mulVec t + c) r₁ r₂ r₃
          simp only [Pi.add_apply] at key
          rw [← key]
          ring
      _ = ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
            (2 : ℤ) ^ r₁.val * (2 : ℤ) ^ r₂.val * (2 : ℤ) ^ r₃.val *
            (∑ t : Fin m → ZMod 2, ∏ r ∈ ({r₁, r₂, r₃} : Finset (Fin N)),
              ((D.mulVec t r + c r).val : ℤ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₃ _ => (Finset.mul_sum _ _ _).symm
  rw [hexp D₁ c₁, hexp D₂ c₂]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ =>
    Finset.sum_congr rfl fun r₃ _ => ?_
  congr 1
  have hcard : ({r₁, r₂, r₃} : Finset (Fin N)).card ≤ 3 := by
    calc ({r₁, r₂, r₃} : Finset (Fin N)).card
        ≤ ({r₂, r₃} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({r₃} : Finset (Fin N)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  exact fiber_invariant_of_minDistGe4 D₁ D₂ hD₁ hD₂ c₁ c₂ {r₁, r₂, r₃} hcard

/-! ## Section 3: Theorem 1 (Multi-Hyperplane Exclusion for Arbitrary m >= 1) -/

/-- Horizontal block matrix M = [B 0 | B 1 | B 2] of size 3m × 3m over F_2. -/
def blockMat {m : ℕ} (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) :
    Matrix (Fin (3 * m)) (Fin 3 × Fin m) (ZMod 2) :=
  fun i ⟨k, j⟩ => B k i j

/-- Direction matrix D(d) = d_0 B_0 + d_1 B_1 + d_2 B_2. -/
def dirMat {m : ℕ} (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (d : Fin 3 → ZMod 2) : Matrix (Fin (3 * m)) (Fin m) (ZMod 2) :=
  fun i j => ∑ k : Fin 3, d k * B k i j

/-- Kronecker block vector d ⊗ v ∈ (F_2^m)^3. -/
def kronVec {m : ℕ} (d : Fin 3 → ZMod 2) (v : Fin m → ZMod 2) : Fin 3 × Fin m → ZMod 2 :=
  fun ⟨k, j⟩ => d k * v j

/-- A direction matrix D lies in an affine hyperplane iff D v = 1_{3m} for some v ≠ 0. -/
def InAffineHyperplane {m : ℕ} (D : Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) : Prop :=
  ∃ v : Fin m → ZMod 2, v ≠ 0 ∧ D.mulVec v = fun _ => 1

private lemma blockMat_mulVec_kronVec {m : ℕ}
    (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (d : Fin 3 → ZMod 2) (v : Fin m → ZMod 2) :
    (blockMat B).mulVec (kronVec d v) = (dirMat B d).mulVec v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, blockMat, kronVec, dirMat]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/--
  Theorem 1 (Multi-Hyperplane Exclusion):
  For any invertible M = [A | B | C] ∈ GL_{3m}(F_2), at most one direction matrix
  D(d) can lie in an affine hyperplane.
-/
theorem multi_hyperplane_exclusion {m : ℕ}
    (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hBij : Function.Bijective (blockMat B).mulVec)
    {d₁ d₂ : Fin 3 → ZMod 2}
    (h₁ : InAffineHyperplane (dirMat B d₁))
    (h₂ : InAffineHyperplane (dirMat B d₂)) :
    d₁ = d₂ := by
  by_contra hne
  obtain ⟨v₁, hv₁_ne, hv₁_eq⟩ := h₁
  obtain ⟨v₂, hv₂_ne, hv₂_eq⟩ := h₂
  let w : Fin 3 × Fin m → ZMod 2 := kronVec d₁ v₁ + kronVec d₂ v₂
  have hw_ne : w ≠ 0 := by
    obtain ⟨k, hdk⟩ := Function.ne_iff.mp hne
    have hcases : (d₁ k = 1 ∧ d₂ k = 0) ∨ (d₁ k = 0 ∧ d₂ k = 1) := by
      revert hdk
      generalize d₁ k = a
      generalize d₂ k = b
      revert a b
      decide
    rcases hcases with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₁_ne
      intro hw0
      have hkj : w (k, j) = 0 := congrFun hw0 (k, j)
      simp only [w, Pi.add_apply, kronVec, h1, h0, one_mul, zero_mul, add_zero] at hkj
      exact hj hkj
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₂_ne
      intro hw0
      have hkj : w (k, j) = 0 := congrFun hw0 (k, j)
      simp only [w, Pi.add_apply, kronVec, h1, h0, one_mul, zero_mul, zero_add] at hkj
      exact hj hkj
  have hw_ker : (blockMat B).mulVec w = 0 := by
    simp only [w, Matrix.mulVec_add, blockMat_mulVec_kronVec, hv₁_eq, hv₂_eq]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    decide
  have hEq : (blockMat B).mulVec w = (blockMat B).mulVec 0 := by
    rw [hw_ker, Matrix.mulVec_zero]
  exact hw_ne (hBij.1 hEq)

/-! ## Section 4: Theorem 2 (Z/7Z-Block-Circulant Impossibility at m = 7) -/

/-- Explicit representation of F_8 = F_2[α]/(α^3 + α + 1) as Fin 3 → ZMod 2. -/
abbrev F8 := Fin 3 → ZMod 2

/-- Multiplication in F_8 = F_2[α]/(α^3 + α + 1). -/
def f8Mul (a b : F8) : F8 :=
  ![ a 0 * b 0 + a 1 * b 2 + a 2 * b 1,
     a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2,
     a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2 ]

/-- Field trace Tr_{F_8/F_2}(x_0 + x_1 α + x_2 α^2) = x_0. -/
def f8Tr (x : F8) : ZMod 2 := x 0

/-- Powers α^k for k ∈ ZMod 7. -/
def alphaPow (k : ZMod 7) : F8 :=
  match k.val with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![0, 1, 1]
  | 5 => ![1, 1, 1]
  | _ => ![1, 0, 1]

private lemma f8Mul_add_right (a b c : F8) : f8Mul a (b + c) = f8Mul a b + f8Mul a c := by
  funext i; fin_cases i <;> simp [f8Mul] <;> ring

private lemma f8Mul_add_left (a b c : F8) : f8Mul (a + b) c = f8Mul a c + f8Mul b c := by
  funext i; fin_cases i <;> simp [f8Mul] <;> ring

private lemma f8Mul_zero_right (a : F8) : f8Mul a 0 = 0 := by
  funext i; fin_cases i <;> simp [f8Mul]

private lemma f8Mul_zero_left (b : F8) : f8Mul 0 b = 0 := by
  funext i; fin_cases i <;> simp [f8Mul]

private lemma f8Mul_smul_right (a b : F8) (s : ZMod 2) :
    f8Mul a (s • b) = s • f8Mul a b := by
  funext i; fin_cases i <;> simp [f8Mul] <;> ring

private lemma f8Mul_sum_right {ι : Type*} (a : F8) (s : Finset ι) (f : ι → F8) :
    f8Mul a (∑ i ∈ s, f i) = ∑ i ∈ s, f8Mul a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f8Mul_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, f8Mul_add_right, ih]

private lemma f8Tr_add (a b : F8) : f8Tr (a + b) = f8Tr a + f8Tr b := rfl

private lemma f8Tr_sum {ι : Type*} (s : Finset ι) (f : ι → F8) :
    f8Tr (∑ i ∈ s, f i) = ∑ i ∈ s, f8Tr (f i) := by
  simp only [f8Tr, Finset.sum_apply]

private lemma f8Tr_smul (s : ZMod 2) (a : F8) : f8Tr (s • a) = s * f8Tr a := rfl

private lemma alphaPow_add (k₁ k₂ : ZMod 7) :
    f8Mul (alphaPow k₁) (alphaPow k₂) = alphaPow (k₁ + k₂) := by
  revert k₁ k₂; decide

private lemma f8Mul_assoc (a b c : F8) :
    f8Mul (f8Mul a b) c = f8Mul a (f8Mul b c) := by
  funext i; fin_cases i <;> simp [f8Mul] <;> ring

private lemma exists_alphaPow_of_ne_zero (x : F8) (hx : x ≠ 0) :
    ∃ k : ZMod 7, x = alphaPow k := by
  revert x hx; decide

private lemma tr_kernel (s : ZMod 7) :
    1 + f8Tr (alphaPow s) + f8Tr (alphaPow (-s)) = if s = 0 then 1 else 0 := by
  revert s; decide

/-- Cyclic shift (S_r g)(j) = g(j - r) on ZMod 7 → ZMod 2. -/
def cShift (r : ZMod 7) (g : ZMod 7 → ZMod 2) : ZMod 7 → ZMod 2 :=
  fun j => g (j - r)

/-- Augmentation (parity) map ε(g) = ∑_j g(j) ∈ F_2. -/
def eps (g : ZMod 7 → ZMod 2) : ZMod 2 := ∑ j : ZMod 7, g j

/-- First F_8 spectral coordinate φ_1(g) = ∑_j g(j) α^j. -/
def phi1 (g : ZMod 7 → ZMod 2) : F8 := ∑ j : ZMod 7, g j • alphaPow j

/-- Second F_8 spectral coordinate φ_2(g) = ∑_j g(j) α^{-j}. -/
def phi2 (g : ZMod 7 → ZMod 2) : F8 := ∑ j : ZMod 7, g j • alphaPow (-j)

private lemma eps_add (f g : ZMod 7 → ZMod 2) : eps (f + g) = eps f + eps g := by
  simp only [eps, Pi.add_apply, Finset.sum_add_distrib]

private lemma eps_cShift (r : ZMod 7) (g : ZMod 7 → ZMod 2) : eps (cShift r g) = eps g := by
  simpa [eps, cShift] using Equiv.sum_comp (Equiv.subRight r) g

private lemma phi1_add (f g : ZMod 7 → ZMod 2) : phi1 (f + g) = phi1 f + phi1 g := by
  simp only [phi1, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma phi2_add (f g : ZMod 7 → ZMod 2) : phi2 (f + g) = phi2 f + phi2 g := by
  simp only [phi2, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma phi1_cShift (r : ZMod 7) (g : ZMod 7 → ZMod 2) :
    phi1 (cShift r g) = f8Mul (alphaPow r) (phi1 g) := by
  unfold phi1
  rw [f8Mul_sum_right]
  have hre : ∑ j : ZMod 7, cShift r g j • alphaPow j
      = ∑ k : ZMod 7, g k • alphaPow (k + r) := by
    calc ∑ j : ZMod 7, cShift r g j • alphaPow j
        = ∑ k : ZMod 7, cShift r g (k + r) • alphaPow (k + r) :=
          (Equiv.sum_comp (Equiv.addRight r) (fun j => cShift r g j • alphaPow j)).symm
      _ = ∑ k : ZMod 7, g k • alphaPow (k + r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          show g (k + r - r) • alphaPow (k + r) = g k • alphaPow (k + r)
          rw [add_sub_cancel_right]
  refine hre.trans (Finset.sum_congr rfl fun k _ => ?_)
  show g k • alphaPow (k + r) = f8Mul (alphaPow r) (g k • alphaPow k)
  rw [f8Mul_smul_right, alphaPow_add, add_comm k r]

private lemma phi2_cShift (r : ZMod 7) (g : ZMod 7 → ZMod 2) :
    phi2 (cShift r g) = f8Mul (alphaPow (-r)) (phi2 g) := by
  unfold phi2 cShift
  rw [← Equiv.sum_comp (Equiv.addRight r), f8Mul_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, f8Mul_smul_right, alphaPow_add]
  congr 2; ring

/-- Exact inverse discrete Fourier formula over F_2[x]/(x^7 - 1) ≅ F_2 × F_8 × F_8. -/
private lemma crt_recover (g : ZMod 7 → ZMod 2) (j : ZMod 7) :
    eps g + f8Tr (f8Mul (alphaPow (-j)) (phi1 g)) + f8Tr (f8Mul (alphaPow j) (phi2 g)) = g j := by
  unfold eps phi1 phi2
  rw [f8Mul_sum_right, f8Mul_sum_right, f8Tr_sum, f8Tr_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ k : ZMod 7,
      g k + f8Tr (f8Mul (alphaPow (-j)) (g k • alphaPow k)) +
        f8Tr (f8Mul (alphaPow j) (g k • alphaPow (-k))) =
      g k * (if k - j = 0 then 1 else 0) := by
    intro k
    rw [f8Mul_smul_right, f8Mul_smul_right, f8Tr_smul, f8Tr_smul, alphaPow_add, alphaPow_add]
    have h1 : -j + k = k - j := by ring
    have h2 : j + -k = -(k - j) := by ring
    rw [h1, h2, ← tr_kernel (k - j)]
    ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    have hsub : k - j ≠ 0 := sub_ne_zero.mpr hne
    simp [hsub]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Injectivity of the CRT isomorphism Φ = (ε, φ_1, φ_2). -/
private lemma crt_injective (g : ZMod 7 → ZMod 2)
    (he : eps g = 0) (h1 : phi1 g = 0) (h2 : phi2 g = 0) : g = 0 := by
  funext j
  rw [← crt_recover g j, he, h1, h2, f8Mul_zero_right, f8Mul_zero_right]
  rfl

/-- Explicit discrete-logarithm triple witnesses covering all nonzero δ = k - l ∈ ZMod 7. -/
private lemma f8_triple_witness (k l : ZMod 7) (hne : k ≠ l) :
    (∃ u v : ZMod 7, u ≠ 0 ∧
      alphaPow 0 + alphaPow u + alphaPow (v + k) = 0 ∧
      alphaPow 0 + alphaPow (-u) + alphaPow (-(v + l)) = 0) ∨
    (∃ u v : ZMod 7, u ≠ 0 ∧
      alphaPow 0 + alphaPow u + alphaPow (v - k) = 0 ∧
      alphaPow 0 + alphaPow (-u) + alphaPow (-(v - l)) = 0) := by
  revert k l hne; decide

/-- 3 × 3 block-circulant matrix over F_2[x]/(x^7 - 1) of size 21 × 21. -/
def blockCircMat (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) :
    Matrix (Fin 3 × ZMod 7) (Fin 3 × ZMod 7) (ZMod 2) :=
  fun ⟨i, r⟩ ⟨k, j⟩ => cShift r (F i k) j

/-- Generator polynomial for block i of direction d. -/
def dirGen (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) (d : Fin 3 → ZMod 2) (i : Fin 3) :
    ZMod 7 → ZMod 2 :=
  fun j => ∑ k : Fin 3, d k * F i k j

/-- 21 × 7 direction matrix D(d) associated with a 3 × 3 block-circulant matrix. -/
def blockCircDir (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) (d : Fin 3 → ZMod 2) :
    Matrix (Fin 3 × ZMod 7) (ZMod 7) (ZMod 2) :=
  fun ⟨i, r⟩ j => cShift r (dirGen F d i) j

/-- Augmentation 3 × 3 matrix E_{ik} = ε(F_{ik}) ∈ M_3(F_2). -/
def augMat (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  fun i k => eps (F i k)

/-- Lifting c ∈ F_2^3 to the block-constant vector (c_0 1_7, c_1 1_7, c_2 1_7). -/
def liftConst (c : Fin 3 → ZMod 2) : Fin 3 × ZMod 7 → ZMod 2 :=
  fun ⟨k, _⟩ => c k

private lemma blockCircMat_mulVec_liftConst
    (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) (c : Fin 3 → ZMod 2) :
    (blockCircMat F).mulVec (liftConst c) = liftConst ((augMat F).mulVec c) := by
  funext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, blockCircMat, liftConst, augMat]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ∑ j : ZMod 7, cShift r (F i k) j * c k = eps (F i k) * c k := by
    rw [← Finset.sum_mul]
    congr 1
    exact eps_cShift r (F i k)
  first
    | exact hk
    | (simp only [blockCircMat, liftConst]; exact hk)
    | (simpa [blockCircMat, liftConst] using hk)

/-- Even-weight two-block obstruction: any two even-weight circulant blocks violate d >= 4. -/
private lemma even_two_blocks_violate
    (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2)) (d : Fin 3 → ZMod 2)
    (he1 : eps (dirGen F d 1) = 0) (he2 : eps (dirGen F d 2) = 0) :
    ¬ MinDistGe4 (blockCircDir F d) := by
  intro hDist
  set g₁ := dirGen F d 1
  set g₂ := dirGen F d 2
  -- Degenerate Case A: φ_1(g_1) = 0 or φ_2(g_1) = 0
  by_cases hb1 : phi1 g₁ = 0
  · by_cases hc1 : phi2 g₁ = 0
    · have hg0 : g₁ = 0 := crt_injective g₁ he1 hb1 hc1
      have hrow : (fun j => ∑ p ∈ ({(1, 0)} : Finset (Fin 3 × ZMod 7)), blockCircDir F d p j) = 0 := by
        funext j; simp [blockCircDir, cShift, g₁, hg0]
      exact hDist {(1, 0)} (by decide) (by decide) hrow
    · have hS : ({(1, 0), (1, 2), (1, 3)} : Finset (Fin 3 × ZMod 7)).card = 3 := by decide
      have hzero : cShift 0 g₁ + cShift 2 g₁ + cShift 3 g₁ = 0 := by
        apply crt_injective
        · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he1]; decide
        · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift, hb1,
              f8Mul_zero_right, f8Mul_zero_right, f8Mul_zero_right]; simp
        · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift,
              ← f8Mul_add_left, ← f8Mul_add_left]
          have hcoef : alphaPow (-0) + alphaPow (-2) + alphaPow (-3) = 0 := by decide
          rw [hcoef, f8Mul_zero_left]
      have hsum : (fun j => ∑ p ∈ ({(1, 0), (1, 2), (1, 3)} : Finset (Fin 3 × ZMod 7)),
          blockCircDir F d p j) = 0 := by
        funext j
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        have h := congrFun hzero j
        simp only [Pi.add_apply, Pi.zero_apply, g₁] at h
        simp only [blockCircDir, Pi.zero_apply]
        linear_combination h
      exact hDist _ (by omega) (by omega) hsum
  by_cases hc1 : phi2 g₁ = 0
  · have hS : ({(1, 0), (1, 1), (1, 3)} : Finset (Fin 3 × ZMod 7)).card = 3 := by decide
    have hzero : cShift 0 g₁ + cShift 1 g₁ + cShift 3 g₁ = 0 := by
      apply crt_injective
      · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he1]; decide
      · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift,
            ← f8Mul_add_left, ← f8Mul_add_left]
        have hcoef : alphaPow 0 + alphaPow 1 + alphaPow 3 = 0 := by decide
        rw [hcoef, f8Mul_zero_left]
      · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift, hc1,
            f8Mul_zero_right, f8Mul_zero_right, f8Mul_zero_right]; simp
    have hsum : (fun j => ∑ p ∈ ({(1, 0), (1, 1), (1, 3)} : Finset (Fin 3 × ZMod 7)),
        blockCircDir F d p j) = 0 := by
      funext j
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have h := congrFun hzero j
      simp only [Pi.add_apply, Pi.zero_apply, g₁] at h
      simp only [blockCircDir, Pi.zero_apply]
      linear_combination h
    exact hDist _ (by omega) (by omega) hsum
  -- Degenerate Case B: φ_1(g_2) = 0 or φ_2(g_2) = 0
  by_cases hb2 : phi1 g₂ = 0
  · by_cases hc2 : phi2 g₂ = 0
    · have hg0 : g₂ = 0 := crt_injective g₂ he2 hb2 hc2
      have hrow : (fun j => ∑ p ∈ ({(2, 0)} : Finset (Fin 3 × ZMod 7)), blockCircDir F d p j) = 0 := by
        funext j; simp [blockCircDir, cShift, g₂, hg0]
      exact hDist {(2, 0)} (by decide) (by decide) hrow
    · have hS : ({(2, 0), (2, 2), (2, 3)} : Finset (Fin 3 × ZMod 7)).card = 3 := by decide
      have hzero : cShift 0 g₂ + cShift 2 g₂ + cShift 3 g₂ = 0 := by
        apply crt_injective
        · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he2]; decide
        · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift, hb2,
              f8Mul_zero_right, f8Mul_zero_right, f8Mul_zero_right]; simp
        · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift,
              ← f8Mul_add_left, ← f8Mul_add_left]
          have hcoef : alphaPow (-0) + alphaPow (-2) + alphaPow (-3) = 0 := by decide
          rw [hcoef, f8Mul_zero_left]
      have hsum : (fun j => ∑ p ∈ ({(2, 0), (2, 2), (2, 3)} : Finset (Fin 3 × ZMod 7)),
          blockCircDir F d p j) = 0 := by
        funext j
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        have h := congrFun hzero j
        simp only [Pi.add_apply, Pi.zero_apply, g₂] at h
        simp only [blockCircDir, Pi.zero_apply]
        linear_combination h
      exact hDist _ (by omega) (by omega) hsum
  by_cases hc2 : phi2 g₂ = 0
  · have hS : ({(2, 0), (2, 1), (2, 3)} : Finset (Fin 3 × ZMod 7)).card = 3 := by decide
    have hzero : cShift 0 g₂ + cShift 1 g₂ + cShift 3 g₂ = 0 := by
      apply crt_injective
      · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he2]; decide
      · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift,
            ← f8Mul_add_left, ← f8Mul_add_left]
        have hcoef : alphaPow 0 + alphaPow 1 + alphaPow 3 = 0 := by decide
        rw [hcoef, f8Mul_zero_left]
      · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift, hc2,
            f8Mul_zero_right, f8Mul_zero_right, f8Mul_zero_right]; simp
    have hsum : (fun j => ∑ p ∈ ({(2, 0), (2, 1), (2, 3)} : Finset (Fin 3 × ZMod 7)),
        blockCircDir F d p j) = 0 := by
      funext j
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have h := congrFun hzero j
      simp only [Pi.add_apply, Pi.zero_apply, g₂] at h
      simp only [blockCircDir, Pi.zero_apply]
      linear_combination h
    exact hDist _ (by omega) (by omega) hsum
  -- Full-Support Case: all four spectral coordinates lie in F_8^\times = ⟨α⟩
  obtain ⟨p₁, hp₁⟩ := exists_alphaPow_of_ne_zero (phi1 g₁) hb1
  obtain ⟨q₁, hq₁⟩ := exists_alphaPow_of_ne_zero (phi2 g₁) hc1
  obtain ⟨p₂, hp₂⟩ := exists_alphaPow_of_ne_zero (phi1 g₂) hb2
  obtain ⟨q₂, hq₂⟩ := exists_alphaPow_of_ne_zero (phi2 g₂) hc2
  set k : ZMod 7 := p₂ - p₁
  set l : ZMod 7 := q₁ - q₂
  have hb_rel : phi1 g₂ = f8Mul (alphaPow k) (phi1 g₁) := by
    rw [hp₁, hp₂, alphaPow_add]; congr 1; simp [k]
  have hc_rel : phi2 g₂ = f8Mul (alphaPow (-l)) (phi2 g₁) := by
    rw [hq₁, hq₂, alphaPow_add]; congr 1; simp [l]
  by_cases hkl : k = l
  · -- Subcase δ = 0: two-row dependence S_k g_1 + S_0 g_2 = 0
    have hne : ((1 : Fin 3), k) ≠ ((2 : Fin 3), (0 : ZMod 7)) := by
      intro h; exact absurd (Prod.mk.inj h).1 (by decide)
    have hcard : ({((1 : Fin 3), k), ((2 : Fin 3), (0 : ZMod 7))} :
        Finset (Fin 3 × ZMod 7)).card = 2 := by
      rw [Finset.card_pair hne]
    have hzero : cShift k g₁ + cShift 0 g₂ = 0 := by
      apply crt_injective
      · rw [eps_add, eps_cShift, eps_cShift, he1, he2]; decide
      · rw [phi1_add, phi1_cShift, phi1_cShift, hb_rel, ← f8Mul_assoc, alphaPow_add, zero_add]
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        generalize f8Mul (alphaPow k) (phi1 g₁) i = a
        revert a
        decide
      · rw [phi2_add, phi2_cShift, phi2_cShift, hc_rel, ← f8Mul_assoc, alphaPow_add,
            neg_zero, zero_add, hkl]
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        generalize f8Mul (alphaPow (-l)) (phi2 g₁) i = a
        revert a
        decide
    have hsum : (fun j => ∑ p ∈ ({((1 : Fin 3), k), ((2 : Fin 3), (0 : ZMod 7))} :
        Finset (Fin 3 × ZMod 7)), blockCircDir F d p j) = 0 := by
      funext j
      rw [Finset.sum_pair hne]
      have h := congrFun hzero j
      simp only [Pi.add_apply, Pi.zero_apply, g₁, g₂] at h
      simp only [blockCircDir, Pi.zero_apply]
      linear_combination h
    exact hDist _ (by omega) (by omega) hsum
  · -- Subcase δ ≠ 0: three-row dependence from discrete-log witness
    rcases f8_triple_witness k l hkl with ⟨u, v, hu, h1, h2⟩ | ⟨u, v, hu, h1, h2⟩
    · have h0u : ((1 : Fin 3), (0 : ZMod 7)) ≠ ((1 : Fin 3), u) := by
        intro h; exact hu (Prod.mk.inj h).2.symm
      have h0v : ((1 : Fin 3), (0 : ZMod 7)) ≠ ((2 : Fin 3), v) := by
        intro h; exact absurd (Prod.mk.inj h).1 (by decide)
      have huv : ((1 : Fin 3), u) ≠ ((2 : Fin 3), v) := by
        intro h; exact absurd (Prod.mk.inj h).1 (by decide)
      let S : Finset (Fin 3 × ZMod 7) :=
        {((1 : Fin 3), (0 : ZMod 7)), ((1 : Fin 3), u), ((2 : Fin 3), v)}
      have hnot : ((1 : Fin 3), (0 : ZMod 7)) ∉
          ({((1 : Fin 3), u), ((2 : Fin 3), v)} : Finset (Fin 3 × ZMod 7)) := by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0u, h0v⟩
      have hcard : S.card = 3 := by
        have h2 := Finset.card_pair huv
        have h3 := Finset.card_insert_of_notMem hnot
        simp only [S]
        omega
      have hzero : cShift 0 g₁ + cShift u g₁ + cShift v g₂ = 0 := by
        apply crt_injective
        · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he1, he2]; decide
        · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift, hb_rel,
              ← f8Mul_assoc, alphaPow_add, ← f8Mul_add_left, ← f8Mul_add_left, h1, f8Mul_zero_left]
        · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift, hc_rel,
              ← f8Mul_assoc, alphaPow_add, ← f8Mul_add_left, ← f8Mul_add_left]
          have hneg : -v + -l = -(v + l) := by ring
          rw [neg_zero, hneg, h2, f8Mul_zero_left]
      have hsum : (fun j => ∑ p ∈ S, blockCircDir F d p j) = 0 := by
        funext j
        simp only [S]
        rw [Finset.sum_insert (by simp [h0u, h0v]), Finset.sum_pair huv]
        have h := congrFun hzero j
        simp only [Pi.add_apply, Pi.zero_apply, g₁, g₂] at h
        simp only [blockCircDir, Pi.zero_apply]
        linear_combination h
      exact hDist S (by omega) (by omega) hsum
    · have hb_rel' : phi1 g₁ = f8Mul (alphaPow (-k)) (phi1 g₂) := by
        rw [hp₁, hp₂, alphaPow_add]; congr 1; simp [k]
      have hc_rel' : phi2 g₁ = f8Mul (alphaPow l) (phi2 g₂) := by
        rw [hq₁, hq₂, alphaPow_add]; congr 1; simp [l]
      have h0u : ((2 : Fin 3), (0 : ZMod 7)) ≠ ((2 : Fin 3), u) := by
        intro h; exact hu (Prod.mk.inj h).2.symm
      have h0v : ((2 : Fin 3), (0 : ZMod 7)) ≠ ((1 : Fin 3), v) := by
        intro h; exact absurd (Prod.mk.inj h).1 (by decide)
      have huv : ((2 : Fin 3), u) ≠ ((1 : Fin 3), v) := by
        intro h; exact absurd (Prod.mk.inj h).1 (by decide)
      let S : Finset (Fin 3 × ZMod 7) :=
        {((2 : Fin 3), (0 : ZMod 7)), ((2 : Fin 3), u), ((1 : Fin 3), v)}
      have hnot : ((2 : Fin 3), (0 : ZMod 7)) ∉
          ({((2 : Fin 3), u), ((1 : Fin 3), v)} : Finset (Fin 3 × ZMod 7)) := by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0u, h0v⟩
      have hcard : S.card = 3 := by
        have h2 := Finset.card_pair huv
        have h3 := Finset.card_insert_of_notMem hnot
        simp only [S]
        omega
      have hzero : cShift 0 g₂ + cShift u g₂ + cShift v g₁ = 0 := by
        apply crt_injective
        · rw [eps_add, eps_add, eps_cShift, eps_cShift, eps_cShift, he1, he2]; decide
        · rw [phi1_add, phi1_add, phi1_cShift, phi1_cShift, phi1_cShift, hb_rel',
              ← f8Mul_assoc, alphaPow_add, ← f8Mul_add_left, ← f8Mul_add_left]
          have hsub : v + -k = v - k := by ring
          rw [hsub, h1, f8Mul_zero_left]
        · rw [phi2_add, phi2_add, phi2_cShift, phi2_cShift, phi2_cShift, hc_rel',
              ← f8Mul_assoc, alphaPow_add, ← f8Mul_add_left, ← f8Mul_add_left]
          have hsub : -v + l = -(v - l) := by ring
          rw [neg_zero, hsub, h2, f8Mul_zero_left]
      have hsum : (fun j => ∑ p ∈ S, blockCircDir F d p j) = 0 := by
        funext j
        simp only [S]
        rw [Finset.sum_insert (by simp [h0u, h0v]), Finset.sum_pair huv]
        have h := congrFun hzero j
        simp only [Pi.add_apply, Pi.zero_apply, g₁, g₂] at h
        simp only [blockCircDir, Pi.zero_apply]
        linear_combination h
      exact hDist S (by omega) (by omega) hsum

/--
  Theorem 2 (Z/7Z-Block-Circulant Impossibility at m = 7):
  No invertible 3 × 3 block-circulant matrix M ∈ GL_21(F_2) over F_2[x]/(x^7 - 1)
  can satisfy the 7-direction d >= 4 condition.
-/
theorem block_circulant_128_impossible
    (F : Fin 3 → Fin 3 → (ZMod 7 → ZMod 2))
    (hBij : Function.Bijective (blockCircMat F).mulVec) :
    ∃ d : Fin 3 → ZMod 2, d ≠ 0 ∧ ¬ MinDistGe4 (blockCircDir F d) := by
  have hAugInj : Function.Injective (augMat F).mulVec := by
    intro c₁ c₂ hEq
    have hLift : (blockCircMat F).mulVec (liftConst c₁) =
        (blockCircMat F).mulVec (liftConst c₂) := by
      rw [blockCircMat_mulVec_liftConst, blockCircMat_mulVec_liftConst, hEq]
    have hEqLift : liftConst c₁ = liftConst c₂ := hBij.1 hLift
    funext k
    exact congrFun hEqLift (k, 0)
  have hAugSurj : Function.Surjective (augMat F).mulVec :=
    Finite.injective_iff_surjective.mp hAugInj
  obtain ⟨d, hd⟩ := hAugSurj (fun i : Fin 3 => if i = 0 then 1 else 0)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 : (augMat F).mulVec d 0 = 1 := by simp [hd]
    rw [hd0, Matrix.mulVec_zero] at h0
    exact absurd h0 (by decide)
  have heps_eq : ∀ i : Fin 3, eps (dirGen F d i) = (augMat F).mulVec d i := by
    intro i
    simp only [eps, dirGen, Matrix.mulVec, dotProduct, augMat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have he1 : eps (dirGen F d 1) = 0 := by rw [heps_eq, hd]; decide
  have he2 : eps (dirGen F d 2) = 0 := by rw [heps_eq, hd]; decide
  exact ⟨d, hd_ne, even_two_blocks_violate F d he1 he2⟩

end PerfectTrimagic128
