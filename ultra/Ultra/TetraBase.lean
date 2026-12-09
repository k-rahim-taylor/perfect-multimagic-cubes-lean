/-
PerfectTetramagic4096.lean
Lean 4 / Mathlib4 formalization of:
1. Binary expansion `beta`, valuation `nuNat`, and algebraic bijection `betaEquiv` for all m.
2. Bit-complement collapse: `beta m (bitComp m x) = beta m x + 1`.
3. Arbitrary-degree Walsh-Hadamard sufficiency: `MinDistGe d` implies exact power-sum
   invariance for every power `k < d` (in particular, `d = 5` gives tetramagic `k = 1, 2, 3, 4`).
4. Multi-hyperplane exclusion for invertible `3m x 3m` matrices over `F_2`.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PerfectTetramagic4096

/-! ## Section 1: Binary Expansion, Valuation, and Bit-Complement Collapse -/

/-- Binary digit expansion `β_m : Fin (2^m) → (Fin m → ZMod 2)`. -/
def beta (m : ℕ) (x : Fin (2 ^ m)) : Fin m → ZMod 2 :=
  fun j => ((x.val / 2 ^ j.val : ℕ) : ZMod 2)

/-- Natural-number binary valuation `ν_N(w) = ∑ r, val(w_r) * 2^r`. -/
def nuNat (N : ℕ) (w : Fin N → ZMod 2) : ℕ :=
  ∑ r : Fin N, (w r).val * 2 ^ r.val

/-- Integer binary valuation `ν_N(w) = ∑ r, val(w_r) * 2^r ∈ ℤ`. -/
def nuZ (N : ℕ) (w : Fin N → ZMod 2) : ℤ :=
  ∑ r : Fin N, ((w r).val : ℤ) * (2 : ℤ) ^ r.val

lemma nuNat_cast_int (N : ℕ) (w : Fin N → ZMod 2) :
    (nuNat N w : ℤ) = nuZ N w := by
  simp [nuNat, nuZ]

private lemma nuNat_succ (N : ℕ) (w : Fin (N + 1) → ZMod 2) :
    nuNat (N + 1) w = (w 0).val + 2 * nuNat N (fun i => w i.succ) := by
  unfold nuNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem nuNat_lt : ∀ (N : ℕ) (w : Fin N → ZMod 2), nuNat N w < 2 ^ N
  | 0, _ => by simp [nuNat]
  | N + 1, w => by
    have hlt := nuNat_lt N (fun i => w i.succ)
    have hb : (w 0).val < 2 := ZMod.val_lt (w 0)
    rw [nuNat_succ, pow_succ]
    omega

theorem nuNat_injective : ∀ (N : ℕ), Function.Injective (nuNat N)
  | 0 => fun _ _ _ => by funext i; exact Fin.elim0 i
  | N + 1 => fun w1 w2 h => by
    rw [nuNat_succ N w1, nuNat_succ N w2] at h
    have hb1 : (w1 0).val < 2 := ZMod.val_lt (w1 0)
    have hb2 : (w2 0).val < 2 := ZMod.val_lt (w2 0)
    have h0val : (w1 0).val = (w2 0).val := by omega
    have htail : nuNat N (fun i => w1 i.succ) = nuNat N (fun i => w2 i.succ) := by omega
    have htail_eq := nuNat_injective N htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail_eq j) i
    exact (ZMod.val_injective 2) h0val

private lemma nuNat_beta_aux :
    ∀ (m x : ℕ), x < 2 ^ m →
      nuNat m (fun j : Fin m => ((x / 2 ^ j.val : ℕ) : ZMod 2)) = x
  | 0, x, hx => by
    have hx0 : x = 0 := by simpa using hx
    simp [nuNat, hx0]
  | m + 1, x, hx => by
    rw [nuNat_succ]
    have h0 : (((x / 2 ^ (0 : Fin (m + 1)).val : ℕ) : ZMod 2)).val = x % 2 := by
      simp [ZMod.val_natCast]
    have htail_fn :
        (fun i : Fin m => ((x / 2 ^ i.succ.val : ℕ) : ZMod 2)) =
        (fun i : Fin m => (((x / 2) / 2 ^ i.val : ℕ) : ZMod 2)) := by
      funext i
      congr 1
      simp only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    have hx2 : x / 2 < 2 ^ m := by
      rw [pow_succ'] at hx
      omega
    rw [h0, htail_fn, nuNat_beta_aux m (x / 2) hx2]
    omega

/-- Algebraic bijection `Fin (2^m) ≃ (Fin m → ZMod 2)` for every `m : ℕ`. -/
def betaEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun := beta m
  invFun := fun v => ⟨nuNat m v, nuNat_lt m v⟩
  left_inv := fun x => by
    ext
    exact nuNat_beta_aux m x.val x.isLt
  right_inv := fun v =>
    nuNat_injective m (nuNat_beta_aux m (nuNat m v) (nuNat_lt m v))

/-- Bitwise complement `x ↦ 2^m - 1 - x` on `Fin (2^m)`. -/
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

/-- Bit-complement collapse: `β_m(2^m - 1 - x) = β_m(x) + 1_m` in `F_2^m`. -/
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

/-! ## Section 2: General Walsh-Hadamard Sufficiency (`MinDistGe d`) -/

/-- Minimum-distance `≥ d` condition: no `1 ≤ |S| < d` distinct rows sum to `0` in `F_2^m`. -/
def MinDistGe {ι : Type*} {m : ℕ} (d : ℕ) (D : Matrix ι (Fin m) (ZMod 2)) : Prop :=
  ∀ S : Finset ι, 1 ≤ S.card → S.card < d → (∑ i ∈ S, D i) ≠ 0

/-- Specialization to `d ≥ 5` (required for perfect tetramagic cubes, `k = 1, 2, 3, 4`). -/
abbrev MinDistGe5 {ι : Type*} {m : ℕ} (D : Matrix ι (Fin m) (ZMod 2)) : Prop :=
  MinDistGe 5 D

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
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  have hu1 : u j₀ = 1 := by
    have hne : u j₀ ≠ 0 := by simpa using hj₀
    revert hne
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
  have hflip : ∀ t : Fin m → ZMod 2, chi (dotProduct u (flip t)) = -chi (dotProduct u t) := by
    intro t
    have hfj : flip t j₀ = t j₀ + 1 := by simp [flip]
    have hdot : dotProduct u (flip t) = dotProduct u t + 1 := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest :
          ∑ x ∈ Finset.univ.erase j₀, u x * flip t x =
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
      -(∑ t : Fin m → ZMod 2, chi (dotProduct u t)) := by
    calc (∑ t : Fin m → ZMod 2, chi (dotProduct u t))
      _ = ∑ t : Fin m → ZMod 2, chi (dotProduct u (flip t)) := (Equiv.sum_comp flip _).symm
      _ = ∑ t : Fin m → ZMod 2, -chi (dotProduct u t) :=
          Finset.sum_congr rfl fun t _ => hflip t
      _ = -(∑ t : Fin m → ZMod 2, chi (dotProduct u t)) := by
          rw [Finset.sum_neg_distrib]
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

/-- Equicardinality of affine fibers across any two `MinDistGe d` direction matrices and offsets. -/
theorem fiber_invariant_of_minDistGe {m N d : ℕ}
    (D1 D2 : Matrix (Fin N) (Fin m) (ZMod 2))
    (hD1 : MinDistGe d D1) (hD2 : MinDistGe d D2)
    (c1 c2 : Fin N → ZMod 2) (S : Finset (Fin N)) (hS : S.card < d) :
    (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D1.mulVec t r + c1 r).val : ℤ)) =
    (∑ t : Fin m → ZMod 2, ∏ r ∈ S, ((D2.mulVec t r + c2 r).val : ℤ)) := by
  have h1 := scaled_fiber_eq_two_pow D1 hD1 c1 S hS
  have h2 := scaled_fiber_eq_two_pow D2 hD2 c2 S hS
  have hne : (2 : ℤ) ^ S.card ≠ 0 := pow_ne_zero _ (by decide)
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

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
  have hcard : (Finset.univ.image f).card < d := by
    have hle : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact lt_of_le_of_lt hle hk
  exact fiber_invariant_of_minDistGe D1 D2 hD1 hD2 c1 c2 (Finset.univ.image f) hcard

/-! ## Section 3: Fano-Pencil Block Matrices and Multi-Hyperplane Exclusion -/

/-- Horizontal block matrix `M = [B_0 | B_1 | B_2]` of size `3m × 3m` over `F_2`. -/
def blockMat {m : ℕ} (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) :
    Matrix (Fin (3 * m)) (Fin 3 × Fin m) (ZMod 2) :=
  fun i (k, j) => B k i j

/-- Direction matrix `D(d) = d_0 B_0 + d_1 B_1 + d_2 B_2`. -/
def dirMat {m : ℕ} (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (d : Fin 3 → ZMod 2) : Matrix (Fin (3 * m)) (Fin m) (ZMod 2) :=
  fun i j => ∑ k : Fin 3, d k * B k i j

/-- Kronecker block vector `d ⊗ v ∈ (F_2^m)^3`. -/
def kronVec {m : ℕ} (d : Fin 3 → ZMod 2) (v : Fin m → ZMod 2) : Fin 3 × Fin m → ZMod 2 :=
  fun (k, j) => d k * v j

/-- A direction matrix `D` lies in an affine hyperplane iff `D v = 1_{3m}` for some `v ≠ 0`. -/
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

/-- Multi-Hyperplane Exclusion: at most one direction matrix `D(d)` of an invertible `blockMat B`
can lie in an affine hyperplane. -/
theorem multi_hyperplane_exclusion {m : ℕ}
    (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hBij : Function.Bijective (blockMat B).mulVec)
    {d1 d2 : Fin 3 → ZMod 2}
    (h1 : InAffineHyperplane (dirMat B d1))
    (h2 : InAffineHyperplane (dirMat B d2)) :
    d1 = d2 := by
  by_contra hne
  obtain ⟨v1, hv1_ne, hv1_eq⟩ := h1
  obtain ⟨v2, hv2_ne, hv2_eq⟩ := h2
  let w : Fin 3 × Fin m → ZMod 2 := kronVec d1 v1 + kronVec d2 v2
  have hw_ne : w ≠ 0 := by
    obtain ⟨k, hdk⟩ := Function.ne_iff.mp hne
    have hcases : (d1 k = 1 ∧ d2 k = 0) ∨ (d1 k = 0 ∧ d2 k = 1) := by
      revert hdk
      generalize d1 k = a
      generalize d2 k = b
      revert a b
      decide
    rcases hcases with ⟨ha1, ha0⟩ | ⟨ha0, ha1⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv1_ne
      intro hw0
      have hkj : w (k, j) = 0 := congrFun hw0 (k, j)
      simp only [w, Pi.add_apply, kronVec, ha1, ha0, one_mul, zero_mul, add_zero] at hkj
      exact hj hkj
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv2_ne
      intro hw0
      have hkj : w (k, j) = 0 := congrFun hw0 (k, j)
      simp only [w, Pi.add_apply, kronVec, ha1, ha0, one_mul, zero_mul, zero_add] at hkj
      exact hj hkj
  have hw_ker : (blockMat B).mulVec w = 0 := by
    simp only [w, Matrix.mulVec_add, blockMat_mulVec_kronVec, hv1_eq, hv2_eq]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    decide
  have hEq : (blockMat B).mulVec w = (blockMat B).mulVec 0 := by
    rw [hw_ker, Matrix.mulVec_zero]
  exact hw_ne (hBij.1 hEq)

end PerfectTetramagic4096
