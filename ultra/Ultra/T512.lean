/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Cheshire Cat had a grin of 128, and it was very pleased with it.
"Grow it," said the Queen of Hearts, "or off with your head."
"You cannot cut off a head," said the Cat, "when there is nothing but a grin."

So the grin grew: one more bit for each of x, y and z, 9 bits each, 27 rows of zeros and ones,
until the grin stretched 512 wide. Nothing else about the Cat changed: the same engine, the same
seven directions, the same rule that no row is zero, no two rows are equal, and no three cancel.
Only the witness matrix was new, and the kernel checked that it is invertible and that every
direction keeps its strength.
"Every line of me has the same sum," purred the Cat, "and the same sum of squares, and the same
sum of cubes. A grin that wide had better be balanced."
The Queen looked for a neck to cut and found only arithmetic.

PUNCH LINE: C512_isPerfectTrimagicCube, hence perfect_trimagic_cube_512.
The Cat vanished, but the 512-wide grin stayed, perfectly trimagic.
(The joke claims exactly the theorem: a perfect trimagic cube of order 512 exists.)
-/

module

public import Ultra.Defs
public import Ultra.Core

@[expose] public section


/-
  PerfectTrimagic512Witness.lean
  Formal verification of the order-512 witness (m = 9, N = 27):
  1. Verifies W * W_inv = 1 and W_inv * W = 1, yielding Function.Bijective W.mulVec.
  2. Reduces MinDistGe4 to pairwise/triple index checks and verifies all 7 nonzero directions.
  3. Defines the order-512 cube and proves all 7 directions share identical 1st, 2nd, and 3rd
     power sums for every affine offset.
-/


namespace PerfectTrimagic512Witness

open PerfectTrimagic128

/-- Order-512 witness rows (m = 9, N = 27, B1_spectrum/w_m9.txt) encoded as 27-bit integers [B0 (9b) | B1 (9b) | B2 (9b)]. -/
def witnessInts : Fin 27 → ℕ :=
  ![13774392, 57179874, 7453458, 87473710, 111146357, 24438613,
    107831965, 100226105, 77652729, 4574996, 120606041, 130328952,
    34742367, 94130599, 98693145, 41106132, 4868766, 85854657,
    4402052, 46656783, 15267740, 130947551, 67757958, 132015168,
    25548437, 48218537, 23623475]

/-- Explicit GF(2) inverse rows of `W`, encoded as 27-bit integers. -/
def witnessInvInts : Fin 27 → ℕ :=
  ![97015980, 110344728, 48429158, 14749518, 21327518, 98251562,
    121323437, 64889012, 35599115, 24499227, 77078564, 80172295,
    96581880, 109638064, 3107052, 23099213, 124033238, 22795776,
    10179615, 82766153, 38091834, 22096351, 102946211, 115424746,
    80497829, 45109029, 72366704]

/-- Extract bit `b` of natural number `n` as an element of `ZMod 2`. -/
def bitAt (n b : ℕ) : ZMod 2 := ((n / 2 ^ b : ℕ) : ZMod 2)

/-- The three 27 × 9 block matrices B_0, B_1, B_2 of the order-512 witness. -/
def witnessBlocks : Fin 3 → Matrix (Fin 27) (Fin 9) (ZMod 2) :=
  fun k i j => bitAt (witnessInts i) (9 * k.val + j.val)

/-- The 27 × 27 witness matrix W = [B_0 | B_1 | B_2]. -/
def W : Matrix (Fin 27) (Fin 3 × Fin 9) (ZMod 2) :=
  blockMat (m := 9) witnessBlocks

/-- The 27 × 27 inverse matrix W⁻¹. -/
def W_inv : Matrix (Fin 3 × Fin 9) (Fin 27) (ZMod 2) :=
  fun ⟨k, j⟩ i => bitAt (witnessInvInts ⟨9 * k.val + j.val, by omega⟩) i.val

/-! ## Section 1: Invertibility and Bijectivity of W -/

theorem W_mul_W_inv : W * W_inv = 1 := by
  decide +kernel

theorem W_inv_mul_W : W_inv * W = 1 := by
  decide +kernel

theorem W_bijective : Function.Bijective W.mulVec := by
  refine ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg W_inv.mulVec h
    simpa [Matrix.mulVec_mulVec, W_inv_mul_W] using h'
  · intro y
    refine ⟨W_inv.mulVec y, ?_⟩
    simp [Matrix.mulVec_mulVec, W_mul_W_inv]

/-! ## Section 2: Fast Decidable Criterion for MinDistGe4 -/

/-- Decidable triple-based characterization of MinDistGe4 on `Fin N`. -/
def MinDistGe4Check {m N : ℕ} (D : Matrix (Fin N) (Fin m) (ZMod 2)) : Prop :=
  (∀ i : Fin N, (fun c : Fin m => D i c) ≠ 0) ∧
  (∀ i j : Fin N, i < j → (fun c : Fin m => D i c + D j c) ≠ 0) ∧
  (∀ i j k : Fin N, i < j → j < k → (fun c : Fin m => D i c + D j c + D k c) ≠ 0)

instance {m N : ℕ} (D : Matrix (Fin N) (Fin m) (ZMod 2)) :
    Decidable (MinDistGe4Check D) := by
  unfold MinDistGe4Check
  infer_instance

theorem minDistGe4_of_check {m N : ℕ} (D : Matrix (Fin N) (Fin m) (ZMod 2))
    (h : MinDistGe4Check D) : MinDistGe4 D := by
  rcases h with ⟨h1, h2, h3⟩
  intro S hc1 hc3
  interval_cases hc : S.card
  · rcases Finset.card_eq_one.mp hc with ⟨i, rfl⟩
    have hs : (fun c : Fin m => ∑ x ∈ ({i} : Finset (Fin N)), D x c) = (fun c : Fin m => D i c) :=
      funext fun c => Finset.sum_singleton _ _
    exact fun hz => h1 i (hs.symm.trans hz)
  · rcases Finset.card_eq_two.mp hc with ⟨i, j, hij, rfl⟩
    have hs : (fun c : Fin m => ∑ x ∈ ({i, j} : Finset (Fin N)), D x c) =
        (fun c : Fin m => D i c + D j c) :=
      funext fun c => Finset.sum_pair hij
    intro hz
    have hz' : (fun c : Fin m => D i c + D j c) = 0 := hs.symm.trans hz
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h2 i j hlt hz'
    · exact h2 j i hgt (Eq.trans (by funext c; ring) hz')
  · rcases Finset.card_eq_three.mp hc with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hs : (fun e : Fin m => ∑ x ∈ ({a, b, c} : Finset (Fin N)), D x e) =
        (fun e : Fin m => D a e + D b e + D c e) := by
      funext e
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    intro hz
    have hz' : (fun e : Fin m => D a e + D b e + D c e) = 0 := hs.symm.trans hz
    rcases lt_or_gt_of_ne hab with h12 | h21
    · rcases lt_or_gt_of_ne hbc with h23 | h32
      · exact h3 a b c h12 h23 hz'
      · rcases lt_or_gt_of_ne hac with h13 | h31
        · exact h3 a c b h13 h32 (Eq.trans (by funext e; ring) hz')
        · exact h3 c a b h31 h12 (Eq.trans (by funext e; ring) hz')
    · rcases lt_or_gt_of_ne hac with h13 | h31
      · exact h3 b a c h21 h13 (Eq.trans (by funext e; ring) hz')
      · rcases lt_or_gt_of_ne hbc with h23 | h32
        · exact h3 b c a h23 h31 (Eq.trans (by funext e; ring) hz')
        · exact h3 c b a h32 h21 (Eq.trans (by funext e; ring) hz')

/-! ## Section 3: Verification of All 7 Directions -/

theorem witness_all_dirs_minDistGe4 :
    ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe4 (dirMat (m := 9) witnessBlocks d) := by
  intro d hd
  apply minDistGe4_of_check
  revert d hd
  decide +kernel

/-! ## Section 4: Order-512 Cube Power-Sum Invariance -/

/-- Pack three 9-bit vectors into `Fin 3 × Fin 9 → ZMod 2`. -/
def pack3 (u v w : Fin 9 → ZMod 2) : Fin 3 × Fin 9 → ZMod 2
  | ⟨0, j⟩ => u j
  | ⟨1, j⟩ => v j
  | ⟨2, j⟩ => w j

/-- The order-512 cube (0-indexed entries in `0 .. 2^27 - 1`) induced by `W`. -/
def cube512Z (x y z : Fin 512) : ℤ :=
  nuZ 27 (W.mulVec (pack3 (beta 9 x) (beta 9 y) (beta 9 z)))

/--
  Every line parameterized by `t : Fin 512` along any nonzero direction `d`
  and offset `c` has identical 1st, 2nd, and 3rd power sums across the entire cube.
-/
theorem cube512_trimagic_invariance
    (d₁ d₂ : Fin 3 → ZMod 2) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (c₁ c₂ : Fin 27 → ZMod 2) :
    (∑ t : Fin 9 → ZMod 2, nuZ 27 ((dirMat witnessBlocks d₁).mulVec t + c₁)) =
      (∑ t : Fin 9 → ZMod 2, nuZ 27 ((dirMat witnessBlocks d₂).mulVec t + c₂)) ∧
    (∑ t : Fin 9 → ZMod 2, (nuZ 27 ((dirMat witnessBlocks d₁).mulVec t + c₁)) ^ 2) =
      (∑ t : Fin 9 → ZMod 2, (nuZ 27 ((dirMat witnessBlocks d₂).mulVec t + c₂)) ^ 2) ∧
    (∑ t : Fin 9 → ZMod 2, (nuZ 27 ((dirMat witnessBlocks d₁).mulVec t + c₁)) ^ 3) =
      (∑ t : Fin 9 → ZMod 2, (nuZ 27 ((dirMat witnessBlocks d₂).mulVec t + c₂)) ^ 3) := by
  have h1 := witness_all_dirs_minDistGe4 d₁ hd₁
  have h2 := witness_all_dirs_minDistGe4 d₂ hd₂
  exact ⟨power_sum_invariant_k1 _ _ h1 h2 c₁ c₂,
         power_sum_invariant_k2 _ _ h1 h2 c₁ c₂,
         power_sum_invariant_k3 _ _ h1 h2 c₁ c₂⟩

end PerfectTrimagic512Witness

/-
  PerfectTrimagicCube512.lean
  End-to-end Lean 4 / Mathlib4 proof that a perfect trimagic cube of order 512 exists,
  instantiated by the order-512 GL_27(F_2) witness from PerfectTrimagic512Witness.lean.
-/


open scoped BigOperators

namespace PerfectTrimagicCube512

open PerfectTrimagic128 PerfectTrimagic512Witness
open PerfectTrimagicCube128

-- (definitions block removed: they are the shared ones in Ultra.Defs)

/-! ## Section 2: Binary Valuation `nuNat` and Equivalence `beta9Equiv` -/

/-- Natural-number binary valuation `∑ r, val(w_r) * 2^r`. -/
def nuNat (N : ℕ) (w : Fin N → ZMod 2) : ℕ :=
  ∑ r : Fin N, (w r).val * 2 ^ r.val

private lemma nuNat_cast_int (N : ℕ) (w : Fin N → ZMod 2) :
    (nuNat N w : ℤ) = nuZ N w := by
  simp [nuNat, nuZ]

lemma nuNat_lt : ∀ (N : ℕ) (w : Fin N → ZMod 2), nuNat N w < 2 ^ N
  | 0, _ => by simp [nuNat]
  | N + 1, w => by
    have hsplit : nuNat (N + 1) w =
        (w 0).val + 2 * nuNat N (fun i => w i.succ) := by
      unfold nuNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlt := nuNat_lt N (fun i => w i.succ)
    have hb : (w 0).val < 2 := ZMod.val_lt (w 0)
    rw [hsplit, pow_succ]
    omega

private lemma nuNat_injective : ∀ (N : ℕ), Function.Injective (nuNat N)
  | 0 => fun w₁ w₂ _ => by funext i; exact Fin.elim0 i
  | N + 1 => fun w₁ w₂ h => by
    have hsplit : ∀ w : Fin (N + 1) → ZMod 2,
        nuNat (N + 1) w = (w 0).val + 2 * nuNat N (fun i => w i.succ) := by
      intro w
      unfold nuNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit w₁, hsplit w₂] at h
    have hb₁ : (w₁ 0).val < 2 := ZMod.val_lt (w₁ 0)
    have hb₂ : (w₂ 0).val < 2 := ZMod.val_lt (w₂ 0)
    have h0val : (w₁ 0).val = (w₂ 0).val := by omega
    have htail : nuNat N (fun i => w₁ i.succ) = nuNat N (fun i => w₂ i.succ) := by omega
    have htail_eq := nuNat_injective N htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail_eq j) i
    exact (ZMod.val_injective 2) h0val

/-- Bijection between `Fin 512` and `Fin 9 → ZMod 2` via `beta 9`. -/
def beta9Equiv : Fin 512 ≃ (Fin 9 → ZMod 2) where
  toFun := beta 9
  invFun := fun v => ⟨nuNat 9 v, nuNat_lt 9 v⟩
  left_inv := by
    intro x
    ext
    change nuNat 9 (beta 9 x) = x.val
    revert x
    decide +kernel
  right_inv := by
    intro v
    change beta 9 ⟨nuNat 9 v, nuNat_lt 9 v⟩ = v
    revert v
    decide +kernel

private lemma rev_eq_bitComp (x : Fin 512) : x.rev = bitComp 9 x := by
  ext
  simp [Fin.rev, bitComp]

/-! ## Section 3: The Order-512 Cube and Normality -/

/-- The 1-indexed order-512 cube induced by the order-512 matrix `W`. -/
def C512 : Cube 512 :=
  fun x y z => 1 + nuNat 27 (W.mulVec (pack3 (beta 9 x) (beta 9 y) (beta 9 z)))

private lemma pack3_injective :
    Function.Injective (fun p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) =>
      pack3 p.1 p.2.1 p.2.2) := by
  intro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h
  have hu : u₁ = u₂ := funext fun j => congrFun h (0, j)
  have hv : v₁ = v₂ := funext fun j => congrFun h (1, j)
  have hw : w₁ = w₂ := funext fun j => congrFun h (2, j)
  subst hu; subst hv; subst hw; rfl

theorem C512_isNormal : IsNormal C512 := by
  refine ⟨?_, ?_⟩
  · intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [C512] at h
    have hnu : nuNat 27 (W.mulVec (pack3 (beta 9 x₁) (beta 9 y₁) (beta 9 z₁))) =
        nuNat 27 (W.mulVec (pack3 (beta 9 x₂) (beta 9 y₂) (beta 9 z₂))) := by omega
    have hW := W_bijective.1 (nuNat_injective 27 hnu)
    have hp : ((beta 9 x₁, beta 9 y₁, beta 9 z₁) :
        (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)) =
        (beta 9 x₂, beta 9 y₂, beta 9 z₂) := pack3_injective hW
    have hx : x₁ = x₂ := beta9Equiv.injective (congrArg Prod.fst hp)
    have hy : y₁ = y₂ := beta9Equiv.injective (congrArg (fun p => p.2.1) hp)
    have hz : z₁ = z₂ := beta9Equiv.injective (congrArg (fun p => p.2.2) hp)
    subst hx; subst hy; subst hz; rfl
  · intro x y z
    have hlt := nuNat_lt 27 (W.mulVec (pack3 (beta 9 x) (beta 9 y) (beta 9 z)))
    simp only [C512]
    omega

/-! ## Section 4: Line-Sum Reduction to `cube512_trimagic_invariance` -/

private lemma pack3_add (u₁ u₂ v₁ v₂ w₁ w₂ : Fin 9 → ZMod 2) :
    pack3 (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) = pack3 u₁ v₁ w₁ + pack3 u₂ v₂ w₂ := by
  funext ⟨k, j⟩
  fin_cases k <;> rfl

private lemma W_mulVec_pack3_dir (d : Fin 3 → ZMod 2) (t : Fin 9 → ZMod 2) :
    W.mulVec (pack3 (d 0 • t) (d 1 • t) (d 2 • t)) = (dirMat witnessBlocks d).mulVec t := by
  funext i
  simp only [W, Matrix.mulVec, dotProduct, blockMat, dirMat]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  fin_cases k <;> simp [pack3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Canonical reference direction `d₀ = ![1, 0, 0]`. -/
def d0 : Fin 3 → ZMod 2 := ![1, 0, 0]

private lemma d0_ne_zero : d0 ≠ 0 := by
  intro h
  have h0 : d0 0 = 0 := congrFun h 0
  exact absurd h0 (by decide)

/-- Reference line power sum (in `ℕ`) along `d₀` with offset `0`. -/
def refSum (k : ℕ) : ℕ :=
  ∑ t : Fin 512, (C512 t 0 0) ^ k

private lemma C512_cast_int (x y z : Fin 512) :
    (C512 x y z : ℤ) = 1 + nuZ 27 (W.mulVec (pack3 (beta 9 x) (beta 9 y) (beta 9 z))) := by
  have h : C512 x y z = 1 + nuNat 27 (W.mulVec (pack3 (beta 9 x) (beta 9 y) (beta 9 z))) := rfl
  rw [h, Nat.cast_add, Nat.cast_one, nuNat_cast_int]

/--
  Master line lemma: any line `t ↦ C512 (fx t) (fy t) (fz t)` whose binary coordinates
  are affine in `beta 9 t` with nonzero direction `d` has 1st, 2nd, and 3rd power sums
  equal to `refSum 1`, `refSum 2`, and `refSum 3`.
-/
private lemma line_power_sums_eq
    (fx fy fz : Fin 512 → Fin 512)
    (d : Fin 3 → ZMod 2) (hd : d ≠ 0)
    (ox oy oz : Fin 9 → ZMod 2)
    (hx : ∀ t, beta 9 (fx t) = d 0 • beta 9 t + ox)
    (hy : ∀ t, beta 9 (fy t) = d 1 • beta 9 t + oy)
    (hz : ∀ t, beta 9 (fz t) = d 2 • beta 9 t + oz) :
    (∑ t : Fin 512, (C512 (fx t) (fy t) (fz t)) ^ 1 = refSum 1) ∧
    (∑ t : Fin 512, (C512 (fx t) (fy t) (fz t)) ^ 2 = refSum 2) ∧
    (∑ t : Fin 512, (C512 (fx t) (fy t) (fz t)) ^ 3 = refSum 3) := by
  have hline : ∀ t : Fin 512,
      (C512 (fx t) (fy t) (fz t) : ℤ) =
      1 + nuZ 27 ((dirMat witnessBlocks d).mulVec (beta 9 t) + W.mulVec (pack3 ox oy oz)) := by
    intro t
    rw [C512_cast_int, hx t, hy t, hz t, pack3_add, Matrix.mulVec_add, W_mulVec_pack3_dir]
  have href : ∀ t : Fin 512,
      (C512 t 0 0 : ℤ) =
      1 + nuZ 27 ((dirMat witnessBlocks d0).mulVec (beta 9 t) +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0))) := by
    intro t
    have e0 : d0 0 = 1 := by decide
    have e1 : d0 1 = 0 := by decide
    have e2 : d0 2 = 0 := by decide
    have hp : pack3 (beta 9 t) (beta 9 0) (beta 9 0) =
        pack3 (d0 0 • beta 9 t + 0) (d0 1 • beta 9 t + beta 9 0) (d0 2 • beta 9 t + beta 9 0) := by
      simp only [e0, e1, e2, one_smul, zero_smul, add_zero, zero_add]
    rw [C512_cast_int, hp, pack3_add, Matrix.mulVec_add, W_mulVec_pack3_dir]
  obtain ⟨hinv1, hinv2, hinv3⟩ := cube512_trimagic_invariance d d0 hd d0_ne_zero
    (W.mulVec (pack3 ox oy oz)) (W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))
  have hreidx : ∀ (f : (Fin 9 → ZMod 2) → ℤ),
      (∑ t : Fin 512, f (beta 9 t)) = ∑ u : Fin 9 → ZMod 2, f u := fun f =>
    Equiv.sum_comp beta9Equiv f
  have h1Z : (∑ t : Fin 512, ((C512 (fx t) (fy t) (fz t) : ℤ) ^ 1)) =
      ∑ t : Fin 512, ((C512 t 0 0 : ℤ) ^ 1) := by
    simp only [pow_one, hline, href, Finset.sum_add_distrib]
    rw [hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))),
      hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))), hinv1]
  have h2Z : (∑ t : Fin 512, ((C512 (fx t) (fy t) (fz t) : ℤ) ^ 2)) =
      ∑ t : Fin 512, ((C512 t 0 0 : ℤ) ^ 2) := by
    have hexp : ∀ a : ℤ, (1 + a) ^ 2 = 1 + 2 * a + a ^ 2 := fun a => by ring
    simp only [hline, href, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))),
      hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))) ^ 2),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))) ^ 2), hinv1, hinv2]
  have h3Z : (∑ t : Fin 512, ((C512 (fx t) (fy t) (fz t) : ℤ) ^ 3)) =
      ∑ t : Fin 512, ((C512 t 0 0 : ℤ) ^ 3) := by
    have hexp : ∀ a : ℤ, (1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 3 := fun a => by ring
    simp only [hline, href, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))),
      hreidx (fun u => nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))) ^ 2),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))) ^ 2),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d).mulVec u + W.mulVec (pack3 ox oy oz))) ^ 3),
      hreidx (fun u => (nuZ 27 ((dirMat witnessBlocks d0).mulVec u +
        W.mulVec (pack3 0 (beta 9 0) (beta 9 0)))) ^ 3),
      hinv1, hinv2, hinv3]
  exact ⟨by exact_mod_cast h1Z, by exact_mod_cast h2Z, by exact_mod_cast h3Z⟩

/-! ## Section 5: Verification that `refSum k = magicSum 512 k` -/

private lemma refSum_eq_magicSum (k : ℕ)
    (horth : ∀ y z : Fin 512, ∑ x : Fin 512, (C512 x y z) ^ k = refSum k) :
    refSum k = magicSum 512 k := by
  have htot : 512 ^ 2 * refSum k = ∑ p : Fin 512 × Fin 512 × Fin 512, (C512 p.1 p.2.1 p.2.2) ^ k := by
    calc 512 ^ 2 * refSum k
        = ∑ _y : Fin 512, ∑ _z : Fin 512, refSum k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ = ∑ y : Fin 512, ∑ z : Fin 512, ∑ x : Fin 512, (C512 x y z) ^ k := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => (horth y z).symm
      _ = ∑ y : Fin 512, ∑ x : Fin 512, ∑ z : Fin 512, (C512 x y z) ^ k :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x : Fin 512, ∑ y : Fin 512, ∑ z : Fin 512, (C512 x y z) ^ k := Finset.sum_comm
      _ = ∑ p : Fin 512 × Fin 512 × Fin 512, (C512 p.1 p.2.1 p.2.2) ^ k := by
            simp only [Fintype.sum_prod_type]
  have himg : (Finset.univ.image (fun p : Fin 512 × Fin 512 × Fin 512 => C512 p.1 p.2.1 p.2.2)) =
      Finset.Icc 1 (512 ^ 3) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro p _
      exact Finset.mem_Icc.mpr (C512_isNormal.2 p.1 p.2.1 p.2.2)
    · rw [Finset.card_image_of_injective _ C512_isNormal.1, Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
      norm_num
  have hsum_eq : (∑ p : Fin 512 × Fin 512 × Fin 512, (C512 p.1 p.2.1 p.2.2) ^ k) =
      ∑ v ∈ Finset.Icc 1 (512 ^ 3), v ^ k := by
    rw [← himg, Finset.sum_image (s := (Finset.univ : Finset (Fin 512 × Fin 512 × Fin 512)))
      (g := fun p : Fin 512 × Fin 512 × Fin 512 => C512 p.1 p.2.1 p.2.2)
      (Set.injOn_of_injective C512_isNormal.1)]
  rw [magicSum, ← hsum_eq, ← htot, Nat.mul_div_right _ (by decide)]

/-! ## Section 6: Main Theorem — Perfect Trimagic Cube of Order 512 -/

private lemma orth_all :
    (∀ y z, (∑ x : Fin 512, (C512 x y z) ^ 1 = refSum 1) ∧
            (∑ x : Fin 512, (C512 x y z) ^ 2 = refSum 2) ∧
            (∑ x : Fin 512, (C512 x y z) ^ 3 = refSum 3)) ∧
    (∀ x z, (∑ y : Fin 512, (C512 x y z) ^ 1 = refSum 1) ∧
            (∑ y : Fin 512, (C512 x y z) ^ 2 = refSum 2) ∧
            (∑ y : Fin 512, (C512 x y z) ^ 3 = refSum 3)) ∧
    (∀ x y, (∑ z : Fin 512, (C512 x y z) ^ 1 = refSum 1) ∧
            (∑ z : Fin 512, (C512 x y z) ^ 2 = refSum 2) ∧
            (∑ z : Fin 512, (C512 x y z) ^ 3 = refSum 3)) := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
  · exact line_power_sums_eq id (fun _ => y) (fun _ => z) ![1, 0, 0] (by decide)
      0 (beta 9 y) (beta 9 z) (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq (fun _ => x) id (fun _ => z) ![0, 1, 0] (by decide)
      (beta 9 x) 0 (beta 9 z) (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq (fun _ => x) (fun _ => y) id ![0, 0, 1] (by decide)
      (beta 9 x) (beta 9 y) 0 (fun t => by simp) (fun t => by simp) (fun t => by simp)

private lemma space_all :
    ((∑ i : Fin 512, (C512 i i i) ^ 1 = refSum 1) ∧
     (∑ i : Fin 512, (C512 i i i) ^ 2 = refSum 2) ∧
     (∑ i : Fin 512, (C512 i i i) ^ 3 = refSum 3)) ∧
    ((∑ i : Fin 512, (C512 i i i.rev) ^ 1 = refSum 1) ∧
     (∑ i : Fin 512, (C512 i i i.rev) ^ 2 = refSum 2) ∧
     (∑ i : Fin 512, (C512 i i i.rev) ^ 3 = refSum 3)) ∧
    ((∑ i : Fin 512, (C512 i i.rev i) ^ 1 = refSum 1) ∧
     (∑ i : Fin 512, (C512 i i.rev i) ^ 2 = refSum 2) ∧
     (∑ i : Fin 512, (C512 i i.rev i) ^ 3 = refSum 3)) ∧
    ((∑ i : Fin 512, (C512 i.rev i i) ^ 1 = refSum 1) ∧
     (∑ i : Fin 512, (C512 i.rev i i) ^ 2 = refSum 2) ∧
     (∑ i : Fin 512, (C512 i.rev i i) ^ 3 = refSum 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact line_power_sums_eq id id id ![1, 1, 1] (by decide) 0 0 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq id id Fin.rev ![1, 1, 1] (by decide) 0 0 (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [rev_eq_bitComp, beta_bitComp])
  · exact line_power_sums_eq id Fin.rev id ![1, 1, 1] (by decide) 0 (fun _ => 1) 0
      (fun t => by simp) (fun t => by simp [rev_eq_bitComp, beta_bitComp]) (fun t => by simp)
  · exact line_power_sums_eq Fin.rev id id ![1, 1, 1] (by decide) (fun _ => 1) 0 0
      (fun t => by simp [rev_eq_bitComp, beta_bitComp]) (fun t => by simp) (fun t => by simp)

private lemma planar_all :
    (∀ i, (∑ j : Fin 512, (C512 i j j) ^ 1 = refSum 1) ∧
          (∑ j : Fin 512, (C512 i j j) ^ 2 = refSum 2) ∧
          (∑ j : Fin 512, (C512 i j j) ^ 3 = refSum 3)) ∧
    (∀ i, (∑ j : Fin 512, (C512 i j j.rev) ^ 1 = refSum 1) ∧
          (∑ j : Fin 512, (C512 i j j.rev) ^ 2 = refSum 2) ∧
          (∑ j : Fin 512, (C512 i j j.rev) ^ 3 = refSum 3)) ∧
    (∀ j, (∑ i : Fin 512, (C512 i j i) ^ 1 = refSum 1) ∧
          (∑ i : Fin 512, (C512 i j i) ^ 2 = refSum 2) ∧
          (∑ i : Fin 512, (C512 i j i) ^ 3 = refSum 3)) ∧
    (∀ j, (∑ i : Fin 512, (C512 i j i.rev) ^ 1 = refSum 1) ∧
          (∑ i : Fin 512, (C512 i j i.rev) ^ 2 = refSum 2) ∧
          (∑ i : Fin 512, (C512 i j i.rev) ^ 3 = refSum 3)) ∧
    (∀ k, (∑ i : Fin 512, (C512 i i k) ^ 1 = refSum 1) ∧
          (∑ i : Fin 512, (C512 i i k) ^ 2 = refSum 2) ∧
          (∑ i : Fin 512, (C512 i i k) ^ 3 = refSum 3)) ∧
    (∀ k, (∑ i : Fin 512, (C512 i i.rev k) ^ 1 = refSum 1) ∧
          (∑ i : Fin 512, (C512 i i.rev k) ^ 2 = refSum 2) ∧
          (∑ i : Fin 512, (C512 i i.rev k) ^ 3 = refSum 3)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun k => ?_, fun k => ?_⟩
  · exact line_power_sums_eq (fun _ => i) id id ![0, 1, 1] (by decide)
      (beta 9 i) 0 0 (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq (fun _ => i) id Fin.rev ![0, 1, 1] (by decide)
      (beta 9 i) 0 (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [rev_eq_bitComp, beta_bitComp])
  · exact line_power_sums_eq id (fun _ => j) id ![1, 0, 1] (by decide)
      0 (beta 9 j) 0 (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq id (fun _ => j) Fin.rev ![1, 0, 1] (by decide)
      0 (beta 9 j) (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [rev_eq_bitComp, beta_bitComp])
  · exact line_power_sums_eq id id (fun _ => k) ![1, 1, 0] (by decide)
      0 0 (beta 9 k) (fun t => by simp) (fun t => by simp) (fun t => by simp)
  · exact line_power_sums_eq id Fin.rev (fun _ => k) ![1, 1, 0] (by decide)
      0 (fun _ => 1) (beta 9 k)
      (fun t => by simp) (fun t => by simp [rev_eq_bitComp, beta_bitComp]) (fun t => by simp)

/-- `C512` is a perfect trimagic cube of order 512. -/
theorem C512_isPerfectTrimagicCube : IsPerfectTrimagicCube C512 := by
  have hm1 : refSum 1 = magicSum 512 1 := refSum_eq_magicSum 1 (fun y z => (orth_all.1 y z).1)
  have hm2 : refSum 2 = magicSum 512 2 := refSum_eq_magicSum 2 (fun y z => (orth_all.1 y z).2.1)
  have hm3 : refSum 3 = magicSum 512 3 := refSum_eq_magicSum 3 (fun y z => (orth_all.1 y z).2.2)
  refine ⟨C512_isNormal, ?_, ?_, ?_⟩
  · -- Power 1
    refine ⟨⟨fun y z => (orth_all.1 y z).1.trans hm1,
             fun x z => (orth_all.2.1 x z).1.trans hm1,
             fun x y => (orth_all.2.2 x y).1.trans hm1⟩,
            ⟨space_all.1.1.trans hm1, space_all.2.1.1.trans hm1,
             space_all.2.2.1.1.trans hm1, space_all.2.2.2.1.trans hm1⟩,
            ⟨fun i => (planar_all.1 i).1.trans hm1,
             fun i => (planar_all.2.1 i).1.trans hm1,
             fun j => (planar_all.2.2.1 j).1.trans hm1,
             fun j => (planar_all.2.2.2.1 j).1.trans hm1,
             fun k => (planar_all.2.2.2.2.1 k).1.trans hm1,
             fun k => (planar_all.2.2.2.2.2 k).1.trans hm1⟩⟩
  · -- Power 2
    refine ⟨⟨fun y z => (orth_all.1 y z).2.1.trans hm2,
             fun x z => (orth_all.2.1 x z).2.1.trans hm2,
             fun x y => (orth_all.2.2 x y).2.1.trans hm2⟩,
            ⟨space_all.1.2.1.trans hm2, space_all.2.1.2.1.trans hm2,
             space_all.2.2.1.2.1.trans hm2, space_all.2.2.2.2.1.trans hm2⟩,
            ⟨fun i => (planar_all.1 i).2.1.trans hm2,
             fun i => (planar_all.2.1 i).2.1.trans hm2,
             fun j => (planar_all.2.2.1 j).2.1.trans hm2,
             fun j => (planar_all.2.2.2.1 j).2.1.trans hm2,
             fun k => (planar_all.2.2.2.2.1 k).2.1.trans hm2,
             fun k => (planar_all.2.2.2.2.2 k).2.1.trans hm2⟩⟩
  · -- Power 3
    refine ⟨⟨fun y z => (orth_all.1 y z).2.2.trans hm3,
             fun x z => (orth_all.2.1 x z).2.2.trans hm3,
             fun x y => (orth_all.2.2 x y).2.2.trans hm3⟩,
            ⟨space_all.1.2.2.trans hm3, space_all.2.1.2.2.trans hm3,
             space_all.2.2.1.2.2.trans hm3, space_all.2.2.2.2.2.trans hm3⟩,
            ⟨fun i => (planar_all.1 i).2.2.trans hm3,
             fun i => (planar_all.2.1 i).2.2.trans hm3,
             fun j => (planar_all.2.2.1 j).2.2.trans hm3,
             fun j => (planar_all.2.2.2.1 j).2.2.trans hm3,
             fun k => (planar_all.2.2.2.2.1 k).2.2.trans hm3,
             fun k => (planar_all.2.2.2.2.2 k).2.2.trans hm3⟩⟩

/-- There exists a perfect trimagic cube of order 512 (namely n = 512 = 2^9). -/
theorem perfect_trimagic_cube_512 :
    ∃ C : Cube 512, IsPerfectTrimagicCube C :=
  ⟨C512, C512_isPerfectTrimagicCube⟩

end PerfectTrimagicCube512
#print axioms PerfectTrimagicCube512.perfect_trimagic_cube_512
#print axioms PerfectTrimagicCube512.C512_isPerfectTrimagicCube
