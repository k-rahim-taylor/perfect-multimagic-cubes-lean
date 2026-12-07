/-
PerfectTetramagicCube2048.lean
End-to-end Lean 4 / Mathlib4 proof that a perfect tetramagic cube of order 2048 < 4096 < 8192 exists,
instantiated by the seed-20261206 block-circulant GL_33(F_2) witness from PerfectTetramagic2048Witness.lean.
-/

import PerfectTetramagic2048Witness

open scoped BigOperators

namespace PerfectTetramagicCube2048

open PerfectTetramagic4096 PerfectTetramagic2048Witness

/-! ## Section 1: Standard Definitions for Perfect Tetramagic Cubes -/

/-- A cube of order `n` populated with natural numbers. -/
abbrev Cube (n : ℕ) := Fin n → Fin n → Fin n → ℕ

/-- The magic constant for power `k` in a normal cube of order `n`. -/
def magicSum (n k : ℕ) : ℕ :=
  (∑ x ∈ Finset.Icc 1 (n ^ 3), x ^ k) / (n ^ 2)

/-- A cube is normal iff its entries are pairwise distinct and lie in `{1, ..., n^3}`. -/
def IsNormal {n : ℕ} (C : Cube n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2) ∧
  ∀ i j k, 1 ≤ C i j k ∧ C i j k ≤ n ^ 3

/-- All `3 n^2` orthogonal lines sum to `S` at power `p`. -/
def OrthogonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∀ j k, ∑ i : Fin n, (C i j k) ^ p = S) ∧
  (∀ i k, ∑ j : Fin n, (C i j k) ^ p = S) ∧
  (∀ i j, ∑ k : Fin n, (C i j k) ^ p = S)

/-- All `4` space diagonals sum to `S` at power `p`. -/
def SpaceDiagonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∑ i : Fin n, (C i i i) ^ p = S) ∧
  (∑ i : Fin n, (C i i i.rev) ^ p = S) ∧
  (∑ i : Fin n, (C i i.rev i) ^ p = S) ∧
  (∑ i : Fin n, (C i.rev i i) ^ p = S)

/-- All `6 n` planar (face-parallel) diagonals sum to `S` at power `p`. -/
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

/-- A perfect tetramagic (4-multimagic) cube of order `n`. -/
def IsPerfectTetramagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3 ∧
  IsPerfectPowerMagic C 4

/-! ## Section 2: The Order-2048 Cube and Normality -/

private def beta11Equiv : Fin 2048 ≃ (Fin 11 → ZMod 2) where
  toFun := beta 11
  invFun := fun v => ⟨nuNat 11 v, nuNat_lt 11 v⟩
  left_inv := (betaEquiv 11).left_inv
  right_inv := (betaEquiv 11).right_inv

private lemma rev_eq_bitComp (x : Fin 2048) : x.rev = bitComp 11 x := by
  ext
  simp [Fin.rev, bitComp]

/-- The 1-indexed order-2048 cube induced by the seed-20261206 block-circulant matrix `W`. -/
def C2048 : Cube 2048 :=
  fun x y z => 1 + nuNat 33 (W.mulVec (pack3 (beta 11 x) (beta 11 y) (beta 11 z)))

private lemma pack3_injective :
    Function.Injective
      (fun p : (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2) =>
        pack3 p.1 p.2.1 p.2.2) := by
  rintro ⟨u1, v1, w1⟩ ⟨u2, v2, w2⟩ h
  have hu : u1 = u2 := funext fun j => congrFun h (0, j)
  have hv : v1 = v2 := funext fun j => congrFun h (1, j)
  have hw : w1 = w2 := funext fun j => congrFun h (2, j)
  subst hu; subst hv; subst hw; rfl

theorem C2048_isNormal : IsNormal C2048 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
    simp only [C2048] at h
    have hnu :
        nuNat 33 (W.mulVec (pack3 (beta 11 x1) (beta 11 y1) (beta 11 z1))) =
        nuNat 33 (W.mulVec (pack3 (beta 11 x2) (beta 11 y2) (beta 11 z2))) := by
      omega
    have hw := W_bijective.1 (nuNat_injective 33 hnu)
    have hp : ((beta 11 x1, beta 11 y1, beta 11 z1) :
        (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2) × (Fin 11 → ZMod 2)) =
        (beta 11 x2, beta 11 y2, beta 11 z2) := pack3_injective hw
    have hx : x1 = x2 := beta11Equiv.injective (congrArg Prod.fst hp)
    have hy : y1 = y2 := beta11Equiv.injective (congrArg (fun p => p.2.1) hp)
    have hz : z1 = z2 := beta11Equiv.injective (congrArg (fun p => p.2.2) hp)
    subst hx; subst hy; subst hz; rfl
  · intro x y z
    have hlt := nuNat_lt 33 (W.mulVec (pack3 (beta 11 x) (beta 11 y) (beta 11 z)))
    simp only [C2048]
    omega

/-! ## Section 3: Line-Sum Reduction to `cube2048_tetramagic_invariance` -/

private lemma pack3_add (u1 u2 v1 v2 w1 w2 : Fin 11 → ZMod 2) :
    pack3 (u1 + u2) (v1 + v2) (w1 + w2) = pack3 u1 v1 w1 + pack3 u2 v2 w2 := by
  funext ⟨k, j⟩
  fin_cases k <;> rfl

private lemma W_mulVec_pack3_dir (d : Fin 3 → ZMod 2) (t : Fin 11 → ZMod 2) :
    W.mulVec (pack3 (d 0 • t) (d 1 • t) (d 2 • t)) = (dirMat witnessBlocks d).mulVec t := by
  funext i
  simp only [W, Matrix.mulVec, dotProduct, blockMat, dirMat]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  fin_cases k <;> simp [pack3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Canonical reference direction `d0 = ![1, 0, 0]`. -/
def d0 : Fin 3 → ZMod 2 := ![1, 0, 0]

private lemma d0_ne_zero : d0 ≠ 0 := by
  intro h
  have h0 : d0 0 = 0 := congrFun h 0
  exact absurd h0 (by decide)

/-- Reference line power sum (in `ℕ`) along `d0` with offset `0`. -/
def refSum (k : ℕ) : ℕ :=
  ∑ t : Fin 2048, (C2048 t 0 0) ^ k

private lemma C2048_cast_int (x y z : Fin 2048) :
    (C2048 x y z : ℤ) = 1 + nuZ 33 (W.mulVec (pack3 (beta 11 x) (beta 11 y) (beta 11 z))) := by
  have h : C2048 x y z = 1 + nuNat 33 (W.mulVec (pack3 (beta 11 x) (beta 11 y) (beta 11 z))) := rfl
  rw [h, Nat.cast_add, Nat.cast_one, nuNat_cast_int]

/-- Master line lemma: any affine line in `F_2^11` with nonzero direction `d` has
`k`-th power sum equal to `refSum k` for every `k ≤ 4`. -/
private lemma line_power_sum_eq
    (fx fy fz : Fin 2048 → Fin 2048)
    (d : Fin 3 → ZMod 2) (hd : d ≠ 0)
    (ox oy oz : Fin 11 → ZMod 2)
    (hx : ∀ t, beta 11 (fx t) = d 0 • beta 11 t + ox)
    (hy : ∀ t, beta 11 (fy t) = d 1 • beta 11 t + oy)
    (hz : ∀ t, beta 11 (fz t) = d 2 • beta 11 t + oz)
    (k : ℕ) (hk : k ≤ 4) :
    (∑ t : Fin 2048, (C2048 (fx t) (fy t) (fz t)) ^ k) = refSum k := by
  let c := W.mulVec (pack3 ox oy oz)
  let c0 := W.mulVec (pack3 0 (beta 11 0) (beta 11 0))
  have hline : ∀ t : Fin 2048,
      (C2048 (fx t) (fy t) (fz t) : ℤ) =
        1 + nuZ 33 ((dirMat witnessBlocks d).mulVec (beta 11 t) + c) := by
    intro t
    rw [C2048_cast_int, hx t, hy t, hz t, pack3_add, Matrix.mulVec_add, W_mulVec_pack3_dir]
  have href : ∀ t : Fin 2048,
      (C2048 t 0 0 : ℤ) =
        1 + nuZ 33 ((dirMat witnessBlocks d0).mulVec (beta 11 t) + c0) := by
    intro t
    have e0 : d0 0 = 1 := by decide
    have e1 : d0 1 = 0 := by decide
    have e2 : d0 2 = 0 := by decide
    have hp : pack3 (beta 11 t) (beta 11 0) (beta 11 0) =
        pack3 (d0 0 • beta 11 t + 0) (d0 1 • beta 11 t + beta 11 0)
              (d0 2 • beta 11 t + beta 11 0) := by
      simp only [e0, e1, e2, one_smul, zero_smul, add_zero, zero_add]
    rw [C2048_cast_int, hp, pack3_add, Matrix.mulVec_add, W_mulVec_pack3_dir]
  have hexpZ : ∀ (a : (Fin 11 → ZMod 2) → ℤ),
      (∑ t : Fin 2048, (1 + a (beta 11 t)) ^ k) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (∑ u : Fin 11 → ZMod 2, (a u) ^ j) := by
    intro a
    calc (∑ t : Fin 2048, (1 + a (beta 11 t)) ^ k)
      _ = ∑ t : Fin 2048, ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) * (a (beta 11 t)) ^ j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [add_comm 1 (a (beta 11 t)), add_pow]
          refine Finset.sum_congr rfl fun j _ => by simp only [one_pow]; ring
      _ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) * (∑ t : Fin 2048, (a (beta 11 t)) ^ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℤ) * (∑ u : Fin 11 → ZMod 2, (a u) ^ j) := by
          refine Finset.sum_congr rfl fun j _ =>
            congrArg ((k.choose j : ℤ) * ·)
              (Equiv.sum_comp beta11Equiv (fun u => (a u) ^ j))
  have hZ : (∑ t : Fin 2048, ((C2048 (fx t) (fy t) (fz t) : ℤ) ^ k)) =
      ∑ t : Fin 2048, ((C2048 t 0 0 : ℤ) ^ k) := by
    simp_rw [hline, href]
    rw [hexpZ (fun u => nuZ 33 ((dirMat witnessBlocks d).mulVec u + c)),
        hexpZ (fun u => nuZ 33 ((dirMat witnessBlocks d0).mulVec u + c0))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj4 : j ≤ 4 := by
      have hjlt := Finset.mem_range.mp hj
      omega
    exact congrArg ((k.choose j : ℤ) * ·)
      (cube2048_tetramagic_invariance d d0 hd d0_ne_zero c c0 j hj4)
  unfold refSum
  exact_mod_cast hZ

/-! ## Section 4: Verification that `refSum k = magicSum 2048 k` -/

private lemma refSum_eq_magicSum (k : ℕ)
    (horth : ∀ y z : Fin 2048, ∑ x : Fin 2048, (C2048 x y z) ^ k = refSum k) :
    refSum k = magicSum 2048 k := by
  have htot : 2048 ^ 2 * refSum k =
      ∑ p : Fin 2048 × Fin 2048 × Fin 2048, (C2048 p.1 p.2.1 p.2.2) ^ k := by
    calc 2048 ^ 2 * refSum k
      _ = ∑ _y : Fin 2048, ∑ _z : Fin 2048, refSum k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ = ∑ y : Fin 2048, ∑ z : Fin 2048, ∑ x : Fin 2048, (C2048 x y z) ^ k := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => (horth y z).symm
      _ = ∑ y : Fin 2048, ∑ x : Fin 2048, ∑ z : Fin 2048, (C2048 x y z) ^ k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin 2048, ∑ y : Fin 2048, ∑ z : Fin 2048, (C2048 x y z) ^ k := Finset.sum_comm
      _ = ∑ p : Fin 2048 × Fin 2048 × Fin 2048, (C2048 p.1 p.2.1 p.2.2) ^ k := by
          simp only [Fintype.sum_prod_type]
  have himg : (Finset.univ.image (fun p : Fin 2048 × Fin 2048 × Fin 2048 =>
        C2048 p.1 p.2.1 p.2.2)) = Finset.Icc 1 (2048 ^ 3) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro p _
      exact Finset.mem_Icc.mpr (C2048_isNormal.2 p.1 p.2.1 p.2.2)
    · rw [Finset.card_image_of_injective _ C2048_isNormal.1, Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
      norm_num
  have hsum_eq : (∑ p : Fin 2048 × Fin 2048 × Fin 2048, (C2048 p.1 p.2.1 p.2.2) ^ k) =
      ∑ v ∈ Finset.Icc 1 (2048 ^ 3), v ^ k := by
    rw [← himg, Finset.sum_image (s := (Finset.univ : Finset (Fin 2048 × Fin 2048 × Fin 2048)))
          (g := fun p : Fin 2048 × Fin 2048 × Fin 2048 => C2048 p.1 p.2.1 p.2.2)
          (Set.injOn_of_injective C2048_isNormal.1)]
  rw [magicSum, ← hsum_eq, ← htot, Nat.mul_div_right _ (by decide)]

/-! ## Section 5: Main Theorems — Perfect Tetramagic Cube of Order 2048 < 4096 < 8192 -/

theorem C2048_isPerfectPowerMagic (k : ℕ) (hk : k ≤ 4) :
    IsPerfectPowerMagic C2048 k := by
  have horthX : ∀ y z : Fin 2048, ∑ x : Fin 2048, (C2048 x y z) ^ k = refSum k := fun y z =>
    line_power_sum_eq id (fun _ => y) (fun _ => z) ![1, 0, 0] (by decide)
      0 (beta 11 y) (beta 11 z)
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk
  have hm : refSum k = magicSum 2048 k := refSum_eq_magicSum k horthX
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- Orthogonal lines
  · intro y z; exact (horthX y z).trans hm
  · intro x z
    exact (line_power_sum_eq (fun _ => x) id (fun _ => z) ![0, 1, 0] (by decide)
      (beta 11 x) 0 (beta 11 z)
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  · intro x y
    exact (line_power_sum_eq (fun _ => x) (fun _ => y) id ![0, 0, 1] (by decide)
      (beta 11 x) (beta 11 y) 0
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  -- Space diagonals
  · exact (line_power_sum_eq id id id ![1, 1, 1] (by decide) 0 0 0
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  · exact (line_power_sum_eq id id Fin.rev ![1, 1, 1] (by decide) 0 0 (fun _ => 1)
      (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp [rev_eq_bitComp, beta_bitComp]) k hk).trans hm
  · exact (line_power_sum_eq id Fin.rev id ![1, 1, 1] (by decide) 0 (fun _ => 1) 0
      (fun _ => by simp) (fun _ => by simp [rev_eq_bitComp, beta_bitComp])
      (fun _ => by simp) k hk).trans hm
  · exact (line_power_sum_eq Fin.rev id id ![1, 1, 1] (by decide) (fun _ => 1) 0 0
      (fun _ => by simp [rev_eq_bitComp, beta_bitComp]) (fun _ => by simp)
      (fun _ => by simp) k hk).trans hm
  -- Planar diagonals
  · intro i
    exact (line_power_sum_eq (fun _ => i) id id ![0, 1, 1] (by decide) (beta 11 i) 0 0
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  · intro i
    exact (line_power_sum_eq (fun _ => i) id Fin.rev ![0, 1, 1] (by decide)
      (beta 11 i) 0 (fun _ => 1)
      (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp [rev_eq_bitComp, beta_bitComp]) k hk).trans hm
  · intro j
    exact (line_power_sum_eq id (fun _ => j) id ![1, 0, 1] (by decide) 0 (beta 11 j) 0
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  · intro j
    exact (line_power_sum_eq id (fun _ => j) Fin.rev ![1, 0, 1] (by decide)
      0 (beta 11 j) (fun _ => 1)
      (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp [rev_eq_bitComp, beta_bitComp]) k hk).trans hm
  · intro z
    exact (line_power_sum_eq id id (fun _ => z) ![1, 1, 0] (by decide) 0 0 (beta 11 z)
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) k hk).trans hm
  · intro z
    exact (line_power_sum_eq id Fin.rev (fun _ => z) ![1, 1, 0] (by decide)
      0 (fun _ => 1) (beta 11 z)
      (fun _ => by simp) (fun _ => by simp [rev_eq_bitComp, beta_bitComp])
      (fun _ => by simp) k hk).trans hm

/-- `C2048` is a perfect tetramagic cube of order `2048`. -/
theorem C2048_isPerfectTetramagicCube : IsPerfectTetramagicCube C2048 :=
  ⟨C2048_isNormal,
   C2048_isPerfectPowerMagic 1 (by decide),
   C2048_isPerfectPowerMagic 2 (by decide),
   C2048_isPerfectPowerMagic 3 (by decide),
   C2048_isPerfectPowerMagic 4 (by decide)⟩

/-- There exists a perfect tetramagic cube of order `1 < n < 4096` (namely `n = 2048`). -/
theorem perfect_tetramagic_cube_lt_4096 :
    ∃ n : ℕ, 1 < n ∧ n < 4096 ∧ ∃ C : Cube n, IsPerfectTetramagicCube C :=
  ⟨2048, by decide, by decide, C2048, C2048_isPerfectTetramagicCube⟩

/-- Corollary: beats Boyer's 2003 order-8192 record by 4× in side length (64× in volume). -/
theorem perfect_tetramagic_cube_lt_8192 :
    ∃ n : ℕ, 1 < n ∧ n < 8192 ∧ ∃ C : Cube n, IsPerfectTetramagicCube C :=
  ⟨2048, by decide, by decide, C2048, C2048_isPerfectTetramagicCube⟩

end PerfectTetramagicCube2048

#print axioms PerfectTetramagicCube2048.perfect_tetramagic_cube_lt_4096
#print axioms PerfectTetramagicCube2048.C2048_isPerfectTetramagicCube
