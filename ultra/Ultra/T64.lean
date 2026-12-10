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

module

public import Ultra.PowCube

@[expose] public section

/-! # Ultra.T64 (2026-12-09)

An F2-linear cube of order 64 = 2^6 with an output XOR constant. Strength 3 holds in the six
directions other than (1,1,1); the four space diagonals are checked by kernel computation.
Part 1 is order-generic (a variant of Ultra.PowCube with a constant vector and six directions);
Part 2 is the witness. -/

namespace PerfectTrimagicPow

open PerfectTrimagic128 PerfectTrimagicCube128

variable {m : ℕ}

/-- The cube of order 2^m of the block matrix of `B` with the output constant `cv` added. -/
def cubeC (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) (cv : Fin (3 * m) → ZMod 2) :
    Cube (2 ^ m) :=
  fun x y z =>
    1 + nuNat (3 * m) ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z)) + cv)

theorem cubeC_isNormal (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (cv : Fin (3 * m) → ZMod 2)
    (hinj : Function.Injective (blockMat B).mulVec) : IsNormal (cubeC B cv) := by
  refine ⟨?_, ?_⟩
  · intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [cubeC] at h
    have hnu : nuNat (3 * m)
          ((blockMat B).mulVec (pack3 (beta m x₁) (beta m y₁) (beta m z₁)) + cv) =
        nuNat (3 * m)
          ((blockMat B).mulVec (pack3 (beta m x₂) (beta m y₂) (beta m z₂)) + cv) := by omega
    have hp : ((beta m x₁, beta m y₁, beta m z₁) :
        (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2)) =
        (beta m x₂, beta m y₂, beta m z₂) :=
      pack3_injective (hinj (add_right_cancel (nuNat_injective _ hnu)))
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hx, hy, hz⟩ := hp
    rw [beta_injective m hx, beta_injective m hy, beta_injective m hz]
  · intro x y z
    have hlt := nuNat_lt (3 * m)
      ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z)) + cv)
    have hpow : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    simp only [cubeC]
    omega

lemma cubeC_cast_int (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (cv : Fin (3 * m) → ZMod 2) (x y z : Fin (2 ^ m)) :
    (cubeC B cv x y z : ℤ) =
      1 + nuZ (3 * m) ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z)) + cv) := by
  simp only [cubeC, Nat.cast_add, Nat.cast_one, nuNat_cast_int]

/-- Reference line power sum along the x axis through the origin. -/
def refSumC (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) (cv : Fin (3 * m) → ZMod 2)
    (k : ℕ) : ℕ :=
  ∑ t : Fin (2 ^ m), (cubeC B cv t z0 z0) ^ k

/-- A line with direction `d` has the reference power sums, given strength 3 in direction `d`
    and in the x direction only. -/
lemma line_power_sums_eqC (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (cv : Fin (3 * m) → ZMod 2)
    (h100 : MinDistGe4 (dirMat B ![1, 0, 0]))
    (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (d : Fin 3 → ZMod 2) (hd : MinDistGe4 (dirMat B d))
    (ox oy oz : Fin m → ZMod 2)
    (hx : ∀ t, beta m (fx t) = d 0 • beta m t + ox)
    (hy : ∀ t, beta m (fy t) = d 1 • beta m t + oy)
    (hz : ∀ t, beta m (fz t) = d 2 • beta m t + oz) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∑ t : Fin (2 ^ m), (cubeC B cv (fx t) (fy t) (fz t)) ^ k = refSumC B cv k := by
  have hline : ∀ (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (d : Fin 3 → ZMod 2)
      (ox oy oz : Fin m → ZMod 2),
      (∀ t, beta m (fx t) = d 0 • beta m t + ox) → (∀ t, beta m (fy t) = d 1 • beta m t + oy) →
      (∀ t, beta m (fz t) = d 2 • beta m t + oz) → ∀ t,
      (cubeC B cv (fx t) (fy t) (fz t) : ℤ) = 1 + nuZ (3 * m)
        ((dirMat B d).mulVec (beta m t) + ((blockMat B).mulVec (pack3 ox oy oz) + cv)) := by
    intro fx fy fz d ox oy oz hx hy hz t
    rw [cubeC_cast_int, hx t, hy t, hz t, pack3_add, Matrix.mulVec_add,
      blockMat_mulVec_pack3_dir, add_assoc]
  have h1 := hline fx fy fz d ox oy oz hx hy hz
  have h0 := hline id (fun _ => z0) (fun _ => z0) ![1, 0, 0] 0 0 0 (fun t => by simp)
    (fun t => by simp [beta_z0]) (fun t => by simp [beta_z0])
  have hre : ∀ f : (Fin m → ZMod 2) → ℤ, (∑ t : Fin (2 ^ m), f (beta m t)) = ∑ u, f u :=
    fun f => Equiv.sum_comp (betaEquiv m) f
  have i1 := power_sum_invariant_k1 _ _ hd h100
    ((blockMat B).mulVec (pack3 ox oy oz) + cv) ((blockMat B).mulVec (pack3 0 0 0) + cv)
  have i2 := power_sum_invariant_k2 _ _ hd h100
    ((blockMat B).mulVec (pack3 ox oy oz) + cv) ((blockMat B).mulVec (pack3 0 0 0) + cv)
  have i3 := power_sum_invariant_k3 _ _ hd h100
    ((blockMat B).mulVec (pack3 ox oy oz) + cv) ((blockMat B).mulVec (pack3 0 0 0) + cv)
  have key : ∑ t : Fin (2 ^ m), ((cubeC B cv (fx t) (fy t) (fz t) : ℤ)) ^ k =
      ∑ t : Fin (2 ^ m), ((cubeC B cv (id t) z0 z0 : ℤ)) ^ k := by
    simp only [h1, h0]
    rw [hre (fun u => (1 + nuZ (3 * m) ((dirMat B d).mulVec u +
        ((blockMat B).mulVec (pack3 ox oy oz) + cv))) ^ k),
      hre (fun u => (1 + nuZ (3 * m) ((dirMat B ![1, 0, 0]).mulVec u +
        ((blockMat B).mulVec (pack3 0 0 0) + cv))) ^ k)]
    rcases hk with rfl | rfl | rfl
    · simp only [pow_one, Finset.sum_add_distrib, i1]
    · have e : ∀ a : ℤ, (1 + a) ^ 2 = 1 + 2 * a + a ^ 2 := fun a => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, i1, i2]
    · have e : ∀ a : ℤ, (1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 3 := fun a => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, i1, i2, i3]
  unfold refSumC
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

/-- Orthogonal lines and planar diagonals of `cubeC B cv` from strength 3 in the six directions
    other than (1,1,1). -/
lemma cubeC_six_dirs (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (cv : Fin (3 * m) → ZMod 2)
    (hdir : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → d ≠ ![1, 1, 1] → MinDistGe4 (dirMat B d))
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    OrthogonalMagic (cubeC B cv) k (refSumC B cv k) ∧
      PlanarDiagonalMagic (cubeC B cv) k (refSumC B cv k) := by
  have hr : ∀ t : Fin (2 ^ m), beta m t.rev = beta m t + fun _ => 1 := fun t => by
    rw [rev_eq_bitComp, beta_bitComp]
  have n1 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have n2 : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 1) (by decide)
  have n3 : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 2) (by decide)
  have n5 : (![0, 1, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 1) (by decide)
  have n6 : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have n7 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have e1 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 1) (by decide)
  have e2 : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 0) (by decide)
  have e3 : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 0) (by decide)
  have e5 : (![0, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 0) (by decide)
  have e6 : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 1) (by decide)
  have e7 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] :=
    fun h => absurd (congrFun h 2) (by decide)
  have L := line_power_sums_eqC B cv (hdir _ n1 e1)
  refine ⟨⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩,
    ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩⟩
  · exact L id (fun _ => y) (fun _ => z) _ (hdir _ n1 e1) 0 (beta m y) (beta m z)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => x) id (fun _ => z) _ (hdir _ n2 e2) (beta m x) 0 (beta m z)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => x) (fun _ => y) id _ (hdir _ n3 e3) (beta m x) (beta m y) 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => i) id id _ (hdir _ n5 e5) (beta m i) 0 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => i) id Fin.rev _ (hdir _ n5 e5) (beta m i) 0 (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [hr]) k hk
  · exact L id (fun _ => j) id _ (hdir _ n6 e6) 0 (beta m j) 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id (fun _ => j) Fin.rev _ (hdir _ n6 e6) 0 (beta m j) (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [hr]) k hk
  · exact L id id (fun _ => c) _ (hdir _ n7 e7) 0 0 (beta m c)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id Fin.rev (fun _ => c) _ (hdir _ n7 e7) 0 (fun _ => 1) (beta m c)
      (fun t => by simp) (fun t => by simp [hr]) (fun t => by simp) k hk

/-- THE SIX-PLUS-FOUR THEOREM: an injective block matrix with strength 3 in the six directions
    other than (1,1,1), any output constant, and the four space diagonals equal to the reference
    line at the powers 1, 2, 3, give a perfect trimagic cube of order 2^m. -/
theorem cubeC_isPerfectTrimagicCube (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (cv : Fin (3 * m) → ZMod 2)
    (hinj : Function.Injective (blockMat B).mulVec)
    (hdir : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → d ≠ ![1, 1, 1] → MinDistGe4 (dirMat B d))
    (hdiag : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) →
      SpaceDiagonalMagic (cubeC B cv) k (refSumC B cv k)) :
    IsPerfectTrimagicCube (cubeC B cv) := by
  have hN := cubeC_isNormal B cv hinj
  have P : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → IsPerfectPowerMagic (cubeC B cv) k := by
    intro k hk
    have h := cubeC_six_dirs B cv hdir k hk
    have hs := hdiag k hk
    have hS := sum_eq_magicSum_of_normal (Nat.two_pow_pos m) (cubeC B cv) hN k (refSumC B cv k) h.1.1
    rw [hS] at h hs
    exact ⟨h.1, hs, h.2⟩
  exact ⟨hN, P 1 (Or.inl rfl), P 2 (Or.inr (Or.inl rfl)), P 3 (Or.inr (Or.inr rfl))⟩

/-- Strength 3 in the six directions other than (1,1,1) from six Boolean integer checks. -/
theorem dirs6_minDistGe4 (m : ℕ) (w : ℕ → ℕ)
    (h1 : natCheckB m (3 * m) (dirRow m w ![1, 0, 0]) = true)
    (h2 : natCheckB m (3 * m) (dirRow m w ![0, 1, 0]) = true)
    (h3 : natCheckB m (3 * m) (dirRow m w ![1, 1, 0]) = true)
    (h4 : natCheckB m (3 * m) (dirRow m w ![0, 0, 1]) = true)
    (h5 : natCheckB m (3 * m) (dirRow m w ![1, 0, 1]) = true)
    (h6 : natCheckB m (3 * m) (dirRow m w ![0, 1, 1]) = true) :
    ∀ d : Fin 3 → ZMod 2, d ≠ 0 → d ≠ ![1, 1, 1] → MinDistGe4 (dirMat (blocksOf m w) d) := by
  intro d hd hne
  rw [dirMat_blocksOf]
  apply minDistGe4_of_check
  apply minDistGe4Check_of_natCheck (fun i : Fin (3 * m) => dirRow m w d i.val)
  apply natCheck_of_B
  rcases ne_zero_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, absurd rfl hne]

end PerfectTrimagicPow

namespace PerfectTrimagicCube64

open PerfectTrimagic128 PerfectTrimagicCube128 PerfectTrimagicPow

/-- Witness rows as 18-bit integers, listed by output bit position: bits 0..5 x, 6..11 y,
    12..17 z (design/FOUND_ORDER64.json, rows re-ordered so that the permutation is the identity). -/
def witnessList : List ℕ :=
  [189415, 142293, 98131, 216091, 119597, 253259,
    192697, 59469, 32655, 14699, 242241, 99834,
    203507, 69727, 177390, 199897, 36551, 115199]

/-- Row `i` of the witness (0 past the end). -/
def witnessInts (i : ℕ) : ℕ := witnessList.getD i 0

/-- Rows of a left inverse V (V * W = 1), row c as an integer over the rows of W. -/
def witnessInvList : List ℕ :=
  [174696, 35984, 43188, 47844, 239979, 99803,
    93627, 132772, 5285, 151468, 224603, 202401,
    344, 95520, 223111, 184581, 53536, 194594]

/-- The output XOR constant. -/
def cConst : ℕ := 49221

/-- The blocks B_0, B_1, B_2 of the witness. -/
def B : Fin 3 → Matrix (Fin (3 * 6)) (Fin 6) (ZMod 2) := blocksOf 6 witnessInts

/-- The constant as a vector of bits. -/
def cv : Fin (3 * 6) → ZMod 2 := fun i => bitAt cConst i.val

/-- The left inverse, indexed like the columns of `blockMat B`. -/
def W_inv : Matrix (Fin 3 × Fin 6) (Fin (3 * 6)) (ZMod 2) :=
  fun p i => bitAt (witnessInvList.getD (6 * p.1.val + p.2.val) 0) i.val

theorem W_inv_mul_W : W_inv * blockMat B = 1 := by
  decide +kernel

theorem dir1 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![1, 0, 0]) = true := by
  decide +kernel

theorem dir2 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![0, 1, 0]) = true := by
  decide +kernel

theorem dir3 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![1, 1, 0]) = true := by
  decide +kernel

theorem dir4 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![0, 0, 1]) = true := by
  decide +kernel

theorem dir5 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![1, 0, 1]) = true := by
  decide +kernel

theorem dir6 : natCheckB 6 (3 * 6) (dirRow 6 witnessInts ![0, 1, 1]) = true := by
  decide +kernel

/-- The four space diagonals against the reference x-line, power 1 (64 cells each, kernel). -/
theorem diag1 : SpaceDiagonalMagic (cubeC B cv) 1 (refSumC B cv 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The four space diagonals against the reference x-line, power 2. -/
theorem diag2 : SpaceDiagonalMagic (cubeC B cv) 2 (refSumC B cv 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The four space diagonals against the reference x-line, power 3. -/
theorem diag3 : SpaceDiagonalMagic (cubeC B cv) 3 (refSumC B cv 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The 1-indexed cube of order 64. -/
def C64 : Cube 64 := cubeC B cv

/-- `C64` is a perfect trimagic cube of order 64. -/
theorem C64_isPerfectTrimagicCube : IsPerfectTrimagicCube C64 :=
  cubeC_isPerfectTrimagicCube B cv (mulVec_injective_of_left_inv _ _ W_inv_mul_W)
    (dirs6_minDistGe4 6 witnessInts dir1 dir2 dir3 dir4 dir5 dir6)
    (fun k hk => by
      rcases hk with rfl | rfl | rfl
      exacts [diag1, diag2, diag3])

/-- There exists a perfect trimagic cube of order 64 = 2^6. -/
theorem perfect_trimagic_cube_64 : ∃ C : Cube 64, IsPerfectTrimagicCube C :=
  ⟨C64, C64_isPerfectTrimagicCube⟩

end PerfectTrimagicCube64

#print axioms PerfectTrimagicCube64.perfect_trimagic_cube_64
#print axioms PerfectTrimagicCube64.C64_isPerfectTrimagicCube
