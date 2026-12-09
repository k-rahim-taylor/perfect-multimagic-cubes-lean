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

PUNCH LINE: cubeOf_isPerfectTrimagicCube.
(The joke claims exactly the theorem: for every m, every injective block matrix with strength 3
in all seven directions gives a perfect trimagic cube of order 2^m; it brings no matrix itself.)
-/

module

public import Ultra.Defs
public import Ultra.PowEngine

@[expose] public section

/-! # Ultra.PowCube (hand-written, 2026-12-09)

The order-1024 argument of Ultra.T1024 with the order made a parameter: any
`B : Fin 3 → Matrix (Fin (3m)) (Fin m) (ZMod 2)` whose block matrix `[B0 | B1 | B2]` is injective
and whose seven direction matrices have minimum distance >= 4 gives a perfect trimagic cube of
order 2^m. Nothing here evaluates anything of size 2^m. -/

namespace PerfectTrimagicPow

open PerfectTrimagic128 PerfectTrimagicCube128

variable {m : ℕ}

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

lemma blockMat_mulVec_pack3_dir (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (d : Fin 3 → ZMod 2) (t : Fin m → ZMod 2) :
    (blockMat B).mulVec (pack3 (d 0 • t) (d 1 • t) (d 2 • t)) = (dirMat B d).mulVec t := by
  funext i
  simp only [Matrix.mulVec, dotProduct, blockMat, dirMat]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  fin_cases k <;> simp [pack3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The 1-indexed cube of order 2^m induced by the block matrix of `B`. -/
def cubeOf (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) : Cube (2 ^ m) :=
  fun x y z => 1 + nuNat (3 * m) ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z)))

theorem cubeOf_isNormal (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hinj : Function.Injective (blockMat B).mulVec) : IsNormal (cubeOf B) := by
  refine ⟨?_, ?_⟩
  · intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [cubeOf] at h
    have hnu : nuNat (3 * m) ((blockMat B).mulVec (pack3 (beta m x₁) (beta m y₁) (beta m z₁))) =
        nuNat (3 * m) ((blockMat B).mulVec (pack3 (beta m x₂) (beta m y₂) (beta m z₂))) := by omega
    have hp : ((beta m x₁, beta m y₁, beta m z₁) :
        (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin m → ZMod 2)) =
        (beta m x₂, beta m y₂, beta m z₂) := pack3_injective (hinj (nuNat_injective _ hnu))
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hx, hy, hz⟩ := hp
    rw [beta_injective m hx, beta_injective m hy, beta_injective m hz]
  · intro x y z
    have hlt := nuNat_lt (3 * m) ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z)))
    have hpow : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    simp only [cubeOf]
    omega

lemma cubeOf_cast_int (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) (x y z : Fin (2 ^ m)) :
    (cubeOf B x y z : ℤ) =
      1 + nuZ (3 * m) ((blockMat B).mulVec (pack3 (beta m x) (beta m y) (beta m z))) := by
  simp only [cubeOf, Nat.cast_add, Nat.cast_one, nuNat_cast_int]

/-- The point 0 of `Fin (2^m)`. -/
def z0 : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩

lemma beta_z0 : beta m (z0 (m := m)) = 0 := by
  funext j; simp [beta, z0]

/-- Reference line power sum along the x axis through the origin. -/
def refSum (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2)) (k : ℕ) : ℕ :=
  ∑ t : Fin (2 ^ m), (cubeOf B t z0 z0) ^ k

/-- Every line whose binary coordinates are affine in `beta m t`, with nonzero direction `d`,
    has the power sums of the reference line at the powers 1, 2 and 3. -/
lemma line_power_sums_eq (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hdir : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe4 (dirMat B d))
    (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (d : Fin 3 → ZMod 2) (hd : d ≠ 0)
    (ox oy oz : Fin m → ZMod 2)
    (hx : ∀ t, beta m (fx t) = d 0 • beta m t + ox)
    (hy : ∀ t, beta m (fy t) = d 1 • beta m t + oy)
    (hz : ∀ t, beta m (fz t) = d 2 • beta m t + oz) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∑ t : Fin (2 ^ m), (cubeOf B (fx t) (fy t) (fz t)) ^ k = refSum B k := by
  have d0ne : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have hline : ∀ (fx fy fz : Fin (2 ^ m) → Fin (2 ^ m)) (d : Fin 3 → ZMod 2)
      (ox oy oz : Fin m → ZMod 2),
      (∀ t, beta m (fx t) = d 0 • beta m t + ox) → (∀ t, beta m (fy t) = d 1 • beta m t + oy) →
      (∀ t, beta m (fz t) = d 2 • beta m t + oz) → ∀ t,
      (cubeOf B (fx t) (fy t) (fz t) : ℤ) = 1 + nuZ (3 * m)
        ((dirMat B d).mulVec (beta m t) + (blockMat B).mulVec (pack3 ox oy oz)) := by
    intro fx fy fz d ox oy oz hx hy hz t
    rw [cubeOf_cast_int, hx t, hy t, hz t, pack3_add, Matrix.mulVec_add, blockMat_mulVec_pack3_dir]
  have h1 := hline fx fy fz d ox oy oz hx hy hz
  have h0 := hline id (fun _ => z0) (fun _ => z0) ![1, 0, 0] 0 0 0 (fun t => by simp)
    (fun t => by simp [beta_z0]) (fun t => by simp [beta_z0])
  have hre : ∀ f : (Fin m → ZMod 2) → ℤ, (∑ t : Fin (2 ^ m), f (beta m t)) = ∑ u, f u :=
    fun f => Equiv.sum_comp (betaEquiv m) f
  have i1 := power_sum_invariant_k1 _ _ (hdir d hd) (hdir _ d0ne)
    ((blockMat B).mulVec (pack3 ox oy oz)) ((blockMat B).mulVec (pack3 0 0 0))
  have i2 := power_sum_invariant_k2 _ _ (hdir d hd) (hdir _ d0ne)
    ((blockMat B).mulVec (pack3 ox oy oz)) ((blockMat B).mulVec (pack3 0 0 0))
  have i3 := power_sum_invariant_k3 _ _ (hdir d hd) (hdir _ d0ne)
    ((blockMat B).mulVec (pack3 ox oy oz)) ((blockMat B).mulVec (pack3 0 0 0))
  have key : ∑ t : Fin (2 ^ m), ((cubeOf B (fx t) (fy t) (fz t) : ℤ)) ^ k =
      ∑ t : Fin (2 ^ m), ((cubeOf B (id t) z0 z0 : ℤ)) ^ k := by
    simp only [h1, h0]
    rw [hre (fun u => (1 + nuZ (3 * m) ((dirMat B d).mulVec u +
        (blockMat B).mulVec (pack3 ox oy oz))) ^ k),
      hre (fun u => (1 + nuZ (3 * m) ((dirMat B ![1, 0, 0]).mulVec u +
        (blockMat B).mulVec (pack3 0 0 0))) ^ k)]
    rcases hk with rfl | rfl | rfl
    · simp only [pow_one, Finset.sum_add_distrib, i1]
    · have e : ∀ a : ℤ, (1 + a) ^ 2 = 1 + 2 * a + a ^ 2 := fun a => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, i1, i2]
    · have e : ∀ a : ℤ, (1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 3 := fun a => by ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, i1, i2, i3]
  unfold refSum
  exact_mod_cast key

lemma refSum_eq_magicSum (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hinj : Function.Injective (blockMat B).mulVec) (k : ℕ)
    (horth : ∀ y z : Fin (2 ^ m), ∑ x : Fin (2 ^ m), (cubeOf B x y z) ^ k = refSum B k) :
    refSum B k = magicSum (2 ^ m) k := by
  set n := 2 ^ m
  have hN := cubeOf_isNormal B hinj
  have htot : n ^ 2 * refSum B k = ∑ p : Fin n × Fin n × Fin n, (cubeOf B p.1 p.2.1 p.2.2) ^ k := by
    calc n ^ 2 * refSum B k
        = ∑ _y : Fin n, ∑ _z : Fin n, refSum B k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ = ∑ y : Fin n, ∑ z : Fin n, ∑ x : Fin n, (cubeOf B x y z) ^ k := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => (horth y z).symm
      _ = ∑ y : Fin n, ∑ x : Fin n, ∑ z : Fin n, (cubeOf B x y z) ^ k :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, (cubeOf B x y z) ^ k := Finset.sum_comm
      _ = ∑ p : Fin n × Fin n × Fin n, (cubeOf B p.1 p.2.1 p.2.2) ^ k := by
            simp only [Fintype.sum_prod_type]
  have himg : (Finset.univ.image (fun p : Fin n × Fin n × Fin n => cubeOf B p.1 p.2.1 p.2.2)) =
      Finset.Icc 1 (n ^ 3) := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro p _
      exact Finset.mem_Icc.mpr (hN.2 p.1 p.2.1 p.2.2)
    · rw [Finset.card_image_of_injective _ hN.1, Finset.card_univ,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
      apply le_of_eq
      simp only [n, Nat.add_sub_cancel]
      ring
  have hsum_eq : (∑ p : Fin n × Fin n × Fin n, (cubeOf B p.1 p.2.1 p.2.2) ^ k) =
      ∑ v ∈ Finset.Icc 1 (n ^ 3), v ^ k := by
    rw [← himg, Finset.sum_image (s := (Finset.univ : Finset (Fin n × Fin n × Fin n)))
      (g := fun p : Fin n × Fin n × Fin n => cubeOf B p.1 p.2.1 p.2.2)
      (Set.injOn_of_injective hN.1)]
  rw [magicSum, ← hsum_eq, ← htot, Nat.mul_div_right _ (by positivity)]

/-- All 3n^2 + 4 + 6n lines of `cubeOf B` have the reference power sums at k = 1, 2, 3. -/
lemma cubeOf_all_lines (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hdir : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe4 (dirMat B d))
    (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    OrthogonalMagic (cubeOf B) k (refSum B k) ∧ SpaceDiagonalMagic (cubeOf B) k (refSum B k) ∧
      PlanarDiagonalMagic (cubeOf B) k (refSum B k) := by
  have L := line_power_sums_eq B hdir
  have hr : ∀ t : Fin (2 ^ m), beta m t.rev = beta m t + fun _ => 1 := fun t => by
    rw [rev_eq_bitComp, beta_bitComp]
  have n1 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have n2 : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 1) (by decide)
  have n3 : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 2) (by decide)
  have n4 : (![1, 1, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have n5 : (![0, 1, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 1) (by decide)
  have n6 : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have n7 : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  refine ⟨⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩⟩
  · exact L id (fun _ => y) (fun _ => z) _ n1 0 (beta m y) (beta m z)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => x) id (fun _ => z) _ n2 (beta m x) 0 (beta m z)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => x) (fun _ => y) id _ n3 (beta m x) (beta m y) 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id id id _ n4 0 0 0 (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id id Fin.rev _ n4 0 0 (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [hr]) k hk
  · exact L id Fin.rev id _ n4 0 (fun _ => 1) 0
      (fun t => by simp) (fun t => by simp [hr]) (fun t => by simp) k hk
  · exact L Fin.rev id id _ n4 (fun _ => 1) 0 0
      (fun t => by simp [hr]) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => i) id id _ n5 (beta m i) 0 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L (fun _ => i) id Fin.rev _ n5 (beta m i) 0 (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [hr]) k hk
  · exact L id (fun _ => j) id _ n6 0 (beta m j) 0
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id (fun _ => j) Fin.rev _ n6 0 (beta m j) (fun _ => 1)
      (fun t => by simp) (fun t => by simp) (fun t => by simp [hr]) k hk
  · exact L id id (fun _ => c) _ n7 0 0 (beta m c)
      (fun t => by simp) (fun t => by simp) (fun t => by simp) k hk
  · exact L id Fin.rev (fun _ => c) _ n7 0 (fun _ => 1) (beta m c)
      (fun t => by simp) (fun t => by simp [hr]) (fun t => by simp) k hk

/-- THE ORDER-GENERIC THEOREM: an injective block matrix with strength 3 in all seven directions
    gives a perfect trimagic cube of order 2^m. -/
theorem cubeOf_isPerfectTrimagicCube (B : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2))
    (hinj : Function.Injective (blockMat B).mulVec)
    (hdir : ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe4 (dirMat B d)) :
    IsPerfectTrimagicCube (cubeOf B) := by
  have P : ∀ k, (k = 1 ∨ k = 2 ∨ k = 3) → IsPerfectPowerMagic (cubeOf B) k := by
    intro k hk
    have h := cubeOf_all_lines B hdir k hk
    rw [refSum_eq_magicSum B hinj k h.1.1] at h
    exact h
  exact ⟨cubeOf_isNormal B hinj, P 1 (Or.inl rfl), P 2 (Or.inr (Or.inl rfl)),
    P 3 (Or.inr (Or.inr rfl))⟩

/-- An injective linear map from a left inverse (the form the witness files check). -/
lemma mulVec_injective_of_left_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ (ZMod 2)) (V : Matrix κ ι (ZMod 2)) (h : V * W = 1) :
    Function.Injective W.mulVec := by
  intro x y hxy
  have h' := congrArg V.mulVec hxy
  simpa [Matrix.mulVec_mulVec, h] using h'

end PerfectTrimagicPow
