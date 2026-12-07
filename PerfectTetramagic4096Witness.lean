/-
PerfectTetramagic4096Witness.lean
Formal verification of the seed-23261215 GL_36(F_2) witness (order 4096 = 2^12):
1. Verifies `W * W_inv = 1` and `W_inv * W = 1` via O(N^2) row-XOR checks (`decide +kernel`),
   yielding `Function.Bijective W.mulVec`.
2. Reduces `MinDistGe5` to distinctness of the 667 syndromes of weight <= 2, verified via
   a 4096-bit Nat bitmask across all 7 nonzero directions (`decide +kernel`).
3. Proves all 7 directions share identical k-th power sums for every k <= 4 and every offset.
-/

import PerfectTetramagic4096

namespace PerfectTetramagic4096Witness

open PerfectTetramagic4096

/-- Seed-23261215 witness rows encoded as 36-bit integers `[B0 (12b) | B1 (12b) | B2 (12b)]`. -/
def witnessList : List ℕ :=
  [11429903247, 17709200103, 20910123736, 66776244825, 48044949110,  9532104321,
   14624269268, 15918446234, 13548377097, 60012367530, 19066595993, 31645244231,
   54324351251, 13899515966,  3491201879, 41965219828, 22984781062, 35281036920,
   14148042381, 43295458063, 66957536791, 19938784444, 34951857260, 17846326049,
    6206800379, 16826202360, 10856169354, 55093893226, 43602603758, 53579300615,
   56286066496, 60524154716, 41333562999, 57165890017,   981158991,  3130414961]

/-- Explicit GF(2) inverse rows of `W`, encoded as 36-bit integers. -/
def witnessInvList : List ℕ :=
  [50295414631, 64977105736, 17813454071, 20357253595, 35211187494, 18473367395,
   21358127434, 38416786084, 41983528462, 47459526207, 55901370195, 49293784617,
   59601358263, 39385609098, 28176037319, 36584279732, 48626985181, 60109092628,
   67124098293, 29110196867, 26574606837, 33590649966,  3700898623, 16610960307,
   19652301904, 65022038474, 23529255096, 50585113599, 34899874614, 41010748953,
   52683271689, 57758240199, 48113785090, 60675736299, 63038732040, 67185047968]

private lemma witnessList_length : witnessList.length = 36 := rfl
private lemma witnessInvList_length : witnessInvList.length = 36 := rfl

def witnessInts (i : Fin 36) : ℕ :=
  witnessList[i.val]'(Nat.lt_of_lt_of_eq i.isLt witnessList_length.symm)

def witnessInvInts (i : Fin 36) : ℕ :=
  witnessInvList[i.val]'(Nat.lt_of_lt_of_eq i.isLt witnessInvList_length.symm)

/-- Extract bit `b` of natural number `n` as an element of `ZMod 2`. -/
def bitAt (n b : ℕ) : ZMod 2 :=
  if n.testBit b then 1 else 0

private lemma bitAt_zero (b : ℕ) : bitAt 0 b = 0 := by
  simp [bitAt]

private lemma bitAt_xor (x y b : ℕ) : bitAt (x ^^^ y) b = bitAt x b + bitAt y b := by
  simp only [bitAt, Nat.testBit_xor]
  cases x.testBit b <;> cases y.testBit b <;> decide

private lemma bitAt_two_pow (i j : ℕ) : bitAt (2 ^ i) j = if i = j then 1 else 0 := by
  unfold bitAt
  rw [Nat.testBit_two_pow]
  split_ifs <;> simp_all

/-- The three `36 × 12` block matrices `B_0, B_1, B_2` of the seed-23261215 witness. -/
def witnessBlocks : Fin 3 → Matrix (Fin 36) (Fin 12) (ZMod 2) :=
  fun k i j => bitAt (witnessInts i) (12 * k.val + j.val)

/-- The `36 × 36` witness matrix `W = [B_0 | B_1 | B_2]`. -/
def W : Matrix (Fin 36) (Fin 3 × Fin 12) (ZMod 2) :=
  blockMat (m := 12) witnessBlocks

/-- The `36 × 36` inverse matrix `W⁻¹`. -/
def W_inv : Matrix (Fin 3 × Fin 12) (Fin 36) (ZMod 2) :=
  fun (k, j) i => bitAt (witnessInvInts ⟨12 * k.val + j.val, by omega⟩) i.val

/-! ## Section 1: Fast O(N^2) Row-XOR Verification of Invertibility -/

private def fin36Equiv : Fin 3 × Fin 12 ≃ Fin 36 where
  toFun := fun (k, j) => ⟨12 * k.val + j.val, by omega⟩
  invFun := fun r => (⟨r.val / 12, by omega⟩, ⟨r.val % 12, by omega⟩)
  left_inv := fun (k, j) => by
    ext <;> (dsimp; omega)
  right_inv := fun r => by
    ext; dsimp; omega

/-- Computes row `a · B` over `GF(2)` via row XORs (36 ops per row). -/
def rowXorMulAux (a : ℕ) (B : Fin 36 → ℕ) : (k : ℕ) → k ≤ 36 → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    let prev := rowXorMulAux a B k (Nat.le_of_succ_le hk)
    if a.testBit k then prev ^^^ B ⟨k, hk⟩ else prev

private lemma bitAt_rowXorMulAux (a : ℕ) (B : Fin 36 → ℕ) (j : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 36),
      bitAt (rowXorMulAux a B k hk) j =
        ∑ r : Fin k, bitAt a r.val * bitAt (B ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) j
  | 0, _ => by simp [rowXorMulAux, bitAt_zero]
  | k + 1, hk => by
    rw [Fin.sum_univ_castSucc]
    simp only [rowXorMulAux, Fin.val_castSucc, Fin.val_last]
    cases hbit : a.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, bitAt, hbit, zero_mul, add_zero]
      exact bitAt_rowXorMulAux a B j k (Nat.le_of_succ_le hk)
    · simp only [↓reduceIte, bitAt_xor, bitAt_rowXorMulAux a B j k (Nat.le_of_succ_le hk)]
      congr 1
      simp [bitAt, hbit]

private theorem W_mul_W_inv_check :
    ∀ i : Fin 36, rowXorMulAux (witnessInts i) witnessInvInts 36 (le_refl 36) = 2 ^ i.val := by
  decide +kernel

private theorem W_inv_mul_W_check :
    ∀ i : Fin 36, rowXorMulAux (witnessInvInts i) witnessInts 36 (le_refl 36) = 2 ^ i.val := by
  decide +kernel

theorem W_mul_W_inv : W * W_inv = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.one_apply, W, blockMat, witnessBlocks, W_inv]
  have hsum :
      (∑ p : Fin 3 × Fin 12,
        bitAt (witnessInts i) (12 * p.1.val + p.2.val) *
        bitAt (witnessInvInts ⟨12 * p.1.val + p.2.val, by omega⟩) i'.val) =
      ∑ r : Fin 36, bitAt (witnessInts i) r.val * bitAt (witnessInvInts r) i'.val := by
    exact Equiv.sum_comp fin36Equiv
      (fun r : Fin 36 => bitAt (witnessInts i) r.val * bitAt (witnessInvInts r) i'.val)
  rw [hsum, ← bitAt_rowXorMulAux (witnessInts i) witnessInvInts i'.val 36 (le_refl 36),
      W_mul_W_inv_check i, bitAt_two_pow]
  by_cases h : i = i'
  · subst h; simp
  · have hval : i.val ≠ i'.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

theorem W_inv_mul_W : W_inv * W = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply, W, blockMat, witnessBlocks, W_inv]
  have hrow := bitAt_rowXorMulAux
    (witnessInvInts (fin36Equiv p)) witnessInts (fin36Equiv q).val 36 (le_refl 36)
  change (∑ r : Fin 36,
      bitAt (witnessInvInts (fin36Equiv p)) r.val *
      bitAt (witnessInts r) (fin36Equiv q).val) = _
  rw [← hrow, W_inv_mul_W_check (fin36Equiv p), bitAt_two_pow]
  by_cases h : p = q
  · subst h; simp
  · have hval : (fin36Equiv p).val ≠ (fin36Equiv q).val := fun hv =>
      h (fin36Equiv.injective (Fin.ext hv))
    simp [h, hval]

theorem W_bijective : Function.Bijective W.mulVec := by
  refine ⟨?_, ?_⟩
  · intro x y h
    have h' := congrArg W_inv.mulVec h
    simpa [Matrix.mulVec_mulVec, W_inv_mul_W] using h'
  · intro y
    refine ⟨W_inv.mulVec y, ?_⟩
    simp [Matrix.mulVec_mulVec, W_mul_W_inv]

/-! ## Section 2: O(N^2) Syndrome-Mask Verification of `MinDistGe5` -/

/-- Compute the 12-bit row of direction `(b0, b1, b2)` from a 36-bit integer row `w`. -/
def dirRowOfBits (b0 b1 b2 : Bool) (w : ℕ) : ℕ :=
  (if b0 then w % 4096 else 0) ^^^
  (if b1 then (w >>> 12) % 4096 else 0) ^^^
  (if b2 then (w >>> 24) % 4096 else 0)

/-- The 36 weight-1 syndromes of direction `(b0, b1, b2)`. -/
def dirRowsOfBits (b0 b1 b2 : Bool) : List ℕ :=
  witnessList.map (dirRowOfBits b0 b1 b2)

/-- All pairwise XORs `L[i] ^^^ L[j]` (`i < j`) of a list `L : List ℕ`. -/
def pairXors : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs.map (x ^^^ ·) ++ pairXors xs

/-- All 667 syndromes of weight `≤ 2` for direction `(b0, b1, b2)`. -/
def allSyndromesOfBits (b0 b1 b2 : Bool) : List ℕ :=
  let rs := dirRowsOfBits b0 b1 b2
  0 :: (rs ++ pairXors rs)

/-- O(|L|) bitmask uniqueness checker for lists of natural numbers. -/
def checkDistinctMask (mask : ℕ) : List ℕ → Bool
  | [] => true
  | s :: rest =>
    if mask.testBit s then false
    else checkDistinctMask (mask ||| (1 <<< s)) rest

private lemma dirRowOfBits_testBit_ge (b0 b1 b2 : Bool) (w : ℕ) {j : ℕ} (hj : 12 ≤ j) :
    (dirRowOfBits b0 b1 b2 w).testBit j = false := by
  have hmod : ∀ x : ℕ, (x % 4096).testBit j = false := by
    intro x
    change (x % 2 ^ 12).testBit j = false
    rw [Nat.testBit_mod_two_pow]
    simp [Nat.not_lt.mpr hj]
  have hcond : ∀ (b : Bool) (x : ℕ), (if b then x % 4096 else 0).testBit j = false := by
    intro b x
    cases b
    · simp
    · exact hmod x
  simp only [dirRowOfBits, Nat.testBit_xor, hcond]
  rfl

private lemma bitAt_dirRowOfBits (d : Fin 3 → ZMod 2) (i : Fin 36) (j : Fin 12) :
    bitAt (dirRowOfBits (decide (d 0 = 1)) (decide (d 1 = 1)) (decide (d 2 = 1)) (witnessInts i))
      j.val = dirMat (m := 12) witnessBlocks d i j := by
  simp only [dirRowOfBits, bitAt_xor, dirMat, witnessBlocks, Fin.sum_univ_three]
  have h0f : decide ((0 : ZMod 2) = 1) = false := by decide
  have h1t : decide ((1 : ZMod 2) = 1) = true := by decide
  have hterm : ∀ (c : ZMod 2) (x : ℕ),
      bitAt (if decide (c = 1) then x % 4096 else 0) j.val = c * bitAt x j.val := by
    intro c x
    have hlt : j.val < 12 := j.isLt
    have hbit : bitAt (x % 4096) j.val = bitAt x j.val := by
      have htb : (x % 4096).testBit j.val = x.testBit j.val := by
        change (x % 2 ^ 12).testBit j.val = x.testBit j.val
        rw [Nat.testBit_mod_two_pow]
        simp [hlt]
      simp only [bitAt, htb]
    rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
    · rw [h0f]; simp [bitAt_zero]
    · rw [h1t]; simp [hbit]
  have hsh : ∀ (w s : ℕ), bitAt (w >>> s) j.val = bitAt w (s + j.val) := by
    intro w s
    simp [bitAt, Nat.testBit_shiftRight]
  rw [hterm, hterm, hterm, hsh, hsh]
  simp

private lemma eq_of_bitAt_lt12 {x y : ℕ}
    (hx : ∀ j, 12 ≤ j → x.testBit j = false)
    (hy : ∀ j, 12 ≤ j → y.testBit j = false)
    (h : ∀ j : Fin 12, bitAt x j.val = bitAt y j.val) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 12
  · have hjb := h ⟨j, hj⟩
    simp only [bitAt] at hjb
    cases hx' : x.testBit j <;> cases hy' : y.testBit j
    · rfl
    · simp [hx', hy'] at hjb
    · simp [hx', hy'] at hjb
    · rfl
  · rw [hx j (Nat.le_of_not_lt hj), hy j (Nat.le_of_not_lt hj)]

private lemma xor_testBit_ge {x y : ℕ}
    (hx : ∀ j, 12 ≤ j → x.testBit j = false)
    (hy : ∀ j, 12 ≤ j → y.testBit j = false) :
    ∀ j, 12 ≤ j → (x ^^^ y).testBit j = false := by
  intro j hj
  rw [Nat.testBit_xor, hx j hj, hy j hj]
  rfl

private lemma checkDistinctMask_not_mem {mask : ℕ} {L : List ℕ}
    (h : checkDistinctMask mask L = true) :
    ∀ x ∈ L, mask.testBit x = false := by
  induction L generalizing mask with
  | nil => intro _ hx; cases hx
  | cons s rest ih =>
    simp only [checkDistinctMask] at h
    cases hs : mask.testBit s with
    | true => simp [hs] at h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · have hrest := ih h x hx'
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hrest
        exact hrest.1

private lemma nodup_of_checkDistinctMask {mask : ℕ} {L : List ℕ}
    (h : checkDistinctMask mask L = true) : L.Nodup := by
  induction L generalizing mask with
  | nil => exact List.nodup_nil
  | cons s rest ih =>
    simp only [checkDistinctMask] at h
    cases hs : mask.testBit s with
    | true => simp [hs] at h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      refine List.nodup_cons.mpr ⟨?_, ih h⟩
      intro hmem
      have hfalse := checkDistinctMask_not_mem h s hmem
      have htrue : (mask ||| (1 <<< s)).testBit s = true := by
        simp [Nat.testBit_or, Nat.shiftLeft_eq]
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse

private lemma pairXors_mem :
    ∀ {L : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < L.length),
      L[i]'(Nat.lt_trans hij hj) ^^^ L[j]'hj ∈ pairXors L
  | [], _, _, _, hj => by simp at hj
  | x :: xs, 0, j + 1, _, hj => by
    simp only [pairXors, List.mem_append, List.mem_map, List.getElem_cons_zero,
      List.getElem_cons_succ]
    exact Or.inl ⟨xs[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, rfl⟩
  | _ :: xs, i + 1, j + 1, hij, hj => by
    simp only [pairXors, List.mem_append, List.getElem_cons_succ]
    exact Or.inr (pairXors_mem (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj))

private lemma pairXors_inj :
    ∀ {L : List ℕ}, (pairXors L).Nodup →
      ∀ {i j u v : ℕ} (hij : i < j) (hj : j < L.length) (huv : u < v) (hv : v < L.length),
        L[i]'(Nat.lt_trans hij hj) ^^^ L[j]'hj = L[u]'(Nat.lt_trans huv hv) ^^^ L[v]'hv →
        i = u ∧ j = v
  | [], _, _, _, _, _, _, hj, _, _, _ => by simp at hj
  | x :: xs, hnd, i, j, u, v, hij, hj, huv, hv, heq => by
    simp only [pairXors, List.nodup_append] at hnd
    rcases hnd with ⟨hnd_map, hnd_tail, hdisj⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases u with
        | zero =>
          cases v with
          | zero => omega
          | succ v' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hj' : j' < (xs.map (x ^^^ ·)).length := by
              simpa using Nat.lt_of_succ_lt_succ hj
            have hv' : v' < (xs.map (x ^^^ ·)).length := by
              simpa using Nat.lt_of_succ_lt_succ hv
            have hget : (xs.map (x ^^^ ·))[j']'hj' = (xs.map (x ^^^ ·))[v']'hv' := by
              simpa using heq
            exact ⟨rfl, congrArg Nat.succ (hnd_map.getElem_inj_iff.mp hget)⟩
        | succ u' =>
          cases v with
          | zero => omega
          | succ v' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hm1 : x ^^^ xs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ xs.map (x ^^^ ·) :=
              List.mem_map.mpr ⟨xs[j']'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, rfl⟩
            have hm2 : xs[u']'(Nat.lt_trans (Nat.lt_of_succ_lt_succ huv) (Nat.lt_of_succ_lt_succ hv)) ^^^
                xs[v']'(Nat.lt_of_succ_lt_succ hv) ∈ pairXors xs :=
              pairXors_mem (Nat.lt_of_succ_lt_succ huv) (Nat.lt_of_succ_lt_succ hv)
            exact absurd heq (hdisj _ hm1 _ hm2)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases u with
        | zero =>
          cases v with
          | zero => omega
          | succ v' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hm1 : x ^^^ xs[v']'(Nat.lt_of_succ_lt_succ hv) ∈ xs.map (x ^^^ ·) :=
              List.mem_map.mpr ⟨xs[v']'(Nat.lt_of_succ_lt_succ hv), List.getElem_mem _, rfl⟩
            have hm2 : xs[i']'(Nat.lt_trans (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)) ^^^
                xs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ pairXors xs :=
              pairXors_mem (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
            exact absurd heq.symm (hdisj _ hm1 _ hm2)
        | succ u' =>
          cases v with
          | zero => omega
          | succ v' =>
            simp only [List.getElem_cons_succ] at heq
            have ⟨hiu, hjv⟩ := pairXors_inj hnd_tail
              (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)
              (Nat.lt_of_succ_lt_succ huv) (Nat.lt_of_succ_lt_succ hv) heq
            exact ⟨congrArg Nat.succ hiu, congrArg Nat.succ hjv⟩

private lemma eq_of_add_eq_zero_f2 {m : ℕ} {x y : Fin m → ZMod 2} (h : x + y = 0) : x = y := by
  funext j
  have hj := congrFun h j
  simp only [Pi.add_apply, Pi.zero_apply] at hj
  revert hj
  generalize x j = a
  generalize y j = b
  revert a b
  decide

private lemma minDistGe5_of_syndrome_nodup (d : Fin 3 → ZMod 2)
    (hnd : (allSyndromesOfBits (decide (d 0 = 1)) (decide (d 1 = 1)) (decide (d 2 = 1))).Nodup) :
    MinDistGe5 (dirMat (m := 12) witnessBlocks d) := by
  set b0 := decide (d 0 = 1)
  set b1 := decide (d 1 = 1)
  set b2 := decide (d 2 = 1)
  set rs := dirRowsOfBits b0 b1 b2
  let f : Fin (3 * 12) → Fin 12 → ZMod 2 := fun i j => dirMat (m := 12) witnessBlocks d i j
  have hrs_len : rs.length = 3 * 12 := rfl
  have hrs_lt : ∀ i : Fin (3 * 12), i.val < rs.length := fun i =>
    Nat.lt_of_lt_of_eq i.isLt hrs_len.symm
  have hrs_get : ∀ i : Fin (3 * 12), rs[i.val]'(hrs_lt i) = dirRowOfBits b0 b1 b2 (witnessInts i) := by
    intro i
    simp only [rs, dirRowsOfBits, List.getElem_map, witnessInts]
  have hrs_ge : ∀ (i : Fin (3 * 12)) (j : ℕ), 12 ≤ j → (rs[i.val]'(hrs_lt i)).testBit j = false := by
    intro i j hj
    rw [hrs_get i]
    exact dirRowOfBits_testBit_ge b0 b1 b2 (witnessInts i) hj
  have hrs_bit : ∀ (i : Fin (3 * 12)) (j : Fin 12), bitAt (rs[i.val]'(hrs_lt i)) j.val = f i j := by
    intro i j
    rw [hrs_get i]
    exact bitAt_dirRowOfBits d i j
  have h0_ge : ∀ j, 12 ≤ j → (0 : ℕ).testBit j = false := fun _ _ => by simp
  unfold allSyndromesOfBits at hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hnd
  rcases hnd with ⟨⟨h0_row, h0_pair⟩, hnd_app⟩
  rw [List.nodup_append] at hnd_app
  rcases hnd_app with ⟨_hnd_row, hnd_pair, hdisj⟩
  have hpair_mem : ∀ {x y : Fin (3 * 12)}, x ≠ y →
      rs[x.val]'(hrs_lt x) ^^^ rs[y.val]'(hrs_lt y) ∈ pairXors rs := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact pairXors_mem hlt (hrs_lt y)
    · rw [Nat.xor_comm]
      exact pairXors_mem hgt (hrs_lt x)
  have hpair_eq : ∀ {x y u v : Fin (3 * 12)}, x ≠ y → u ≠ v →
      rs[x.val]'(hrs_lt x) ^^^ rs[y.val]'(hrs_lt y) =
      rs[u.val]'(hrs_lt u) ^^^ rs[v.val]'(hrs_lt v) →
      x = u ∨ x = v := by
    intro x y u v hxy huv heq
    rcases lt_or_gt_of_ne hxy with hlt1 | hgt1 <;>
    rcases lt_or_gt_of_ne huv with hlt2 | hgt2
    · have ⟨h1, _⟩ := pairXors_inj hnd_pair hlt1 (hrs_lt y) hlt2 (hrs_lt v) heq
      exact Or.inl (Fin.ext h1)
    · rw [Nat.xor_comm (rs[u.val]'(hrs_lt u))] at heq
      have ⟨h1, _⟩ := pairXors_inj hnd_pair hlt1 (hrs_lt y) hgt2 (hrs_lt u) heq
      exact Or.inr (Fin.ext h1)
    · rw [Nat.xor_comm (rs[x.val]'(hrs_lt x))] at heq
      have ⟨_, h2⟩ := pairXors_inj hnd_pair hgt1 (hrs_lt x) hlt2 (hrs_lt v) heq
      exact Or.inr (Fin.ext h2)
    · rw [Nat.xor_comm (rs[x.val]'(hrs_lt x)),
          Nat.xor_comm (rs[u.val]'(hrs_lt u))] at heq
      have ⟨_, h2⟩ := pairXors_inj hnd_pair hgt1 (hrs_lt x) hgt2 (hrs_lt u) heq
      exact Or.inl (Fin.ext h2)
  intro S h1 h5 hsum
  have hsum : (∑ i ∈ S, f i) = 0 := hsum
  interval_cases hc : S.card
  · rcases Finset.card_eq_one.mp hc with ⟨a, rfl⟩
    simp only [Finset.sum_singleton] at hsum
    have ha0 : rs[a.val]'(hrs_lt a) = 0 := by
      apply eq_of_bitAt_lt12 (hrs_ge a) h0_ge
      intro j
      rw [hrs_bit a j, bitAt_zero]
      exact congrFun hsum j
    exact h0_row (ha0 ▸ List.getElem_mem (hrs_lt a))
  · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
    rw [Finset.sum_pair hab] at hsum
    have hab0 : rs[a.val]'(hrs_lt a) ^^^ rs[b.val]'(hrs_lt b) = 0 := by
      apply eq_of_bitAt_lt12 (xor_testBit_ge (hrs_ge a) (hrs_ge b)) h0_ge
      intro j
      rw [bitAt_xor, hrs_bit a j, hrs_bit b j, bitAt_zero]
      exact congrFun hsum j
    exact h0_pair (hab0 ▸ hpair_mem hab)
  · rcases Finset.card_eq_three.mp hc with ⟨a, b, c, hab, hac, hbc, rfl⟩
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
    have hsum' : (f a + f b) + f c = 0 := by rw [← hsum]; abel
    have heq := eq_of_add_eq_zero_f2 hsum'
    have hnat : rs[a.val]'(hrs_lt a) ^^^ rs[b.val]'(hrs_lt b) = rs[c.val]'(hrs_lt c) := by
      apply eq_of_bitAt_lt12 (xor_testBit_ge (hrs_ge a) (hrs_ge b)) (hrs_ge c)
      intro j
      rw [bitAt_xor, hrs_bit a j, hrs_bit b j, hrs_bit c j]
      exact congrFun heq j
    exact hdisj (rs[c.val]'(hrs_lt c)) (List.getElem_mem (hrs_lt c))
      (rs[c.val]'(hrs_lt c)) (hnat ▸ hpair_mem hab) rfl
  · rcases Finset.card_eq_succ.mp hc with ⟨a, S3, haS3, rfl, hc3⟩
    rcases Finset.card_eq_three.mp hc3 with ⟨b, c, e, hbc, hbe, hce, rfl⟩
    have hab : a ≠ b := fun h => haS3 (by simp [h])
    have hac : a ≠ c := fun h => haS3 (by simp [h])
    have hae : a ≠ e := fun h => haS3 (by simp [h])
    rw [Finset.sum_insert haS3, Finset.sum_insert (by simp [hbc, hbe]),
        Finset.sum_pair hce] at hsum
    have hsum' : (f a + f b) + (f c + f e) = 0 := by rw [← hsum]; abel
    have heq := eq_of_add_eq_zero_f2 hsum'
    have hnat : rs[a.val]'(hrs_lt a) ^^^ rs[b.val]'(hrs_lt b) =
        rs[c.val]'(hrs_lt c) ^^^ rs[e.val]'(hrs_lt e) := by
      apply eq_of_bitAt_lt12
        (xor_testBit_ge (hrs_ge a) (hrs_ge b))
        (xor_testBit_ge (hrs_ge c) (hrs_ge e))
      intro j
      rw [bitAt_xor, bitAt_xor, hrs_bit a j, hrs_bit b j, hrs_bit c j, hrs_bit e j]
      exact congrFun heq j
    rcases hpair_eq hab hce hnat with h | h
    · exact hac h
    · exact hae h

/-! ## Section 3: Kernel Verification of All 7 Directions -/

private theorem check_dir_001 :
    checkDistinctMask 0 (allSyndromesOfBits false false true) = true := by decide +kernel
private theorem check_dir_010 :
    checkDistinctMask 0 (allSyndromesOfBits false true false) = true := by decide +kernel
private theorem check_dir_011 :
    checkDistinctMask 0 (allSyndromesOfBits false true true) = true := by decide +kernel
private theorem check_dir_100 :
    checkDistinctMask 0 (allSyndromesOfBits true false false) = true := by decide +kernel
private theorem check_dir_101 :
    checkDistinctMask 0 (allSyndromesOfBits true false true) = true := by decide +kernel
private theorem check_dir_110 :
    checkDistinctMask 0 (allSyndromesOfBits true true false) = true := by decide +kernel
private theorem check_dir_111 :
    checkDistinctMask 0 (allSyndromesOfBits true true true) = true := by decide +kernel

private theorem witness_all_dirs_check (d : Fin 3 → ZMod 2) (hd : d ≠ 0) :
    checkDistinctMask 0
      (allSyndromesOfBits (decide (d 0 = 1)) (decide (d 1 = 1)) (decide (d 2 = 1))) = true := by
  have h012 : ¬(d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hd
    funext k
    fin_cases k <;> assumption
  generalize d 0 = a at h012 ⊢
  generalize d 1 = b at h012 ⊢
  generalize d 2 = c at h012 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact absurd ⟨rfl, rfl, rfl⟩ h012
  · exact check_dir_001
  · exact check_dir_010
  · exact check_dir_011
  · exact check_dir_100
  · exact check_dir_101
  · exact check_dir_110
  · exact check_dir_111

theorem witness_all_dirs_minDistGe5 :
    ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe5 (dirMat (m := 12) witnessBlocks d) :=
  fun d hd => minDistGe5_of_syndrome_nodup d (nodup_of_checkDistinctMask (witness_all_dirs_check d hd))

/-! ## Section 4: Order-4096 Cube Power-Sum Invariance (`k ≤ 4`) -/

/-- Pack three 12-bit vectors into `Fin 3 × Fin 12 → ZMod 2`. -/
def pack3 (u v w : Fin 12 → ZMod 2) : Fin 3 × Fin 12 → ZMod 2
  | (0, j) => u j
  | (1, j) => v j
  | (2, j) => w j

/-- Every line along any nonzero direction `d` and offset `c` has identical `k`-th power sum
for every `k ≤ 4`. -/
theorem cube4096_tetramagic_invariance
    (d1 d2 : Fin 3 → ZMod 2) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (c1 c2 : Fin 36 → ZMod 2) (k : ℕ) (hk : k ≤ 4) :
    (∑ t : Fin 12 → ZMod 2, (nuZ 36 ((dirMat (m := 12) witnessBlocks d1).mulVec t + c1)) ^ k) =
    (∑ t : Fin 12 → ZMod 2, (nuZ 36 ((dirMat (m := 12) witnessBlocks d2).mulVec t + c2)) ^ k) :=
  @power_sum_invariant 12 36 5 k (Nat.lt_succ_of_le hk)
    (dirMat (m := 12) witnessBlocks d1) (dirMat (m := 12) witnessBlocks d2)
    (witness_all_dirs_minDistGe5 d1 hd1) (witness_all_dirs_minDistGe5 d2 hd2) c1 c2

end PerfectTetramagic4096Witness
