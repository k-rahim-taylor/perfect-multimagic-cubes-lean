/-
PerfectTetramagic2048Witness.lean
Formal verification of the seed-20261206 block-circulant GL_33(F_2) witness (order 2048 = 2^11):
1. Verifies `W * W_inv = 1` and `W_inv * W = 1` via O(N^2) row-XOR checks (`decide +kernel`),
   yielding `Function.Bijective W.mulVec`.
2. Reduces `MinDistGe5` to distinctness of the 562 syndromes of weight <= 2, verified via
   a 2048-bit Nat bitmask across all 7 nonzero directions (`decide +kernel`).
3. Proves all 7 directions share identical k-th power sums for every k <= 4 and every offset.
-/

import PerfectTetramagic4096

namespace PerfectTetramagic2048Witness

open PerfectTetramagic4096

/-- Seed-20261206 block-circulant witness rows encoded as 33-bit integers `[B0 (11b) | B1 (11b) | B2 (11b)]`. -/
def witnessList : List ℕ :=
  [4884082689, 1182425090, 2360657924, 4717123592,  844314640, 1688629280,
   3373066304, 6746132608, 4906524928, 1223117312, 2442042368, 2813972572,
   5623752888, 2657573232, 5310954208, 2036168128, 4072334209, 8140476162,
   7691017733, 6792100875, 4998459415, 1406986286, 5041723862, 1497707436,
   2995414872, 5990827697, 3395913059, 6787631815, 4989523342, 1389112093,
   2778224186, 5556446325, 2522958059]

/-- Explicit GF(2) inverse rows of `W`, encoded as 33-bit integers. -/
def witnessInvList : List ℕ :=
  [1852255841, 3700317379, 7400632711, 6215525134, 3841117724, 7678041145,
   6766147699, 4946555110, 1307369932, 2610547608, 5221095216, 3447953592,
   6895907184, 5206074080, 1826407872, 3652813697, 7301435138, 6012935685,
   3435936779, 6871871511, 5158002734, 1726072924, 7446964527, 6308188766,
   4026444988, 8048695673, 7507458802, 6424985060, 4260035529, 8515878802,
   8446015269, 8302095947, 8018449559]

private lemma witnessList_length : witnessList.length = 33 := rfl
private lemma witnessInvList_length : witnessInvList.length = 33 := rfl

def witnessInts (i : Fin 33) : ℕ :=
  witnessList[i.val]'(Nat.lt_of_lt_of_eq i.isLt witnessList_length.symm)

def witnessInvInts (i : Fin 33) : ℕ :=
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

/-- The three `33 × 11` block matrices `B_0, B_1, B_2` of the seed-20261206 witness. -/
def witnessBlocks : Fin 3 → Matrix (Fin 33) (Fin 11) (ZMod 2) :=
  fun k i j => bitAt (witnessInts i) (11 * k.val + j.val)

/-- The `33 × 33` witness matrix `W = [B_0 | B_1 | B_2]`. -/
def W : Matrix (Fin 33) (Fin 3 × Fin 11) (ZMod 2) :=
  blockMat (m := 11) witnessBlocks

/-- The `33 × 33` inverse matrix `W⁻¹`. -/
def W_inv : Matrix (Fin 3 × Fin 11) (Fin 33) (ZMod 2) :=
  fun (k, j) i => bitAt (witnessInvInts ⟨11 * k.val + j.val, by omega⟩) i.val

/-! ## Section 1: Fast O(N^2) Row-XOR Verification of Invertibility -/

private def fin33Equiv : Fin 3 × Fin 11 ≃ Fin 33 where
  toFun := fun (k, j) => ⟨11 * k.val + j.val, by omega⟩
  invFun := fun r => (⟨r.val / 11, by omega⟩, ⟨r.val % 11, by omega⟩)
  left_inv := fun (k, j) => by
    ext <;> (dsimp; omega)
  right_inv := fun r => by
    ext; dsimp; omega

/-- Computes row `a · B` over `GF(2)` via row XORs (33 ops per row). -/
def rowXorMulAux (a : ℕ) (B : Fin 33 → ℕ) : (k : ℕ) → k ≤ 33 → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    let prev := rowXorMulAux a B k (Nat.le_of_succ_le hk)
    if a.testBit k then prev ^^^ B ⟨k, hk⟩ else prev

private lemma bitAt_rowXorMulAux (a : ℕ) (B : Fin 33 → ℕ) (j : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 33),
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
    ∀ i : Fin 33, rowXorMulAux (witnessInts i) witnessInvInts 33 (le_refl 33) = 2 ^ i.val := by
  decide +kernel

private theorem W_inv_mul_W_check :
    ∀ i : Fin 33, rowXorMulAux (witnessInvInts i) witnessInts 33 (le_refl 33) = 2 ^ i.val := by
  decide +kernel

theorem W_mul_W_inv : W * W_inv = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.one_apply, W, blockMat, witnessBlocks, W_inv]
  have hsum :
      (∑ p : Fin 3 × Fin 11,
        bitAt (witnessInts i) (11 * p.1.val + p.2.val) *
        bitAt (witnessInvInts ⟨11 * p.1.val + p.2.val, by omega⟩) i'.val) =
      ∑ r : Fin 33, bitAt (witnessInts i) r.val * bitAt (witnessInvInts r) i'.val := by
    exact Equiv.sum_comp fin33Equiv
      (fun r : Fin 33 => bitAt (witnessInts i) r.val * bitAt (witnessInvInts r) i'.val)
  rw [hsum, ← bitAt_rowXorMulAux (witnessInts i) witnessInvInts i'.val 33 (le_refl 33),
      W_mul_W_inv_check i, bitAt_two_pow]
  by_cases h : i = i'
  · subst h; simp
  · have hval : i.val ≠ i'.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

theorem W_inv_mul_W : W_inv * W = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply, W, blockMat, witnessBlocks, W_inv]
  have hrow := bitAt_rowXorMulAux
    (witnessInvInts (fin33Equiv p)) witnessInts (fin33Equiv q).val 33 (le_refl 33)
  change (∑ r : Fin 33,
      bitAt (witnessInvInts (fin33Equiv p)) r.val *
      bitAt (witnessInts r) (fin33Equiv q).val) = _
  rw [← hrow, W_inv_mul_W_check (fin33Equiv p), bitAt_two_pow]
  by_cases h : p = q
  · subst h; simp
  · have hval : (fin33Equiv p).val ≠ (fin33Equiv q).val := fun hv =>
      h (fin33Equiv.injective (Fin.ext hv))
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

/-- Compute the 11-bit row of direction `(b0, b1, b2)` from a 33-bit integer row `w`. -/
def dirRowOfBits (b0 b1 b2 : Bool) (w : ℕ) : ℕ :=
  (if b0 then w % 2048 else 0) ^^^
  (if b1 then (w >>> 11) % 2048 else 0) ^^^
  (if b2 then (w >>> 22) % 2048 else 0)

/-- The 33 weight-1 syndromes of direction `(b0, b1, b2)`. -/
def dirRowsOfBits (b0 b1 b2 : Bool) : List ℕ :=
  witnessList.map (dirRowOfBits b0 b1 b2)

/-- All pairwise XORs `L[i] ^^^ L[j]` (`i < j`) of a list `L : List ℕ`. -/
def pairXors : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs.map (x ^^^ ·) ++ pairXors xs

/-- All 562 syndromes of weight `≤ 2` for direction `(b0, b1, b2)`. -/
def allSyndromesOfBits (b0 b1 b2 : Bool) : List ℕ :=
  let rs := dirRowsOfBits b0 b1 b2
  0 :: (rs ++ pairXors rs)

/-- O(|L|) bitmask uniqueness checker for lists of natural numbers. -/
def checkDistinctMask (mask : ℕ) : List ℕ → Bool
  | [] => true
  | s :: rest =>
    if mask.testBit s then false
    else checkDistinctMask (mask ||| (1 <<< s)) rest

private lemma dirRowOfBits_testBit_ge (b0 b1 b2 : Bool) (w : ℕ) {j : ℕ} (hj : 11 ≤ j) :
    (dirRowOfBits b0 b1 b2 w).testBit j = false := by
  have hmod : ∀ x : ℕ, (x % 2048).testBit j = false := by
    intro x
    change (x % 2 ^ 11).testBit j = false
    rw [Nat.testBit_mod_two_pow]
    simp [Nat.not_lt.mpr hj]
  have hcond : ∀ (b : Bool) (x : ℕ), (if b then x % 2048 else 0).testBit j = false := by
    intro b x
    cases b
    · simp
    · exact hmod x
  simp only [dirRowOfBits, Nat.testBit_xor, hcond]
  rfl

private lemma bitAt_dirRowOfBits (d : Fin 3 → ZMod 2) (i : Fin 33) (j : Fin 11) :
    bitAt (dirRowOfBits (decide (d 0 = 1)) (decide (d 1 = 1)) (decide (d 2 = 1)) (witnessInts i))
      j.val = dirMat (m := 11) witnessBlocks d i j := by
  simp only [dirRowOfBits, bitAt_xor, dirMat, witnessBlocks, Fin.sum_univ_three]
  have h0f : decide ((0 : ZMod 2) = 1) = false := by decide
  have h1t : decide ((1 : ZMod 2) = 1) = true := by decide
  have hterm : ∀ (c : ZMod 2) (x : ℕ),
      bitAt (if decide (c = 1) then x % 2048 else 0) j.val = c * bitAt x j.val := by
    intro c x
    have hlt : j.val < 11 := j.isLt
    have hbit : bitAt (x % 2048) j.val = bitAt x j.val := by
      have htb : (x % 2048).testBit j.val = x.testBit j.val := by
        change (x % 2 ^ 11).testBit j.val = x.testBit j.val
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

private lemma eq_of_bitAt_lt11 {x y : ℕ}
    (hx : ∀ j, 11 ≤ j → x.testBit j = false)
    (hy : ∀ j, 11 ≤ j → y.testBit j = false)
    (h : ∀ j : Fin 11, bitAt x j.val = bitAt y j.val) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 11
  · have hjb := h ⟨j, hj⟩
    simp only [bitAt] at hjb
    cases hx' : x.testBit j <;> cases hy' : y.testBit j
    · rfl
    · simp [hx', hy'] at hjb
    · simp [hx', hy'] at hjb
    · rfl
  · rw [hx j (Nat.le_of_not_lt hj), hy j (Nat.le_of_not_lt hj)]

private lemma xor_testBit_ge {x y : ℕ}
    (hx : ∀ j, 11 ≤ j → x.testBit j = false)
    (hy : ∀ j, 11 ≤ j → y.testBit j = false) :
    ∀ j, 11 ≤ j → (x ^^^ y).testBit j = false := by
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
    MinDistGe5 (dirMat (m := 11) witnessBlocks d) := by
  set b0 := decide (d 0 = 1)
  set b1 := decide (d 1 = 1)
  set b2 := decide (d 2 = 1)
  set rs := dirRowsOfBits b0 b1 b2
  let f : Fin (3 * 11) → Fin 11 → ZMod 2 := fun i j => dirMat (m := 11) witnessBlocks d i j
  have hrs_len : rs.length = 3 * 11 := rfl
  have hrs_lt : ∀ i : Fin (3 * 11), i.val < rs.length := fun i =>
    Nat.lt_of_lt_of_eq i.isLt hrs_len.symm
  have hrs_get : ∀ i : Fin (3 * 11), rs[i.val]'(hrs_lt i) = dirRowOfBits b0 b1 b2 (witnessInts i) := by
    intro i
    simp only [rs, dirRowsOfBits, List.getElem_map, witnessInts]
  have hrs_ge : ∀ (i : Fin (3 * 11)) (j : ℕ), 11 ≤ j → (rs[i.val]'(hrs_lt i)).testBit j = false := by
    intro i j hj
    rw [hrs_get i]
    exact dirRowOfBits_testBit_ge b0 b1 b2 (witnessInts i) hj
  have hrs_bit : ∀ (i : Fin (3 * 11)) (j : Fin 11), bitAt (rs[i.val]'(hrs_lt i)) j.val = f i j := by
    intro i j
    rw [hrs_get i]
    exact bitAt_dirRowOfBits d i j
  have h0_ge : ∀ j, 11 ≤ j → (0 : ℕ).testBit j = false := fun _ _ => by simp
  unfold allSyndromesOfBits at hnd
  rw [List.nodup_cons, List.mem_append, not_or] at hnd
  rcases hnd with ⟨⟨h0_row, h0_pair⟩, hnd_app⟩
  rw [List.nodup_append] at hnd_app
  rcases hnd_app with ⟨_hnd_row, hnd_pair, hdisj⟩
  have hpair_mem : ∀ {x y : Fin (3 * 11)}, x ≠ y →
      rs[x.val]'(hrs_lt x) ^^^ rs[y.val]'(hrs_lt y) ∈ pairXors rs := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact pairXors_mem hlt (hrs_lt y)
    · rw [Nat.xor_comm]
      exact pairXors_mem hgt (hrs_lt x)
  have hpair_eq : ∀ {x y u v : Fin (3 * 11)}, x ≠ y → u ≠ v →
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
      apply eq_of_bitAt_lt11 (hrs_ge a) h0_ge
      intro j
      rw [hrs_bit a j, bitAt_zero]
      exact congrFun hsum j
    exact h0_row (ha0 ▸ List.getElem_mem (hrs_lt a))
  · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
    rw [Finset.sum_pair hab] at hsum
    have hab0 : rs[a.val]'(hrs_lt a) ^^^ rs[b.val]'(hrs_lt b) = 0 := by
      apply eq_of_bitAt_lt11 (xor_testBit_ge (hrs_ge a) (hrs_ge b)) h0_ge
      intro j
      rw [bitAt_xor, hrs_bit a j, hrs_bit b j, bitAt_zero]
      exact congrFun hsum j
    exact h0_pair (hab0 ▸ hpair_mem hab)
  · rcases Finset.card_eq_three.mp hc with ⟨a, b, c, hab, hac, hbc, rfl⟩
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
    have hsum' : (f a + f b) + f c = 0 := by rw [← hsum]; abel
    have heq := eq_of_add_eq_zero_f2 hsum'
    have hnat : rs[a.val]'(hrs_lt a) ^^^ rs[b.val]'(hrs_lt b) = rs[c.val]'(hrs_lt c) := by
      apply eq_of_bitAt_lt11 (xor_testBit_ge (hrs_ge a) (hrs_ge b)) (hrs_ge c)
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
      apply eq_of_bitAt_lt11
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
    ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe5 (dirMat (m := 11) witnessBlocks d) :=
  fun d hd => minDistGe5_of_syndrome_nodup d (nodup_of_checkDistinctMask (witness_all_dirs_check d hd))

/-! ## Section 4: Order-2048 Cube Power-Sum Invariance (`k ≤ 4`) -/

/-- Pack three 11-bit vectors into `Fin 3 × Fin 11 → ZMod 2`. -/
def pack3 (u v w : Fin 11 → ZMod 2) : Fin 3 × Fin 11 → ZMod 2
  | (0, j) => u j
  | (1, j) => v j
  | (2, j) => w j

/-- Every line along any nonzero direction `d` and offset `c` has identical `k`-th power sum
for every `k ≤ 4`. -/
theorem cube2048_tetramagic_invariance
    (d1 d2 : Fin 3 → ZMod 2) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (c1 c2 : Fin 33 → ZMod 2) (k : ℕ) (hk : k ≤ 4) :
    (∑ t : Fin 11 → ZMod 2, (nuZ 33 ((dirMat (m := 11) witnessBlocks d1).mulVec t + c1)) ^ k) =
    (∑ t : Fin 11 → ZMod 2, (nuZ 33 ((dirMat (m := 11) witnessBlocks d2).mulVec t + c2)) ^ k) :=
  @power_sum_invariant 11 33 5 k (Nat.lt_succ_of_le hk)
    (dirMat (m := 11) witnessBlocks d1) (dirMat (m := 11) witnessBlocks d2)
    (witness_all_dirs_minDistGe5 d1 hd1) (witness_all_dirs_minDistGe5 d2 hd2) c1 c2

end PerfectTetramagic2048Witness
