/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

The Duchess's cook had been counting the pepper one grain at a time: two thousand and forty-eight
grains for one dish, and the kitchen kernel sneezed so deep that it could not climb back out.
"Stop counting grains," said Alice, "and count bits. A grain is a number; a number is its bits;
and bits add by exclusive or, which the kernel does in one breath."
So the cook learned three lessons. A number read back from its own bits is the same number,
by induction on the bits, not by tasting every grain. Two rows add as their XOR. And a row of
bits is zero exactly when the number is zero below 2^m.
"Then any cube, of any size," said the Duchess, "can be checked by the pinch, not by the grain.
And the moral of that is: the more there is of yours, the less there is to count."

PUNCH LINE: minDistGe4Check_of_natCheck, with nuNat_beta and betaEquiv beside it.
(The joke claims exactly the lemmas below: no cube is claimed in this module.)
-/

module

public import Ultra.Core

@[expose] public section

/-! # Ultra.PowEngine (hand-written, 2026-12-09)

Order-generic helpers for F2-linear cubes of order 2^m, written so that every kernel computation
left to the witness files is shallow: the binary digits `beta m` form an equivalence proved by
induction (no `decide` over 2^m points), and the strength-3 check of a 3m × m direction matrix
reduces to XORs of row integers (`Nat.xor` is evaluated by the kernel on literals). -/

namespace PerfectTrimagicPow

open PerfectTrimagic128

/-! ## Section 1: Bits of naturals as `ZMod 2` -/

/-- Bit `b` of `n` as an element of `ZMod 2` (the same encoding as `beta`). -/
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

lemma bitAt_block (n m k c : ℕ) (hc : c < m) :
    bitAt (n / 2 ^ (m * k) % 2 ^ m) c = bitAt n (m * k + c) := by
  rw [bitAt_eq, bitAt_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true hc, Bool.true_and, add_comm c]

lemma mul_bitAt (s : ZMod 2) (n c : ℕ) :
    s * bitAt n c = bitAt (if s = 1 then n else 0) c := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) s with rfl | rfl
  · simp [bitAt_zero]
  · simp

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

/-! ## Section 2: Binary valuation and the equivalence `beta m` -/

/-- Natural-number binary valuation `∑ r, val(w_r) * 2^r`. -/
def nuNat (N : ℕ) (w : Fin N → ZMod 2) : ℕ :=
  ∑ r : Fin N, (w r).val * 2 ^ r.val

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
    have h0val : (w₁ 0).val = (w₂ 0).val := by omega
    have htail : nuNat N (fun i => w₁ i.succ) = nuNat N (fun i => w₂ i.succ) := by omega
    have htail_eq := nuNat_injective N htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail_eq j) i
    exact (ZMod.val_injective 2) h0val

/-- Reading the binary digits of `x < 2^m` back gives `x` (induction on `m`, no `decide`). -/
lemma nuNat_bits : ∀ (m x : ℕ), x < 2 ^ m →
    nuNat m (fun j : Fin m => ((x / 2 ^ j.val : ℕ) : ZMod 2)) = x
  | 0, x, hx => by
    have h0 : x = 0 := by rw [pow_zero] at hx; omega
    subst h0; simp [nuNat]
  | m + 1, x, hx => by
    have hx2 : x / 2 < 2 ^ m := by rw [pow_succ] at hx; omega
    have ih := nuNat_bits m (x / 2) hx2
    rw [nuNat_succ]
    have htail : (fun i : Fin m => ((x / 2 ^ (Fin.succ i).val : ℕ) : ZMod 2)) =
        (fun i : Fin m => (((x / 2) / 2 ^ i.val : ℕ) : ZMod 2)) := by
      funext i
      rw [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [htail, ih]
    have h0 : (((x / 2 ^ (0 : Fin (m + 1)).val : ℕ) : ZMod 2)).val = x % 2 := by
      simp only [Fin.val_zero, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [h0]
    omega

lemma nuNat_beta (m : ℕ) (x : Fin (2 ^ m)) : nuNat m (beta m x) = x.val :=
  nuNat_bits m x.val x.isLt

lemma beta_injective (m : ℕ) : Function.Injective (beta m) := by
  intro x y h
  apply Fin.ext
  rw [← nuNat_beta m x, ← nuNat_beta m y, h]

/-- The binary digits as an equivalence `Fin (2^m) ≃ (Fin m → ZMod 2)` (injective, equal cards). -/
noncomputable def betaEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) :=
  Equiv.ofBijective (beta m) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨beta_injective m, by simp [ZMod.card]⟩)

lemma betaEquiv_apply (m : ℕ) (x : Fin (2 ^ m)) : betaEquiv m x = beta m x := rfl

lemma rev_eq_bitComp (m : ℕ) (x : Fin (2 ^ m)) : x.rev = bitComp m x := by
  ext
  simp only [Fin.val_rev, bitComp]
  omega

/-! ## Section 3: Strength 3 from row integers -/

/-- Decidable triple-based characterization of MinDistGe4 on `Fin N`. -/
def MinDistGe4Check {m N : ℕ} (D : Matrix (Fin N) (Fin m) (ZMod 2)) : Prop :=
  (∀ i : Fin N, (fun c : Fin m => D i c) ≠ 0) ∧
  (∀ i j : Fin N, i < j → (fun c : Fin m => D i c + D j c) ≠ 0) ∧
  (∀ i j k : Fin N, i < j → j < k → (fun c : Fin m => D i c + D j c + D k c) ≠ 0)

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

/-- The same check on row integers: XORs of 1, 2 or 3 distinct rows are nonzero below 2^m. -/
def NatCheck (m N : ℕ) (r : Fin N → ℕ) : Prop :=
  (∀ i : Fin N, r i % 2 ^ m ≠ 0) ∧
  (∀ i j : Fin N, i < j → (r i ^^^ r j) % 2 ^ m ≠ 0) ∧
  (∀ i j k : Fin N, i < j → j < k → (r i ^^^ r j ^^^ r k) % 2 ^ m ≠ 0)

theorem minDistGe4Check_of_natCheck {m N : ℕ} (r : Fin N → ℕ) (h : NatCheck m N r) :
    MinDistGe4Check (fun (i : Fin N) (c : Fin m) => bitAt (r i) c) := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨fun i hz => h1 i (mod_eq_zero_of_bits _ m hz), fun i j hij hz => ?_,
    fun i j k hij hjk hz => ?_⟩
  · refine h2 i j hij (mod_eq_zero_of_bits _ m ?_)
    funext c; rw [bitAt_xor]; exact congrFun hz c
  · refine h3 i j k hij hjk (mod_eq_zero_of_bits _ m ?_)
    funext c; rw [bitAt_xor, bitAt_xor]; exact congrFun hz c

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

/-- The integer check as one Boolean, over rows `r 0, ..., r (N-1)` and triples i < j < k. -/
def natCheckB (m N : ℕ) (r : ℕ → ℕ) : Bool :=
  allLt N (fun i => r i % 2 ^ m != 0) &&
  allLt N (fun j => allLt j (fun i => (r i ^^^ r j) % 2 ^ m != 0)) &&
  allLt N (fun k => allLt k (fun j => allLt j (fun i => (r i ^^^ r j ^^^ r k) % 2 ^ m != 0)))

theorem natCheck_of_B {m N : ℕ} (r : ℕ → ℕ) (h : natCheckB m N r = true) :
    NatCheck m N (fun i : Fin N => r i.val) := by
  simp only [natCheckB, Bool.and_eq_true, allLt_iff, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨fun i => h1 i i.isLt, fun i j hij => h2 j j.isLt i hij,
    fun i j k hij hjk => h3 k k.isLt j hjk i hij⟩

/-! ## Section 4: Direction rows of a witness given by row integers -/

/-- The blocks `B_k` of a witness whose row `i` is the 3m-bit integer `w i`. -/
def blocksOf (m : ℕ) (w : ℕ → ℕ) : Fin 3 → Matrix (Fin (3 * m)) (Fin m) (ZMod 2) :=
  fun k i j => bitAt (w i.val) (m * k.val + j.val)

/-- Row `i` of the direction matrix `dirMat (blocksOf m w) d`, as an integer. -/
def dirRow (m : ℕ) (w : ℕ → ℕ) (d : Fin 3 → ZMod 2) (i : ℕ) : ℕ :=
  (if d 0 = 1 then w i / 2 ^ (m * 0) % 2 ^ m else 0) ^^^
  (if d 1 = 1 then w i / 2 ^ (m * 1) % 2 ^ m else 0) ^^^
  (if d 2 = 1 then w i / 2 ^ (m * 2) % 2 ^ m else 0)

lemma term_bitAt (s : ZMod 2) (n m k : ℕ) (c : Fin m) :
    s * bitAt n (m * k + c.val) = bitAt (if s = 1 then n / 2 ^ (m * k) % 2 ^ m else 0) c := by
  rw [mul_bitAt]
  split_ifs
  · exact (bitAt_block n m k c c.isLt).symm
  · rw [bitAt_zero, bitAt_zero]

lemma dirMat_blocksOf (m : ℕ) (w : ℕ → ℕ) (d : Fin 3 → ZMod 2) :
    dirMat (blocksOf m w) d =
      fun (i : Fin (3 * m)) (c : Fin m) => bitAt (dirRow m w d i.val) c := by
  funext i c
  simp only [dirMat, blocksOf, dirRow, Fin.sum_univ_three, bitAt_xor]
  rw [term_bitAt, term_bitAt, term_bitAt]
  rfl

lemma ne_zero_cases (d : Fin 3 → ZMod 2) (hd : d ≠ 0) :
    d = ![1, 0, 0] ∨ d = ![0, 1, 0] ∨ d = ![1, 1, 0] ∨ d = ![0, 0, 1] ∨ d = ![1, 0, 1] ∨
      d = ![0, 1, 1] ∨ d = ![1, 1, 1] := by
  revert d; decide

/-- Strength 3 in all 7 directions from one Boolean integer check per direction. -/
theorem dirs_minDistGe4 (m : ℕ) (w : ℕ → ℕ)
    (h1 : natCheckB m (3 * m) (dirRow m w ![1, 0, 0]) = true)
    (h2 : natCheckB m (3 * m) (dirRow m w ![0, 1, 0]) = true)
    (h3 : natCheckB m (3 * m) (dirRow m w ![1, 1, 0]) = true)
    (h4 : natCheckB m (3 * m) (dirRow m w ![0, 0, 1]) = true)
    (h5 : natCheckB m (3 * m) (dirRow m w ![1, 0, 1]) = true)
    (h6 : natCheckB m (3 * m) (dirRow m w ![0, 1, 1]) = true)
    (h7 : natCheckB m (3 * m) (dirRow m w ![1, 1, 1]) = true) :
    ∀ d : Fin 3 → ZMod 2, d ≠ 0 → MinDistGe4 (dirMat (blocksOf m w) d) := by
  intro d hd
  rw [dirMat_blocksOf]
  apply minDistGe4_of_check
  apply minDistGe4Check_of_natCheck (fun i : Fin (3 * m) => dirRow m w d i.val)
  apply natCheck_of_B
  rcases ne_zero_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, h7]

end PerfectTrimagicPow
