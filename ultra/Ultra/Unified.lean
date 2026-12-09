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

def memBool {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | b :: l => if a = b then true else memBool a l

theorem memBool_eq_true {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, memBool a l = true ↔ a ∈ l
  | [] => by simp [memBool]
  | b :: l => by
    simp only [memBool]
    by_cases h : a = b
    · subst h; simp
    · simp [h, memBool_eq_true a l]

def allDistinctBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: l => (!memBool a l) && allDistinctBool l

theorem allDistinct_of_bool {α : Type} [DecidableEq α] :
    ∀ l : List α, allDistinctBool l = true → AllDistinct l
  | [], _ => AllDistinct.nil
  | a :: l, h => by
    simp only [allDistinctBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    apply AllDistinct.cons
    · intro hmem
      have ht := (memBool_eq_true a l).mpr hmem
      rw [h.1] at ht; contradiction
    · exact allDistinct_of_bool l h.2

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
theorem add_right_cancel {a b c : F} (h : b +ᶠ a = c +ᶠ a) : b = c := by
  rw [add_comm b a, add_comm c a] at h; exact add_left_cancel h
theorem mul_zero (a : F) : a *ᶠ zero = zero := by
  have h : (a *ᶠ zero) +ᶠ (a *ᶠ zero) = (a *ᶠ zero) +ᶠ zero := by
    rw [← mul_add, zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : F) : zero *ᶠ a = zero := by rw [mul_comm, mul_zero]
theorem neg_eq_of_add_eq_zero {a b : F} (h : a +ᶠ b = zero) : -ᶠa = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]
theorem neg_neg (a : F) : -ᶠ(-ᶠa) = a := neg_eq_of_add_eq_zero (add_left_neg a)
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
theorem inv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro hi
  have := mul_inv_cancel a ha
  rw [hi, mul_zero] at this
  exact zero_ne_one this
theorem fpow_ne_zero {a : F} (ha : a ≠ zero) : ∀ n : Nat, fpow a n ≠ zero
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero (fpow_ne_zero ha n) ha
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
  | a :: l, h =>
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
  | a :: as, h =>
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

def sumListNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: as => f a + sumListNat as f

theorem sumListNat_congr {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → sumListNat l f = sumListNat l g
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumListNat, h a (List.Mem.head _), sumListNat_congr (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumListNat_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, sumListNat l (fun a => c * f a) = c * sumListNat l f
  | [] => by simp [sumListNat]
  | a :: l => by simp only [sumListNat, sumListNat_mul_left c f l, Nat.mul_add]

theorem sumListNat_zero {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a = 0) → sumListNat l f = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [sumListNat, h a (List.Mem.head _),
      sumListNat_zero (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumListNat_partition {α β : Type} [DecidableEq β]
    (allY : List β) (hdY : AllDistinct allY) (f : α → β) (g : β → Nat) :
    ∀ (allX : List α), (∀ x ∈ allX, f x ∈ allY) →
      sumListNat allX (fun x => g (f x)) =
      sumListNat allY (fun y => (allX.filter (fun x => decide (f x = y))).length * g y)
  | [], _ => by
    simp only [sumListNat, List.filter, List.length_nil, Nat.zero_mul]
    symm
    exact sumListNat_zero (fun _ _ => rfl)
  | x :: xs, hmem => by
    have ih := sumListNat_partition allY hdY f g xs (fun a ha => hmem a (List.Mem.tail _ ha))
    simp only [sumListNat, ih]
    have hfx : f x ∈ allY := hmem x (List.Mem.head _)
    have step : ∀ (ly : List β), AllDistinct ly → f x ∈ ly →
        g (f x) + sumListNat ly (fun y => (xs.filter (fun a => decide (f a = y))).length * g y) =
        sumListNat ly (fun y => ((x :: xs).filter (fun a => decide (f a = y))).length * g y) := by
      intro ly hdly hfxly
      induction ly with
      | nil => nomatch hfxly
      | cons y ys ihys =>
        cases hdly with
        | cons hny hdys =>
          change g (f x) + ((xs.filter (fun a => decide (f a = y))).length * g y +
              sumListNat ys (fun z => (xs.filter (fun a => decide (f a = z))).length * g z)) =
            ((x :: xs).filter (fun a => decide (f a = y))).length * g y +
              sumListNat ys (fun z => ((x :: xs).filter (fun a => decide (f a = z))).length * g z)
          by_cases heq : f x = y
          · subst heq
            have hrest : sumListNat ys (fun z => (xs.filter (fun a => decide (f a = z))).length * g z) =
                sumListNat ys (fun z => ((x :: xs).filter (fun a => decide (f a = z))).length * g z) := by
              apply sumListNat_congr; intro z hz
              have hne : f x ≠ z := fun h => hny (h ▸ hz)
              simp [List.filter, hne]
            have hhead : ((x :: xs).filter (fun a => decide (f a = f x))).length =
                (xs.filter (fun a => decide (f a = f x))).length + 1 := by
              simp [List.filter]
            rw [hrest, hhead, Nat.add_mul, Nat.one_mul]; omega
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

/-- **Unified Moment-Annihilation / Offset-Invariance Theorem**:
    Summing any function `g` of `r` output digits over an affine coset `t ↦ M t + c`
    (with `M` row-independent) equals `|ker M|` times the global sum over `F^r`,
    and is therefore strictly invariant under all affine offsets `c`. -/
theorem affine_sum_eq_ker_mul {r k : Nat} (elems : List F)
    (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (M : Fin r → Fin k → F) (hind : rowIndep M) (c : Fin r → F)
    (g : (Fin r → F) → Nat) :
    sumListNat (allVecs elems k) (fun t => g (vecAdd (applyMat M t) c)) =
    ((allVecs elems k).filter (fun t => decide (applyMat M t = vecZero))).length *
    sumListNat (allVecs elems r) g := by
  rw [sumListNat_partition (allVecs elems r) (allDistinct_allVecs elems hd r)
        (fun t => vecAdd (applyMat M t) c) g (allVecs elems k)
        (fun _ _ => mem_allVecs elems hfull _)]
  rw [← sumListNat_mul_left]
  apply sumListNat_congr
  intro y _
  rw [affine_fiber_uniform elems hfull hd M hind c y]

theorem affine_sum_offset_invariant {r k : Nat} (elems : List F)
    (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (M : Fin r → Fin k → F) (hind : rowIndep M) (c1 c2 : Fin r → F)
    (g : (Fin r → F) → Nat) :
    sumListNat (allVecs elems k) (fun t => g (vecAdd (applyMat M t) c1)) =
    sumListNat (allVecs elems k) (fun t => g (vecAdd (applyMat M t) c2)) := by
  rw [affine_sum_eq_ker_mul elems hfull hd M hind c1 g,
      affine_sum_eq_ker_mul elems hfull hd M hind c2 g]

/-- Dual minimum distance `d_min(ker H^T) ≥ dmin`: no non-zero linear combination of
    fewer than `dmin` rows of `H` vanishes. -/
def hasDualMinDist {B k : Nat} (H : Fin B → Fin k → F) (dmin : Nat) : Prop :=
  ∀ c : Fin B → F, hammingWeight c < dmin →
    (∀ j : Fin k, sumFin (fun i => c i *ᶠ H i j) = zero) → ∀ i, c i = zero

def findIdx {p B : Nat} (idx : Fin p → Fin B) (target : Fin B) : List (Fin p) → Option (Fin p)
  | [] => none
  | a :: as => if idx a = target then some a else findIdx idx target as

theorem findIdx_some {p B : Nat} (idx : Fin p → Fin B) (target : Fin B) :
    ∀ {l : List (Fin p)} {a : Fin p}, findIdx idx target l = some a → idx a = target
  | [], _, h => by simp [findIdx] at h
  | b :: bs, a, h => by
    simp only [findIdx] at h
    by_cases hbt : idx b = target
    · simp only [hbt, ite_true] at h; cases h; exact hbt
    · simp only [hbt, ite_false] at h; exact findIdx_some idx target h

theorem findIdx_ne_none_of_mem {p B : Nat} (idx : Fin p → Fin B) (target : Fin B) :
    ∀ {l : List (Fin p)} {a : Fin p}, a ∈ l → idx a = target → ∃ b, findIdx idx target l = some b
  | [], _, h, _ => nomatch h
  | b :: bs, a, h, hat => by
    simp only [findIdx]
    by_cases hbt : idx b = target
    · exact ⟨b, by simp only [hbt, ite_true]⟩
    · simp only [hbt, ite_false]
      cases h with
      | head => exact absurd hat hbt
      | tail _ hl => exact findIdx_ne_none_of_mem idx target hl hat

/-- **Dual-Distance to Submatrix Independence**: if `d_min(ker H^T) ≥ P + 1`, then every
    selection of `p ≤ P` distinct rows of `H` is linearly independent, guaranteeing uniform
    fibers and exact degree-`P` moment annihilation on every affine coset. -/
theorem rowIndep_of_hasDualMinDist {B k P p : Nat} (H : Fin B → Fin k → F)
    (hdist : hasDualMinDist H (P + 1)) (hp : p ≤ P)
    (idx : Fin p → Fin B) (hinj : ∀ a b, idx a = idx b → a = b) :
    rowIndep (fun a j => H (idx a) j) := by
  cases p with
  | zero =>
    intro lam _ a; exact Fin.elim0 a
  | succ p' =>
    intro lam hdep
    let c : Fin B → F := fun i => sumFin (fun a : Fin (p' + 1) => if idx a = i then lam a else zero)
    have hc_at : ∀ a : Fin (p' + 1), c (idx a) = lam a := by
      intro a
      simp only [c]
      have hfn : (fun b : Fin (p' + 1) => if idx b = idx a then lam b else zero) =
          (fun b : Fin (p' + 1) => if b = a then lam a else zero) := by
        funext b
        by_cases hba : b = a
        · subst hba; simp
        · have hne : idx b ≠ idx a := fun h => hba (hinj b a h)
          simp [hba, hne]
      rw [hfn, sumFin_single]
    let pick (i : Fin B) : Fin (p' + 1) :=
      match findIdx idx i (finList (p' + 1)) with
      | some a => a
      | none => ⟨0, Nat.zero_lt_succ p'⟩
    have hpick : ∀ i : Fin B, c i ≠ zero → idx (pick i) = i := by
      intro i hne
      simp only [pick]
      cases hf : findIdx idx i (finList (p' + 1)) with
      | some a => exact findIdx_some idx i hf
      | none =>
        exfalso; apply hne
        apply sumFin_zero; intro a
        by_cases hai : idx a = i
        · have ⟨b, hb⟩ := findIdx_ne_none_of_mem idx i (mem_finList a) hai
          rw [hf] at hb; cases hb
        · simp [hai]
    have hwt : hammingWeight c ≤ p' + 1 := by
      have hlen := length_le_of_inj pick
        (allDistinct_filter _ (allDistinct_finList B))
        (fun i _ => mem_finList (pick i))
        (fun i hi j hj hpij => by
          have hi_nz : c i ≠ zero := of_decide_eq_true (List.mem_filter.mp hi).2
          have hj_nz : c j ≠ zero := of_decide_eq_true (List.mem_filter.mp hj).2
          rw [← hpick i hi_nz, ← hpick j hj_nz, hpij])
      rw [length_finList] at hlen
      exact hlen
    have hdepC : ∀ j : Fin k, sumFin (fun i => c i *ᶠ H i j) = zero := by
      intro j
      simp only [c]
      have h1 : (fun i : Fin B => sumFin (fun a : Fin (p' + 1) => if idx a = i then lam a else zero) *ᶠ H i j) =
          (fun i : Fin B => sumFin (fun a : Fin (p' + 1) => (if idx a = i then lam a else zero) *ᶠ H i j)) := by
        funext i; rw [← sumFin_mul_right]
      rw [h1, sumFin_swap]
      have h2 : (fun a : Fin (p' + 1) => sumFin (fun i : Fin B => (if idx a = i then lam a else zero) *ᶠ H i j)) =
          (fun a : Fin (p' + 1) => lam a *ᶠ H (idx a) j) := by
        funext a
        have h3 : (fun i : Fin B => (if idx a = i then lam a else zero) *ᶠ H i j) =
            (fun i : Fin B => if i = idx a then lam a *ᶠ H (idx a) j else zero) := by
          funext i
          by_cases hi : i = idx a
          · subst hi; simp
          · have hne : idx a ≠ i := fun h => hi h.symm
            simp [hi, hne, zero_mul]
        rw [h3, sumFin_single]
      rw [h2, hdep j]
    have hc0 := hdist c (Nat.lt_succ_of_le (Nat.le_trans hwt hp)) hdepC
    intro a
    rw [← hc_at a]
    exact hc0 (idx a)

/-- **Master Multimagic Moment Corollary**: when `d_min(ker H^T) ≥ P + 1`, every functional `g`
    of any `p ≤ P` distinct output digits has identical sum on all affine cosets `t ↦ H t + c`. -/
theorem multimagic_digit_tuple_invariant {B k P p : Nat}
    (elems : List F) (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (H : Fin B → Fin k → F) (hdist : hasDualMinDist H (P + 1)) (hp : p ≤ P)
    (idx : Fin p → Fin B) (hinj : ∀ a b, idx a = idx b → a = b)
    (c1 c2 : Fin B → F) (g : (Fin p → F) → Nat) :
    sumListNat (allVecs elems k) (fun t => g (fun a => vecAdd (applyMat H t) c1 (idx a))) =
    sumListNat (allVecs elems k) (fun t => g (fun a => vecAdd (applyMat H t) c2 (idx a))) := by
  let M : Fin p → Fin k → F := fun a j => H (idx a) j
  have hind := rowIndep_of_hasDualMinDist H hdist hp idx hinj
  exact affine_sum_offset_invariant elems hfull hd M hind (fun a => c1 (idx a)) (fun a => c2 (idx a)) g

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
    · simp [two_pow_pos]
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
    · simp [two_pow_pos]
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

/-- Exact radix-3 value map `C(y) = 1 + ∑_{j=0}^{B-1} y_j · 3^j` on `Fin B → F3`. -/
def base3Val : {B : Nat} → (Fin B → F3) → Nat
  | 0, _ => 0
  | B + 1, y => (y ⟨0, Nat.zero_lt_succ B⟩).val + 3 * base3Val (fun i => y i.succ)

theorem base3Val_complement : ∀ {B : Nat} (y z : Fin B → F3),
    (∀ i, FField.add (y i) (z i) = ⟨2, by decide⟩) →
    base3Val y + base3Val z + 1 = 3 ^ B
  | 0, _, _, _ => rfl
  | B + 1, y, z, h => by
    simp only [base3Val, Nat.pow_succ]
    have ih := base3Val_complement (fun i => y i.succ) (fun i => z i.succ) (fun i => h i.succ)
    have h0 := congrArg Fin.val (h ⟨0, Nat.zero_lt_succ B⟩)
    change ((y ⟨0, Nat.zero_lt_succ B⟩).val + (z ⟨0, Nat.zero_lt_succ B⟩).val) % 3 = 2 at h0
    have hy0 : (y ⟨0, Nat.zero_lt_succ B⟩).val < 3 := (y ⟨0, Nat.zero_lt_succ B⟩).isLt
    have hz0 : (z ⟨0, Nat.zero_lt_succ B⟩).val < 3 := (z ⟨0, Nat.zero_lt_succ B⟩).isLt
    have hsum0 : (y ⟨0, Nat.zero_lt_succ B⟩).val + (z ⟨0, Nat.zero_lt_succ B⟩).val = 2 := by omega
    omega

/-- **Exact Antipodal Edge-Linear Pairing Theorem**: for any invertible ternary matrix `A`,
    setting the affine offset `c_i = 1 - ∑_j A_{i,j}` preserves all multimagic sub-gasket sums
    while forcing `C(τ) + C(2 - τ) = 3^B + 1` pointwise (certifying exact P=1 invariance on
    antipodal Euclidean edges such as `{0, 2}^B`). -/
theorem s8_antipodal_edge_pairing {B : Nat} (A : Fin B → Fin B → F3) :
    let ones : Fin B → F3 := fun _ => ⟨1, by decide⟩
    let c : Fin B → F3 := FField.vecSub ones (FField.applyMat A ones)
    let yOf (τ : Fin B → F3) : Fin B → F3 := FField.vecAdd (FField.applyMat A τ) c
    let C (τ : Fin B → F3) : Nat := 1 + base3Val (yOf τ)
    ∀ τ : Fin B → F3, C τ + C (fun j => FField.sub ⟨2, by decide⟩ (τ j)) = 3 ^ B + 1 := by
  intro ones c yOf C τ
  have hcomp : ∀ i : Fin B, FField.add (yOf τ i) (yOf (fun j => FField.sub ⟨2, by decide⟩ (τ j)) i) = ⟨2, by decide⟩ := by
    intro i
    let τ' : Fin B → F3 := fun j => FField.sub ⟨2, by decide⟩ (τ j)
    have hsum_in : FField.vecAdd τ τ' = FField.vecAdd ones ones := by
      funext j; simp only [FField.vecAdd, τ', ones, FField.sub]
      have h11 : FField.add (⟨1, by decide⟩ : F3) ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
      rw [h11, FField.add_comm (τ j), FField.add_assoc, FField.add_left_neg, FField.add_zero]
    have hlin : FField.add (FField.applyMat A τ i) (FField.applyMat A τ' i) =
        FField.add (FField.applyMat A ones i) (FField.applyMat A ones i) := by
      have := congrFun (FField.applyMat_add A τ τ') i
      rw [hsum_in, FField.applyMat_add] at this
      exact this.symm
    simp only [yOf, FField.vecAdd, c, FField.vecSub, ones]
    rw [FField.add4_swap, hlin, ← FField.add4_swap]
    have hsub1 : FField.add (FField.applyMat A ones i) (FField.sub ⟨1, by decide⟩ (FField.applyMat A ones i)) = ⟨1, by decide⟩ := by
      rw [FField.add_comm, FField.sub_add_cancel]
    rw [hsub1]; rfl
  have hb := base3Val_complement (yOf τ) (yOf (fun j => FField.sub ⟨2, by decide⟩ (τ j))) hcomp
  simp only [C]; omega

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

/-- **Odd-Degree Zonal Non-Existence (`ℓ = 1, 3`)**: any monomial `∏ z_a^{α_a} z̄_a^{β_a}` of odd
    total degree `∑ (α_a + β_a) ≡ 1 (mod 2)` necessarily carries a non-zero phase vector (`∃ a, α_a ≠ β_a`). -/
theorem odd_deg_has_nonzonal_freq {r : Nat} (α β : Fin r → Nat)
    (hodd : (FField.sumListNat (finList r) (fun a => α a + β a)) % 2 = 1) :
    ∃ a : Fin r, α a ≠ β a := by
  by_cases he : (finList r).any (fun a => decide (α a ≠ β a)) = true
  · have ⟨a, _, ha⟩ := List.any_eq_true.mp he
    exact ⟨a, of_decide_eq_true ha⟩
  · exfalso
    have heq : ∀ a ∈ finList r, α a = β a := by
      intro a ha
      by_cases hab : α a = β a
      · exact hab
      · exfalso; apply he
        exact List.any_eq_true.mpr ⟨a, ha, decide_eq_true hab⟩
    have heven : ∀ l : List (Fin r), (∀ a ∈ l, α a = β a) →
        (FField.sumListNat l (fun a => α a + β a)) % 2 = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hl x (List.Mem.head _)
        have hxs := ih (fun y hy => hl y (List.Mem.tail _ hy))
        simp only [FField.sumListNat, hx]
        omega
    have h0 := heven (finList r) heq
    omega

-- ----------------------------------------------------------------------------
-- 9C. Kernel-Certified Faulhaber Power-Sum Integrality & Exact Constants
-- ----------------------------------------------------------------------------

def faulhaber1 (n N : Nat) : Nat := n * (N + 1) / 2
def faulhaber2 (n N : Nat) : Nat := n * (N + 1) * (2 * N + 1) / 6
def faulhaber3 (n N : Nat) : Nat := n * N * (N + 1) * (N + 1) / 4
def faulhaber4 (n N : Nat) : Nat := n * (N + 1) * (2 * N + 1) * (3 * N * N + 3 * N - 1) / 30
def faulhaber5 (n N : Nat) : Nat := n * N * (N + 1) * (N + 1) * (2 * N * N + 2 * N - 1) / 12

theorem faulhaber_p5c3_exact :
    let n := 2 ^ 20
    let N := 2 ^ 60
    (n * (N + 1)) % 2 = 0 ∧
    (n * (N + 1) * (2 * N + 1)) % 6 = 0 ∧
    (n * N * (N + 1) * (N + 1)) % 4 = 0 ∧
    (n * (N + 1) * (2 * N + 1) * (3 * N * N + 3 * N - 1)) % 30 = 0 ∧
    (n * N * (N + 1) * (N + 1) * (2 * N * N + 2 * N - 1)) % 12 = 0 ∧
    faulhaber1 n N = 604462909807314587877376 ∧
    faulhaber2 n N = 464598858302721316053123707154155452235776 ∧
    faulhaber3 n N = 401734511064747569582388810539372624105773399369616799563776 ∧
    faulhaber4 n N = 370534685559411826158896174157296443366043855403352421636026563063559297171456 ∧
    faulhaber5 n N = 355997839320151681325506998260121583158576152236858005959817683770978884229274859508743301758976 := by
  decide

theorem faulhaber_t4d_exact :
    let n := 2 ^ 20
    let N := 2 ^ 80
    (n * (N + 1)) % 2 = 0 ∧
    (n * (N + 1) * (2 * N + 1)) % 6 = 0 ∧
    (n * N * (N + 1) * (N + 1)) % 4 = 0 ∧
    (n * (N + 1) * (2 * N + 1) * (3 * N * N + 3 * N - 1)) % 30 = 0 ∧
    faulhaber1 n N = 633825300114114700748352126976 ∧
    faulhaber2 n N = 510831846955296286119449642875403175320947122412978176 ∧
    faulhaber3 n N = 463168356949264781694284706282522064357509117836392743962479202751587786162176 ∧
    faulhaber4 n N = 447948948435560842111489382450402754153892488015320808330215942638755148369594607798053808333419708416 := by
  decide

theorem faulhaber_s8_exact :
    let n := 3 ^ 6
    let N := 3 ^ 8
    (n * (N + 1)) % 2 = 0 ∧
    (n * (N + 1) * (2 * N + 1)) % 6 = 0 ∧
    (n * N * (N + 1) * (N + 1)) % 4 = 0 ∧
    faulhaber1 n N = 2391849 ∧
    faulhaber2 n N = 10462744809 ∧
    faulhaber3 n N = 51488474749209 := by
  decide

theorem faulhaber_tet12_and_s11_exact :
    -- Sierpiński Tetrahedron T_12 (n = 2^12 = 4096, N = 2^24 = 16,777,216)
    (4096 * (16777216 + 1)) % 2 = 0 ∧
    (4096 * (16777216 + 1) * (2 * 16777216 + 1)) % 6 = 0 ∧
    (4096 * 16777216 * (16777216 + 1) * (16777216 + 1)) % 4 = 0 ∧
    faulhaber1 4096 16777216 = 34359740416 ∧
    -- Harmonic Hypersphere S^11 (3-subtori: n = 13^3 = 2197, N = 13^6 = 4,826,809)
    (2197 * (4826809 + 1)) % 2 = 0 ∧
    (2197 * (4826809 + 1) * (2 * 4826809 + 1)) % 6 = 0 ∧
    (2197 * 4826809 * (4826809 + 1) * (4826809 + 1)) % 4 = 0 ∧
    faulhaber1 2197 4826809 = 5302250785 := by
  decide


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
#print axioms UnifiedMultimagic.unified_multimagic_master_theorem
#print axioms UnifiedMultimagic.faulhaber_p5c3_exact
#print axioms UnifiedMultimagic.faulhaber_t4d_exact
#print axioms UnifiedMultimagic.faulhaber_s8_exact
#print axioms UnifiedMultimagic.faulhaber_tet12_and_s11_exact
