/-
## The proof, as a joke (Alice in Wonderland)

"Your crystal is perfect only on the walks you chose," said Alice. "Thirty-four of them. I want
EVERY walk. And I want the knot, each way of reading it, both ways, and all of them at once."
"With eighty-one places at the table it cannot be done," said the Hatter. "Five guests at a table
that small always lean on one another, and then some walk hears nought."
"Then lay a bigger table," said Alice.
So the March Hare laid a table of fifty-nine thousand and forty-nine places, and the Hatter
invited twenty guests: the first twenty powers of one restless guest called g.
"For each guest," said the Queen, "bring me his fourth power, and its square, cube and fourth
power, and the number one. Five cards. Show me that no card is made of the other four."
The Rabbit showed her, guest by guest, with one small square of numbers that undoes another.
"Now call out ANY walk you like," said the Queen to Alice, "so long as it goes somewhere."
Alice called out the knot with a nought in it, the knot with a z in it, the knot with a minus z
in it, and then every walk she could think of, and no guest ever heard nought.
"And if I walk the ordinary way," asked Alice, "one, two, three, without your nonary digits?"
"Straight along a row, or up one side while down another, corner to corner," said the Rabbit,
"counting up is a walk of ones and counting down is a walk of minus ones that starts from the
far end. Those are walks too."
"And round the corner and back in at the other side?"
"That," said the Queen, "is carrying, and carrying is another story. We do not claim it."

PUNCH LINE: hypertime_crystal_all_master_theorem.
The theorem states exactly this and no more: the 100 x 100 matrix A_all over GF(9) has linearly
independent rows; for EVERY nonzero direction v in GF(9)^5, no nonzero combination of fewer than
5 rows of the 100 x 20 direction matrix H_all v vanishes, the sum of label^k over the 9^20 cells
of a line of direction v is the same for all parallel lines for every k <= 4, and for
k = 1, 2, 3, 4 it equals the four stated constants magic1..magic4 (this is stated again by name
for the three readings (2,0,1,1,1), (2,z,1,1,1), (2,-z,1,1,1) of the knot fibre); and every
diagonal taken with ordinary integer steps s = 0, 1, ..., 9^20 - 1, each coordinate being fixed,
equal to s, or equal to 9^20 - 1 - s, with at least one coordinate moving, has the same four sums.
A line of direction v is { x + s*v : s in GF(9)^20 } with digit-wise GF(9) arithmetic, and the
label of a cell with digits x is 1 + sum_rho 9^rho * (A_all x)_rho.
-/

/-!
# The every-direction perfect tetramagic nonary hypertime-crystal (side 9^20)

Self-contained Lean 4 (no Mathlib, no `sorry`, no `native_decide`, no new axiom).

Object: a 5-dimensional periodic array (4 space axes + 1 time axis) of side n = 9^20 =
12,157,665,459,056,928,801, with 9^100 cells labelled 1..9^100, each once. A cell has 5
coordinates of 20 base-9 digits each: 100 digits x in GF(9)^100 (digit j of coordinate i, lowest
digit first, is entry 20 i + j). Its label is 1 + sum_rho 9^rho * (A_all x)_rho.

Construction: GF(9) = F3[zeta]/(zeta^2+1) (code a0 + 3 a1). GF(243) = F3[y]/(y^5 - y - 2).
K = GF(9^5) = GF(243)[z]/(z^2+1), which contains GF(9) as a0 + a1 z and has the GF(9)-basis
1, y, y^2, y^3, y^4. g = y^2 + z. The 20 points are p_u = g^(u+1), u = 0..19. The generator over
K is the plain 20 x 20 Vandermonde matrix A[u][k] = p_u^k (column 4 i + c belongs to axis i), and
A_all is its flat lift to GF(9) (100 x 100).

Why every direction: along direction v the label digits move by H_all v, the lift of the K-matrix
S_v(p_u) * p_u^c with S_v(p) = sum_i v_i p^(4 i). Strength 4 holds as soon as S_v(p_u) != 0 at the
20 points. For v in GF(9)^5 this says that 1, q, q^2, q^3, q^4 (q = p_u^4) are independent over
GF(9); it is certified for each point by a 5 x 5 matrix of GF(9)-coordinates together with its
inverse (`cert_check`), which is the same certificate as one nonzero 5 x 5 determinant per point.

WHAT IS PROVED HERE (theorem `hypertime_crystal_all_master_theorem`)
1. `rowIndep A_all`: the labelling is one-to-one (each label 1..9^100 exactly once).
2. `hasDualMinDist (H_all v) 5` for EVERY nonzero v in GF(9)^5 (strength 4 over GF(9)).
3. Equal sums of label^k, k <= 4, on all parallel lines of every nonzero direction.
4. Those sums are the magic constants for k = 1, 2, 3, 4 (`magic1..magic4`; closed forms in
   `magic_closed_forms`).
5. The three readings of the knot fibre (2,3,1,1,1), by name: `knotMod3`, `knotZ`, `knotZMirror`.
6. Ordinary integer steps: every unbroken diagonal of every axis-parallel sub-array (each
   coordinate fixed, counting up 0..n-1, or counting down n-1..0) has the four magic sums
   (`diag_is_line` proves that these ARE digit-wise lines, of a direction with entries 0, 1, -1).
Also `hypertime_crystal_all_points` (the 20 points are the listed elements) and
`hypertime_crystal_all_key_numbers` (the 100 rows of A_all are the listed integers).
The field laws of GF(3), GF(9), GF(243) and K are proved, not assumed.

WHAT IS NOT PROVED AND NOT CLAIMED: broken (pandiagonal) diagonals x_i + s mod n with an
arbitrary start. Integer addition carries, so these are not digit-wise lines; on scaled-down
siblings and on the published side-9^8 crystal they are NOT magic (see the report). "Every
direction" means: every direction of GF(9)^5 with digit-wise lines, and every unbroken ordinary
diagonal. No complete line of this object has been summed by a program (a line has 9^20 cells);
this file is the only full-size guarantee.

Sections 1-5 and 7A are the field/list/lift library of the project's Unified.lean, copied
unchanged; sections 6B, 9 and 10 are new.
-/

namespace HypertimeCrystalAll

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

set_option warn.classDefReducibility false in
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
  | a :: _, h =>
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
  | a :: _, h =>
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

omit [FField F] in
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

omit [FField F] in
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
-- SECTION 6: GF(9), the extension-basis structure, and GF(81) with its field laws proved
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

-- ---- Associativity/commutativity instances: `ac_rfl` closes commutative-ring identities in any FField ----

instance instAssocFAdd {F : Type} [FField F] : Std.Associative (α := F) FField.add := ⟨FField.add_assoc⟩
instance instCommFAdd {F : Type} [FField F] : Std.Commutative (α := F) FField.add := ⟨FField.add_comm⟩
instance instAssocFMul {F : Type} [FField F] : Std.Associative (α := F) FField.mul := ⟨FField.mul_assoc⟩
instance instCommFMul {F : Type} [FField F] : Std.Commutative (α := F) FField.mul := ⟨FField.mul_comm⟩

section QuadExt

local infixl:65 " ⊞ " => FField.add
local infixl:70 " ⊠ " => FField.mul

variable {F : Type} [FField F]

/-- The ring identities behind `(a + b t)(c + d t) = (a c + q b d) + (a d + b c) t` with `t² = q`. -/
theorem qext_assoc_re (q a b c d e f : F) :
    ((a ⊠ c) ⊞ (q ⊠ (b ⊠ d))) ⊠ e ⊞ q ⊠ (((a ⊠ d) ⊞ (b ⊠ c)) ⊠ f) =
    a ⊠ ((c ⊠ e) ⊞ (q ⊠ (d ⊠ f))) ⊞ q ⊠ (b ⊠ ((c ⊠ f) ⊞ (d ⊠ e))) := by
  simp only [FField.mul_add, FField.add_mul]; ac_rfl

theorem qext_assoc_im (q a b c d e f : F) :
    ((a ⊠ c) ⊞ (q ⊠ (b ⊠ d))) ⊠ f ⊞ ((a ⊠ d) ⊞ (b ⊠ c)) ⊠ e =
    a ⊠ ((c ⊠ f) ⊞ (d ⊠ e)) ⊞ b ⊠ ((c ⊠ e) ⊞ (q ⊠ (d ⊠ f))) := by
  simp only [FField.mul_add, FField.add_mul]; ac_rfl

theorem qext_distrib_re (q a b c d c' d' : F) :
    a ⊠ (c ⊞ c') ⊞ q ⊠ (b ⊠ (d ⊞ d')) =
    ((a ⊠ c) ⊞ (q ⊠ (b ⊠ d))) ⊞ ((a ⊠ c') ⊞ (q ⊠ (b ⊠ d'))) := by
  simp only [FField.mul_add]; ac_rfl

theorem qext_distrib_im (a b c d c' d' : F) :
    a ⊠ (d ⊞ d') ⊞ b ⊠ (c ⊞ c') = ((a ⊠ d) ⊞ (b ⊠ c)) ⊞ ((a ⊠ d') ⊞ (b ⊠ c')) := by
  simp only [FField.mul_add]; ac_rfl

theorem qext_comm_re (q a b c d : F) : (a ⊠ c) ⊞ (q ⊠ (b ⊠ d)) = (c ⊠ a) ⊞ (q ⊠ (d ⊠ b)) := by ac_rfl

theorem qext_comm_im (a b c d : F) : (a ⊠ d) ⊞ (b ⊠ c) = (c ⊠ b) ⊞ (d ⊠ a) := by ac_rfl

theorem qext_one_re (q c d : F) : (FField.one ⊠ c) ⊞ (q ⊠ (FField.zero ⊠ d)) = c := by
  rw [FField.one_mul, FField.zero_mul, FField.mul_zero, FField.add_zero]

theorem qext_one_im (c d : F) : (FField.one ⊠ d) ⊞ (FField.zero ⊠ c) = d := by
  rw [FField.one_mul, FField.zero_mul, FField.add_zero]

end QuadExt

-- ============================================================================
-- SECTION 6B: GF(3), GF(243) = F3[y]/(y^5 - y - 2), and K = GF(9^5) = GF(243)[z]/(z^2 + 1),
--             with their field laws proved; K as a 5-dimensional extension of GF(9)
-- ============================================================================

/-- In any extension with a basis, the coordinates are linear over the base field:
    `coord_b (s · x) = s · coord_b x`. -/
theorem ExtBasis.coord_smul {F K : Type} [FField F] [FField K] {m : Nat}
    (B : ExtBasis F K m) (b : Fin m) (s : F) (x : K) :
    B.coord b (FField.mul (B.emb s) x) = FField.mul s (B.coord b x) := by
  have hx : FField.mul (B.emb s) x =
      FField.sumFin (fun j => FField.mul (B.emb (FField.mul s (B.coord j x))) (B.basis j)) := by
    have h1 : FField.mul (B.emb s) x =
        FField.mul (B.emb s) (FField.sumFin (fun j => FField.mul (B.emb (B.coord j x)) (B.basis j))) :=
      congrArg (FField.mul (B.emb s)) (B.decomp x)
    rw [h1, ← FField.sumFin_mul_left]
    refine congrArg FField.sumFin (funext fun j => ?_)
    rw [B.emb_mul, FField.mul_assoc]
  rw [hx, B.coord_sumFin b]
  have hfn : (fun j : Fin m => B.coord b (FField.mul (B.emb (FField.mul s (B.coord j x))) (B.basis j))) =
      (fun j : Fin m => if j = b then FField.mul s (B.coord b x) else FField.zero) := by
    funext j
    rw [B.coord_basis b j]
    by_cases hjb : j = b
    · subst hjb; simp
    · simp [hjb]
  rw [hfn, FField.sumFin_single]

-- ---- GF(3) backed by Fin 3 ----

abbrev F3 := Fin 3

def f3Add (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Neg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

instance instFFieldF3 : FField F3 where
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := fun a => a
  add_assoc := by
    have h : allFin3Bool 3 (fun a b c => decide (f3Add (f3Add a b) c = f3Add a (f3Add b c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  add_comm := by
    have h : allFin2Bool 3 (fun a b => decide (f3Add a b = f3Add b a)) = true := by decide
    exact fun a b => of_decide_eq_true (forall_fin2_of_bool _ h a b)
  zero_add := by
    have h : allFinBool 3 (fun a => decide (f3Add ⟨0, by decide⟩ a = a)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  add_left_neg := by
    have h : allFinBool 3 (fun a => decide (f3Add (f3Neg a) a = ⟨0, by decide⟩)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  mul_assoc := by
    have h : allFin3Bool 3 (fun a b c => decide (f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  mul_comm := by
    have h : allFin2Bool 3 (fun a b => decide (f3Mul a b = f3Mul b a)) = true := by decide
    exact fun a b => of_decide_eq_true (forall_fin2_of_bool _ h a b)
  one_mul := by
    have h : allFinBool 3 (fun a => decide (f3Mul ⟨1, by decide⟩ a = a)) = true := by decide
    exact fun a => of_decide_eq_true (forall_fin_of_bool _ h a)
  mul_add := by
    have h : allFin3Bool 3 (fun a b c => decide (f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c))) = true := by decide
    exact fun a b c => of_decide_eq_true (forall_fin3_of_bool _ h a b c)
  mul_inv_cancel := by
    have h : allFinBool 3 (fun a => decide (a = ⟨0, by decide⟩) || decide (f3Mul a a = ⟨1, by decide⟩)) = true := by decide
    intro a ha
    have ha' := forall_fin_of_bool _ h a
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha'
    cases ha' with
    | inl hz => exact absurd hz ha
    | inr hok => exact hok
  zero_ne_one := by decide

-- ---- Generic quintic extension: F[y] / (y^5 - α y - β), element c0 + c1 y + ... + c4 y^4 ----

structure Q5 (F : Type) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F
  c4 : F
  deriving DecidableEq

section QuintExt

local infixl:65 " ⊞ " => FField.add
local infixl:70 " ⊠ " => FField.mul

variable {F : Type} [FField F]

def q5Zero : Q5 F := ⟨FField.zero, FField.zero, FField.zero, FField.zero, FField.zero⟩
def q5One : Q5 F := ⟨FField.one, FField.zero, FField.zero, FField.zero, FField.zero⟩
def q5Add (a b : Q5 F) : Q5 F := ⟨a.c0 ⊞ b.c0, a.c1 ⊞ b.c1, a.c2 ⊞ b.c2, a.c3 ⊞ b.c3, a.c4 ⊞ b.c4⟩
def q5Neg (a : Q5 F) : Q5 F :=
  ⟨FField.neg a.c0, FField.neg a.c1, FField.neg a.c2, FField.neg a.c3, FField.neg a.c4⟩

/-- Product modulo `y^5 = α y + β`: the plain polynomial product (degrees 0..8) with
    `y^5, y^6, y^7, y^8` replaced by `α y + β`, `α y² + β y`, `α y³ + β y²`, `α y⁴ + β y³`. -/
def q5Mul (α β : F) (a b : Q5 F) : Q5 F :=
  ⟨(a.c0 ⊠ b.c0) ⊞
      β ⊠ ((a.c1 ⊠ b.c4) ⊞ (a.c2 ⊠ b.c3) ⊞ (a.c3 ⊠ b.c2) ⊞ (a.c4 ⊠ b.c1)),
   ((a.c0 ⊠ b.c1) ⊞ (a.c1 ⊠ b.c0)) ⊞
      α ⊠ ((a.c1 ⊠ b.c4) ⊞ (a.c2 ⊠ b.c3) ⊞ (a.c3 ⊠ b.c2) ⊞ (a.c4 ⊠ b.c1)) ⊞
      β ⊠ ((a.c2 ⊠ b.c4) ⊞ (a.c3 ⊠ b.c3) ⊞ (a.c4 ⊠ b.c2)),
   ((a.c0 ⊠ b.c2) ⊞ (a.c1 ⊠ b.c1) ⊞ (a.c2 ⊠ b.c0)) ⊞
      α ⊠ ((a.c2 ⊠ b.c4) ⊞ (a.c3 ⊠ b.c3) ⊞ (a.c4 ⊠ b.c2)) ⊞
      β ⊠ ((a.c3 ⊠ b.c4) ⊞ (a.c4 ⊠ b.c3)),
   ((a.c0 ⊠ b.c3) ⊞ (a.c1 ⊠ b.c2) ⊞ (a.c2 ⊠ b.c1) ⊞ (a.c3 ⊠ b.c0)) ⊞
      α ⊠ ((a.c3 ⊠ b.c4) ⊞ (a.c4 ⊠ b.c3)) ⊞
      β ⊠ (a.c4 ⊠ b.c4),
   ((a.c0 ⊠ b.c4) ⊞ (a.c1 ⊠ b.c3) ⊞ (a.c2 ⊠ b.c2) ⊞ (a.c3 ⊠ b.c1) ⊞ (a.c4 ⊠ b.c0)) ⊞
      α ⊠ (a.c4 ⊠ b.c4)⟩

theorem q5_add_assoc (a b c : Q5 F) : q5Add (q5Add a b) c = q5Add a (q5Add b c) := by
  simp only [q5Add, FField.add_assoc]

theorem q5_add_comm (a b : Q5 F) : q5Add a b = q5Add b a := by
  simp only [q5Add]
  rw [FField.add_comm a.c0, FField.add_comm a.c1, FField.add_comm a.c2, FField.add_comm a.c3,
    FField.add_comm a.c4]

theorem q5_zero_add (a : Q5 F) : q5Add q5Zero a = a := by
  cases a; simp only [q5Add, q5Zero, FField.zero_add]

theorem q5_add_left_neg (a : Q5 F) : q5Add (q5Neg a) a = q5Zero := by
  simp only [q5Add, q5Neg, q5Zero, FField.add_left_neg]

theorem q5_mul_comm (α β : F) (a b : Q5 F) : q5Mul α β a b = q5Mul α β b a := by
  simp only [q5Mul]
  congr 1 <;> ac_rfl

theorem q5_one_mul (α β : F) (a : Q5 F) : q5Mul α β q5One a = a := by
  cases a
  simp only [q5Mul, q5One, FField.one_mul, FField.zero_mul, FField.mul_zero, FField.add_zero]

theorem q5_mul_add (α β : F) (a b c : Q5 F) :
    q5Mul α β a (q5Add b c) = q5Add (q5Mul α β a b) (q5Mul α β a c) := by
  simp only [q5Mul, q5Add]
  congr 1 <;> (simp only [FField.mul_add]; ac_rfl)

theorem q5_mul_assoc (α β : F) (a b c : Q5 F) :
    q5Mul α β (q5Mul α β a b) c = q5Mul α β a (q5Mul α β b c) := by
  simp only [q5Mul]
  congr 1 <;> (simp only [FField.mul_add, FField.add_mul]; ac_rfl)

end QuintExt

-- ---- GF(243) = F3[y] / (y^5 - y - 2): y^5 = y + 2 ----

structure G243 where
  p : Q5 F3
  deriving DecidableEq

def aG : F3 := ⟨1, by decide⟩
def bG : F3 := ⟨2, by decide⟩

def g243Mul (a b : G243) : G243 := ⟨q5Mul aG bG a.p b.p⟩
def g243Cube (a : G243) : G243 := g243Mul (g243Mul a a) a
/-- `a^241 = a^(3^5 - 2)`: with `a3 = a^3, a9 = a^9, a27 = a^27, a81 = a^81`,
    `a^241 = (a3 · a9 · a27 · a81)^2 · a`. -/
def g243Inv (a : G243) : G243 :=
  let a3 := g243Cube a
  let a9 := g243Cube a3
  let a27 := g243Cube a9
  let a81 := g243Cube a27
  let P := g243Mul (g243Mul a3 a9) (g243Mul a27 a81)
  g243Mul (g243Mul P P) a

def g243Mk (c0 c1 c2 c3 c4 : F3) : G243 := ⟨⟨c0, c1, c2, c3, c4⟩⟩

theorem forall_g243 (P : G243 → Bool)
    (h : allFinBool 3 (fun c0 => allFinBool 3 (fun c1 => allFinBool 3 (fun c2 =>
      allFinBool 3 (fun c3 => allFinBool 3 (fun c4 => P (g243Mk c0 c1 c2 c3 c4)))))) = true)
    (a : G243) : P a = true := by
  cases a with
  | mk p =>
    cases p with
    | mk c0 c1 c2 c3 c4 =>
      exact forall_fin_of_bool _ (forall_fin_of_bool _ (forall_fin_of_bool _
        (forall_fin_of_bool _ (forall_fin_of_bool _ h c0) c1) c2) c3) c4

/-- Every nonzero element of GF(243) has the stated inverse: all 243 elements checked by the kernel.
    (This is also the proof that `y^5 - y - 2` is irreducible over GF(3).) -/
theorem g243_mul_inv_all : allFinBool 3 (fun c0 => allFinBool 3 (fun c1 => allFinBool 3 (fun c2 =>
    allFinBool 3 (fun c3 => allFinBool 3 (fun c4 =>
      decide (g243Mk c0 c1 c2 c3 c4 = ⟨q5Zero⟩) ||
      decide (g243Mul (g243Mk c0 c1 c2 c3 c4) (g243Inv (g243Mk c0 c1 c2 c3 c4)) = ⟨q5One⟩)))))) = true := by
  decide +kernel

theorem g243_ext {a b : Q5 F3} (h : a = b) : G243.mk a = G243.mk b := by subst h; rfl

instance instFFieldG243 : FField G243 where
  decEq := inferInstance
  zero := ⟨q5Zero⟩
  one := ⟨q5One⟩
  add := fun a b => ⟨q5Add a.p b.p⟩
  neg := fun a => ⟨q5Neg a.p⟩
  mul := g243Mul
  inv := g243Inv
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => g243_ext (q5_add_assoc a b c)
  add_comm := fun ⟨a⟩ ⟨b⟩ => g243_ext (q5_add_comm a b)
  zero_add := fun ⟨a⟩ => g243_ext (q5_zero_add a)
  add_left_neg := fun ⟨a⟩ => g243_ext (q5_add_left_neg a)
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => g243_ext (q5_mul_assoc aG bG a b c)
  mul_comm := fun ⟨a⟩ ⟨b⟩ => g243_ext (q5_mul_comm aG bG a b)
  one_mul := fun ⟨a⟩ => g243_ext (q5_one_mul aG bG a)
  mul_add := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => g243_ext (q5_mul_add aG bG a b c)
  mul_inv_cancel := fun a ha => by
    have h := forall_g243 (fun x => decide (x = ⟨q5Zero⟩) || decide (g243Mul x (g243Inv x) = ⟨q5One⟩))
      g243_mul_inv_all a
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl hz => exact absurd hz ha
    | inr hok => exact hok
  zero_ne_one := by decide

/-- `q = -1` in GF(243). -/
def qA : G243 := FField.neg FField.one

/-- `-1` is not a square in GF(243): all 243 elements checked by the kernel.
    (So `z^2 + 1` is irreducible over GF(243).) -/
theorem g243_nonsquare_all : allFinBool 3 (fun c0 => allFinBool 3 (fun c1 => allFinBool 3 (fun c2 =>
    allFinBool 3 (fun c3 => allFinBool 3 (fun c4 =>
      decide (g243Mul (g243Mk c0 c1 c2 c3 c4) (g243Mk c0 c1 c2 c3 c4) ≠ qA)))))) = true := by
  decide +kernel

theorem g243_nonsquare (c : G243) : FField.mul c c ≠ qA :=
  of_decide_eq_true (forall_g243 (fun x => decide (g243Mul x x ≠ qA)) g243_nonsquare_all c)

-- ---- K = GF(9^5) = GF(243)[z] / (z² + 1); element a + b·z = ⟨a, b⟩ ----

structure KA where
  re : G243
  im : G243
  deriving DecidableEq

theorem ka_ext {a b c d : G243} (h1 : a = c) (h2 : b = d) : KA.mk a b = KA.mk c d := by
  subst h1; subst h2; rfl

def kaZero : KA := ⟨FField.zero, FField.zero⟩
def kaOne : KA := ⟨FField.one, FField.zero⟩
def kaAdd (x y : KA) : KA := ⟨FField.add x.re y.re, FField.add x.im y.im⟩
def kaNeg (x : KA) : KA := ⟨FField.neg x.re, FField.neg x.im⟩
def kaMul (x y : KA) : KA :=
  ⟨FField.add (FField.mul x.re y.re) (FField.mul qA (FField.mul x.im y.im)),
   FField.add (FField.mul x.re y.im) (FField.mul x.im y.re)⟩
/-- The norm `a² - q b² = a² + b²` (nonzero for every nonzero element because `-1` is a non-square). -/
def kaNorm (x : KA) : G243 :=
  FField.add (FField.mul x.re x.re) (FField.neg (FField.mul qA (FField.mul x.im x.im)))
def kaInv (x : KA) : KA :=
  ⟨FField.mul x.re (FField.inv (kaNorm x)), FField.mul (FField.neg x.im) (FField.inv (kaNorm x))⟩

theorem ka_norm_ne_zero (a b : G243) (hx : KA.mk a b ≠ kaZero) : kaNorm ⟨a, b⟩ ≠ FField.zero := by
  intro h0
  have heq : FField.mul a a = FField.mul qA (FField.mul b b) := FField.eq_of_sub_eq_zero h0
  by_cases hb : b = FField.zero
  · subst hb
    rw [FField.mul_zero, FField.mul_zero] at heq
    have ha : a = FField.zero := by
      by_cases ha0 : a = FField.zero
      · exact ha0
      · exact FField.eq_zero_of_mul_eq_zero_left ha0 heq
    subst ha
    exact hx rfl
  · have hsq : FField.mul (FField.mul a (FField.inv b)) (FField.mul a (FField.inv b)) = qA := by
      have e1 : FField.mul (FField.mul a (FField.inv b)) (FField.mul a (FField.inv b)) =
          FField.mul (FField.mul a a) (FField.mul (FField.inv b) (FField.inv b)) := by ac_rfl
      have e2 : FField.mul (FField.mul qA (FField.mul b b)) (FField.mul (FField.inv b) (FField.inv b)) =
          FField.mul qA (FField.mul (FField.mul b (FField.inv b)) (FField.mul b (FField.inv b))) := by ac_rfl
      rw [e1, heq, e2, FField.mul_inv_cancel b hb, FField.mul_one, FField.mul_one]
    exact g243_nonsquare _ hsq

instance instFFieldKA : FField KA where
  decEq := inferInstance
  zero := kaZero
  one := kaOne
  add := kaAdd
  neg := kaNeg
  mul := kaMul
  inv := kaInv
  add_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => ka_ext (FField.add_assoc a c e) (FField.add_assoc b d f)
  add_comm := fun ⟨a, b⟩ ⟨c, d⟩ => ka_ext (FField.add_comm a c) (FField.add_comm b d)
  zero_add := fun ⟨a, b⟩ => ka_ext (FField.zero_add a) (FField.zero_add b)
  add_left_neg := fun ⟨a, b⟩ => ka_ext (FField.add_left_neg a) (FField.add_left_neg b)
  mul_assoc := fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => ka_ext (qext_assoc_re qA a b c d e f) (qext_assoc_im qA a b c d e f)
  mul_comm := fun ⟨a, b⟩ ⟨c, d⟩ => ka_ext (qext_comm_re qA a b c d) (qext_comm_im a b c d)
  one_mul := fun ⟨c, d⟩ => ka_ext (qext_one_re qA c d) (qext_one_im c d)
  mul_add := fun ⟨a, b⟩ ⟨c, d⟩ ⟨c', d'⟩ => ka_ext (qext_distrib_re qA a b c d c' d') (qext_distrib_im a b c d c' d')
  mul_inv_cancel := fun ⟨a, b⟩ ha => by
    have hN := ka_norm_ne_zero a b ha
    apply ka_ext
    · -- a·(a·n) + q·(b·((-b)·n)) = (a·a + -(q·(b·b)))·n = 1
      show FField.add (FField.mul a (FField.mul a (FField.inv (kaNorm ⟨a, b⟩))))
          (FField.mul qA (FField.mul b (FField.mul (FField.neg b) (FField.inv (kaNorm ⟨a, b⟩))))) = FField.one
      rw [FField.neg_mul, FField.mul_neg, FField.mul_neg, ← FField.mul_assoc a a,
        ← FField.mul_assoc b b, ← FField.mul_assoc qA, ← FField.neg_mul, ← FField.add_mul]
      exact FField.mul_inv_cancel _ hN
    · show FField.add (FField.mul a (FField.mul (FField.neg b) (FField.inv (kaNorm ⟨a, b⟩))))
          (FField.mul b (FField.mul a (FField.inv (kaNorm ⟨a, b⟩)))) = FField.zero
      rw [FField.neg_mul, FField.mul_neg]
      have e : FField.mul b (FField.mul a (FField.inv (kaNorm ⟨a, b⟩))) =
          FField.mul a (FField.mul b (FField.inv (kaNorm ⟨a, b⟩))) := by ac_rfl
      rw [e, FField.add_left_neg]
  zero_ne_one := by decide

-- ---- K as a 5-dimensional extension of GF(9): basis 1, y, y², y³, y⁴ ----
-- GF(9) = F3[ζ]/(ζ²+1) (code a0 + 3 a1) sits in K as a0 + a1·z.

def q5Get {F : Type} (a : Q5 F) (j : Fin 5) : F :=
  match j.val with
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | _ => a.c4

def q5Single {F : Type} [FField F] (j : Fin 5) (c : F) : Q5 F :=
  match j.val with
  | 0 => ⟨c, FField.zero, FField.zero, FField.zero, FField.zero⟩
  | 1 => ⟨FField.zero, c, FField.zero, FField.zero, FField.zero⟩
  | 2 => ⟨FField.zero, FField.zero, c, FField.zero, FField.zero⟩
  | 3 => ⟨FField.zero, FField.zero, FField.zero, c, FField.zero⟩
  | _ => ⟨FField.zero, FField.zero, FField.zero, FField.zero, c⟩

/-- The element `r + i·ζ` of GF(9) (code `r + 3 i`). -/
def f9OfPair (r i : F3) : F9 := ⟨r.val + 3 * i.val, by omega⟩

def kaEmb (s : F9) : KA :=
  ⟨⟨q5Single ⟨0, by decide⟩ ⟨s.val % 3, Nat.mod_lt _ (by decide)⟩⟩,
   ⟨q5Single ⟨0, by decide⟩ ⟨s.val / 3, by omega⟩⟩⟩

def kaBasis (j : Fin 5) : KA := ⟨⟨q5Single j FField.one⟩, FField.zero⟩

def kaCoord (j : Fin 5) (x : KA) : F9 := f9OfPair (q5Get x.re.p j) (q5Get x.im.p j)

theorem f9OfPair_add : ∀ r1 i1 r2 i2 : F3,
    f9OfPair (FField.add r1 r2) (FField.add i1 i2) = FField.add (f9OfPair r1 i1) (f9OfPair r2 i2) := by
  have h : allFin2Bool 3 (fun r1 i1 => allFin2Bool 3 (fun r2 i2 =>
      decide (f9OfPair (FField.add r1 r2) (FField.add i1 i2) =
        FField.add (f9OfPair r1 i1) (f9OfPair r2 i2)))) = true := by decide
  exact fun r1 i1 r2 i2 => of_decide_eq_true (forall_fin2_of_bool _ (forall_fin2_of_bool _ h r1 i1) r2 i2)

theorem q5Get_add {F : Type} [FField F] (a b : Q5 F) (j : Fin 5) :
    q5Get (q5Add a b) j = FField.add (q5Get a j) (q5Get b j) := by
  rcases j with ⟨_ | _ | _ | _ | _ | j, hj⟩ <;> first | rfl | omega

/-- `emb(r + i ζ) · y^b` is the element with `r` (resp. `i`) at position `b` of the real (resp.
    imaginary) part: 5 × 3 × 3 cases by the kernel. -/
theorem ka_emb_mul_basis : ∀ (b : Fin 5) (r i : F3),
    FField.mul (kaEmb (f9OfPair r i)) (kaBasis b) = KA.mk ⟨q5Single b r⟩ ⟨q5Single b i⟩ := by
  have h : allFinBool 5 (fun b => allFin2Bool 3 (fun r i =>
      decide (FField.mul (kaEmb (f9OfPair r i)) (kaBasis b) = KA.mk ⟨q5Single b r⟩ ⟨q5Single b i⟩))) = true := by
    decide +kernel
  exact fun b r i => of_decide_eq_true (forall_fin2_of_bool _ (forall_fin_of_bool _ h b) r i)

theorem sumFin5 {F : Type} [FField F] (f : Fin 5 → F) :
    FField.sumFin f = FField.add (f ⟨0, by decide⟩) (FField.add (f ⟨1, by decide⟩)
      (FField.add (f ⟨2, by decide⟩) (FField.add (f ⟨3, by decide⟩)
      (FField.add (f ⟨4, by decide⟩) FField.zero)))) := rfl

theorem q5_decomp {F : Type} [FField F] (a : Q5 F) :
    a = q5Add (q5Single ⟨0, by decide⟩ (q5Get a ⟨0, by decide⟩))
      (q5Add (q5Single ⟨1, by decide⟩ (q5Get a ⟨1, by decide⟩))
      (q5Add (q5Single ⟨2, by decide⟩ (q5Get a ⟨2, by decide⟩))
      (q5Add (q5Single ⟨3, by decide⟩ (q5Get a ⟨3, by decide⟩))
      (q5Add (q5Single ⟨4, by decide⟩ (q5Get a ⟨4, by decide⟩)) q5Zero)))) := by
  cases a with
  | mk c0 c1 c2 c3 c4 =>
    show Q5.mk c0 c1 c2 c3 c4 = Q5.mk
      (FField.add c0 (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero FField.zero)))))
      (FField.add FField.zero (FField.add c1 (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero FField.zero)))))
      (FField.add FField.zero (FField.add FField.zero (FField.add c2 (FField.add FField.zero (FField.add FField.zero FField.zero)))))
      (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero (FField.add c3 (FField.add FField.zero FField.zero)))))
      (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero (FField.add FField.zero (FField.add c4 FField.zero)))))
    simp only [FField.zero_add, FField.add_zero]

def redAll : ExtBasis F9 KA 5 where
  hm := by decide
  emb := kaEmb
  basis := kaBasis
  coord := kaCoord
  emb_zero := by decide
  emb_add := by
    have h : allFin2Bool 9 (fun x y => decide (kaEmb (FField.add x y) = FField.add (kaEmb x) (kaEmb y))) = true := by
      decide +kernel
    exact fun x y => of_decide_eq_true (forall_fin2_of_bool _ h x y)
  emb_mul := by
    have h : allFin2Bool 9 (fun x y => decide (kaEmb (FField.mul x y) = FField.mul (kaEmb x) (kaEmb y))) = true := by
      decide +kernel
    exact fun x y => of_decide_eq_true (forall_fin2_of_bool _ h x y)
  coord_zero := by
    have h : allFinBool 5 (fun b => decide (kaCoord b FField.zero = FField.zero)) = true := by decide +kernel
    exact fun b => of_decide_eq_true (forall_fin_of_bool _ h b)
  coord_add := fun b x y => by
    show f9OfPair (q5Get (q5Add x.re.p y.re.p) b) (q5Get (q5Add x.im.p y.im.p) b) = _
    rw [q5Get_add, q5Get_add, f9OfPair_add]
    rfl
  coord_basis := by
    have h : allFinBool 5 (fun b => allFinBool 5 (fun k => allFinBool 9 (fun s =>
      decide (kaCoord b (FField.mul (kaEmb s) (kaBasis k)) = if k = b then s else FField.zero)))) = true := by
      decide +kernel
    exact fun b k s => of_decide_eq_true (forall_fin_of_bool _ (forall_fin_of_bool _ (forall_fin_of_bool _ h b) k) s)
  decomp := fun x => by
    rw [sumFin5]
    cases x with
    | mk re im =>
      cases re with
      | mk a =>
        cases im with
        | mk b =>
          show KA.mk ⟨a⟩ ⟨b⟩ = _
          simp only [kaCoord, ka_emb_mul_basis]
          show KA.mk ⟨a⟩ ⟨b⟩ = KA.mk
            ⟨q5Add (q5Single ⟨0, by decide⟩ (q5Get a ⟨0, by decide⟩))
              (q5Add (q5Single ⟨1, by decide⟩ (q5Get a ⟨1, by decide⟩))
              (q5Add (q5Single ⟨2, by decide⟩ (q5Get a ⟨2, by decide⟩))
              (q5Add (q5Single ⟨3, by decide⟩ (q5Get a ⟨3, by decide⟩))
              (q5Add (q5Single ⟨4, by decide⟩ (q5Get a ⟨4, by decide⟩)) q5Zero))))⟩
            ⟨q5Add (q5Single ⟨0, by decide⟩ (q5Get b ⟨0, by decide⟩))
              (q5Add (q5Single ⟨1, by decide⟩ (q5Get b ⟨1, by decide⟩))
              (q5Add (q5Single ⟨2, by decide⟩ (q5Get b ⟨2, by decide⟩))
              (q5Add (q5Single ⟨3, by decide⟩ (q5Get b ⟨3, by decide⟩))
              (q5Add (q5Single ⟨4, by decide⟩ (q5Get b ⟨4, by decide⟩)) q5Zero))))⟩
          rw [← q5_decomp a, ← q5_decomp b]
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

-- ============================================================================
-- SECTION 8: The perfect tetramagic nonary hypertime-crystal (d = 5, P = 4, GF(81) → GL(40, GF(9)))
-- ============================================================================

/-- Direction scale `S_v(p_u) = Σ_i v_i · β_i · p_u^(i·r)` for a direction with entries in `K`. -/
def vdmDirScaleV {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (v : Fin d → K) (u : Fin (d * r)) : K :=
  FField.sumFin (fun i : Fin d => FField.mul (v i) (FField.mul (betas i) (FField.fpow (pts u) (i.val * r))))

/-- Direction matrix `H_v = Σ_i v_i · (axis block i)` for a direction with entries in `K`. -/
def vdmDirMatV {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (v : Fin d → K) :
    Fin (d * r) → Fin r → K :=
  fun u k => FField.sumFin (fun i : Fin d => FField.mul (v i) (vdmBlock pts betas i u k))

theorem vdmDirMatV_eq_scaled {K : Type} [FField K] {d r : Nat}
    (pts : Fin (d * r) → K) (betas : Fin d → K) (v : Fin d → K)
    (u : Fin (d * r)) (k : Fin r) :
    vdmDirMatV pts betas v u k = FField.mul (vdmDirScaleV pts betas v u) (FField.fpow (pts u) k.val) := by
  simp only [vdmDirMatV, vdmDirScaleV, vdmBlock, ← FField.sumFin_mul_right]
  congr; funext i
  rw [FField.fpow_add, FField.mul_assoc, FField.mul_assoc]

-- ============================================================================
-- SECTION 9: From strength 4 to equal sums of powers (generic part)
-- ============================================================================

namespace FField

variable {F : Type} [FField F]

/-- Sum of natural numbers over `Fin n`. -/
def natSumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + natSumFin (fun i => f i.succ)

theorem natSumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSumFin f = natSumFin g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem natSumFin_mul_right : ∀ {n : Nat} (f : Fin n → Nat) (x : Nat),
    natSumFin f * x = natSumFin (fun i => f i * x)
  | 0, _, _ => by simp only [natSumFin, Nat.zero_mul]
  | n + 1, f, x => by
    simp only [natSumFin, Nat.add_mul]
    rw [natSumFin_mul_right (fun i => f i.succ) x]

theorem natSumFin_mul_left : ∀ {n : Nat} (x : Nat) (f : Fin n → Nat),
    x * natSumFin f = natSumFin (fun i => x * f i)
  | 0, _, _ => by simp only [natSumFin, Nat.mul_zero]
  | n + 1, x, f => by
    simp only [natSumFin, Nat.mul_add]
    rw [natSumFin_mul_left x (fun i => f i.succ)]

theorem sumListNat_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, sumListNat l (fun a => f a + g a) = sumListNat l f + sumListNat l g
  | [] => rfl
  | a :: l => by
    simp only [sumListNat, sumListNat_add f g l]; omega

theorem sumListNat_natSumFin {α : Type} : ∀ {n : Nat} (l : List α) (f : α → Fin n → Nat),
    sumListNat l (fun a => natSumFin (fun i => f a i)) =
    natSumFin (fun i => sumListNat l (fun a => f a i))
  | 0, l, f => by
    simp only [natSumFin]
    exact sumListNat_zero (fun _ _ => rfl)
  | n + 1, l, f => by
    simp only [natSumFin]
    rw [sumListNat_add, sumListNat_natSumFin l (fun a i => f a i.succ)]

theorem sumListNat_swap {α β : Type} (f : α → β → Nat) (l2 : List β) :
    ∀ l1 : List α, sumListNat l1 (fun a => sumListNat l2 (fun b => f a b)) =
      sumListNat l2 (fun b => sumListNat l1 (fun a => f a b))
  | [] => by
    simp only [sumListNat]
    exact (sumListNat_zero (fun _ _ => rfl)).symm
  | a :: l1 => by
    simp only [sumListNat]
    rw [sumListNat_swap f l2 l1, ← sumListNat_add]

theorem sumListNat_append {α : Type} (f : α → Nat) :
    ∀ l1 l2 : List α, sumListNat (l1 ++ l2) f = sumListNat l1 f + sumListNat l2 f
  | [], l2 => by simp [sumListNat]
  | a :: l1, l2 => by
    simp only [List.cons_append, sumListNat, sumListNat_append f l1 l2]; omega

theorem sumListNat_lflatMap {α β : Type} (g : α → List β) (f : β → Nat) :
    ∀ l : List α, sumListNat (lflatMap g l) f = sumListNat l (fun a => sumListNat (g a) f)
  | [] => rfl
  | a :: l => by
    simp only [lflatMap, sumListNat, sumListNat_append, sumListNat_lflatMap g f l]

theorem sumListNat_map {α β : Type} (g : α → β) (f : β → Nat) :
    ∀ l : List α, sumListNat (l.map g) f = sumListNat l (fun a => f (g a))
  | [] => rfl
  | a :: l => by simp only [List.map, sumListNat, sumListNat_map g f l]

theorem sumListNat_const {α : Type} (c : Nat) :
    ∀ l : List α, sumListNat l (fun _ => c) = sumListNat l (fun _ => 1) * c
  | [] => by simp [sumListNat]
  | a :: l => by
    simp only [sumListNat, sumListNat_const c l, Nat.add_mul, Nat.one_mul]

theorem consVec_zero {α : Type} {n : Nat} (a : α) (v : Fin n → α) :
    consVec a v ⟨0, Nat.zero_lt_succ n⟩ = a := rfl

theorem consVec_succ {α : Type} {n : Nat} (a : α) (v : Fin n → α) (i : Fin n) :
    consVec a v i.succ = v i := by
  cases i; rfl

/-- **Power-sum lemma, general form.** If no nonzero combination of at most `P` rows of `H`
    vanishes, then for every weight table `w`, every constant `c0`, every `m` and every function
    `g` of `p` distinct digits with `p + m ≤ P`, the sum over a line `t ↦ H t + c` of
    `g(digits) * (c0 + Σ_ρ w ρ (digit ρ))^m` does not depend on the offset `c`.
    Proof: induction on `m`; one factor of the power is expanded into its `B` digit terms, and
    each term is absorbed into `g` (which then depends on at most one more digit). -/
theorem power_sum_aux {B k P : Nat} (elems : List F)
    (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (H : Fin B → Fin k → F) (hdist : hasDualMinDist H (P + 1))
    (w : Fin B → F → Nat) (c0 : Nat) :
    ∀ (m p : Nat), p + m ≤ P → ∀ (idx : Fin p → Fin B), (∀ a b, idx a = idx b → a = b) →
    ∀ (g : (Fin p → F) → Nat) (c1 c2 : Fin B → F),
      sumListNat (allVecs elems k) (fun t =>
        g (fun a => vecAdd (applyMat H t) c1 (idx a)) *
          (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c1 ρ))) ^ m) =
      sumListNat (allVecs elems k) (fun t =>
        g (fun a => vecAdd (applyMat H t) c2 (idx a)) *
          (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c2 ρ))) ^ m)
  | 0, p, hp, idx, hinj, g, c1, c2 => by
    simp only [Nat.pow_zero, Nat.mul_one]
    exact multimagic_digit_tuple_invariant elems hfull hd H hdist (by omega) idx hinj c1 c2 g
  | m + 1, p, hp, idx, hinj, g, c1, c2 => by
    have e : ∀ (G S X : Nat) (ws : Fin B → Nat), S = natSumFin ws →
        G * (X * (c0 + S)) = c0 * G * X + natSumFin (fun ρ => G * ws ρ * X) := by
      intro G S X ws hS
      have h1 : natSumFin (fun ρ => G * ws ρ * X) = G * S * X := by
        rw [hS, natSumFin_mul_left, natSumFin_mul_right]
      rw [h1, Nat.mul_add, Nat.mul_add]
      have h2 : G * (X * c0) = c0 * G * X := by ac_rfl
      have h3 : G * (X * S) = G * S * X := by ac_rfl
      rw [h2, h3]
    have key : ∀ c : Fin B → F,
        sumListNat (allVecs elems k) (fun t =>
          g (fun a => vecAdd (applyMat H t) c (idx a)) *
            (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c ρ))) ^ (m + 1)) =
        sumListNat (allVecs elems k) (fun t =>
          (c0 * g (fun a => vecAdd (applyMat H t) c (idx a))) *
            (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c ρ))) ^ m) +
        natSumFin (fun ρ => sumListNat (allVecs elems k) (fun t =>
          (g (fun a => vecAdd (applyMat H t) c (idx a)) * w ρ (vecAdd (applyMat H t) c ρ)) *
            (c0 + natSumFin (fun ρ' => w ρ' (vecAdd (applyMat H t) c ρ'))) ^ m)) := by
      intro c
      refine Eq.trans (sumListNat_congr (g := fun t =>
          (c0 * g (fun a => vecAdd (applyMat H t) c (idx a))) *
            (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c ρ))) ^ m +
          natSumFin (fun ρ =>
            (g (fun a => vecAdd (applyMat H t) c (idx a)) * w ρ (vecAdd (applyMat H t) c ρ)) *
              (c0 + natSumFin (fun ρ' => w ρ' (vecAdd (applyMat H t) c ρ'))) ^ m))
        (fun t _ => ?_)) ?_
      · rw [Nat.pow_succ]
        exact e _ _ _ (fun ρ => w ρ (vecAdd (applyMat H t) c ρ)) rfl
      · rw [sumListNat_add, sumListNat_natSumFin]
    rw [key c1, key c2]
    have hX := power_sum_aux elems hfull hd H hdist w c0 m p (by omega) idx hinj
      (fun y => c0 * g y) c1 c2
    have hN : ∀ ρ : Fin B,
        sumListNat (allVecs elems k) (fun t =>
          (g (fun a => vecAdd (applyMat H t) c1 (idx a)) * w ρ (vecAdd (applyMat H t) c1 ρ)) *
            (c0 + natSumFin (fun ρ' => w ρ' (vecAdd (applyMat H t) c1 ρ'))) ^ m) =
        sumListNat (allVecs elems k) (fun t =>
          (g (fun a => vecAdd (applyMat H t) c2 (idx a)) * w ρ (vecAdd (applyMat H t) c2 ρ)) *
            (c0 + natSumFin (fun ρ' => w ρ' (vecAdd (applyMat H t) c2 ρ'))) ^ m) := by
      intro ρ
      by_cases hex : ∃ a0, idx a0 = ρ
      · obtain ⟨a0, rfl⟩ := hex
        exact power_sum_aux elems hfull hd H hdist w c0 m p (by omega) idx hinj
          (fun y => g y * w (idx a0) (y a0)) c1 c2
      · have hne : ∀ a, idx a ≠ ρ := fun a h => hex ⟨a, h⟩
        have hinj' : ∀ a b : Fin (p + 1), consVec ρ idx a = consVec ρ idx b → a = b := by
          intro a b
          rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
          · intro _; rfl
          · intro h
            exact absurd (show idx ⟨b, Nat.lt_of_succ_lt_succ hb⟩ = ρ from h.symm) (hne _)
          · intro h
            exact absurd (show idx ⟨a, Nat.lt_of_succ_lt_succ ha⟩ = ρ from h) (hne _)
          · intro h
            have hab := hinj ⟨a, Nat.lt_of_succ_lt_succ ha⟩ ⟨b, Nat.lt_of_succ_lt_succ hb⟩ h
            have hv : a = b := congrArg Fin.val hab
            subst hv; rfl
        have ih := power_sum_aux elems hfull hd H hdist w c0 m (p + 1) (by omega)
          (consVec ρ idx) hinj'
          (fun y => g (fun a => y a.succ) * w ρ (y ⟨0, Nat.zero_lt_succ p⟩)) c1 c2
        simp only [consVec_succ, consVec_zero] at ih
        exact ih
    rw [hX]
    exact congrArg (fun z => _ + z) (natSumFin_congr hN)

/-- **Power-sum invariance.** Strength `P` (dual minimum distance `≥ P + 1`) of `H` gives: for
    every `k' ≤ P` the sum over a line of `(c0 + Σ_ρ w ρ (digit ρ))^k'` is the same for all offsets. -/
theorem power_sum_invariant {B k P : Nat} (elems : List F)
    (hfull : ∀ x : F, x ∈ elems) (hd : AllDistinct elems)
    (H : Fin B → Fin k → F) (hdist : hasDualMinDist H (P + 1))
    (w : Fin B → F → Nat) (c0 : Nat) (k' : Nat) (hk : k' ≤ P) (c1 c2 : Fin B → F) :
    sumListNat (allVecs elems k) (fun t =>
      (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c1 ρ))) ^ k') =
    sumListNat (allVecs elems k) (fun t =>
      (c0 + natSumFin (fun ρ => w ρ (vecAdd (applyMat H t) c2 ρ))) ^ k') := by
  have h := power_sum_aux elems hfull hd H hdist w c0 k' 0 (by omega)
    (fun a => Fin.elim0 a) (fun a => Fin.elim0 a) (fun _ => 1) c1 c2
  simp only [Nat.one_mul] at h
  exact h

end FField

-- ---- Ranges of natural numbers, base-9 digits, labels ----

/-- `sumRange N f = f 0 + f 1 + ... + f (N-1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {f g : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → f i = g i) →
    sumRange N f = sumRange N g
  | 0, _ => rfl
  | N + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem sumRange_const_one : ∀ N : Nat, sumRange N (fun _ => 1) = N
  | 0 => rfl
  | N + 1 => by simp only [sumRange, sumRange_const_one N]

theorem sumListNat_finList9 (h : Fin 9 → Nat) :
    FField.sumListNat (finList 9) h =
      h ⟨0, by decide⟩ + (h ⟨1, by decide⟩ + (h ⟨2, by decide⟩ + (h ⟨3, by decide⟩ +
      (h ⟨4, by decide⟩ + (h ⟨5, by decide⟩ + (h ⟨6, by decide⟩ + (h ⟨7, by decide⟩ +
      (h ⟨8, by decide⟩ + 0)))))))) := rfl

/-- Splitting a range of length `9 N` by the lowest base-9 digit. -/
theorem sumRange_nine (f : Nat → Nat) : ∀ N : Nat,
    sumRange (9 * N) f =
      FField.sumListNat (finList 9) (fun a => sumRange N (fun L => f (a.val + 9 * L)))
  | 0 => by
    rw [sumListNat_finList9]; rfl
  | N + 1 => by
    have h9 : 9 * (N + 1) = 9 * N + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h9]
    simp only [sumRange]
    rw [sumRange_nine f N, sumListNat_finList9, sumListNat_finList9]
    simp only [Nat.zero_add]
    have e1 : 9 * N + 1 = 1 + 9 * N := by omega
    have e2 : 9 * N + 1 + 1 = 2 + 9 * N := by omega
    have e3 : 9 * N + 1 + 1 + 1 = 3 + 9 * N := by omega
    have e4 : 9 * N + 1 + 1 + 1 + 1 = 4 + 9 * N := by omega
    have e5 : 9 * N + 1 + 1 + 1 + 1 + 1 = 5 + 9 * N := by omega
    have e6 : 9 * N + 1 + 1 + 1 + 1 + 1 + 1 = 6 + 9 * N := by omega
    have e7 : 9 * N + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 7 + 9 * N := by omega
    have e8 : 9 * N + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 + 9 * N := by omega
    rw [e8, e7, e6, e5, e4, e3, e2, e1]
    omega

/-- The number with base-9 digits `d` (digit `ρ` has weight `9^ρ`; a digit of GF(9) is read as
    its code `0..8`). -/
def valueOf {n : Nat} (d : Fin n → F9) : Nat :=
  FField.natSumFin (fun ρ => 9 ^ ρ.val * (d ρ).val)

/-- The label of a cell whose label digits are `d`: `1 + Σ_ρ 9^ρ · d_ρ`. -/
def labelOf {n : Nat} (d : Fin n → F9) : Nat := 1 + valueOf d

theorem valueOf_cons {n : Nat} (a : F9) (v : Fin n → F9) :
    valueOf (FField.consVec a v) = a.val + 9 * valueOf v := by
  simp only [valueOf, FField.natSumFin, FField.consVec_zero, FField.consVec_succ, Fin.val_succ,
    Nat.pow_zero, Nat.one_mul]
  rw [FField.natSumFin_mul_left]
  congr 1
  apply FField.natSumFin_congr
  intro i
  rw [Nat.pow_succ]; ac_rfl

/-- The values of all digit vectors of length `n` are exactly `0 .. 9^n - 1`, each once:
    summing `f (valueOf v)` over all vectors is summing `f` over that range. -/
theorem sum_allVecs_valueOf : ∀ (n : Nat) (f : Nat → Nat),
    FField.sumListNat (FField.allVecs (finList 9) n) (fun v => f (valueOf v)) = sumRange (9 ^ n) f
  | 0, f => by
    simp [FField.allVecs, FField.sumListNat, valueOf, FField.natSumFin, sumRange]
  | n + 1, f => by
    simp only [FField.allVecs]
    rw [FField.sumListNat_lflatMap]
    have hin : ∀ a : F9, FField.sumListNat ((FField.allVecs (finList 9) n).map (FField.consVec a))
          (fun v => f (valueOf v)) = sumRange (9 ^ n) (fun L => f (a.val + 9 * L)) := by
      intro a
      rw [FField.sumListNat_map]
      simp only [valueOf_cons]
      exact sum_allVecs_valueOf n (fun L => f (a.val + 9 * L))
    rw [FField.sumListNat_congr (fun a _ => hin a), Nat.pow_succ, Nat.mul_comm, sumRange_nine]

theorem count_allVecs (n : Nat) :
    FField.sumListNat (FField.allVecs (finList 9) n) (fun _ => 1) = 9 ^ n := by
  have h := sum_allVecs_valueOf n (fun _ => 1)
  rw [sumRange_const_one] at h
  exact h

/-- The base-9 digits of `s`, lowest first (`n` of them). -/
def digitsOf : (n : Nat) → Nat → (Fin n → F9)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, s => FField.consVec ⟨s % 9, Nat.mod_lt s (by decide)⟩ (digitsOf n (s / 9))

/-- Digit `j` of `s` is `(s / 9^j) % 9`. -/
theorem digitsOf_val : ∀ (n : Nat) (s : Nat) (j : Fin n), (digitsOf n s j).val = s / 9 ^ j.val % 9
  | 0, _, j => Fin.elim0 j
  | n + 1, s, ⟨0, _⟩ => by
    simp only [digitsOf, FField.consVec_zero, Nat.pow_zero, Nat.div_one]
  | n + 1, s, ⟨j + 1, hj⟩ => by
    have h := digitsOf_val n (s / 9) ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have hc : digitsOf (n + 1) s ⟨j + 1, hj⟩ = digitsOf n (s / 9) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := rfl
    rw [hc, h, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Summing over all digit vectors of length `n` is summing over `s = 0 .. 9^n - 1` (ordinary
    integers), with `s` replaced by its base-9 digits. -/
theorem sum_allVecs_digits : ∀ (n : Nat) (G : (Fin n → F9) → Nat),
    FField.sumListNat (FField.allVecs (finList 9) n) G = sumRange (9 ^ n) (fun s => G (digitsOf n s))
  | 0, G => by
    simp [FField.allVecs, FField.sumListNat, sumRange, digitsOf]
  | n + 1, G => by
    simp only [FField.allVecs]
    rw [FField.sumListNat_lflatMap]
    have hin : ∀ a : F9, FField.sumListNat ((FField.allVecs (finList 9) n).map (FField.consVec a)) G =
        sumRange (9 ^ n) (fun L => G (digitsOf (n + 1) (a.val + 9 * L))) := by
      intro a
      rw [FField.sumListNat_map, sum_allVecs_digits n (fun v => G (FField.consVec a v))]
      apply sumRange_congr
      intro L _
      have h1 : (a.val + 9 * L) % 9 = a.val := by have := a.isLt; omega
      have h2 : (a.val + 9 * L) / 9 = L := by have := a.isLt; omega
      have h3 : digitsOf (n + 1) (a.val + 9 * L) = FField.consVec a (digitsOf n L) := by
        simp only [digitsOf, h1, h2]
      rw [h3]
    rw [FField.sumListNat_congr (fun a _ => hin a), Nat.pow_succ, Nat.mul_comm,
      sumRange_nine (fun s => G (digitsOf (n + 1) s))]

-- ---- The generic line theorem ----

/-- Sum of `label^k` over the line through the cell with digits `x`: the cells `x + E s`,
    `s` running over all of GF(9)^kk. -/
def lineSum {B kk : Nat} (A : Fin B → Fin B → F9) (E : (Fin kk → F9) → (Fin B → F9))
    (x : Fin B → F9) (k : Nat) : Nat :=
  FField.sumListNat (FField.allVecs (finList 9) kk)
    (fun s => labelOf (FField.applyMat A (FField.vecAdd x (E s))) ^ k)

theorem lineSum_invariant {B kk : Nat} (A : Fin B → Fin B → F9) (H : Fin B → Fin kk → F9)
    (hH : FField.hasDualMinDist H 5) (E : (Fin kk → F9) → (Fin B → F9))
    (hE : ∀ x s, FField.applyMat A (FField.vecAdd x (E s)) =
      FField.vecAdd (FField.applyMat H s) (FField.applyMat A x))
    (k : Nat) (hk : k ≤ 4) (x1 x2 : Fin B → F9) :
    lineSum A E x1 k = lineSum A E x2 k := by
  simp only [lineSum, hE]
  exact FField.power_sum_invariant (finList 9) (fun x => mem_finList x) (allDistinct_finList 9)
    H hH (fun ρ y => 9 ^ ρ.val * y.val) 1 k hk (FField.applyMat A x1) (FField.applyMat A x2)

/-- For an invertible `A`, the sum of any function of the label digits over all cells shifted by
    any fixed cell is the sum of that function over all digit vectors. -/
theorem sum_all_cells {B : Nat} (A : Fin B → Fin B → F9) (hA : FField.rowIndep A)
    (g : (Fin B → F9) → Nat) (c : Fin B → F9) :
    FField.sumListNat (FField.allVecs (finList 9) B)
      (fun y => g (FField.vecAdd (FField.applyMat A y) c)) =
    FField.sumListNat (FField.allVecs (finList 9) B) g := by
  have hk1 := FField.affine_sum_eq_ker_mul (finList 9) (fun x => mem_finList x)
    (allDistinct_finList 9) A hA c (fun _ => 1)
  rw [count_allVecs] at hk1
  have hpos : 0 < 9 ^ B := Nat.pow_pos (by decide)
  have hker : ((FField.allVecs (finList 9) B).filter
      (fun t => decide (FField.applyMat A t = FField.vecZero))).length = 1 := by
    have h2 : 1 * 9 ^ B = ((FField.allVecs (finList 9) B).filter
      (fun t => decide (FField.applyMat A t = FField.vecZero))).length * 9 ^ B := by
      rw [Nat.one_mul]; exact hk1
    exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm
  rw [FField.affine_sum_eq_ker_mul (finList 9) (fun x => mem_finList x)
    (allDistinct_finList 9) A hA c g, hker, Nat.one_mul]

/-- **Every line sum against the total.** With an invertible labelling matrix `A` and strength 4
    along the line direction: `9^B` times the sum of `label^k` over one line equals `9^kk` times
    the sum of `L^k` over all labels `L = 1 .. 9^B` (for `k ≤ 4`). -/
theorem lineSum_total {B kk : Nat} (A : Fin B → Fin B → F9) (hA : FField.rowIndep A)
    (H : Fin B → Fin kk → F9) (hH : FField.hasDualMinDist H 5)
    (E : (Fin kk → F9) → (Fin B → F9))
    (hE : ∀ x s, FField.applyMat A (FField.vecAdd x (E s)) =
      FField.vecAdd (FField.applyMat H s) (FField.applyMat A x))
    (k : Nat) (hk : k ≤ 4) (x : Fin B → F9) :
    9 ^ B * lineSum A E x k = 9 ^ kk * sumRange (9 ^ B) (fun L => (1 + L) ^ k) := by
  -- the sum over all cells y of the line sum through y, computed in two ways
  have hconst : FField.sumListNat (FField.allVecs (finList 9) B) (fun y => lineSum A E y k) =
      9 ^ B * lineSum A E x k := by
    rw [FField.sumListNat_congr (fun y _ => lineSum_invariant A H hH E hE k hk y x),
      FField.sumListNat_const, count_allVecs]
  have hinner : ∀ s : Fin kk → F9,
      FField.sumListNat (FField.allVecs (finList 9) B)
        (fun y => labelOf (FField.applyMat A (FField.vecAdd y (E s))) ^ k) =
      sumRange (9 ^ B) (fun L => (1 + L) ^ k) := by
    intro s
    have h1 : (fun y : Fin B → F9 => labelOf (FField.applyMat A (FField.vecAdd y (E s))) ^ k) =
        (fun y => (fun d => labelOf d ^ k)
          (FField.vecAdd (FField.applyMat A y) (FField.applyMat A (E s)))) := by
      funext y; rw [FField.applyMat_add]
    rw [h1, sum_all_cells A hA (fun d => labelOf d ^ k)]
    exact sum_allVecs_valueOf B (fun L => (1 + L) ^ k)
  have hswap : FField.sumListNat (FField.allVecs (finList 9) B) (fun y => lineSum A E y k) =
      9 ^ kk * sumRange (9 ^ B) (fun L => (1 + L) ^ k) := by
    simp only [lineSum]
    rw [FField.sumListNat_swap]
    rw [FField.sumListNat_congr (fun s _ => hinner s), FField.sumListNat_const, count_allVecs]
  rw [← hconst, hswap]

-- ---- Sums of powers of 1..N in closed form (Faulhaber), by induction ----

theorem faulhaber1 : ∀ N : Nat, 2 * sumRange N (fun L => (1 + L) ^ 1) = N * (N + 1)
  | 0 => rfl
  | N + 1 => by
    have ih := faulhaber1 N
    simp only [sumRange] at ih ⊢
    grind

theorem faulhaber2 : ∀ N : Nat, 6 * sumRange N (fun L => (1 + L) ^ 2) = N * (N + 1) * (2 * N + 1)
  | 0 => rfl
  | N + 1 => by
    have ih := faulhaber2 N
    simp only [sumRange] at ih ⊢
    grind

theorem faulhaber3 : ∀ N : Nat, 4 * sumRange N (fun L => (1 + L) ^ 3) = N * N * ((N + 1) * (N + 1))
  | 0 => rfl
  | N + 1 => by
    have ih := faulhaber3 N
    simp only [sumRange] at ih ⊢
    grind

theorem faulhaber4 : ∀ N : Nat,
    30 * sumRange N (fun L => (1 + L) ^ 4) + N * (N + 1) * (2 * N + 1) =
      N * (N + 1) * (2 * N + 1) * (3 * N * N + 3 * N)
  | 0 => rfl
  | N + 1 => by
    have ih := faulhaber4 N
    simp only [sumRange] at ih ⊢
    grind

/-- Arithmetic that turns "line sum against the total" plus a closed form into the constant. -/
theorem magic_of_total (a b c R LS Mg X Y : Nat) (ha : 0 < a) (hc : 0 < c)
    (h1 : a * LS = b * R) (h2 : c * R + X = Y) (h3 : b * Y = c * (a * Mg) + b * X) : LS = Mg := by
  have e1 : c * (a * LS) = b * (c * R) := by rw [h1]; ac_rfl
  have e2 : b * (c * R) + b * X = b * Y := by rw [← Nat.mul_add, h2]
  have e3 : c * (a * LS) = c * (a * Mg) := by omega
  exact Nat.eq_of_mul_eq_mul_left ha (Nat.eq_of_mul_eq_mul_left hc e3)

theorem magic_of_total0 (a b c R LS Mg Y : Nat) (ha : 0 < a) (hc : 0 < c)
    (h1 : a * LS = b * R) (h2 : c * R = Y) (h3 : b * Y = c * (a * Mg)) : LS = Mg :=
  magic_of_total a b c R LS Mg 0 Y ha hc h1 (by rw [Nat.add_zero]; exact h2)
    (by rw [Nat.mul_zero, Nat.add_zero]; exact h3)

-- ---- Columns of the lifted generator by axis; the line of a direction ----

/-- The column that carries digit `j` of axis `i`: column `i·(r·m) + j`. -/
def colIdx {d r m : Nat} (i : Fin d) (j : Fin (r * m)) : Fin (d * r * m) :=
  ⟨i.val * (r * m) + j.val, by
    have h1 : (i.val + 1) * (r * m) ≤ d * (r * m) := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 := j.isLt
    rw [Nat.mul_assoc]; omega⟩

/-- The axis of a column: `col / (r·m)`. -/
def axisOf {d r m : Nat} (col : Fin (d * r * m)) : Fin d :=
  ⟨col.val / (r * m), Nat.div_lt_of_lt_mul (by
    have h : col.val < d * r * m := col.isLt
    rw [Nat.mul_comm (r * m) d, ← Nat.mul_assoc]; exact h)⟩

/-- The digit position of a column inside its axis: `col % (r·m)`. -/
def digOf {d r m : Nat} (hrm : 0 < r * m) (col : Fin (d * r * m)) : Fin (r * m) :=
  ⟨col.val % (r * m), Nat.mod_lt _ hrm⟩

theorem axisOf_colIdx {d r m : Nat} (i : Fin d) (j : Fin (r * m)) :
    axisOf (colIdx i j) = i := by
  apply Fin.ext
  simp only [axisOf, colIdx]
  have hpos : 0 < r * m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm i.val (r * m), Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem digOf_colIdx {d r m : Nat} (hrm : 0 < r * m) (i : Fin d) (j : Fin (r * m)) :
    digOf hrm (colIdx i j) = j := by
  apply Fin.ext
  simp only [digOf, colIdx]
  rw [Nat.mul_comm i.val (r * m), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem colIdx_eq_pack {d r m : Nat} (hm : 0 < m) (i : Fin d) (j : Fin (r * m)) :
    colIdx i j = packIdx (packIdx i (idxFst hm j)) (idxSnd hm j) := by
  apply Fin.ext
  simp only [colIdx, packIdx, idxFst, idxSnd]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (j.val / m) m, Nat.div_add_mod]

theorem sumFin_axis_split {F : Type} [FField F] {d r m : Nat} (hr : 0 < r) (hm : 0 < m)
    (f : Fin (d * r * m) → F) :
    FField.sumFin f =
      FField.sumFin (fun i : Fin d => FField.sumFin (fun j : Fin (r * m) => f (colIdx i j))) := by
  rw [FField.sumFin_mul_split hm f,
    FField.sumFin_mul_split hr (fun u : Fin (d * r) => FField.sumFin (fun a : Fin m => f (packIdx u a)))]
  refine congrArg FField.sumFin (funext fun i => ?_)
  rw [FField.sumFin_mul_split hm (fun j : Fin (r * m) => f (colIdx i j))]
  refine congrArg FField.sumFin (funext fun c => ?_)
  refine congrArg FField.sumFin (funext fun b => ?_)
  rw [colIdx_eq_pack hm, idxFst_packIdx, idxSnd_packIdx]

theorem flatLift_vdmFull_col {F K : Type} [FField F] [FField K] {d r m : Nat}
    (B : ExtBasis F K m) (pts : Fin (d * r) → K) (betas : Fin d → K)
    (row : Fin (d * r * m)) (i : Fin d) (j : Fin (r * m)) :
    flatLift B (vdmFull pts betas) row (colIdx i j) = flatLift B (vdmBlock pts betas i) row j := by
  rw [colIdx_eq_pack B.hm]
  simp only [flatLift, vdmFull, idxFst_packIdx, idxSnd_packIdx]

/-- The step of a line of direction `v`: digit `j` of axis `i` moves by `v_i · s_j`. -/
def lineShift {F : Type} [FField F] {d r m : Nat} (hrm : 0 < r * m) (v : Fin d → F)
    (s : Fin (r * m) → F) : Fin (d * r * m) → F :=
  fun col => FField.mul (v (axisOf col)) (s (digOf hrm col))

/-- **Line lemma.** Moving a cell by the line step of direction `v` moves its label digits by the
    direction matrix `Σ_i v_i · (lifted axis block i)`. -/
theorem flatLift_line {F K : Type} [FField F] [FField K] {d r m : Nat}
    (B : ExtBasis F K m) (hr : 0 < r) (hrm : 0 < r * m)
    (pts : Fin (d * r) → K) (betas : Fin d → K) (v : Fin d → F)
    (x : Fin (d * r * m) → F) (s : Fin (r * m) → F) :
    FField.applyMat (flatLift B (vdmFull pts betas)) (FField.vecAdd x (lineShift hrm v s)) =
    FField.vecAdd
      (FField.applyMat (fun row col => FField.sumFin (fun i : Fin d =>
        FField.mul (v i) (flatLift B (vdmBlock pts betas i) row col))) s)
      (FField.applyMat (flatLift B (vdmFull pts betas)) x) := by
  rw [FField.applyMat_add]
  funext ρ
  simp only [FField.vecAdd]
  rw [FField.add_comm]
  congr 1
  simp only [FField.applyMat]
  rw [sumFin_axis_split hr B.hm]
  simp only [lineShift, axisOf_colIdx, digOf_colIdx, flatLift_vdmFull_col]
  rw [FField.sumFin_swap]
  refine congrArg FField.sumFin (funext fun j => ?_)
  rw [← FField.sumFin_mul_right]
  refine congrArg FField.sumFin (funext fun i => ?_)
  ac_rfl

-- ============================================================================
-- SECTION 10: The every-direction hypertime-crystal (d = 5, P = 4, GF(9^5) → GL(100, GF(9)))
-- ============================================================================

namespace FField

/-- A square matrix with a right inverse has independent rows: if `C · D = I` and
    `Σ_i v_i C[i][b] = 0` for every column `b`, then `v = 0`. -/
theorem indep_of_right_inverse {F : Type} [FField F] {n : Nat} (C D : Fin n → Fin n → F)
    (hCD : ∀ i j : Fin n, sumFin (fun b => mul (C i b) (D b j)) = if i = j then one else zero)
    (v : Fin n → F) (hv : ∀ b : Fin n, sumFin (fun i => mul (v i) (C i b)) = zero) :
    ∀ j : Fin n, v j = zero := by
  intro j
  have h1 : v j = sumFin (fun i : Fin n => if i = j then v j else zero) := (sumFin_single j (v j)).symm
  have h2 : (fun i : Fin n => if i = j then v j else zero) =
      (fun i : Fin n => sumFin (fun b => mul (mul (v i) (C i b)) (D b j))) := by
    funext i
    have h3 : (fun b : Fin n => mul (mul (v i) (C i b)) (D b j)) =
        (fun b : Fin n => mul (v i) (mul (C i b) (D b j))) := by
      funext b; rw [mul_assoc]
    rw [h3, sumFin_mul_left, hCD i j]
    by_cases hij : i = j
    · subst hij; simp [mul_one]
    · simp [hij, mul_zero]
  rw [h1, h2, sumFin_swap]
  apply sumFin_zero
  intro b
  rw [sumFin_mul_right, hv b, zero_mul]

end FField

/-- `g = y² + z`: a generator of K^× (order 9⁵ − 1 = 59048; the order is a script fact, not used here). -/
def gA : KA :=
  ⟨g243Mk ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
   g243Mk ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩⟩

/-- The 20 points `p_u = g^(u+1)`, `u = 0..19`. -/
def ptsAll : Fin (5 * 4) → KA := fun u => FField.fpow gA (u.val + 1)
/-- All axis scalings are 1. -/
def betasAll : Fin 5 → KA := fun _ => FField.one

/-- The 100 × 100 labelling matrix over GF(9): the flat lift of the 20 × 20 Vandermonde generator
    `A[u][k] = p_u^k` over K = GF(9⁵) (column `4 i + c` belongs to axis `i`).
    Side `n = 9²⁰`, `9¹⁰⁰` cells. -/
def A_all : Fin (5 * 4 * 5) → Fin (5 * 4 * 5) → F9 :=
  flatLift redAll (vdmFull (d := 5) (r := 4) ptsAll betasAll)

/-- The 100 × 20 direction matrix over GF(9) of a direction `v ∈ GF(9)⁵`: the `v`-weighted sum of
    the five lifted axis blocks (columns `20 i .. 20 i + 19` of `A_all` belong to axis `i`). -/
def H_all (v : Fin 5 → F9) : Fin (5 * 4 * 5) → Fin (4 * 5) → F9 :=
  fun row col => FField.sumFin (fun i : Fin 5 =>
    FField.mul (v i) (flatLift redAll (vdmBlock (d := 5) (r := 4) ptsAll betasAll i) row col))

/-- The direction `v` seen in K. -/
def embDirAll (v : Fin 5 → F9) : Fin 5 → KA := fun i => kaEmb (v i)

/-- The scale value `S_v(p_u) = Σ_i v_i · p_u^(4i)` at point `u`. -/
def scaleAll (v : Fin 5 → F9) (u : Fin (5 * 4)) : KA :=
  vdmDirScaleV (d := 5) (r := 4) ptsAll betasAll (embDirAll v) u

theorem H_all_eq_lift (v : Fin 5 → F9) :
    H_all v = flatLift redAll (vdmDirMatV (d := 5) (r := 4) ptsAll betasAll (embDirAll v)) := by
  have key : ∀ (s : F9) (y z : KA) (b : Fin 5),
      redAll.coord b (FField.mul y (FField.mul (redAll.emb s) z)) = FField.mul s (redAll.coord b (FField.mul y z)) := by
    intro s y z b
    rw [← FField.mul_assoc, FField.mul_comm y (redAll.emb s), FField.mul_assoc]
    exact redAll.coord_smul b s (FField.mul y z)
  funext row col
  simp only [H_all, flatLift, vdmDirMatV, embDirAll]
  rw [← FField.sumFin_mul_left, ExtBasis.coord_sumFin redAll]
  congr; funext i
  exact (key _ _ _ _).symm

theorem all_pts_inj : ∀ u v : Fin (5 * 4), ptsAll u = ptsAll v → u = v := by
  have h : allFin2Bool (5 * 4) (fun u v => decide (ptsAll u = ptsAll v → u = v)) = true := by decide +kernel
  exact fun u v => of_decide_eq_true (forall_fin2_of_bool _ h u v)

theorem all_betas_ne_zero : ∀ i : Fin 5, betasAll i ≠ FField.zero := fun _ => FField.one_ne_zero

/-- **Bijectivity**: the rows of `A_all` are linearly independent over GF(9). -/
theorem all_bijective : FField.rowIndep A_all :=
  lift_flat_rowIndep redAll _
    (vdmFull_rowIndep (d := 5) (r := 4) (by decide) ptsAll betasAll all_pts_inj all_betas_ne_zero)

-- ---- The 20 certificates: 1, q, q², q³, q⁴ are GF(9)-independent for q = p_u⁴ ----

/-- `certC u i b`: GF(9)-coordinate `b` of `p_u^(4 i)` (computed from the points). -/
def certC (u : Fin (5 * 4)) (i b : Fin 5) : F9 :=
  redAll.coord b (FField.mul (betasAll i) (FField.fpow (ptsAll u) (i.val * 4)))

/-- The 20 stored inverse matrices `D_u` (5 × 5 over GF(9), codes 0..8), row-major, 25 numbers per point. -/
def certDTable : List Nat :=
  [1, 0, 0, 0, 0, 6, 5, 7, 4, 4, 3, 8, 6, 7, 0, 7, 1, 4, 0, 2, 7, 7, 8, 5, 4,
   1, 0, 0, 0, 0, 4, 6, 7, 6, 3, 6, 0, 3, 6, 4, 4, 4, 5, 6, 8, 5, 5, 0, 4, 3,
   1, 0, 0, 0, 0, 3, 8, 7, 3, 1, 0, 1, 1, 7, 1, 3, 8, 4, 7, 7, 1, 7, 0, 3, 2,
   1, 0, 0, 0, 0, 0, 3, 0, 5, 5, 5, 2, 5, 4, 6, 0, 1, 8, 6, 8, 4, 2, 5, 6, 1,
   1, 0, 0, 0, 0, 0, 7, 6, 3, 6, 3, 4, 5, 8, 6, 5, 5, 2, 4, 6, 6, 4, 7, 0, 5,
   1, 0, 0, 0, 0, 6, 0, 5, 8, 5, 0, 0, 2, 2, 0, 7, 3, 4, 3, 6, 1, 5, 6, 5, 0,
   1, 0, 0, 0, 0, 3, 5, 0, 2, 6, 3, 7, 6, 8, 3, 3, 0, 2, 5, 5, 1, 6, 1, 8, 7,
   1, 0, 0, 0, 0, 3, 7, 2, 6, 0, 8, 5, 3, 4, 2, 8, 6, 0, 0, 3, 5, 7, 0, 5, 5,
   1, 0, 0, 0, 0, 1, 6, 7, 0, 8, 1, 7, 8, 4, 6, 6, 5, 4, 6, 1, 3, 4, 0, 8, 4,
   1, 0, 0, 0, 0, 3, 7, 7, 5, 4, 1, 1, 8, 2, 4, 5, 2, 2, 0, 4, 3, 6, 3, 7, 2,
   1, 0, 0, 0, 0, 4, 5, 1, 8, 0, 2, 8, 8, 7, 6, 3, 5, 7, 8, 5, 1, 8, 0, 8, 6,
   1, 0, 0, 0, 0, 0, 8, 7, 6, 8, 8, 7, 3, 4, 2, 0, 6, 0, 8, 8, 2, 7, 5, 3, 3,
   1, 0, 0, 0, 0, 7, 1, 1, 6, 6, 5, 0, 6, 8, 7, 5, 0, 6, 1, 4, 0, 4, 8, 0, 6,
   1, 0, 0, 0, 0, 1, 4, 1, 2, 6, 6, 2, 4, 6, 0, 5, 5, 0, 4, 3, 2, 8, 3, 3, 4,
   1, 0, 0, 0, 0, 6, 8, 8, 4, 7, 3, 3, 4, 6, 1, 0, 4, 3, 6, 3, 0, 0, 6, 6, 4,
   1, 0, 0, 0, 0, 4, 6, 1, 0, 3, 2, 3, 2, 1, 2, 4, 7, 4, 8, 7, 6, 8, 2, 8, 5,
   1, 0, 0, 0, 0, 4, 1, 1, 2, 5, 8, 8, 6, 5, 7, 1, 2, 2, 4, 8, 8, 6, 3, 6, 6,
   1, 0, 0, 0, 0, 0, 7, 6, 2, 5, 0, 7, 8, 1, 5, 3, 0, 8, 5, 8, 7, 1, 2, 5, 2,
   1, 0, 0, 0, 0, 5, 0, 4, 0, 5, 7, 1, 1, 2, 8, 4, 7, 0, 4, 2, 8, 0, 0, 2, 7,
   1, 0, 0, 0, 0, 3, 3, 2, 4, 5, 1, 5, 5, 3, 2, 5, 5, 6, 2, 0, 3, 5, 3, 0, 7]

def certD (u : Fin (5 * 4)) (b j : Fin 5) : F9 :=
  ⟨certDTable.getD (u.val * 25 + b.val * 5 + j.val) 0 % 9, Nat.mod_lt _ (by decide)⟩

/-- `C_u · D_u = I` for each of the 20 points (20 × 25 entries, by the kernel). -/
theorem cert_check : ∀ (u : Fin (5 * 4)) (i j : Fin 5),
    FField.sumFin (fun b => FField.mul (certC u i b) (certD u b j)) =
      if i = j then FField.one else FField.zero := by
  have h : allFinBool (5 * 4) (fun u => allFin2Bool 5 (fun i j =>
      decide (FField.sumFin (fun b => FField.mul (certC u i b) (certD u b j)) =
        if i = j then FField.one else FField.zero))) = true := by
    decide +kernel
  exact fun u i j => of_decide_eq_true (forall_fin2_of_bool _ (forall_fin_of_bool _ h u) i j)

/-- **Every direction passes.** For every nonzero `v ∈ GF(9)⁵` and every point `u`, the scale
    value `S_v(p_u)` is nonzero. -/
theorem all_scale_ne_zero (v : Fin 5 → F9) (hv : v ≠ fun _ => FField.zero) (u : Fin (5 * 4)) :
    scaleAll v u ≠ FField.zero := by
  intro h0
  apply hv
  have hb : ∀ b : Fin 5, FField.sumFin (fun i => FField.mul (v i) (certC u i b)) = FField.zero := by
    intro b
    have hc := congrArg (redAll.coord b) h0
    simp only [scaleAll, vdmDirScaleV, embDirAll] at hc
    rw [ExtBasis.coord_sumFin redAll, redAll.coord_zero] at hc
    rw [← hc]
    refine congrArg FField.sumFin (funext fun i => ?_)
    exact (redAll.coord_smul b (v i) _).symm
  funext j
  exact FField.indep_of_right_inverse (certC u) (certD u) (cert_check u) v hb j

/-- **Strength 4 in EVERY direction**: for every nonzero `v ∈ GF(9)⁵`, no nonzero combination of
    fewer than 5 rows of `H_all v` vanishes (dual minimum distance ≥ 5 over GF(9)). -/
theorem all_strength4 (v : Fin 5 → F9) (hv : v ≠ fun _ => FField.zero) :
    FField.hasDualMinDist (H_all v) 5 := by
  have hscale : ∀ u : Fin (5 * 4),
      vdmDirScaleV (d := 5) (r := 4) ptsAll betasAll (embDirAll v) u ≠ FField.zero :=
    fun u => all_scale_ne_zero v hv u
  have hmds : ∀ lam : Fin (5 * 4) → KA, FField.hammingWeight lam ≤ 4 →
      (∀ k : Fin 4, FField.sumFin (fun u => FField.mul (lam u)
        (vdmDirMatV (d := 5) (r := 4) ptsAll betasAll (embDirAll v) u k)) = FField.zero) →
      ∀ u, lam u = FField.zero := by
    intro lam hwt hdep
    apply FField.vandermonde_mds ptsAll (vdmDirScaleV (d := 5) (r := 4) ptsAll betasAll (embDirAll v))
      all_pts_inj hscale lam hwt
    intro k
    have e : (fun u : Fin (5 * 4) => FField.mul (lam u)
          (FField.mul (vdmDirScaleV (d := 5) (r := 4) ptsAll betasAll (embDirAll v) u)
            (FField.fpow (ptsAll u) k.val))) =
        (fun u : Fin (5 * 4) => FField.mul (lam u)
          (vdmDirMatV (d := 5) (r := 4) ptsAll betasAll (embDirAll v) u k)) :=
      funext fun u => by rw [vdmDirMatV_eq_scaled]
    rw [e]
    exact hdep k
  have h := lift_flat_hasDualMinDist (P := 4) redAll
    (vdmDirMatV (d := 5) (r := 4) ptsAll betasAll (embDirAll v)) hmds
  rw [H_all_eq_lift]
  exact h

-- ---- Lines, labels, power sums ----

/-- The step of the line of direction `v` with parameter `s ∈ GF(9)²⁰`: digit `j` of coordinate `i`
    (entry `20 i + j` of the cell's 100 digits) moves by `v_i · s_j`. -/
def lineShiftAll (v : Fin 5 → F9) (s : Fin (4 * 5) → F9) : Fin (5 * 4 * 5) → F9 :=
  lineShift (d := 5) (r := 4) (m := 5) (by decide) v s

theorem lineShiftAll_apply (v : Fin 5 → F9) (s : Fin (4 * 5) → F9) (col : Fin (5 * 4 * 5)) :
    lineShiftAll v s col =
      FField.mul (v ⟨col.val / 20, by omega⟩) (s ⟨col.val % 20, by omega⟩) := rfl

/-- The label of the cell with digits `x`: `1 + Σ_ρ 9^ρ · (A_all x)_ρ`. -/
def labelAll (x : Fin (5 * 4 * 5) → F9) : Nat := labelOf (FField.applyMat A_all x)

theorem labelAll_eq (x : Fin (5 * 4 * 5) → F9) :
    labelAll x = 1 + FField.natSumFin (fun ρ : Fin (5 * 4 * 5) => 9 ^ ρ.val * (FField.applyMat A_all x ρ).val) := rfl

/-- The sum of `label^k` over the complete line of direction `v` through the cell `x`
    (all `9²⁰` cells `x + lineShiftAll v s`, `s ∈ GF(9)²⁰`). -/
def lineSumAll (v : Fin 5 → F9) (x : Fin (5 * 4 * 5) → F9) (k : Nat) : Nat :=
  lineSum A_all (lineShiftAll v) x k

theorem lineSumAll_eq (v : Fin 5 → F9) (x : Fin (5 * 4 * 5) → F9) (k : Nat) :
    lineSumAll v x k =
      FField.sumListNat (FField.allVecs (finList 9) (4 * 5))
        (fun s => labelAll (FField.vecAdd x (lineShiftAll v s)) ^ k) := rfl

theorem all_line (v : Fin 5 → F9) (x : Fin (5 * 4 * 5) → F9) (s : Fin (4 * 5) → F9) :
    FField.applyMat A_all (FField.vecAdd x (lineShiftAll v s)) =
      FField.vecAdd (FField.applyMat (H_all v) s) (FField.applyMat A_all x) :=
  flatLift_line redAll (by decide) (by decide) ptsAll betasAll v x s

theorem all_power_sums_invariant (v : Fin 5 → F9) (hv : v ≠ fun _ => FField.zero) (k : Nat) (hk : k ≤ 4)
    (x1 x2 : Fin (5 * 4 * 5) → F9) : lineSumAll v x1 k = lineSumAll v x2 k :=
  lineSum_invariant A_all (H_all v) (all_strength4 v hv) (lineShiftAll v) (all_line v) k hk x1 x2

theorem all_total (v : Fin 5 → F9) (hv : v ≠ fun _ => FField.zero) (k : Nat) (hk : k ≤ 4)
    (x : Fin (5 * 4 * 5) → F9) :
    9 ^ (5 * 4 * 5) * lineSumAll v x k =
      9 ^ (4 * 5) * sumRange (9 ^ (5 * 4 * 5)) (fun L => (1 + L) ^ k) :=
  lineSum_total A_all all_bijective (H_all v) (all_strength4 v hv) (lineShiftAll v) (all_line v) k hk x

/-- The four magic constants (side `n = 9²⁰`, labels `1..N`, `N = 9¹⁰⁰`; power `k`: `(n/N) · Σ_{L=1}^{N} L^k`). -/
def magic1 : Nat := 1614623008999277003757612418256680957351186526013550927509726285888721612846730369323621294570963173588119440050801
def magic2 : Nat := 285910971967376939774054136121903676444599644336360635847336700410237815147829821331508825139836588972289664514139603670991516216313412861617949081018104180834075451379278061773953386977511734255956423529546801
def magic3 : Nat := 56956465295725051121981540813552217550442494589107009055426639665401921994296437316146162695786205906656045538377988302780859568129447733969302264934697255144759789073444648744035105554522847265946004430139067043984498773525612628213063709688270462686703131487978942037379840214360395500724718035009416801
def magic4 : Nat := 12102747151574288866607099174577501338853168417126065148892675956113912982719390353197936014552958928052315748771601990674483384586159879322548589827416302436574324650428322060525925767222154409812916832892245400426175564028843423432049102841005494390514886245042950505556069052783529363709437191180566543859946018133217239772417044638783165244627085997481678527694957920479573310940229165031095986001

/-- The magic constants in closed form. -/
theorem magic_closed_forms :
    2 * magic1 = 9 ^ 20 * (9 ^ 100 + 1) ∧
    6 * magic2 = 9 ^ 20 * (9 ^ 100 + 1) * (2 * 9 ^ 100 + 1) ∧
    4 * magic3 = 9 ^ 20 * 9 ^ 100 * (9 ^ 100 + 1) * (9 ^ 100 + 1) ∧
    30 * magic4 = 9 ^ 20 * (9 ^ 100 + 1) * (2 * 9 ^ 100 + 1) * (3 * 9 ^ 100 * 9 ^ 100 + 3 * 9 ^ 100 - 1) := by
  decide +kernel

/-- Direction `v` is tetramagic: on EVERY line of direction `v` (through every cell `x`) the sums
    of the labels and of their 2nd, 3rd and 4th powers are the four magic constants. -/
def tetramagicAll (v : Fin 5 → F9) : Prop :=
  ∀ x : Fin (5 * 4 * 5) → F9,
    lineSumAll v x 1 = magic1 ∧ lineSumAll v x 2 = magic2 ∧
    lineSumAll v x 3 = magic3 ∧ lineSumAll v x 4 = magic4

theorem all_tetramagic (v : Fin 5 → F9) (hv : v ≠ fun _ => FField.zero) : tetramagicAll v := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact magic_of_total0 (9 ^ (5 * 4 * 5)) (9 ^ (4 * 5)) 2 _ _ _ _ (Nat.pow_pos (by decide)) (by decide)
      (all_total v hv 1 (by decide) x) (faulhaber1 (9 ^ (5 * 4 * 5))) (by decide +kernel)
  · exact magic_of_total0 (9 ^ (5 * 4 * 5)) (9 ^ (4 * 5)) 6 _ _ _ _ (Nat.pow_pos (by decide)) (by decide)
      (all_total v hv 2 (by decide) x) (faulhaber2 (9 ^ (5 * 4 * 5))) (by decide +kernel)
  · exact magic_of_total0 (9 ^ (5 * 4 * 5)) (9 ^ (4 * 5)) 4 _ _ _ _ (Nat.pow_pos (by decide)) (by decide)
      (all_total v hv 3 (by decide) x) (faulhaber3 (9 ^ (5 * 4 * 5))) (by decide +kernel)
  · exact magic_of_total (9 ^ (5 * 4 * 5)) (9 ^ (4 * 5)) 30 _ _ _ _ _ (Nat.pow_pos (by decide)) (by decide)
      (all_total v hv 4 (by decide) x) (faulhaber4 (9 ^ (5 * 4 * 5))) (by decide +kernel)

-- ---- The knot directions, by name ----

def vec5 (a b c d e : F9) : Fin 5 → F9 :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e

/-- The knot fibre (2,3,1,1,1) with its entries read modulo 3: (2,0,1,1,1). In characteristic 3 the
    fibre and its mirror (2,-3,1,1,1) are this same direction. -/
def knotMod3 : Fin 5 → F9 := vec5 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
/-- The knot fibre (2,3,1,1,1) with its entries read as nonary digits: digit 3 is `ζ`: (2,ζ,1,1,1). -/
def knotZ : Fin 5 → F9 := vec5 ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
/-- Its mirror (2,-ζ,1,1,1); `-ζ = 2ζ` has code 6. -/
def knotZMirror : Fin 5 → F9 := vec5 ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩

theorem ne_zero_of_entry (v : Fin 5 → F9) (i : Fin 5) (h : v i ≠ FField.zero) :
    v ≠ fun _ => FField.zero := fun hv => h (congrFun hv i)

theorem knotMod3_ne_zero : knotMod3 ≠ fun _ => FField.zero := ne_zero_of_entry _ ⟨0, by decide⟩ (by decide)
theorem knotZ_ne_zero : knotZ ≠ fun _ => FField.zero := ne_zero_of_entry _ ⟨0, by decide⟩ (by decide)
theorem knotZMirror_ne_zero : knotZMirror ≠ fun _ => FField.zero := ne_zero_of_entry _ ⟨0, by decide⟩ (by decide)

-- ---- Ordinary integer coordinates: the unbroken diagonals of every axis-parallel sub-array ----

/-- The complement digit `8 - d`. -/
def compl9 (d : F9) : F9 := ⟨8 - d.val, by omega⟩

theorem compl9_eq : ∀ d : F9, compl9 d =
    FField.add (⟨8, by decide⟩ : F9) (FField.mul (FField.neg FField.one) d) := by
  have h : allFinBool 9 (fun d => decide (compl9 d =
      FField.add (⟨8, by decide⟩ : F9) (FField.mul (FField.neg FField.one) d))) = true := by decide
  exact fun d => of_decide_eq_true (forall_fin_of_bool _ h d)

/-- The base-9 digits of `9^n - 1 - s` are the complements `8 - d` of the digits of `s`
    (for `s < 9^n`): counting down is digit-wise. -/
theorem digitsOf_compl : ∀ (n s : Nat), s < 9 ^ n →
    digitsOf n (9 ^ n - 1 - s) = fun j => compl9 (digitsOf n s j)
  | 0, _, _ => funext (fun j => Fin.elim0 j)
  | n + 1, s, hs => by
    have hp : 9 ^ (n + 1) = 9 ^ n * 9 := by rw [Nat.pow_succ]
    have h1 : (9 ^ (n + 1) - 1 - s) % 9 = 8 - s % 9 := by omega
    have h2 : (9 ^ (n + 1) - 1 - s) / 9 = 9 ^ n - 1 - s / 9 := by omega
    have h3 : s / 9 < 9 ^ n := by omega
    have ih := digitsOf_compl n (s / 9) h3
    funext j
    rcases j with ⟨_ | j, hj⟩
    · show (⟨(9 ^ (n + 1) - 1 - s) % 9, _⟩ : F9) = compl9 ⟨s % 9, _⟩
      apply Fin.ext
      exact h1
    · show digitsOf n ((9 ^ (n + 1) - 1 - s) / 9) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ =
        compl9 (digitsOf n (s / 9) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
      rw [h2, ih]

/-- How a coordinate moves along an ordinary diagonal: it stays, counts up `s = 0, 1, ..., n-1`,
    or counts down `n-1, ..., 1, 0`. -/
inductive Step where
  | fixed : Step
  | up : Step
  | down : Step
  deriving DecidableEq

def stepDir : Step → F9
  | Step.fixed => FField.zero
  | Step.up => FField.one
  | Step.down => FField.neg FField.one

/-- The 100 digits of the cell with ordinary integer coordinates `x_0..x_4`
    (digit `j` of coordinate `i`, in base 9, lowest first, at entry `20 i + j`). -/
def cellOfCoords (x : Fin 5 → Nat) : Fin (5 * 4 * 5) → F9 :=
  fun col => digitsOf (4 * 5) (x (axisOf col)) (digOf (by decide) col)

/-- The label of the cell with ordinary integer coordinates `x`. -/
def labelCoords (x : Fin 5 → Nat) : Nat := labelAll (cellOfCoords x)

/-- Point number `s` of an ordinary diagonal: coordinate `i` is `x_i` (fixed), `s` (up) or
    `9²⁰ - 1 - s` (down). -/
def diagPoint (pat : Fin 5 → Step) (x : Fin 5 → Nat) (s : Nat) : Fin 5 → Nat :=
  fun i => match pat i with
    | Step.fixed => x i
    | Step.up => s
    | Step.down => 9 ^ (4 * 5) - 1 - s

/-- The sum of `label^k` over the ordinary diagonal: `s` runs over the ordinary integers
    `0, 1, ..., 9²⁰ - 1`. -/
def diagSum (pat : Fin 5 → Step) (x : Fin 5 → Nat) (k : Nat) : Nat :=
  sumRange (9 ^ (4 * 5)) (fun s => labelCoords (diagPoint pat x s) ^ k)

/-- The base cell of an ordinary diagonal, as digits. -/
def diagBase (pat : Fin 5 → Step) (x : Fin 5 → Nat) : Fin (5 * 4 * 5) → F9 :=
  fun col => match pat (axisOf col) with
    | Step.fixed => digitsOf (4 * 5) (x (axisOf col)) (digOf (by decide) col)
    | Step.up => FField.zero
    | Step.down => ⟨8, by decide⟩

/-- **Ordinary integer steps are digit-wise lines.** The cell number `s` of an ordinary diagonal is
    the cell `base + (digits of s) · v` of the digit-wise line of direction `v_i ∈ {0, 1, -1}`. -/
theorem diag_is_line (pat : Fin 5 → Step) (x : Fin 5 → Nat) (s : Nat) (hs : s < 9 ^ (4 * 5)) :
    cellOfCoords (diagPoint pat x s) =
      FField.vecAdd (diagBase pat x) (lineShiftAll (fun i => stepDir (pat i)) (digitsOf (4 * 5) s)) := by
  funext col
  simp only [cellOfCoords, diagPoint, diagBase, FField.vecAdd, lineShiftAll, lineShift]
  cases hpat : pat (axisOf col) with
  | fixed =>
    simp only [stepDir]
    rw [FField.zero_mul, FField.add_zero]
  | up =>
    simp only [stepDir]
    rw [FField.one_mul, FField.zero_add]
  | down =>
    simp only [stepDir]
    rw [digitsOf_compl (4 * 5) s hs]
    exact compl9_eq _

theorem stepDir_ne_zero (pat : Fin 5 → Step) (h : ∃ i, pat i ≠ Step.fixed) :
    (fun i => stepDir (pat i)) ≠ fun _ => FField.zero := by
  obtain ⟨i, hi⟩ := h
  apply ne_zero_of_entry _ i
  cases hp : pat i with
  | fixed => exact absurd hp hi
  | up => simp only [stepDir]; decide
  | down => simp only [stepDir]; decide

/-- An ordinary diagonal sum is a digit-wise line sum. -/
theorem diagSum_eq_lineSum (pat : Fin 5 → Step) (x : Fin 5 → Nat) (k : Nat) :
    diagSum pat x k = lineSumAll (fun i => stepDir (pat i)) (diagBase pat x) k := by
  rw [lineSumAll_eq, sum_allVecs_digits]
  apply sumRange_congr
  intro s hs
  simp only [labelCoords]
  rw [diag_is_line pat x s hs]

/-- **Every unbroken ordinary diagonal is tetramagic.** -/
theorem all_ordinary_diagonals (pat : Fin 5 → Step) (h : ∃ i, pat i ≠ Step.fixed) (x : Fin 5 → Nat) :
    diagSum pat x 1 = magic1 ∧ diagSum pat x 2 = magic2 ∧
    diagSum pat x 3 = magic3 ∧ diagSum pat x 4 = magic4 := by
  simp only [diagSum_eq_lineSum]
  exact all_tetramagic _ (stepDir_ne_zero pat h) _

/-- **Master theorem of the every-direction hypertime-crystal** (side 9²⁰, 9¹⁰⁰ cells).
    (1) The 100 × 100 labelling matrix `A_all` over GF(9) has independent rows.
    (2) Strength 4 (dual minimum distance ≥ 5 over GF(9)) in EVERY nonzero direction `v ∈ GF(9)⁵`.
    (3) For every nonzero `v`, every `k ≤ 4` and any two cells: equal sums of `label^k` over the two
        parallel lines of direction `v`.
    (4) For every nonzero `v`: every line of direction `v` has the four magic sums.
    (5)-(7) The three readings of the knot fibre (2,3,1,1,1), by name.
    (8) Every unbroken diagonal taken with ORDINARY INTEGER steps (each coordinate fixed, counting
        up, or counting down; at least one moving; any fixed coordinates) has the four magic sums.
        With one moving coordinate these are the ordinary axis lines. -/
theorem hypertime_crystal_all_master_theorem :
    FField.rowIndep A_all ∧
    (∀ v : Fin 5 → F9, (v ≠ fun _ => FField.zero) → FField.hasDualMinDist (H_all v) 5) ∧
    (∀ v : Fin 5 → F9, (v ≠ fun _ => FField.zero) →
      ∀ (k : Nat), k ≤ 4 → ∀ x1 x2 : Fin (5 * 4 * 5) → F9, lineSumAll v x1 k = lineSumAll v x2 k) ∧
    (∀ v : Fin 5 → F9, (v ≠ fun _ => FField.zero) → tetramagicAll v) ∧
    tetramagicAll knotMod3 ∧ tetramagicAll knotZ ∧ tetramagicAll knotZMirror ∧
    (∀ (pat : Fin 5 → Step), (∃ i, pat i ≠ Step.fixed) → ∀ x : Fin 5 → Nat,
      diagSum pat x 1 = magic1 ∧ diagSum pat x 2 = magic2 ∧
      diagSum pat x 3 = magic3 ∧ diagSum pat x 4 = magic4) :=
  ⟨all_bijective, all_strength4, all_power_sums_invariant, all_tetramagic,
   all_tetramagic knotMod3 knotMod3_ne_zero,
   all_tetramagic knotZ knotZ_ne_zero,
   all_tetramagic knotZMirror knotZMirror_ne_zero,
   all_ordinary_diagonals⟩

-- ---- The key numbers ----

/-- The element of GF(243) with code `n = c0 + 3 c1 + 9 c2 + 27 c3 + 81 c4`. -/
def g243OfCode (n : Nat) : G243 :=
  g243Mk ⟨n % 3, Nat.mod_lt _ (by decide)⟩ ⟨n / 3 % 3, Nat.mod_lt _ (by decide)⟩
    ⟨n / 9 % 3, Nat.mod_lt _ (by decide)⟩ ⟨n / 27 % 3, Nat.mod_lt _ (by decide)⟩
    ⟨n / 81 % 3, Nat.mod_lt _ (by decide)⟩

/-- The element `re + im·z` of K with code `n = code(re) + 243 · code(im)`. -/
def kaOfCode (n : Nat) : KA := ⟨g243OfCode (n % 243), g243OfCode (n / 243)⟩

/-- The codes of the 20 points. -/
def keyPointsAll : List Nat :=
  [252, 4457, 501, 1594, 26512, 3764, 42143, 41362, 312, 19095, 7558, 6767, 48482, 49294, 19030, 51022, 34328, 11710, 57827, 21922]

def ptsLit : Fin (5 * 4) → KA := fun u => kaOfCode (keyPointsAll.getD u.val 0)

/-- **The 20 points**: `p_u = g^(u+1)` is the element of K with the `u`-th listed code. -/
theorem hypertime_crystal_all_points : ptsAll = ptsLit := by
  have h : allFinBool (5 * 4) (fun u => decide (ptsAll u = ptsLit u)) = true := by decide +kernel
  exact funext (fun u => of_decide_eq_true (forall_fin_of_bool _ h u))

/-- Row `ρ` of a 100 × 100 matrix over GF(9) written as one integer: `Σ_c A[ρ][c] · 9^c`
    (entries as codes 0..8). -/
def rowIntAux (A : Fin (5 * 4 * 5) → Fin (5 * 4 * 5) → F9) (ρ : Fin (5 * 4 * 5)) :
    (k : Nat) → k ≤ 5 * 4 * 5 → Nat
  | 0, _ => 0
  | k + 1, h => rowIntAux A ρ k (Nat.le_of_lt h) + (A ρ ⟨k, h⟩).val * 9 ^ k

def rowIntAll (ρ : Fin (5 * 4 * 5)) : Nat := rowIntAux A_all ρ (5 * 4 * 5) (Nat.le_refl _)

/-- The 100 key numbers: the rows of the labelling matrix as integers (the same list as in the report). -/
def keyRowsAll : List Nat :=
  [265380356334315529452232612130276285475566936324228300707172107661466671767066163712105779919157,
   263731707388355075140537539829407879672016739566747874432171255284831399187037586941484416274422,
   248511523166477777750784257797265354343440309882935735056348896786092438602375235291202140956474,
   111511867128462814285489906171832968244430668138932451451208268341978546113766656577412143154073,
   206899785472145762571012689526996382541960493868849581416616693173293298624226452432316713805486,
   142567890310800510151886965152400898931179712605702786047687006387904082169359722515206728334226,
   220713537120261105515790776158122084316725805667520313026585807172064870510717131952107011361449,
   126939484306310301270660021009414074488014263806939610481639750004452115844152172006606380618653,
   80075872512942371552180083274673164491863621443501574346392278190879915415819745009946716439786,
   189391904002698284568677043234071424510115031371514017407745326719831843052649659183708932934792,
   9138703273093167209365846429792861567568870259104122278110052032735182514231945974062201187597,
   82225842133171935572223581435405344694474569536106392427999088659257173151020501092784615847231,
   208863076169456963809764629834159878578564530552488204448373783885426704486422036753379950762311,
   20753153184208547831771546854628682355560502912878555659358846973975315079105537193112517583765,
   186755883106130307613013660892538089474211025822909373662999154115254142952110368633575203356666,
   9520100446126017577482039624420685737588439641119394114259980083622509887777991000121261384577,
   85667411940307201353703171825356389409303921035760158280090206066678414279037811556989805116863,
   239832706846912239606356487046820086106161186886424041848522148421882513358437167865539996823945,
   33784870588007078805351773507552797762497042046736794061001624814993873152425504135742413939799,
   38472335569055098692581398052064594198074386513898249679303001382785000995322002305078193467238,
   219772595456913377266239398173784448640631858421578550016273430620222222994053998411918989913256,
   118439520515308764603258879972514823748673935827615666281078035003705838994237824292321970526413,
   3558208960835394551315256743957307275406360121330638795383097147525238334154801689154216754671,
   32023880038162979853974666099170601949827220250559358454173390806054704857364185156640937166621,
   22641416147722428603721515401330553895387055898740699502888839714918014996772509606710191843901,
   110298870143494402572991023414594094594617870244006005720500499713400284608367326168713237373306,
   195969313752673348236488466534403328011909162630374344358591002740734825389310603884698838586759,
   169927436146382341362562167468997453748889961108997240606150458851934109519783344102764805137906,
   201479402739087695204370539688844776822683306873128550540804147688719038794700241091320728946922,
   219518234738930351358314680199329626514227959173039751139364681770580073977509271262226132285045,
   569470005660607681919201205559913991930544449475430075408656917979572248199062072922853778473,
   5102740364924308116503081758663147134570780405980548312123280654260325918870212268836764917046,
   45911164886757738260681887807223091458371166737492723758469648165786877575843078352312264001351,
   147613481844653130963916041104021973879828167573808224253229323726659279285337871848519015098448,
   559349312744038478266163332711672675712609609702928604661612854421760948157787903688421656651,
   224346583515458299510008791132348966179961649930849631249942737803047296143763617089351049498320,
   159609913218962441974912048454629302934010476483225627038356609484504361815107033233374142507488,
   108531729192214518048995153355365265500003614193705259498454285329720905515505680102274597187351,
   179696200185203213304605914517548281678311693584468043281720245466667491888344245569782509255874,
   23455919907504813614898216263896534352109652111652789117278635734965693791509838227710167950985,
   31274211059007456221296774820568726656383252801705250259723684260674602906884712742208601571291,
   15880903260495759087809080327880464573663683279577624658941238482771058530924809890038045516545,
   142910133360146424070067895387860946993811159882089404991638185402881018340856891676787795641987,
   223915167559084833266805786617401936716702579698929937732399501671086529781756704883286491360190,
   155727167021621724173173650451402559327667799995112495412873274534414217995760421845066282742904,
   169550576724064180814553113332434069032137129265747287333097319189171259324187857029097295864551,
   197997700433387233775034876384753567513424416361255766714295503330234761558762032406808458833768,
   188182916120469387842092757396390296768001018074414336358085971235461112492607923238717996386165,
   99849855476028534911411184712802501918556591144552707393937448082554139199548832265892842474818,
   101928188144479689709945240001227182863108954604157049739842400635569544545417163821667671469664,
   89800963685499606263126301588594236761837018190631253753508382263471743386242972004497526989512,
   11488155554693770727105606556416916496586313870180946014600313089082720733479748074959734689695,
   103357413432130009169363057711917733528951327472491496036413871031821576142063325028932531847063,
   133505205151491801602496037341091953835267436849735772552000834776706172653047843815462566069735,
   138897466365514036105036980803803505763550717110010534620786342451732898988762788941231040283087,
   34868046985275266223631976762545702032289714186869226920883060478954932271325291766150629277420,
   48103975603615285577311359583081698016977276784590830061300749655299037284455946815290693199635,
   167249820417056316101338493714522588651698681246023242489165629030318826949698287531510622144898,
   177272904694320935791759172976186531596352470192464237622591122941505911207584151296091734940585,
   1637260745485639947861545445055220230855398283508763352198127621257688067426564942840383502735,
   177837750339093306964077203690307298275815454277447603768694962505977687617543747859813582914052,
   6734370631519323241566284456306694398915020826637954026661818306784407595423911820937677817767,
   60604838249227790400518773279345608505240125657226448764553125063359184200048324971226964388412,
   14296532728310703523416562944510999222630535754510547983275296794593943616249385256898295925361,
   128659797172063219062234165889031757470140537558925422055156771705356407078321435591517302983163,
   53560803538543805897349542017391426000431521231381568823896363930230604166993561245848863367931,
   216478223333569870154012586433641012065595480189974791231578579038642809213569046282372778925204,
   89168024763366072504899338281642490032004380976032315818619956245288529905871944800246374027718,
   5818696261095591793650579457734793048243981755534799421382173048643723534106981325156117960124,
   52345778796696545939863546429693332352947141469596269015885565900690933793194731818794373074564,
   195220974836975145348288347598889530539427476990170843580058216324054468112295600080587430242961,
   163529748793771434848251375315372303095463007548864077442277405129405110149016408118324192071833,
   143913709021273561643505932642706370012545354627501717895190770758253349242675981780082272127976,
   232578496647325603246674470517951833067435598176708187829522248961410866060366499412575135309509,
   233697130872467394662002088842780177468263526418272504344610645685073995090298058359891838100934,
   145247692022199424193474633871769761622195871032208775207615039618515632522099843678578921162802,
   244602342001542517738978127864819653962606414893461054358469297209503295158406069512739209455120,
   76333740401184392193814202104645704534995734861872140464916099337370230241306530348919472740764,
   155708209639946161032413285346809686710864784970940644751599825808842674057968695610241082591829,
   73389405823060646292586156789277239253163037651259023555558495819655790464973565942803956593479,
   53196217573973296997808130962913054964796524862396496772777139085362492732043805604891465498838,
   213196952013884056707775905826343666052455791796940585975484205439295279695714659922410763988332,
   59659071962849020229316414774509305503059786004472647150418667421696172787190481015741960090452,
   5636201922086563568953725189347674005696109818931566499575723402996690210053613361277255238639,
   50689828758039903384366220413560133716310285399639085283459025398949788736032747805543595146324,
   90663913737412375133199425732703178571375922672198306662358813857172326730538568780005871488861,
   19259208331649612280245399045825931269472878689421721370473751310570606636563384042026735912363,
   173314879381376561684560005230772375283383611860961287882395799214232328245630913358061137676879,
   231966385302872760010081323835830593922917859422549473872896014032058684508341296516988557038259,
   228314077428736846983866418732459585909823767439789569413757453222604727422219364887230627567873,
   208074598138447124011481102463656957521693374365224178995181208981661536815379140732553882221008,
   13301492412988731917092897106677569123445349629107980349607576778288681603704239506467003885803,
   119713431183699722437011938756729112782012661152695957533822724851659397292616516993483723754645,
   15140358611418580127784342672191163276150068120962692921697893240398941222139470939370395074267,
   136231739138881924044435735503401331175978604596222455166309958467413533594813915265342348811036,
   83637440461435999561849520770828494222767455399697403071694328961611303440096026692915884222100,
   221455011398279357039326182478199579492172017271083426045998903397955059434079674075039758260553,
   134067069408380365320379178993734717743219163836023775330427972137685293903828777288455288501193,
   144201648973953536179634288250352480038652097550297779479664662935205257475716062717773013320683,
   235048505456638921232968504848125906121000035620783621564974513720609651169521384196997479540047]

/-- Row `n` of the lifted matrix (built from the literal points) is the `n`-th key number. -/
def keyOK (n : Nat) : Bool :=
  if h : n < 5 * 4 * 5 then
    decide (rowIntAux (flatLift redAll (vdmFull (d := 5) (r := 4) ptsLit betasAll)) ⟨n, h⟩ (5 * 4 * 5) (Nat.le_refl _) =
      keyRowsAll.getD n 0)
  else true

-- the 100 rows in 10 blocks of 10 (one kernel evaluation per block)
theorem key_chunk_0 : ∀ r : Fin 10, keyOK (0 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (0 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_1 : ∀ r : Fin 10, keyOK (1 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (1 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_2 : ∀ r : Fin 10, keyOK (2 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (2 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_3 : ∀ r : Fin 10, keyOK (3 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (3 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_4 : ∀ r : Fin 10, keyOK (4 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (4 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_5 : ∀ r : Fin 10, keyOK (5 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (5 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_6 : ∀ r : Fin 10, keyOK (6 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (6 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_7 : ∀ r : Fin 10, keyOK (7 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (7 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_8 : ∀ r : Fin 10, keyOK (8 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (8 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_chunk_9 : ∀ r : Fin 10, keyOK (9 * 10 + r.val) = true := by
  have h : allFinBool 10 (fun r => keyOK (9 * 10 + r.val)) = true := by decide +kernel
  exact fun r => forall_fin_of_bool _ h r

theorem key_numbers_lit :
    ∀ ρ : Fin (5 * 4 * 5),
      rowIntAux (flatLift redAll (vdmFull (d := 5) (r := 4) ptsLit betasAll)) ρ (5 * 4 * 5) (Nat.le_refl _) =
        keyRowsAll.getD ρ.val 0 := by
  intro ρ
  have key : ∀ c r : Fin 10, keyOK (c.val * 10 + r.val) = true := by
    intro c r
    rcases c with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c, hc⟩
    · exact key_chunk_0 r
    · exact key_chunk_1 r
    · exact key_chunk_2 r
    · exact key_chunk_3 r
    · exact key_chunk_4 r
    · exact key_chunk_5 r
    · exact key_chunk_6 r
    · exact key_chunk_7 r
    · exact key_chunk_8 r
    · exact key_chunk_9 r
    · omega
  rcases ρ with ⟨n, hn⟩
  have h := key ⟨n / 10, by omega⟩ ⟨n % 10, by omega⟩
  have e : n / 10 * 10 + n % 10 = n := by omega
  simp only [e] at h
  unfold keyOK at h
  split at h
  · exact of_decide_eq_true h
  · exact absurd hn ‹_›

/-- **The key numbers are the matrix**: row `ρ` of `A_all`, read as a base-9 integer, is the
    `ρ`-th key number (all 10,000 entries computed by the kernel). -/
theorem hypertime_crystal_all_key_numbers :
    ∀ ρ : Fin (5 * 4 * 5), rowIntAll ρ = keyRowsAll.getD ρ.val 0 := by
  intro ρ
  have h := key_numbers_lit ρ
  rw [← hypertime_crystal_all_points] at h
  exact h

end HypertimeCrystalAll

-- Kernel axiom audit (allowed: a subset of propext, Classical.choice, Quot.sound)
#print axioms HypertimeCrystalAll.hypertime_crystal_all_master_theorem
#print axioms HypertimeCrystalAll.magic_closed_forms
#print axioms HypertimeCrystalAll.hypertime_crystal_all_points
#print axioms HypertimeCrystalAll.hypertime_crystal_all_key_numbers
