/-
Alice gave each tart a seat. The Hatter read the seating chart backwards
and got the menu. "Same bill," said Alice. "You only shuffled the sums."
The Queen asked for Latin. "Read a whole word, Your Majesty, not one letter!"
PUNCH LINE: series_bijection
Not claimed: existence of a filling for every shape.
-/
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M7

variable {A B L : Type}

def back (xs : List A) (a : A) (eqb : B → B → Bool) (f : A → B) (y : B) : A :=
  (xs.find? (fun x => eqb (f x) y)).getD a

def ExactEq (eqb : B → B → Bool) : Prop := ∀ x y, eqb x y = true ↔ x = y

theorem inverse_ok {xs : List A} {ys : List B} {e : B → B → Bool}
    (a : A) (he : ExactEq e) (dy : ys.Nodup) {f : A → B}
    (p : (xs.map f).Perm ys) :
    (∀ x ∈ xs, back xs a e f (f x) = x) ∧ ((ys.map (back xs a e f)).Perm xs) := by
  have left : ∀ x ∈ xs, back xs a e f (f x) = x := by
    intro x hx
    unfold back
    cases h : xs.find? (fun t => e (f t) (f x)) with
    | none => exact False.elim (List.find?_eq_none.mp h x hx ((he _ _).mpr rfl))
    | some t =>
      exact List.inj_on_of_nodup_map (p.nodup_iff.mpr dy)
        (List.mem_of_find?_eq_some h) hx ((he _ _).mp (List.find?_some (p := fun u => e (f u) (f x)) h))
  refine ⟨left, ?_⟩
  have h := p.symm.map (back xs a e f)
  rw [List.map_map, List.map_congr_left (f := back xs a e f ∘ f) (g := id) left, List.map_id] at h
  exact h

def Table (xs : List A) (ys : List B) (cost : L → A → B → Nat)
    (goal : L → Nat) (f : A → B) : Prop :=
  (xs.map f).Perm ys ∧ ∀ l, (xs.map fun x => cost l x (f x)).sum = goal l

def flipCost (cost : L → A → B → Nat) (l : L) (y : B) (x : A) := cost l x y

theorem transport_table {xs : List A} {ys : List B} {e : B → B → Bool}
    {cost : L → A → B → Nat} {goal : L → Nat} {f : A → B}
    (a : A) (he : ExactEq e) (dy : ys.Nodup) (h : Table xs ys cost goal f) :
    Table ys xs (flipCost cost) goal (back xs a e f) := by
  obtain ⟨left, p⟩ := inverse_ok a he dy h.1
  refine ⟨p, fun l => ?_⟩
  rw [← (h.1.map (fun y => flipCost cost l y (back xs a e f y))).sum_nat,
      List.map_map, ← h.2 l]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, flipCost, left x hx]

theorem series_bijection {xs : List A} {ys : List B} {ea : A → A → Bool}
    {eb : B → B → Bool} (a : A) (b : B) (ha : ExactEq ea) (hb : ExactEq eb)
    (dx : xs.Nodup) (dy : ys.Nodup) (cost : L → A → B → Nat) (goal : L → Nat) :
    (∀ f, Table xs ys cost goal f →
      Table ys xs (flipCost cost) goal (back xs a eb f) ∧
      ∀ x ∈ xs, back ys b ea (back xs a eb f) x = f x) ∧
    (∀ g, Table ys xs (flipCost cost) goal g →
      Table xs ys cost goal (back ys b ea g) ∧
      ∀ y ∈ ys, back xs a eb (back ys b ea g) y = g y) := by
  constructor
  · intro f h
    have k := transport_table a hb dy h
    refine ⟨k, fun x hx => ?_⟩
    have m := h.1.mem_iff.mp (List.mem_map_of_mem (f := f) hx)
    have r := (inverse_ok b ha dx k.1).1 _ m
    rwa [(inverse_ok a hb dy h.1).1 x hx] at r
  · intro g h
    have k := transport_table b ha dx h
    refine ⟨k, fun y hy => ?_⟩
    have m := h.1.mem_iff.mp (List.mem_map_of_mem (f := g) hy)
    have r := (inverse_ok a hb dy k.1).1 _ m
    rwa [(inverse_ok b ha dx h.1).1 y hy] at r

def lineCost (onLine : L → A → Bool) (l : L) (x : A) (n : Nat) :=
  if onLine l x then 2 * n else 0

theorem all_meet_bound {labels : List B} (ds : labels.Nodup)
    (block : List A) (label : A → B)
    (meet : ∀ b ∈ labels, ∃ x ∈ block, label x = b) :
    labels.length ≤ block.length := by
  have h : labels ⊆ block.map label := fun b hb => List.mem_map.mpr (meet b hb)
  simpa only [List.length_map] using ds.length_le_of_subset h

variable {X S I D F : Type}

def Joint (out : X → I → S) : Prop :=
  ∀ y : I → S, ∃! x, ∀ i, out x i = y i

def Latin (syms : List S) (line : L → S → X) (out : X → I → S) : Prop :=
  ∀ l i, (syms.map (fun t => out (line l t) i)).Perm syms

def Covers (line : L → S → X) (out : X → I → S) (read : S → D → F)
    (l : L) (mask : List (I × D)) : Prop :=
  ∀ y : I → S, ∃ t, ∀ j ∈ mask, read (out (line l t) j.1) j.2 = read (y j.1) j.2

def Strength (P : Nat) (line : L → S → X) (out : X → I → S)
    (read : S → D → F) : Prop :=
  ∀ l mask, List.length mask ≤ P → Covers line out read l mask

theorem latin_iff_blocks {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms)
    (line : L → S → X) (out : X → I → S) (read : S → D → F) (digits : List D)
    (sep : ∀ a b, (∀ j ∈ digits, read a j = read b j) → a = b) :
    Latin syms line out ↔ ∀ l i, Covers line out read l (digits.map (Prod.mk i)) := by
  constructor
  · intro h l i y
    obtain ⟨t, _, ht⟩ := List.mem_map.mp ((h l i).mem_iff.mpr (full (y i)))
    refine ⟨t, fun j hj => ?_⟩
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hj
    exact congrArg (fun s => read s d) ht
  · intro h l i
    apply List.Perm.symm
    apply List.Subperm.perm_of_length_le _ (by simp)
    apply List.subperm_of_subset ds
    intro v _
    obtain ⟨t, ht⟩ := h l i (fun _ => v)
    exact List.mem_map.mpr ⟨t, full t, sep _ _ (fun d hd =>
      ht (i,d) (List.mem_map.mpr ⟨d, hd, rfl⟩))⟩

theorem strength_molc {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms)
    {line : L → S → X} {out : X → I → S} {read : S → D → F} (digits : List D)
    (sep : ∀ a b, (∀ j ∈ digits, read a j = read b j) → a = b)
    {P : Nat} (hp : digits.length ≤ P) (bij : Joint out)
    (h : Strength P line out read) : Joint out ∧ Latin syms line out := by
  refine ⟨bij, (latin_iff_blocks ds full line out read digits sep).mpr ?_⟩
  exact fun l i => h l _ (by simpa using hp)

theorem joint_slice {out : X → I → S} (h : Joint out)
    (fixed : I → Bool) (y z : I → S) :
    ∃! x, (∀ i, fixed i = true → out x i = y i) ∧
          (∀ i, fixed i = false → out x i = z i) := by
  obtain ⟨x, hx, ux⟩ := h (fun i => if fixed i then y i else z i)
  refine ⟨x, ⟨fun i hi => by simpa [hi] using hx i,
               fun i hi => by simpa [hi] using hx i⟩, ?_⟩
  intro w hw
  apply ux
  intro i
  cases hi : fixed i
  · exact hw.2 i hi
  · exact hw.1 i hi

abbrev W := Bool × Bool
abbrev Cell := W × W
def bit (w : W) (i : Bool) := if i then w.2 else w.1
def axes (l : Bool × W) (t : W) : Cell := if l.1 then (l.2,t) else (t,l.2)
def words4 : List W := [(false,false),(false,true),(true,false),(true,true)]
def plusW (a b : W) : W := (a.1 ^^ b.1, a.2 ^^ b.2)
def plusC (a b : Cell) : Cell := (plusW a.1 b.1, plusW a.2 b.2)
def mix (s : Cell) (i : Bool) : W :=
  let ((x,y),(u,v)) := s
  if i then (y ^^ u, x ^^ y ^^ u) else (x ^^ u, x ^^ v)
def undo (a b : W) : Cell :=
  let x := b.1 ^^ b.2
  let u := a.1 ^^ x
  ((x,b.1 ^^ u),(u,a.2 ^^ x))

theorem mix_linear (s t : Cell) (i : Bool) :
    mix (plusC s t) i = plusW (mix s i) (mix t i) := by
  rcases s with ⟨⟨x,y⟩,u,v⟩
  rcases t with ⟨⟨a,b⟩,c,d⟩
  cases i <;> simp only [mix, plusC, plusW, Prod.mk.injEq, Bool.false_eq_true,
    ite_false, ite_true] <;> constructor
    <;> simp [Bool.xor_comm, Bool.xor_left_comm]

theorem mix_joint : Joint mix := by
  have left : ∀ s, undo (mix s false) (mix s true) = s := by
    rintro ⟨⟨x,y⟩,u,v⟩
    revert x y u v; decide
  have right : ∀ a b : W, mix (undo a b) false = a ∧ mix (undo a b) true = b := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    revert x y u v; decide
  intro y
  refine ⟨undo (y false) (y true), ?_, ?_⟩
  · intro i
    cases i
    · exact (right _ _).1
    · exact (right _ _).2
  · intro s hs
    simpa only [hs] using (left s).symm

theorem mix_strength : Strength 1 axes mix bit := by
  have one : ∀ l i j b, ∃ t, bit (mix (axes l t) i) j = b := by
    rintro ⟨k,u,v⟩ i j b
    have h : bit (mix (axes (k,u,v) (false,false)) i) j = b ∨
        bit (mix (axes (k,u,v) (true,false)) i) j = b ∨
        bit (mix (axes (k,u,v) (false,true)) i) j = b := by
      revert k u v i j b; decide
    rcases h with h | h | h <;> exact ⟨_,h⟩
  intro l mask hm y
  match mask with
  | [] => exact ⟨(false,false), by simp⟩
  | [(i,j)] =>
    obtain ⟨t, ht⟩ := one l i j (bit (y i) j)
    exact ⟨t, by simpa using ht⟩
  | _ :: _ :: _ => simp at hm

theorem mix_not_latin : ¬ Latin words4 axes mix := by
  intro h
  have m := (h (false,false,false) false).mem_iff.mpr
    (show (false,true) ∈ words4 by decide)
  exact (by decide : (false,true) ∉ words4.map
    (fun t => mix (axes (false,false,false) t) false)) m

theorem strength_bound {P : Nat} {line : L → S → X} {out : X → I → S}
    {read : S → D → F} (h : Strength P line out read)
    (syms : List S) (full : ∀ t, t ∈ syms) (l : L)
    (mask : List (I × D)) (hp : mask.length ≤ P) (targets : List (I → S))
    (nd : (targets.map (fun y => mask.map (fun j => read (y j.1) j.2))).Nodup) :
    targets.length ≤ syms.length := by
  rw [← List.length_map (f := fun y : I → S => mask.map (fun j => read (y j.1) j.2))]
  apply all_meet_bound nd syms (fun t => mask.map
    (fun j => read (out (line l t) j.1) j.2))
  intro b hb
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, ht⟩ := h l mask hp y
  exact ⟨t, full t, List.map_congr_left ht⟩

def axis {J : Type} (dims : List J) (eqJ : J → J → Bool)
    (coord : A → J → Nat) (l : J × A) (x : A) : Bool :=
  dims.all fun j => eqJ j l.1 || coord x j == coord l.2 j

def target (N : Nat) (width : L → Nat) (l : L) := width l * (N + 1)

theorem partition_iff {cells : List A} {nums : List Nat}
    {e : A → A → Bool} (he : ExactEq e) (dc : cells.Nodup)
    (len : nums.length = cells.length) (onLine : L → A → Bool)
    (width : L → Nat) (g : Nat → A) :
    Table nums cells (flipCost (lineCost onLine)) (target nums.length width) g ↔
    (∀ c ∈ cells, ∃! n, n ∈ nums ∧ g n = c) ∧
    ∀ l, (nums.map (fun n => if onLine l (g n) then 2*n else 0)).sum =
      width l * (nums.length + 1) := by
  constructor
  · rintro ⟨p,s⟩
    refine ⟨?_,s⟩
    intro c hc
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (p.mem_iff.mpr hc)
    refine ⟨n, ⟨hn,rfl⟩, ?_⟩
    rintro m ⟨hm, eq⟩
    have left := (inverse_ok 0 he dc p).1
    exact (left m hm).symm.trans (by rw [eq, left n hn])
  · rintro ⟨h,s⟩
    refine ⟨List.Perm.symm (List.Subperm.perm_of_length_le
      (List.subperm_of_subset dc ?_) (by simp [len])), s⟩
    intro c hc
    exact List.mem_map.mpr (h c hc).exists

def checkTable (xs : List A) (ys : List B) (e : B → B → Bool) (ls : List L)
    (cost : L → A → B → Nat) (goal : L → Nat) (f : A → B) : Bool :=
  (xs.length == ys.length) &&
    (ys.all fun y => xs.any fun x => e (f x) y) &&
    (ls.all fun l => (xs.map fun x => cost l x (f x)).sum == goal l)

theorem check_iff (xs : List A) {ys : List B} (dy : ys.Nodup)
    {e : B → B → Bool} (he : ExactEq e) (ls : List L) (hl : ∀ l, l ∈ ls)
    (cost : L → A → B → Nat) (goal : L → Nat) (f : A → B) :
    checkTable xs ys e ls cost goal f = true ↔ Table xs ys cost goal f := by
  unfold ExactEq at he
  simp only [checkTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, he, Table]
  constructor
  · rintro ⟨⟨len, h⟩, s⟩
    exact ⟨((List.subperm_of_subset dy (l₂ := xs.map f)
      (fun y hy => List.mem_map.mpr (h y hy))).perm_of_length_le
      (by simp [len])).symm, fun l => s l (hl l)⟩
  · rintro ⟨p,s⟩
    exact ⟨⟨by simpa using p.length_eq, fun y hy => List.mem_map.mp
      (p.mem_iff.mpr hy)⟩, fun l _ => s l⟩

theorem no_cross {labels : List B} (ds : labels.Nodup) (block : List A)
    (label : A → B) (hn : 1 < block.length)
    (many : block.length * block.length ≤ labels.length) :
    ¬ (∀ b ∈ labels, ∃ x ∈ block, label x = b) := by
  intro h
  have lt := Nat.mul_lt_mul_of_pos_left hn (Nat.lt_trans Nat.zero_lt_one hn)
  rw [Nat.mul_one] at lt
  exact Nat.not_le_of_lt lt (Nat.le_trans many (all_meet_bound ds block label h))

theorem line_parity {cells : List A} {nums : List Nat} {onLine : L → A → Bool}
    {goal : L → Nat} {f : A → Nat}
    (h : Table cells nums (lineCost onLine) goal f) (l : L) :
    ∃ k, goal l = 2 * k := by
  rw [← h.2 l]
  clear h
  induction cells with
  | nil => exact ⟨0,rfl⟩
  | cons c cs ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(if onLine l c then f c else 0) + k, ?_⟩
    rw [List.map_cons, List.sum_cons, hk, Nat.mul_add]
    cases e : onLine l c <;> simp [lineCost,e]

theorem axis_iff {J : Type} {eqJ : J → J → Bool} (he : ExactEq eqJ)
    (dims : List J) (coord : A → J → Nat) (d : J) (p x : A) :
    axis dims eqJ coord (d,p) x = true ↔
    ∀ j ∈ dims, j = d ∨ coord x j = coord p j := by
  unfold ExactEq at he
  simp only [axis, List.all_eq_true, Bool.or_eq_true, he, beq_iff_eq]

theorem kernel_iff {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms)
    (line : L → S → X) (out : X → I → S) (zero : S) (sub : S → S → S)
    (sz : ∀ x, sub x zero = x) (eq : ∀ x y, sub x y = zero ↔ x = y)
    (H : L → I → S → S)
    (aff : ∀ l i x y, sub (out (line l x) i) (out (line l y) i) = H l i (sub x y)) :
    Latin syms line out ↔ ∀ l i x, H l i x = zero → x = zero := by
  constructor
  · intro h l i x hx
    apply List.inj_on_of_nodup_map ((h l i).nodup_iff.mpr ds) (full x) (full zero)
    apply (eq _ _).mp
    rw [aff, sz, hx]
  · intro h l i
    apply List.Subperm.perm_of_length_le _ (by simp)
    apply List.subperm_of_subset _ (fun t _ => full t)
    apply List.Nodup.map_on _ ds
    intro x _ y _ e
    apply (eq x y).mp
    apply h l i
    rw [← aff]
    exact (eq _ _).mpr e

theorem mix_uniform (l : Bool × W) (i j b : Bool) :
    (words4.filter (fun t => bit (mix (axes l t) i) j == b)).length = 2 := by
  rcases l with ⟨k,u,v⟩
  revert k u v i j b
  decide
#print axioms inverse_ok
#print axioms transport_table
#print axioms series_bijection
#print axioms all_meet_bound
#print axioms latin_iff_blocks
#print axioms strength_molc
#print axioms joint_slice
#print axioms mix_linear
#print axioms mix_joint
#print axioms mix_strength
#print axioms mix_not_latin
#print axioms strength_bound
#print axioms partition_iff
#print axioms check_iff
#print axioms no_cross
#print axioms line_parity
#print axioms axis_iff
#print axioms kernel_iff
#print axioms mix_uniform

-- [moonshots_unified wrapper] closing lines
end Moonshots.M7
