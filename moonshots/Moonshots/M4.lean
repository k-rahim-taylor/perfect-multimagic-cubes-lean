/-
Alice gave each guest a private teaspoon and stirred the two pots in turn.
"How do I undo that?" asked the Hatter. "Unstir the second one first."
The Queen tasted P spoonfuls. Every line tasted alike. "Who switched my tea?"
"Only the spoons," said Alice. "I merely permuted them."
PUNCH LINE: wonderland
Not claimed: Carry-free lines trace every Euclidean chord.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Units.Equiv

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M4

open Finset
noncomputable section
namespace Tea
variable {R A X : Type} {q P : ℕ}

def rank (e : A ≃ Fin q) (z : R → A) : List R → ℕ
  | [] => 0
  | i :: l => (e (z i)).val + q * rank e z l

theorem normal [Fintype R] [Fintype A] (e : A ≃ Fin q) (l : List R)
    (all : ∀ i, i ∈ l) (len : l.length = Fintype.card R) :
    ∃ E : (R → A) ≃ Fin (q ^ l.length), ∀ z, (E z).val = rank e z l := by
  classical
  have small (z : R → A) (w : List R) : rank e z w < q ^ w.length := by
    induction w with
    | nil => simp [rank]
    | cons i w ih =>
      have h := Nat.mul_le_mul_left q ih
      rw [Nat.mul_succ] at h
      rw [List.length_cons, pow_succ', rank]
      have := (e (z i)).isLt
      omega
  let f := fun z => (⟨rank e z l, small z l⟩ : Fin (q ^ l.length))
  suffices Function.Bijective f from ⟨Equiv.ofBijective f this, fun _ => rfl⟩
  apply (Fintype.bijective_iff_injective_and_card f).2
  refine ⟨?_, by simp [len, Fintype.card_congr e]⟩
  intro z y h
  have aux (w : List R) (hw : rank e z w = rank e y w) : ∀ i ∈ w, z i = y i := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [rank] at hw
      have a := (e (z i)).isLt
      have b := (e (y i)).isLt
      have t : rank e z w = rank e y w := by
        rcases lt_trichotomy (rank e z w) (rank e y w) with u|u|u
        · have v := Nat.mul_le_mul_left q u
          rw [Nat.mul_succ] at v
          omega
        · exact u
        · have v := Nat.mul_le_mul_left q u
          rw [Nat.mul_succ] at v
          omega
      rw [t] at hw
      exact List.forall_mem_cons.mpr ⟨e.injective (Fin.ext (Nat.add_right_cancel hw)), ih t⟩
  exact funext fun i => aux l (congrArg Fin.val h) i (all i)

variable [AddCommGroup A] [AddCommGroup X] [Fintype X]

def Strong (p : ℕ) (B : X → R → A) :=
  (∀ x y, B (x + y) = B x + B y) ∧
  ∀ s : Finset R, s.card ≤ p → ∀ z : R → A, ∃ x, ∀ i ∈ s, B x i = z i

theorem wonderland (e : A ≃ Fin q) (l : List R) (c : ℕ)
    (B D : X → R → A) (hb : Strong P B) (hd : Strong P D)
    (a b : R → A) (k : ℕ) (hk : k ≤ P) :
    ∑ x, (c + rank e (a + B x) l)^k = ∑ x, (c + rank e (b + D x) l)^k := by
  classical
  let F := fun z => c + rank e z l
  have aux (n : ℕ) (s : Finset R) (h : s.card + n ≤ P)
      (g : (R → A) → ℕ) (hg : ∀ u v, (∀ i ∈ s, u i = v i) → g u = g v) :
      ∑ x, g (a + B x) * F (a + B x)^n = ∑ x, g (b + D x) * F (b + D x)^n := by
    induction n generalizing s g with
    | zero =>
      simp only [pow_zero, mul_one]
      have shift (M : X → R → A) (hm : Strong P M) (u v : R → A) :
          ∑ x, g (u + M x) = ∑ x, g (v + M x) := by
        obtain ⟨t, ht⟩ := hm.2 s h (u - v)
        apply Fintype.sum_equiv (Equiv.addRight t)
        intro x
        change g _ = g (v + M (x + t))
        rw [hm.1]
        apply hg
        intro i hi
        simp only [Pi.add_apply, ht i hi, Pi.sub_apply]
        abel
      apply mul_left_cancel₀ (Fintype.card_ne_zero (α := X))
      calc
        _ = ∑ y, ∑ x, g (a + D y + B x) := by
          simp_rw [fun y => shift B hb (a + D y) a]
          simp
        _ = _ := by
          rw [sum_comm]
          simp_rw [add_right_comm a (D _) (B _), fun x => shift D hd (a + B x) b]
          simp
    | succ n ih =>
      have step (w : List R) (d : ℕ) :
          ∑ x, (g (a + B x) * F (a + B x)^n) * (d + rank e (a + B x) w) =
          ∑ x, (g (b + D x) * F (b + D x)^n) * (d + rank e (b + D x) w) := by
        induction w generalizing d with
        | nil =>
          simp only [rank, add_zero, ← sum_mul]
          rw [ih s (by omega) g hg]
        | cons i w iw =>
          have t := ih (insert i s) (by have := card_insert_le i s; omega)
            (fun z => g z * (e (z i)).val) (by
              intro u v huv
              rw [hg u v (fun j hj => huv j (mem_insert_of_mem hj)), huv i (mem_insert_self ..)])
          simp only [mul_right_comm (g _) (e _).val _] at t
          specialize iw 0
          simp only [zero_add] at iw
          simp only [rank, ← add_assoc, mul_add, sum_add_distrib, mul_left_comm _ q,
            ← mul_sum, ← sum_mul]
          rw [ih s (by omega) g hg, iw, t]
      simp only [pow_succ, ← mul_assoc]
      exact step l c
  simpa [F] using aux k ∅ (by simpa) (fun _ => 1) (by simp)

variable {K T L : Type} [Field K] [Fintype T]
variable (read : R → T → R) (pos : R → L) (d : R → K)

def stir (y : R → K) (r : R) := ∑ t, y (read r t)

def mix (z : R → K × K) (r : R) : K × K :=
  let u := fun i => (z i).1 + stir read (fun j => (z j).2) i
  (u r, (z r).2 + stir read u r)

theorem reversible : Function.Bijective (mix (K := K) read) := by
  let back := fun (z : R → K × K) (r : R) =>
    let y := fun i => (z i).2 - stir read (fun j => (z j).1) i
    ((z r).1 - stir read y r, y r)
  have left : Function.LeftInverse back (mix read) := by
    intro z
    funext r
    simp [back, mix]
  have right : Function.RightInverse back (mix read) := by
    intro z
    funext r
    simp [back, mix]
  exact ⟨left.injective, right.surjective⟩

theorem linearMix (z w : R → K × K) : mix read (z + w) = mix read z + mix read w := by
  funext r
  simp only [mix, stir, Pi.add_apply, Prod.fst_add, Prod.snd_add, sum_add_distrib,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> abel

def ray (x : (L → K) × (L → K)) (r : R) :=
  (d r * x.1 (pos r), d r * x.2 (pos r))

def Private (p : ℕ) := ∀ s : Finset R, s.card ≤ p → ∀ r : R,
  ∃ t, d (read r t) ≠ 0 ∧ (∀ i ∈ s, pos i ≠ pos (read r t)) ∧
    ∀ i ∈ s, ∀ u, pos (read i u) = pos (read r t) → i = r ∧ u = t

theorem twoPots (h : Private read pos d P) :
    Strong P (fun x => mix read (ray pos d x)) := by
  classical
  constructor
  · intro x y
    rw [← linearMix]
    apply congrArg (mix read)
    funext r
    simp [ray, mul_add, Prod.mk_add_mk]
  intro s hs z
  let V := fun (x : L → K) i => d i * x (pos i)
  have solve (w : R → K) : ∃ x : L → K, (∀ i ∈ s, x (pos i) = 0) ∧
      ∀ i ∈ s, stir read (V x) i = w i := by
    choose t ht using h s hs
    let f := fun r j => if j = pos (read r (t r)) then w r / d (read r (t r)) else 0
    refine ⟨fun j => ∑ r ∈ s, f r j, ?_, ?_⟩
    · exact fun i hi => sum_eq_zero fun r _ => ite_eq_right ((ht r).2.1 i hi)
    intro i hi
    simp only [stir, V, mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem (t i) (mem_univ _)]
      · simp [f, mul_div_cancel₀ _ (ht i).1]
      · intro u _ hu
        simp [f, show pos (read i u) ≠ pos (read i (t i)) from
          fun e => hu ((ht i).2.2 i hi u e).2]
    · intro r _ hr
      apply sum_eq_zero
      intro u _
      simp [f, show pos (read i u) ≠ pos (read r (t r)) from
        fun e => hr ((ht r).2.2 i hi u e).1.symm]
  obtain ⟨y, _, hy⟩ := solve (fun i => (z i).1)
  obtain ⟨x, hx, hx'⟩ := solve
    (fun i => (z i).2 - (V y i + stir read (stir read (V y)) i))
  refine ⟨(x,y), fun i hi => ?_⟩
  change (V x i + stir read (V y) i,
    V y i + stir read (fun j => V x j + stir read (V y) j) i) = z i
  have split : stir read (fun j => V x j + stir read (V y) j) i =
      stir read (V x) i + stir read (stir read (V y)) i := sum_add_distrib
  rw [split, hx' i hi, hy i hi, show V x i = 0 by simp [V, hx i hi], zero_add]
  exact Prod.ext rfl (by dsimp; abel)

variable {I U H : Type} [Field H] [Fintype I] [Fintype U]
abbrev Row (I U H : Type) := I × (I × U) × H

variable (slope : I × (I × U) ↪ H) (point : I × U ↪ H)

def tap (r : Row I U H) (t : I × U) : Row I U H :=
  (t.1, t, r.2.2 + slope (r.1, r.2.1) * point t)

theorem lattice (size : 2 * P < Fintype.card U) (v : I → K) (active : ∃ j, v j ≠ 0) :
    Strong P (fun x => mix (tap slope point) (ray Prod.snd (fun r => v r.1) x)) := by
  classical
  apply twoPots
  intro s hs r
  obtain ⟨j, hj⟩ := active
  let y := fun i u => (tap slope point i (j,u)).2.2
  let bad := fun i => univ.filter fun u => i ≠ r ∧ y i u = y r u
  have bound (i) : (bad i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hne, ea⟩ := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2.2
    let m := fun z : Row I U H => slope (z.1, z.2.1)
    change i.2.2 + m i * point (j,a) = r.2.2 + m r * point (j,a) at ea
    change i.2.2 + m i * point (j,b) = r.2.2 + m r * point (j,b) at eb
    have ne : m i ≠ m r := by
      intro e
      rw [e] at ea
      have f := Prod.mk.inj (slope.injective e)
      exact hne (Prod.ext f.1 (Prod.ext f.2 (add_right_cancel ea)))
    have eq : (m i - m r) * (point (j,a) - point (j,b)) = 0 := by
      rw [mul_sub, sub_mul, sub_mul, sub_eq_zero]
      have h := congrArg₂ (fun x z : H => x - z) ea eb
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h
      rw [← sub_eq_zero]
      convert sub_eq_zero.mpr h using 1
      abel
    exact (Prod.mk.inj (point.injective (sub_eq_zero.mp
      ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))))).2
  let blocked := s.image fun i => i.2.1.2
  have hcard : (blocked ∪ s.biUnion bad).card < (univ : Finset U).card := by
    have h1 : blocked.card ≤ s.card := card_image_le
    have h2 := (card_biUnion_le (s := s) (t := bad)).trans
      (sum_le_sum (fun i _ => bound i))
    simp only [sum_const, smul_eq_mul, mul_one] at h2
    have h3 := card_union_le blocked (s.biUnion bad)
    rw [card_univ]
    omega
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨(j,u), hj, ?_, ?_⟩
  · intro i hi e
    exact hu (mem_union_left _ (mem_image.mpr ⟨i, hi, congrArg (fun p => p.1.2) e⟩))
  intro i hi t e
  have et : t = (j,u) := congrArg Prod.fst e
  subst t
  exact ⟨Classical.byContradiction fun ne => hu (mem_union_right _ (mem_biUnion.mpr
    ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ne, congrArg Prod.snd e⟩⟩)), rfl⟩

variable [Fintype H] [Fintype K] [DecidableEq I] [DecidableEq U] [DecidableEq H]

def line (v : I → K) (a : Row I U H → K × K)
    (x : (((I × U) × H) → K) × (((I × U) × H) → K)) :=
  a + ray Prod.snd (fun r => v r.1) x

omit [Field H] [Fintype I] [Fintype U] [Fintype H] [Fintype K] [DecidableEq I] [DecidableEq U] [DecidableEq H] in
theorem faithful (v : I → K) (hv : ∃ i, v i ≠ 0) (a : Row I U H → K × K) :
    Function.Injective (line v a) := by
  obtain ⟨i, hi⟩ := hv
  intro x y h
  have he := add_left_cancel (show a + _ = a + _ from h)
  have f (j : (I × U) × H) := Prod.mk.inj (congrFun he (i,j))
  exact Prod.ext (funext fun j => mul_left_cancel₀ hi (f j).1)
    (funext fun j => mul_left_cancel₀ hi (f j).2)

include slope point in
theorem festival (size : 2 * P < Fintype.card U) (e : K × K ≃ Fin q)
    (l : List (Row I U H)) (all : ∀ i, i ∈ l) (len : l.length = Fintype.card (Row I U H)) :
    ∃ E : (Row I U H → K × K) ≃ Fin (q ^ l.length),
      (∀ z, (E z).val = rank e (mix (tap slope point) z) l) ∧
      ∀ v w : I → K, (∃ i, v i ≠ 0) → (∃ i, w i ≠ 0) →
      ∀ a b : Row I U H → K × K, ∀ c k : ℕ, k ≤ P →
        ∑ x, (c + (E (line v a x)).val)^k = ∑ x, (c + (E (line w b x)).val)^k := by
  obtain ⟨E, h⟩ := normal e l all len
  let M := mix (K := K) (tap slope point)
  refine ⟨(Equiv.ofBijective M (reversible _)).trans E, fun z => h (M z), ?_⟩
  intro v w hv hw a b c k hk
  simp only [Equiv.trans_apply, Equiv.ofBijective_apply, h, line, M, linearMix]
  exact wonderland e l c _ _ (lattice slope point size v hv) (lattice slope point size w hw)
    _ _ k hk

theorem corners {C : Type} (f : C → ℕ) (hf : Function.Injective f)
    (x y : C) (hne : x ≠ y) : f x ^ 1 ≠ f y ^ 1 := by
  simpa using hf.ne hne

def Axis {C Z : Type} (x y : C → ℕ) (z : C → Z) (l : List C) :=
  l.Nodup ∧ ∃ a : C, (∀ b, b ∈ l ↔ x b = x a ∧ z b = z a) ∨
    (∀ b, b ∈ l ↔ y b = y a ∧ z b = z a)

theorem triangle {C Z : Type} (x y : C → ℕ) (z : C → Z)
    (coords : ∀ i j, x i = x j → y i = y j → z i = z j → i = j)
    (n : ℕ) (hn : 0 < n) (bound : ∀ i, x i + y i ≤ n)
    (a b : C) (ha : x a = n) (hb : y b = n)
    (f : C → ℕ) (hf : Function.Injective f) :
    ¬ ∃ m, ∀ l, Axis x y z l → (l.map (fun i => f i ^ 1)).sum = m := by
  rintro ⟨m, h⟩
  have aa := bound a
  have bb := bound b
  have u := h [a] ⟨by simp, a, Or.inl (by
    intro i
    simp only [List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun e => coords i a e.1 (by have := bound i; omega) e.2⟩)⟩
  have v := h [b] ⟨by simp, b, Or.inr (by
    intro i
    simp only [List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun e => coords i b (by have := bound i; omega) e.1 e.2⟩)⟩
  have ne : a ≠ b := by intro e; subst b; omega
  apply corners f hf a b ne
  simpa only [List.map, List.sum_cons, List.sum_nil, add_zero] using u.trans v.symm

def frame {B : Type} (n : ℕ) (xs : List B) : Option (List B) :=
  if xs.length = n then some xs else none

theorem reject {B : Type} (n : ℕ) (xs : List B) :
    frame n xs = none ↔ xs.length ≠ n := by
  simp [frame]

theorem properPrefix {B : Type} (n : ℕ) (xs ys : List B) (hy : ys ≠ [])
    (h : frame n (xs ++ ys) ≠ none) : frame n xs = none := by
  apply (reject n xs).mpr
  have hlen : (xs ++ ys).length = n := by
    by_contra hne
    exact h ((reject n _).mpr hne)
  have := List.length_pos_of_ne_nil hy
  rw [List.length_append] at hlen
  omega

theorem partitions {C : Type} (f : C → ℕ) (p q : List (List C))
    (cover : p.flatten.Perm q.flatten) (different : p.length ≠ q.length)
    (m : ℕ) (hm : m ≠ 0)
    (hp : ∀ l ∈ p, (l.map f).sum = m) (hq : ∀ l ∈ q, (l.map f).sum = m) : False := by
  have count (s : List (List C)) (h : ∀ l ∈ s, (l.map f).sum = m) :
      (s.flatten.map f).sum = s.length * m := by
    induction s with
    | nil => simp
    | cons l s ih =>
      obtain ⟨hl, hs⟩ := List.forall_mem_cons.mp h
      change ((l ++ s.flatten).map f).sum = s.length.succ * m
      rw [List.map_append, List.sum_append, hl, ih hs, Nat.succ_mul, add_comm]
  have e := (cover.map f).sum_eq
  rw [count p hp, count q hq] at e
  exact different (mul_right_cancel₀ hm e)

end Tea
#print axioms Tea.normal
#print axioms Tea.wonderland
#print axioms Tea.reversible
#print axioms Tea.linearMix
#print axioms Tea.twoPots
#print axioms Tea.lattice
#print axioms Tea.corners
#print axioms Tea.faithful
#print axioms Tea.festival
#print axioms Tea.triangle
#print axioms Tea.reject
#print axioms Tea.properPrefix
#print axioms Tea.partitions

-- [moonshots_unified wrapper] closing lines
end
end Moonshots.M4
