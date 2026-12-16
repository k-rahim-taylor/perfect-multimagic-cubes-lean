/-
Alice asked for equal shares of the powered tarts. The Hatter dealt each tray
in a different order. "The lower powers already agree," he said, "and the
highest visits every seat once." "So the secret is changing places!"
PUNCH LINE: fractal_magic
Not claimed: The address lines are straight lines in Euclidean space.
-/
import Std

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M2
open List

abbrev Rule := Nat → Nat → Nat
def digits := List.range
def columns (q : Nat) (r : Rule) : Prop :=
  ∀ b, b < q → ((digits q).map (fun a => r a b)).Perm (digits q)
def rows (q : Nat) (r : Rule) : Prop :=
  ∀ a, a < q → ((digits q).map (r a)).Perm (digits q)

inductive Good (q : Nat) : List Rule → Nat → Prop
  | base : Good q [] 0
  | keep {r t p} : columns q r → Good q t p → Good q (r :: t) p
  | lift {r t p} : columns q r → rows q r → Good q t p → Good q (r :: t) (p+1)

def line (q : Nat) : List Rule → Nat → List Nat
  | [], a => [1+a]
  | r :: t, a => (digits q).flatMap fun b =>
      (line q t (r a b)).map (fun x => b * q^(t.length+1) + x)

def total (l : List Nat) (f : Nat → Nat) := (l.map f).sum
def moment (l : List Nat) (k : Nat) := total l (fun x => x^k)

variable {q p : Nat} {t : List Rule} {r : Rule}

theorem bindPerm (l : List Nat) (f g : Nat → List Nat)
    (h : ∀ i, i ∈ l → (f i).Perm (g i)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact (h a (by simp)).append (ih (fun i hi => h i (by simp [hi])))

theorem distribute (l : List Nat) (f g : Nat → List Nat) :
    (l.flatMap (fun i => f i ++ g i)).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [flatMap_cons, append_assoc]
    apply Perm.append_left
    refine ih.append_left _ |>.trans ?_
    rw [← append_assoc, ← append_assoc]
    exact perm_append_comm.append_right _

theorem transposePerm (u v : List Nat) (f : Nat → Nat → List Nat) :
    (u.flatMap (fun i => v.flatMap (f i))).Perm
      (v.flatMap (fun j => u.flatMap (fun i => f i j))) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [flatMap_cons]
    exact (ih.append_left _).trans (distribute v (f a)
      (fun j => u.flatMap (fun i => f i j))).symm

theorem blocks (n m : Nat) :
    ((digits n).flatMap fun b => (range' 1 m).map (fun x => b*m+x)) =
      range' 1 (m*n) := by
  unfold digits
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton, ih, map_add_range',
      Nat.mul_succ, Nat.mul_comm n m, Nat.add_comm (m*n) 1]
    simp

theorem extend_cover (hc : columns q r)
    (ih : ((digits q).flatMap (line q t)).Perm (range' 1 (q^(t.length+1)))) :
    ((digits q).flatMap (line q (r::t))).Perm (range' 1 (q^((r::t).length+1))) := by
  let m := q^(t.length+1)
  rw [length_cons, Nat.pow_succ q (t.length+1), ← blocks]
  refine (transposePerm (digits q) (digits q) (fun i j =>
    (line q t (r i j)).map (fun x => j*m+x))).trans ?_
  apply bindPerm
  intro j hj
  have h := ((hc j (mem_range.mp hj)).flatMap_right (line q t)).trans ih
  rw [flatMap_map] at h
  simpa only [map_flatMap] using h.map (fun x => j*m+x)

theorem cover (h : Good q t p) :
    ((digits q).flatMap (line q t)).Perm (range' 1 (q^(t.length+1))) := by
  induction h with
  | base =>
    simp only [length_nil, Nat.zero_add, Nat.pow_one, range'_eq_map_range, digits]
    generalize range q = l
    induction l with
    | nil => exact .nil
    | cons a l ih => exact ih.cons (1+a)
  | keep hc _ ih | lift hc _ _ ih => exact extend_cover hc ih

theorem tot_perm {l s : List Nat} (h : l.Perm s) (f : Nat → Nat) :
    total l f = total s f := by
  unfold total
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem tot_bind (l : List Nat) (f : Nat → List Nat) (g : Nat → Nat) :
    total (l.flatMap f) g = total l (fun i => total (f i) g) := by
  unfold total
  induction l <;> simp_all

theorem tot_map (l : List Nat) (f g : Nat → Nat) :
    total (l.map f) g = total l (fun x => g (f x)) := by simp [total, Function.comp_def]

theorem tot_congr {l : List Nat} {f g : Nat → Nat} (h : ∀ x, x ∈ l → f x = g x) :
    total l f = total l g := by rw [total, total, map_congr_left h]

theorem tot_const (l : List Nat) (c : Nat) : total l (fun _ => c) = l.length*c := by
  unfold total
  induction l <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem linear (l : List Nat) (f g : Nat → Nat) (c : Nat) :
    total l (fun x => c*f x + g x) = c*total l f + total l g := by
  unfold total
  induction l with
  | nil => simp
  | cons a l ih => simp only [map_cons, sum_cons, ih, Nat.mul_add]; omega

def mix (l : List Nat) (c j k : Nat) :=
  total l (fun x => x^j * (c+x)^k)

theorem splitMix (l : List Nat) (c j k : Nat) :
    mix l c j (k+1) = c * mix l c j k + mix l c (j+1) k := by
  unfold mix
  rw [← linear]
  apply tot_congr
  intro x _
  simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem shift (l s : List Nat) (c j k : Nat)
    (h : ∀ i, i < j+k → moment l i = moment s i) :
    mix l c j k + moment s (j+k) = mix s c j k + moment l (j+k) := by
  induction k generalizing j with
  | zero => simp [mix, moment, Nat.add_comm]
  | succ k ih =>
    have a := ih j (fun i hi => h i (by omega))
    have b := ih (j+1) (fun i hi => h i (by omega))
    rw [h _ (show j+k < j+k.succ by omega)] at a
    rw [show j+1+k = j+k.succ by omega] at b
    rw [splitMix, splitMix, Nat.add_right_cancel a, Nat.add_assoc, Nat.add_assoc, b]

theorem tot_add (l : List Nat) (f g : Nat → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  simpa using linear l f g 1

def EqualAt (q : Nat) (t : List Rule) (k : Nat) : Prop :=
  ∀ a b, a < q → b < q → moment (line q t a) k = moment (line q t b) k

theorem step_equal (hc : columns q r) (k : Nat)
    (low : ∀ i, i < k → EqualAt q t i) (top : rows q r ∨ EqualAt q t k) :
    EqualAt q (r::t) k := by
  intro a b ha hb
  let u := fun i j => line q t (r i j)
  let f := fun i j => moment (u i j) k
  have bound : ∀ i j, i < q → j ∈ digits q → r i j < q := by
    intro i j hi hj
    apply mem_range.mp
    exact (hc j (mem_range.mp hj)).mem_iff.mp (mem_map.mpr ⟨i, mem_range.mpr hi, rfl⟩)
  have same : total (digits q) (f a) = total (digits q) (f b) := by
    cases top with
    | inl hr =>
      simpa only [tot_map, f, u] using
        tot_perm ((hr a ha).trans (hr b hb).symm) (fun i => moment (line q t i) k)
    | inr he =>
      exact tot_congr (fun j hj => he _ _ (bound a j ha hj) (bound b j hb hj))
  apply Nat.add_right_cancel (m := total (digits q) (f b))
  rw [same.symm] -- use opposite top terms
  conv => lhs; rhs; rw [same]
  unfold moment
  rw [line, line, tot_bind, tot_bind, ← tot_add, ← tot_add]
  apply tot_congr
  intro j hj
  simpa only [tot_map, mix, Nat.pow_zero, Nat.one_mul, Nat.zero_add, f, moment] using
    shift (u a j) (u b j) (j*q^(t.length+1)) 0 k
      (fun i hi => low i (by omega) _ _ (bound a j ha hj) (bound b j hb hj))

theorem balance (h : Good q t p) (k : Nat) (hk : k ≤ p) : EqualAt q t k := by
  induction h generalizing k with
  | base =>
    have : k = 0 := by omega
    intro a b _ _
    simp [this, line, moment, total]
  | keep hc _ ih =>
    exact step_equal hc k (fun i hi => ih i (by omega)) (.inr (ih k hk))
  | lift hc hr _ ih =>
    exact step_equal hc k (fun i hi => ih i (by omega)) (.inl hr)

def Perfect (q : Nat) (t : List Rule) (p : Nat) : Prop :=
  ((digits q).flatMap (line q t)).Perm (range' 1 (q^(t.length+1))) ∧
  ∀ a, a < q → ∀ k, k ≤ p →
    q * moment (line q t a) k = moment (range' 1 (q^(t.length+1))) k

theorem fractal_magic (h : Good q t p) : Perfect q t p := by
  refine ⟨cover h, ?_⟩
  intro a ha k hk
  unfold moment
  rw [← tot_perm (cover h), tot_bind]
  change _ = total (digits q) (fun b => moment (line q t b) k)
  rw [tot_congr (l := digits q) (g := fun _ => moment (line q t a) k)
    (fun b hb => balance h k hk b a (mem_range.mp hb) ha), tot_const]
  simp [digits, moment]

def rotateDigit (q : Nat) : Rule := fun a b =>
  if a+b < q then a+b else a+b-q

theorem cycle_perm (q a : Nat) (ha : a < q) :
    ((digits q).map (rotateDigit q a)).Perm (digits q) := by
  unfold digits
  conv => lhs; arg 2; rw [show q = (q-a)+a by omega, range_add]
  rw [map_append, map_map]
  have l : (range (q-a)).map (rotateDigit q a) = (range (q-a)).map (a+·) := by
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [rotateDigit, show a+i < q by omega]
  have s : (range a).map (rotateDigit q a ∘ (q-a+·)) = range a := by
    refine (map_congr_left (g := id) ?_).trans (map_id _)
    intro i hi
    simp only [Function.comp_apply, rotateDigit, id]
    split <;> omega
  rw [l, s]
  refine perm_append_comm.trans ?_
  rw [← range_add, show a+(q-a) = q by omega]

def schedule (q n : Nat) := replicate n (rotateDigit q)

theorem canonical (q n : Nat) : Perfect q (schedule q n) n := by
  apply fractal_magic
  induction n with
  | zero => exact .base
  | succ n ih =>
    unfold schedule
    rw [replicate_succ]
    refine .lift ?_ (cycle_perm q) ih
    intro b hb
    rw [show (fun a => rotateDigit q a b) = rotateDigit q b by
      funext a; simp [rotateDigit, Nat.add_comm a b]]
    exact cycle_perm q b hb

def vectorAdd (b : Nat) : Nat → Rule
  | 0 => fun _ _ => 0
  | d+1 => fun a x =>
      vectorAdd b d (a/b) (x/b) * b + rotateDigit b (a%b) (x%b)

theorem grid (n b : Nat) :
    (digits n).flatMap (fun i => (digits b).map (fun j => i*b+j)) = digits (n*b) := by
  unfold digits
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton, ih, Nat.succ_mul, range_add]

theorem vector_rows (b d : Nat) (hb : 0 < b) : rows (b^d) (vectorAdd b d) := by
  induction d with
  | zero =>
    intro a _
    exact Perm.refl [0]
  | succ d ih =>
    intro a ha
    rw [Nat.pow_succ] at ha ⊢
    have h := ih (a/b) ((Nat.div_lt_iff_lt_mul hb).mpr ha)
    rw [← grid, map_flatMap]
    let g := fun i => (digits b).map (fun j => i*b+j)
    refine Perm.trans ?_ (h.flatMap_right g)
    rw [flatMap_map]
    apply bindPerm
    intro i _
    have e := (cycle_perm b (a%b) (Nat.mod_lt a hb)).map
      (fun j => vectorAdd b d (a/b) i * b + j)
    refine Perm.trans ?_ e
    rw [map_map, map_map]
    apply Perm.of_eq
    apply map_congr_left
    intro j hj
    have hj' := mem_range.mp hj
    simp only [Function.comp_apply, vectorAdd, Nat.mul_comm i b, Nat.mul_add_div hb,
      Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']

theorem vector_comm (b d a x : Nat) : vectorAdd b d a x = vectorAdd b d x a := by
  induction d generalizing a x with
  | zero => rfl
  | succ d ih =>
    simp only [vectorAdd, ih (a/b) (x/b), rotateDigit, Nat.add_comm (a%b) (x%b)]

def directions (b d : Nat) : List Bool → List Rule
  | [] => []
  | bit::s => (if bit then vectorAdd b d else fun a _ => a) :: directions b d s

theorem vector_magic (b d : Nat) (hb : 0 < b) (s : List Bool) :
    Perfect (b^d) (directions b d s) (s.count true) := by
  apply fractal_magic
  induction s with
  | nil => exact .base
  | cons bit s ih =>
    cases bit with
    | false =>
      simp only [directions, Bool.false_eq_true, ↓reduceIte, count_cons]
      refine .keep ?_ ih
      intro x _
      simp
    | true =>
      simp only [directions, ↓reduceIte, count_cons, beq_self_eq_true]
      refine .lift ?_ (vector_rows b d hb) ih
      intro x hx
      rw [show (fun a => vectorAdd b d a x) = vectorAdd b d x by
        funext a; exact vector_comm b d a x]
      exact vector_rows b d hb x hx

def run (b d : Nat) (s : List Bool) (a : Nat) : Option (List Nat) :=
  if 2 ≤ b ∧ 0 < d ∧ a < b^d then
    some (line (b^d) (directions b d s) a)
  else none

theorem rejection (b d : Nat) (s : List Bool) (a : Nat) :
    run b d s a = none ↔ b < 2 ∨ d = 0 ∨ b^d ≤ a := by
  unfold run
  split <;> simp_all <;> omega

def Family (b d : Nat) : Prop :=
  ∀ s, Perfect (b^d) (directions b d s) (s.count true)

theorem simplex (D : Nat) : Family (D+1) 1 := vector_magic _ _ (by omega)
theorem pentachoron : Family 5 1 := simplex 4
theorem carpet : Family 2 3 := vector_magic _ _ (by decide)
theorem vicsek : Family 5 1 := pentachoron
theorem dust (D : Nat) : Family 2 D := vector_magic _ _ (by decide)
theorem menger (b d : Nat) (hb : 0 < b) : Family b d := vector_magic b d hb

theorem line_size (q : Nat) (t : List Rule) (a : Nat) :
    (line q t a).length = q^t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons r t ih =>
    rw [line, length_cons, Nat.pow_succ, Nat.mul_comm (q^t.length) q]
    simpa only [length_flatMap, length_map, ih, total, digits, length_range] using
      tot_const (digits q) (q^t.length)

theorem run_sound (b d : Nat) (s : List Bool) (a : Nat) (l : List Nat)
    (h : run b d s a = some l) :
    l.length = (b^d)^s.length ∧ ∀ k, k ≤ s.count true →
      b^d * moment l k = moment (range' 1 ((b^d)^(s.length+1))) k := by
  unfold run at h
  split at h
  · next ok =>
      have len : (directions b d s).length = s.length := by
        clear h
        induction s <;> simp_all only [directions, length_cons, length_nil]
      cases h
      refine ⟨by rw [line_size, len], ?_⟩
      simpa only [len] using (vector_magic b d (by omega) s).2 a ok.2.2
  · contradiction

def factor4 (n : Nat) := 6*n^3 + 15*n^2 + 10*n

theorem fourth (n : Nat) :
    30 * moment (range' 1 n) 4 + n = n * (n * factor4 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range'_1_concat]
    have h : moment (range' 1 n ++ [1+n]) 4 =
        moment (range' 1 n) 4 + (1+n)^4 := by simp [moment, total]
    rw [h]
    unfold factor4 at *
    grind

theorem edge_obstruction (n m z : Nat) (hn : 0 < n) (hd : 5 ∣ n)
    (h : n*z = m * moment (range' 1 n) 4) : 5 ∣ m := by
  have e : 30*z + m = m * (n * factor4 n) := by
    apply Nat.mul_left_cancel hn
    have := congrArg (m * ·) (fourth n)
    grind
  obtain ⟨t, ht⟩ := hd
  have e' : 30*z + m = 5 * (m * (t * factor4 n)) := by rw [e]; grind
  omega

theorem pentachoron_edge (L k z : Nat) :
    5^(L+1)*z ≠ 2^k * moment (range' 1 (5^(L+1))) 4 := by
  intro h
  have h₂ : 2^k % 5 ≠ 0 := by
    clear h
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; omega
  exact h₂ (Nat.mod_eq_zero_of_dvd
    (edge_obstruction _ _ _ (Nat.pow_pos (by decide)) ⟨5^L, Nat.pow_succ'⟩ h))

#print axioms fractal_magic
#print axioms canonical
#print axioms vector_magic
#print axioms simplex
#print axioms pentachoron
#print axioms carpet
#print axioms vicsek
#print axioms dust
#print axioms menger
#print axioms line_size
#print axioms run_sound
#print axioms rejection
#print axioms edge_obstruction
#print axioms pentachoron_edge

-- [moonshots_unified wrapper] closing lines
end Moonshots.M2
