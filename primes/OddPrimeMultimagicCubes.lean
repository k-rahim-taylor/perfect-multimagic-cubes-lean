/-
The proof, as a joke (Alice in Wonderland metaphorologicalaughter; Contrary Rigor, rule 6)

The Queen of Hearts had a cube with p^m cells on every side, p a prime of at least seventeen, and she demanded that every row,
every column, every pillar, every diagonal of every square slice and all four great diagonals (3n^2 + 6n + 4 lines in all)
give the same total, and the same total of squares, of cubes, and so on up to the P-th powers.
"Write each cell's address in base p," said the Hatter, "and stir the digits with my matrix. Each of its rows is a point of the
moment curve (1, t, t^2, ..., t^(m-1)) times one of three weights: (1,3,9), (9,1,3) or (3,9,1)."
"But walking a line backwards spoils the digits," said Alice.
"Not at all," said the Queen. "Counting down from p^m - 1 just turns every digit d into p - 1 - d. Nobody ever borrows."
"And which way do you walk?" asked the Caterpillar.
"Each step goes -1, 0 or +1 along each axis," said Alice, "so every digit of the answer moves by (d1 + 3 d2 + 9 d3) times a
point of the curve. And d1 + 3 d2 + 9 d3 is a balanced-ternary numeral with a digit that is not zero, so it is never zero;
and it is at most 13, smaller than seventeen, so the prime cannot swallow it either."
"Then Vandermonde shuffles the deck," said the Dormouse, waking up. "Any m points of the moment curve are independent, so on
every line any m digits of the answer run through all their values equally often."
"And digits that are shuffled that fairly," said Alice, "give equal sums of k-th powers for every k up to m. So every line
agrees, all the way up to P."
The Queen worked out the matrix's determinant, 676, which is 4 times 169 and no multiple of any prime from seventeen upwards,
so every number from 1 to n^3 turned up exactly once.
"What a perfectly ridiculous cube," she said.
"Precisely," said Alice. PUNCH LINE: perfectCube (and primeOrder; infiniteOrders for a garden that never ends).

Plainly: for every prime p >= 17 and every m with 1 <= m and 3m <= p, this file proves that the cube of order n = p^m defined
here is a bijection onto 1..n^3, and that for every P <= m all 3n^2 + 6n + 4 Boyer lines (rows, columns, pillars, the main
diagonals of every orthogonal slice, the 4 space diagonals) have equal sums of k-th powers for k = 1..P (perfectCube,
primeOrder). So for every P there are infinitely many orders with a perfect P-multimagic cube (infiniteOrders). Bertrand's
postulate places such an order within a factor 2^m above any target size (sizeBound).
What is NOT claimed: that p >= 17 or 3m <= p is necessary (smaller primes need other weights); anything about broken
(pandiagonal, Nasik) diagonals; and novelty against all literature. Finite-field linear maps were used for multimagic SQUARES
by Derksen, Eggermont and van den Essen (2007), and our literature check for cubes is not finished. Standard axioms only, with
no sorry, admit, native_decide or new axiom.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Bertrand

open Finset Function Matrix
noncomputable section

theorem uniformPowers {I D X : Type} [Fintype I] [Fintype X]
    (a b : X → I → D) (f : I → D → ℕ) (m k : ℕ) (hk : k ≤ m)
    (h : ∀ s : Finset I, s.card ≤ m →
      ∃ e : Equiv.Perm X, ∀ x i, i ∈ s → a x i = b (e x) i) :
    ∑ x, (1 + ∑ i, f i (a x i)) ^ k = ∑ x, (1 + ∑ i, f i (b x i)) ^ k := by
  classical
  let F (c : X → I → D) (x : X) : Option I → ℕ
    | none => 1
    | some i => f i (c x i)
  have expand (c : X → I → D) (x : X) :
      (1 + ∑ i, f i (c x i)) ^ k =
        ∑ u : Fin k → Option I, ∏ j, F c x (u j) := by
    rw [← Fintype.sum_pow, Fintype.sum_option]
  simp_rw [expand]
  rw [sum_comm, sum_comm (f := fun x (u : Fin k → Option I) => ∏ j, F b x (u j))]
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨e, he⟩ := h (univ.image u).eraseNone
    ((card_eraseNone_le _).trans (card_image_le.trans (by simpa using hk)))
  refine Fintype.sum_equiv e _ _ fun x => prod_congr rfl fun j _ => ?_
  cases hj : u j with
  | none => rfl
  | some i =>
    exact congrArg (f i) (he x i (mem_eraseNone.mpr (mem_image.mpr ⟨j, mem_univ _, hj⟩)))

variable {p m : ℕ} [Fact p.Prime]
abbrev V (p m : ℕ) := Fin m → ZMod p

def pack (p m : ℕ) [Fact p.Prime] : V p m ≃ Fin (p ^ m) :=
  (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv p).toEquiv.symm).trans finFunctionFinEquiv

lemma pack_val (x : V p m) : (pack p m x).val = ∑ i, (x i).val * p ^ i.val := by
  cases p with
  | zero => exact absurd (Fact.out : Nat.Prime 0) (by decide)
  | succ p => exact finFunctionFinEquiv_apply _

lemma complement (x : V p m) :
    (pack p m x).rev = pack p m (fun i => -1 - x i) := by
  have digit (z : ZMod p) : (-1 - z).val + z.val = p - 1 := by
    have hz := ZMod.val_lt z
    have e : ((↑(p - 1 - z.val) : ZMod p)) = -1 - z := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      simp
    rw [← e, ZMod.val_natCast_of_lt (by omega)]
    omega
  have s : (pack p m (fun i => -1 - x i)).val + (pack p m x).val + 1 = p ^ m := by
    rw [pack_val, pack_val, ← sum_add_distrib]
    simp_rw [← add_mul, digit]
    suffices ∀ n : ℕ, (∑ i : Fin n, (p - 1) * p ^ i.val) + 1 = p ^ n from this m
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      have h := Nat.sub_add_cancel (show 1 ≤ p from (Fact.out : p.Prime).pos)
      rw [pow_succ, mul_comm (p^n) p]
      rw [show p * p^n = (p-1) * p^n + p^n by simpa [add_mul] using congrArg (fun a => a * p^n) h.symm]
      omega
  apply Fin.ext
  rw [Fin.val_rev]
  omega

abbrev Triple (A : Type) := Fin 3 → A

def dirs : Fin 13 → Triple ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1],
    ![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1], ![0,1,1], ![0,1,-1],
    ![1,1,1], ![1,1,-1], ![1,-1,1], ![1,-1,-1]]

def line {n : ℕ} (l : Fin 13) (a : Triple (Fin n)) (s : Fin n) : Triple (Fin n) :=
  fun i => if dirs l i = 0 then a i else if dirs l i = 1 then s else s.rev

def BoyerPerfect {n : ℕ} (C : Triple (Fin n) → ℕ) (P : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ P → ∃ S, ∀ l a, ∑ s, C (line l a s) ^ k = S

def L : Matrix (Fin 3) (Fin 3) ℤ := !![1,3,9;9,1,3;3,9,1]
def Wt (p : ℕ) := L.map (Int.castRingHom (ZMod p))

lemma small (hp : 17 ≤ p) (z : ℤ) (h : z ≠ 0 ∧ -13 ≤ z ∧ z ≤ 13) :
    (z : ZMod p) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp e
  rcases lt_trichotomy k 0 with h'|h'|h'
  · nlinarith
  · simp [h'] at hk
    exact h.1 hk
  · nlinarith

lemma weights (hp : 17 ≤ p) : Injective (Wt p).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have h : (Wt p).det = ((2 : ℤ) : ZMod p)^2 * ((13 : ℤ) : ZMod p)^2 := by
    have hd : L.det = 676 := by rw [Matrix.det_fin_three]; decide
    change ((Int.castRingHom (ZMod p)).mapMatrix L).det = _
    rw [← RingHom.map_det, hd]
    norm_num
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (small hp 2 (by decide))) (pow_ne_zero _ (small hp 13 (by decide)))

def scale (p : ℕ) (l : Fin 13) := (Wt p).mulVec (fun i => (dirs l i : ZMod p))

set_option maxRecDepth 4000 in
lemma scales (hp : 17 ≤ p) (l : Fin 13) (j : Fin 3) : scale p l j ≠ 0 := by
  have h : ∀ a b, let z := L.mulVec (dirs a) b
                  z ≠ 0 ∧ -13 ≤ z ∧ z ≤ 13 := by decide
  simpa [Matrix.mulVec, dotProduct, scale, Wt] using small hp _ (h l j)

abbrev R (m : ℕ) := Fin (3*m)
def ev (z : ZMod p) (x : V p m) := ∑ i, z ^ i.val * x i
def mix (j : Fin 3) (x : Triple (V p m)) : V p m :=
  fun i => (Wt p).mulVec (fun a => x a i) j

variable (t : R m ↪ ZMod p) (r : R m ≃ Fin 3 × Fin m)
def digits (x : Triple (V p m)) : V p (3*m) :=
  fun i => ev (t i) (mix (r i).1 x)

lemma interpolation (u : Fin m ↪ ZMod p) :
    Injective (fun x : V p m => fun i => ev (u i) x) := by
  change Injective (Matrix.vandermonde u).mulVec
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr u.injective

lemma invert (hp : 17 ≤ p) : Bijective (digits t r) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
    simp [Triple, V, ← pow_mul, mul_comm m 3]⟩
  intro x y h
  have hm (j : Fin 3) : mix j x = mix j y := by
    let u : Fin m ↪ ZMod p := ⟨fun i => t (r.symm (j,i)),
      fun _ _ e => (Prod.mk.inj (r.symm.injective (t.injective e))).2⟩
    apply interpolation u
    funext i
    -- Lean 4.37: simpa's closing check no longer unfolds the embedding coercion `u i`; `exact` does (definitional equality)
    have e := congrFun h (r.symm (j,i))
    simp [digits] at e
    exact e
  funext a i
  exact congrFun (weights hp (a₁ := fun b => x b i) (a₂ := fun b => y b i)
    (funext fun j => congrFun (hm j) i)) a

def readCoord (a : Triple (Fin (p^m))) : Triple (V p m) :=
  fun i => (pack p m).symm (a i)

def along (l : Fin 13) (a : Triple (Fin (p^m))) (s : V p m) :=
  digits t r (readCoord (line l a (pack p m s)))

lemma affine (l : Fin 13) (a : Triple (Fin (p^m))) (s : V p m) (i : R m) :
    along t r l a s i = along t r l a 0 i + scale p l (r i).1 * ev (t i) s := by
  let x (u : V p m) := readCoord (line l a (pack p m u))
  have hx (b : Fin 3) (j : Fin m) :
      x s b j = x 0 b j + (dirs l b : ZMod p) * s j := by
    have hh : ∀ c d, dirs c d = 0 ∨ dirs c d = 1 ∨ dirs c d = -1 := by decide
    rcases hh l b with h|h|h <;> simp [x, readCoord, line, h, complement, sub_eq_add_neg]
  change ev (t i) (mix _ (x s)) = ev (t i) (mix _ (x 0)) + _
  unfold ev
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mix, scale, mulVec, dotProduct, hx, mul_add, sum_add_distrib, ← mul_assoc,
    ← sum_mul]
  ring

lemma uniform (hp : 17 ≤ p) (l : Fin 13) (a : Triple (Fin (p^m)))
    (u : Fin m ↪ R m) :
    Bijective (fun s : V p m => fun j => along t r l a s (u j)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  apply interpolation (u.trans t)
  funext j
  have e : along t r l a x (u j) = along t r l a y (u j) := congrFun h j
  rw [affine t r l a x, affine t r l a y, add_right_inj] at e
  exact mul_left_cancel₀ (scales hp l _) e

def cube (a : Triple (Fin (p^m))) : Fin (p^(3*m)) :=
  pack p _ (digits t r (readCoord a))

theorem perfectCube (hp : 17 ≤ p) (hm : 1 ≤ m) (_size : 3*m ≤ p)
    (P : ℕ) (hP : P ≤ m) :
    Bijective (cube t r) ∧ BoyerPerfect (fun a => (cube t r a).val + 1) P := by
  constructor
  · exact (pack p _).bijective.comp ((invert t r hp).comp
      (Equiv.arrowCongr (Equiv.refl (Fin 3)) (pack p m).symm).bijective)
  intro k _ hk
  let B := along t r 0 (fun _ => pack p m 0)
  let f (i : R m) (z : ZMod p) := z.val * p ^ i.val
  refine ⟨∑ s, (1 + ∑ i, f i (B s i)) ^ k, fun l a => ?_⟩
  rw [← Equiv.sum_comp (pack p m)]
  simp only [cube, pack_val, Nat.add_comm _ 1]
  apply uniformPowers (along t r l a) B f m k (hk.trans hP)
  intro s hs
  obtain ⟨v, hv, _, hc⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (by simp; omega)
  let g := (Finset.equivFinOfCardEq hc).symm
  let u : Fin m ↪ R m := g.toEmbedding.trans (Function.Embedding.subtype _)
  let A := Equiv.ofBijective _ (uniform t r hp l a u)
  let D := Equiv.ofBijective _ (uniform t r hp 0 (fun _ => pack p m 0) u)
  refine ⟨A.trans D.symm, fun x i hi => ?_⟩
  obtain ⟨j,hj⟩ := g.surjective ⟨i,hv hi⟩
  have e : u j = i := congrArg Subtype.val hj
  rw [← e]
  exact congrFun (D.apply_symm_apply (A x)).symm j

def HasCube (P n : ℕ) := ∃ C : Triple (Fin n) → Fin (n^3),
  Bijective C ∧ BoyerPerfect (fun a => (C a).val + 1) P

theorem primeOrder (hp : 17 ≤ p) (hm : 1 ≤ m) (size : 3*m ≤ p)
    (P : ℕ) (hP : P ≤ m) : HasCube P (p^m) := by
  obtain ⟨t⟩ : Nonempty (R m ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by simpa [R, ZMod.card] using size)
  obtain ⟨h, h'⟩ := perfectCube t finProdFinEquiv.symm hp hm size P hP
  let e := finCongr (show p^(3*m) = (p^m)^3 by rw [← pow_mul, mul_comm 3 m])
  exact ⟨e ∘ cube t finProdFinEquiv.symm, e.bijective.comp h, h'⟩

theorem sizeBound (P m N b : ℕ) (hm : 1 ≤ m) (hP : P ≤ m)
    (hb : 16 ≤ b) (hs : 3*m ≤ b+1) (hN : N < (b+1)^m) :
    ∃ q : ℕ, q.Prime ∧ N < q^m ∧ q^m ≤ 2^m * b^m ∧ HasCube P (q^m) := by
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  letI : Fact q.Prime := ⟨hq⟩
  rw [← mul_pow]
  exact ⟨q,hq,hN.trans_le (Nat.pow_le_pow_left lo m), Nat.pow_le_pow_left hi m,
    primeOrder (by omega : 17 ≤ q) hm (by omega) P hP⟩

theorem infiniteOrders (P N : ℕ) :
    ∃ q m : ℕ, q.Prime ∧ N < q^m ∧ HasCube P (q^m) := by
  let m := max P 1
  let b := N + 16 + 3*m
  have hm : 1 ≤ m := le_max_right _ _
  obtain ⟨q,hq,h,_,c⟩ := sizeBound P m N b hm (le_max_left _ _) (by omega)
    (by omega) (lt_of_lt_of_le (by show N < b+1; omega) (Nat.le_self_pow (by omega) _))
  exact ⟨q,m,hq,h,c⟩

#print axioms uniformPowers
#print axioms perfectCube
#print axioms primeOrder
#print axioms sizeBound
#print axioms infiniteOrders
