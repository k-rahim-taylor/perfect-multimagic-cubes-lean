/-
"All these watches agree," said the Rabbit. "On average," said Alice.
She paired every tick with every tock and added up the products.
"Off with the averages!" cried the Queen. The sum of squared errors
was zero, so even the Hatter had to be on time.
PUNCH LINE: hypertime_crystal
Not claimed: The first passing matrix is efficient to find.
-/
import Init

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M5

namespace Crystal

abbrev Vec := Nat → Nat
abbrev Op := Nat → Nat → Nat

def tot : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

theorem congrTot {n : Nat} {f g : Vec} (h : ∀ i < n, f i = g i) :
    tot n f = tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot, tot, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem plusTot (n : Nat) (f g : Vec) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot, ih]; omega

theorem timesTot (n c : Nat) (f : Vec) :
    tot n (fun i => c * f i) = c * tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot, ih, Nat.mul_add]

theorem constTot (n c : Nat) : tot n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot, ih, Nat.succ_mul]

theorem swapTot (m n : Nat) (f : Op) :
    tot m (fun i => tot n (f i)) = tot n (fun j => tot m (fun i => f i j)) := by
  induction m with
  | zero => simp [tot, constTot]
  | succ m ih => simp only [tot, ih, plusTot]

theorem squareTest (n b : Nat) (f : Vec) :
    tot n (fun x => f x * f x) + n * (b*b) = 2*b * tot n f ↔
      ∀ x < n, f x = b := by
  have sq (a d : Nat) : 2*d*a ≤ a*a + d*d ∧ (a*a + d*d = 2*d*a → a = d) := by
    have diff (u v : Nat) (h : u < v) : 2*u*v < u*u + v*v := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      have e : u*u + v*v = 2*u*v + (z+1)*(z+1) := by rw [hz]; grind
      rw [e]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    rcases Nat.lt_trichotomy a d with l|l|l
    · have := diff a d l
      grind
    · subst a
      grind
    · have := diff d a l
      omega
  have aux (m : Nat) :
      2*b * tot m f ≤ tot m (fun x => f x * f x) + m * (b*b) ∧
      (tot m (fun x => f x * f x) + m * (b*b) = 2*b * tot m f →
        ∀ x < m, f x = b) := by
    induction m with
    | zero => simp [tot]
    | succ m ih =>
      have h := ih.1
      have j : 2*b*f m ≤ f m*f m + b*b := (sq _ _).1
      simp only [tot, Nat.succ_mul m, Nat.mul_add]
      constructor
      · omega
      intro e x hx
      by_cases hx' : x = m
      · subst x
        have he : f m*f m + b*b = 2*b*f m := by omega
        exact (sq _ _).2 he
      · exact ih.2 (by omega) x (by omega)
  refine ⟨(aux n).2, fun h => ?_⟩
  rw [congrTot (g := fun _ => b*b) (fun i hi => by rw [h i hi]),
      congrTot (f := f) (g := fun _ => b) h, constTot, constTot]
  grind

def corr (n : Nat) (F : Op) (s t : Nat) := tot n (fun x => F s x * F t x)
def energy (n m : Nat) (F : Op) := tot m (fun s => tot m (corr n F s))
def mass (n m : Nat) (F : Op) := tot m (fun s => tot n (F s))

theorem energyEq (n m : Nat) (F : Op) :
    energy n m F = tot n (fun x => tot m (fun s => F s x) * tot m (fun s => F s x)) := by
  unfold energy corr
  simp only [swapTot m n, timesTot]
  apply congrTot
  intro x _
  rw [← timesTot]
  apply congrTot
  intro s _
  exact Nat.mul_comm _ _

def checkMoment (n m b : Nat) (F : Op) : Bool :=
  energy n m F + n * (b*b) == 2*b * mass n m F

theorem momentCriterion (n m b : Nat) (F : Op) :
    checkMoment n m b F = true ↔ ∀ x < n, tot m (fun s => F s x) = b := by
  unfold checkMoment mass
  rw [beq_iff_eq, energyEq, swapTot m n F, squareTest]

def digit (q x : Nat) : Nat → Nat
  | 0 => x % q
  | j+1 => digit q (x / q) j

def pack (q : Nat) : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, f => f 0 + q * pack q n (fun i => f (i+1))

def Bound (q n : Nat) (f : Vec) := ∀ i < n, f i < q

theorem digitBound {q : Nat} (hq : 0 < q) (x i : Nat) : digit q x i < q := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ hq
  | succ i ih => exact ih _

theorem unpack {q n : Nat} (hq : 0 < q) (f : Vec) (hf : Bound q n f) :
    ∀ i < n, digit q (pack q n f) i = f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h := hf 0 (by omega)
    intro i hi
    cases i with
    | zero => rw [pack, digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    | succ i =>
      rw [pack, digit, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt h, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i (by omega)

theorem rebuild {q n x : Nat} (hx : x < q^n) : pack q n (digit q x) = x := by
  induction n generalizing x with
  | zero => simp at hx; simp [pack, hx]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm] at hx
    rw [pack]
    change x % q + q * pack q n (digit q (x/q)) = x
    rw [ih (Nat.div_lt_of_lt_mul hx), Nat.mod_add_div]

structure Grid where
  q : Nat
  d : Nat
  m : Nat
  add : Op
  mul : Op

def width (g : Grid) := g.d * g.m
def size (g : Grid) := g.q ^ width g
def side (g : Grid) := g.q ^ g.m
def shift (g : Grid) (v : Vec) (s x r : Nat) :=
  g.add (digit g.q x r) (g.mul (v (r / g.m)) (digit g.q s (r % g.m)))
def move (g : Grid) (v : Vec) (s x : Nat) := pack g.q (width g) (shift g v s x)
def Active (g : Grid) (v : Vec) := ∃ i < g.d, v i ≠ 0

def ActionLaws (g : Grid) :=
  1 < g.q ∧ 0 < g.m ∧
  (∀ a b c, a < g.q → b < g.q → c < g.q → g.add a (g.mul b c) < g.q) ∧
  (∀ a b c e, a < g.q → b < g.q → c < g.q → e < g.q →
    (g.add a (g.mul b c) = g.add a (g.mul b e) ↔ b = 0 ∨ c = e))

theorem packCongr {q n : Nat} {f h : Vec} (he : ∀ i < n, f i = h i) :
    pack q n f = pack q n h := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, he 0 (by omega), ih (f := fun j => f (j+1))
      (h := fun j => h (j+1)) (fun j hj => he _ (by omega))]

theorem full_line (g : Grid) (laws : ActionLaws g) (v : Vec) (hv : Bound g.q g.d v)
    (x : Nat) : Active g v ↔
      ∀ s < side g, ∀ t < side g, move g v s x = move g v t x → s = t := by
  obtain ⟨hq, hm, closed, cancel⟩ := laws
  have db := digitBound (q := g.q) (by omega)
  have ax (r : Nat) (hr : r < width g) : r / g.m < g.d :=
    (Nat.div_lt_iff_lt_mul hm).mpr hr
  have ok (s : Nat) : Bound g.q (width g) (shift g v s x) :=
    fun r hr => closed _ _ _ (db _ _) (hv _ (ax r hr)) (db _ _)
  constructor
  · rintro ⟨i, hi, hn⟩ s hs t ht eq
    have hd : ∀ j < g.m, digit g.q s j = digit g.q t j := by
      intro j hj
      have hr : j + g.m * i < width g := by
        have h := Nat.mul_le_mul_right g.m hi
        rw [Nat.succ_mul, Nat.mul_comm i] at h
        unfold width
        omega
      have e := congrArg (fun z => digit g.q z (j + g.m*i)) eq
      change digit _ (pack _ _ _) _ = digit _ (pack _ _ _) _ at e
      rw [unpack (by omega) _ (ok s) _ hr, unpack (by omega) _ (ok t) _ hr] at e
      simp only [shift, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj] at e
      exact ((cancel _ _ _ _ (db _ _) (hv i hi) (db _ _) (db _ _)).mp e).resolve_left hn
    exact (rebuild hs).symm.trans ((packCongr hd).trans (rebuild ht))
  · intro inj
    apply Classical.byContradiction
    intro ha
    have h : 1 < side g := by
      unfold side
      exact Nat.one_lt_pow (by omega) hq
    have eq : move g v 0 x = move g v 1 x := by
      apply packCongr
      intro r hr
      apply (cancel _ _ _ _ (db _ _) (hv _ (ax r hr)) (db _ _) (db _ _)).mpr
      exact Or.inl (by apply Classical.byContradiction; intro hn; exact ha ⟨_, ax r hr, hn⟩)
    exact Nat.zero_ne_one (inj 0 (by omega) 1 h eq)

def allB (n : Nat) (p : Nat → Bool) := (List.range n).all p
def anyB (n : Nat) (p : Nat → Bool) := (List.range n).any p

theorem allSpec (n : Nat) (p : Nat → Bool) :
    allB n p = true ↔ ∀ i < n, p i = true := by simp [allB]

theorem anySpec (n : Nat) (p : Nat → Bool) :
    anyB n p = true ↔ ∃ i < n, p i = true := by simp [anyB]

def Normal (n : Nat) (L : Vec) :=
  (∀ x < n, 1 ≤ L x ∧ L x ≤ n ∧ ∀ y < n, L x = L y → x = y) ∧
  (∀ y < n, ∃ x < n, L x = y+1)

def normalB (n : Nat) (L : Vec) :=
  allB n (fun x => decide (1 ≤ L x) && decide (L x ≤ n) &&
    allB n (fun y => !(L x == L y) || x == y)) &&
  allB n (fun y => anyB n (fun x => L x == y+1))

theorem normalSpec (n : Nat) (L : Vec) : normalB n L = true ↔ Normal n L := by
  simp [Normal, normalB, allSpec, anySpec, and_assoc]
  grind

def lineSum (g : Grid) (L v : Vec) (k x : Nat) :=
  tot (side g) (fun s => L (move g v s x) ^ k)
def target (g : Grid) (k : Nat) :=
  side g * tot (size g) (fun y => (y+1)^k)

def Magic (g : Grid) (P : Nat) (L v : Vec) :=
  Bound g.q g.d v ∧ Active g v ∧
  ∀ k < P, ∀ x < size g, size g * lineSum g L v (k+1) x = target g (k+1)

def passes (g : Grid) (P : Nat) (L v : Vec) :=
  allB g.d (fun i => decide (v i < g.q)) &&
  (anyB g.d (fun i => !(v i == 0)) &&
  allB P (fun k => checkMoment (size g) (side g) (target g (k+1))
    (fun s x => size g * L (move g v s x) ^ (k+1))))

theorem slopeCriterion (g : Grid) (P : Nat) (L v : Vec) :
    passes g P L v = true ↔ Magic g P L v := by
  simp [passes, Magic, Bound, Active, allSpec, anySpec, momentCriterion, timesTot, lineSum]

theorem rejectZero (g : Grid) (P : Nat) (L v : Vec) (h : ∀ i < g.d, v i = 0) :
    passes g P L v = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,hi,hn⟩ := ((slopeCriterion _ _ _ _).mp e).2.1
  exact hn (h i hi)

def solve (g : Grid) (P : Nat) (V : List Vec) (count : Nat) (book : Op) :=
  anyB count (fun a => normalB (size g) (book a) && V.all (passes g P (book a)))

theorem hypertime_crystal (g : Grid) (P : Nat) (V : List Vec) (count : Nat) (book : Op) :
    solve g P V count book = true ↔
      ∃ a < count, Normal (size g) (book a) ∧ ∀ v ∈ V, Magic g P (book a) v := by
  simp [solve, anySpec, normalSpec, slopeCriterion]

def dot (g : Grid) (a x r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => g.add (dot g a x r j)
      (g.mul (digit g.q a (r * width g + j)) (digit g.q x j))

def matrixLabel (g : Grid) (a x : Nat) :=
  1 + pack g.q (width g) (fun r => dot g a x r (width g))

def matrixSearch (g : Grid) (P : Nat) (V : List Vec) :=
  solve g P V (g.q ^ (width g * width g)) (matrixLabel g)

theorem linear_crystal (g : Grid) (P : Nat) (V : List Vec) :
    matrixSearch g P V = true ↔
      ∃ a < g.q ^ (width g * width g), Normal (size g) (matrixLabel g a) ∧
        ∀ v ∈ V, Magic g P (matrixLabel g a) v :=
  hypertime_crystal _ _ _ _ _

def tableLabel (g : Grid) (a x : Nat) := digit (size g) a x + 1
def tableSearch (g : Grid) (P : Nat) (V : List Vec) :=
  solve g P V (size g ^ size g) (tableLabel g)

theorem packBound {q n : Nat} (f : Vec) (hf : Bound q n f) : pack q n f < q^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := Nat.mul_le_mul_left q
      (ih (fun i => f (i+1)) (fun i hi => hf _ (by omega)))
    rw [Nat.mul_succ] at h
    rw [pack, Nat.pow_succ, Nat.mul_comm (q^n)]
    have := hf 0 (by omega)
    omega

theorem moveBound (g : Grid) (laws : ActionLaws g) (v : Vec) (hv : Bound g.q g.d v)
    (s x : Nat) : move g v s x < size g := by
  obtain ⟨hq, hm, closed, _⟩ := laws
  have db := digitBound (q := g.q) (by omega)
  apply packBound
  intro r hr
  exact closed _ _ _ (db _ _) (hv _ ((Nat.div_lt_iff_lt_mul hm).mpr hr)) (db _ _)

theorem arbitrary_crystal (g : Grid) (laws : ActionLaws g) (P : Nat) (V : List Vec) :
    tableSearch g P V = true ↔
      ∃ L, Normal (size g) L ∧ ∀ v ∈ V, Magic g P L v := by
  unfold tableSearch
  rw [hypertime_crystal]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨_, ha⟩
  rintro ⟨L, h, good⟩
  have hp : 0 < size g := Nat.pow_pos (by have := laws.1; omega)
  let f : Vec := fun i => L i - 1
  have hf : Bound (size g) (size g) f := by
    intro i hi
    have := h.1 i hi
    unfold f
    omega
  let a := pack (size g) (size g) f
  have he (i : Nat) (hi : i < size g) : tableLabel g a i = L i := by
    unfold tableLabel a
    rw [unpack hp f hf i hi]
    exact Nat.sub_add_cancel (h.1 i hi).1
  refine ⟨a, packBound f hf, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [he i hi]
    refine ⟨(h.1 i hi).1, (h.1 i hi).2.1, ?_⟩
    intro j hj
    rw [he j hj]
    exact (h.1 i hi).2.2 j hj
  · intro j hj
    obtain ⟨i, hi, e⟩ := h.2 j hj
    exact ⟨i, hi, (he i hi).trans e⟩
  · intro v hv
    obtain ⟨hb, ha, hs⟩ := good v hv
    refine ⟨hb, ha, ?_⟩
    intro k hk x hx
    rw [← hs k hk x hx]
    apply congrArg (size g * ·)
    apply congrTot
    intro s _
    rw [he _ (moveBound g laws v hb s x)]

def Mixed (b m n : Nat) (X Y : Op) : Nat → Vec → Vec → Prop
  | 0, f, h => tot m f = tot n h
  | k+1, f, h => Mixed b m n X Y k f h ∧
      ∀ i < b, Mixed b m n X Y k (fun s => X s i * f s) (fun t => Y t i * h t)

theorem packLinear (q b m n : Nat) (X Y : Op) (f h : Vec)
    (hd : ∀ i < b, tot m (fun s => X s i * f s) = tot n (fun t => Y t i * h t)) :
    tot m (fun s => pack q b (X s) * f s) = tot n (fun t => pack q b (Y t) * h t) := by
  induction b generalizing X Y with
  | zero => simp [pack, constTot]
  | succ b ih =>
    have tail := ih (fun s i => X s (i+1)) (fun t i => Y t (i+1))
      (fun i hi => hd _ (by omega))
    simp only [pack, Nat.add_mul, Nat.mul_assoc q, plusTot, timesTot]
    rw [hd 0 (by omega), tail]

theorem powerLift (q b m n : Nat) (X Y : Op) (k : Nat) (f h : Vec)
    (hm : Mixed b m n X Y k f h) :
    tot m (fun s => (pack q b (X s) + 1)^k * f s) =
    tot n (fun t => (pack q b (Y t) + 1)^k * h t) := by
  induction k generalizing f h with
  | zero => simpa [Mixed] using hm
  | succ k ih =>
    rw [Mixed] at hm
    have hd := packLinear q b m n X Y
      (fun s => (pack q b (X s) + 1)^k * f s)
      (fun t => (pack q b (Y t) + 1)^k * h t) (by
        intro i hi
        have e := ih _ _ (hm.2 i hi)
        simp only [Nat.mul_left_comm (_ ^ k) (X _ i), Nat.mul_left_comm (_ ^ k) (Y _ i)] at e
        exact e)
    simp only [Nat.pow_succ', Nat.add_mul, Nat.one_mul, Nat.mul_assoc, plusTot]
    rw [hd, ih _ _ hm.1]

theorem strength_magic (g : Grid) (P : Nat) (L v : Vec)
    (hb : Bound g.q g.d v) (ha : Active g v)
    (hl : ∀ s < side g, ∀ x < size g, 1 ≤ L (move g v s x) ∧ L (move g v s x) ≤ size g)
    (cert : ∀ x < size g, Mixed (width g) (side g) (size g)
      (fun s => digit g.q (L (move g v s x) - 1)) (digit g.q) P
      (fun _ => size g) (fun _ => side g)) : Magic g P L v := by
  refine ⟨hb, ha, ?_⟩
  intro k hk x hx
  have down (r : Nat) (hr : k+1 ≤ r)
      (h : Mixed (width g) (side g) (size g) (fun s => digit g.q (L (move g v s x) - 1))
        (digit g.q) r (fun _ => size g) (fun _ => side g)) :
      Mixed (width g) (side g) (size g) (fun s => digit g.q (L (move g v s x) - 1))
        (digit g.q) (k+1) (fun _ => size g) (fun _ => side g) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases he : k+1 = r+1
      · rw [he]; exact h
      · exact ih (by omega) h.1
  have e := powerLift g.q _ _ _ _ _ _ _ _ (down P hk (cert x hx))
  unfold lineSum target
  rw [← timesTot, ← timesTot]
  refine Eq.trans (congrTot ?_) (e.trans (congrTot ?_))
  · intro s hs
    have h := hl s hs x hx
    have lt : L (move g v s x) - 1 < size g := by omega
    rw [rebuild lt, Nat.sub_add_cancel h.1, Nat.mul_comm]
  · intro y hy
    rw [rebuild hy, Nat.mul_comm]

def knot (p : Nat) (k : Nat → Int) : Vec := fun i => (k i % (p : Int)).toNat

theorem integer_knot (g : Grid) (laws : ActionLaws g) (p : Nat)
    (hp : 0 < p) (hle : p ≤ g.q) (k : Nat → Int) (x : Nat) :
    (∃ i < g.d, ¬ (p : Int) ∣ k i) ↔
      ∀ s < side g, ∀ t < side g, move g (knot p k) s x = move g (knot p k) t x → s = t := by
  have pos : (0 : Int) < p := by omega
  have hb : Bound g.q g.d (knot p k) := by
    intro i _
    have := Int.emod_lt_of_pos (k i) pos
    unfold knot
    omega
  rw [← full_line g laws _ hb x]
  have e (i : Nat) : knot p k i ≠ 0 ↔ ¬ (p : Int) ∣ k i := by
    have := Int.emod_nonneg (k i) (by omega : (p : Int) ≠ 0)
    unfold knot
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  simp only [Active, e]

def binary (m : Nat) : Grid := ⟨2, 2, m, fun a b => (a+b)%2, fun a b => (a*b)%2⟩

theorem binary_obstruction (L : Vec) (hn : Normal 4 L) :
    ¬ (Magic (binary 1) 1 L (digit 2 1) ∧ Magic (binary 1) 1 L (digit 2 2)) := by
  intro h
  have a := h.1.2.2 0 (by decide) 0 (by decide)
  have b := h.2.2.2 0 (by decide) 0 (by decide)
  change 4 * (0 + L 0 ^ 1 + L 1 ^ 1) = 20 at a
  change 4 * (0 + L 0 ^ 1 + L 2 ^ 1) = 20 at b
  simp only [Nat.pow_one] at a b
  have := (hn.1 1 (by decide)).2.2 2 (by decide) (by omega)
  omega

theorem diagonal_example :
    Normal 4 (matrixLabel (binary 1) 9) ∧
    Magic (binary 1) 1 (matrixLabel (binary 1) 9) (digit 2 3) := by
  rw [← normalSpec, ← slopeCriterion]
  decide +kernel

end Crystal

#print axioms Crystal.momentCriterion
#print axioms Crystal.full_line
#print axioms Crystal.slopeCriterion
#print axioms Crystal.rejectZero
#print axioms Crystal.hypertime_crystal
#print axioms Crystal.linear_crystal
#print axioms Crystal.arbitrary_crystal
#print axioms Crystal.powerLift
#print axioms Crystal.strength_magic
#print axioms Crystal.integer_knot
#print axioms Crystal.binary_obstruction
#print axioms Crystal.diagonal_example

-- [moonshots_unified wrapper] closing lines
end Moonshots.M5
