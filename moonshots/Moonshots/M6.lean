/-
Alice asked the Queen to check both rows. "Off with the other one!"
The Cat grinned. "Its sum is the negative of this one. Even a row
that meets itself must agree with its own negative. What a lot of
nothing we have proved!"
PUNCH LINE: opposite_rows
Not claimed: every symmetric board has a solution.
-/
import Std

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M6
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sum_turn {P : Type} (t : P → P) (v : P → Int)
    (odd : ∀ p, v (t p) = -v p) (l : List P) :
    ((l.map t).map v).sum = -(l.map v).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, odd]; omega

theorem opposite_rows {P L : Type} (t : P → P) (u : L → L)
    (rows : L → List P) (v : P → Int) (keep : L → Prop)
    (inc : ∀ i, (rows (u i)).Perm ((rows i).map t))
    (odd : ∀ p, v (t p) = -v p)
    (cover : ∀ i, u i = i ∨ keep i ∨ keep (u i)) :
    (∀ i, ((rows i).map v).sum = 0) ↔
    (∀ i, keep i → ((rows i).map v).sum = 0) := by
  refine ⟨fun h i _ => h i, ?_⟩
  intro h i
  have e := (sum_perm ((inc i).map v)).trans (sum_turn t v odd (rows i))
  rcases cover i with a | a | a
  · rw [a] at e; omega
  · exact h i a
  · rw [h _ a] at e; omega

theorem ranked_reduction {P L : Type} (t : P → P) (u : L → L)
    (rows : L → List P) (v : P → Int) (rank : L → Nat)
    (inv : ∀ i, u (u i) = i) (inj : ∀ i j, rank i = rank j → i = j)
    (inc : ∀ i, (rows (u i)).Perm ((rows i).map t))
    (odd : ∀ p, v (t p) = -v p) :
    (∀ i, ((rows i).map v).sum = 0) ↔
    (∀ i, rank i < rank (u i) → ((rows i).map v).sum = 0) := by
  apply opposite_rows t u rows v (fun i => rank i < rank (u i)) inc odd
  intro i
  rw [inv]
  by_cases e : rank (u i) = rank i
  · exact .inl (inj _ _ e)
  · right; omega

theorem edge_obstruction {P : Type} (v : P → Int)
    (inj : ∀ x y, v x = v y → x = y) (a b c : P) (ne : b ≠ c)
    (ab : v a + v b = 0) (ac : v a + v c = 0) : False :=
  ne (inj b c (by omega))

theorem fixed_zero {P : Type} (t : P → P) (v : P → Int)
    (odd : ∀ p, v (t p) = -v p) (x : P) (h : t x = x) : v x = 0 := by
  have e := odd x
  rw [h] at e
  omega

theorem singleton_obstruction (v : Int → Int)
    (inj : ∀ x y, v x = v y → x = y)
    (h : ∀ i : Int, i = -1 ∨ i = 1 → ([i].map v).sum = 0) : False := by
  have a := h (-1) (.inl rfl)
  have b := h 1 (.inr rfl)
  simp at a b
  have := inj _ _ (a.trans b.symm)
  omega

def initial (n : Nat) := (List.range n).map fun (i : Nat) => (i : Int)+1

theorem twice_total (n : Nat) : 2*(initial n).sum = (n : Int)*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : initial (n+1) = initial n ++ [(n : Int)+1] := by
      simp [initial, List.range_succ]
    rw [e, List.sum_append, List.sum_cons, List.sum_nil]
    grind

theorem total_rows (l : List (List Int)) (m : Int)
    (h : ∀ a ∈ l, a.sum = m) : l.flatten.sum = (l.length : Int)*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, List.sum_append, h a (by simp),
      ih (fun b hb => h b (by simp [hb])), List.length_cons]
    grind

theorem normal_orders (r : Nat) (l : List (List Int)) (m : Int)
    (len : l.length = 2*r+1)
    (vals : l.flatten.Perm (initial (3*r*(r+1)+1)))
    (h : ∀ a ∈ l, a.sum = m) : r = 0 ∨ r = 2 := by
  have e := twice_total (3*r*(r+1)+1)
  rw [← sum_perm vals, total_rows l m h, len] at e
  let d := 2*(r : Int)+1
  let k := 32*m - 9*d^3 - 18*d
  have eq : d*k = 5 := by unfold k d; grind
  have hd : d ≥ 1 := by unfold d; omega
  have hk : k ≥ 1 := by
    apply Classical.byContradiction
    intro hn
    have : d*k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have bd := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ d)
  have : d = 1 ∨ d = 3 ∨ d = 5 := by unfold d at *; omega
  rcases this with a | a | a
  · unfold d at a; omega
  · rw [a] at eq; omega
  · unfold d at a; omega

def spanZ (r : Nat) := (List.range (2*r+1)).map fun (i : Nat) => (i : Int) - r
def grid (r : Nat) := (spanZ r).flatMap fun y =>
  ((spanZ r).filter fun x => (x+y).natAbs ≤ r).map fun x => (x,y)
def expandHalf (w : List Int) := w ++ 0 :: w.reverse.map (fun x => -x)
def board (r : Nat) (w : List Int) := (grid r).zip (expandHalf w)
def line (d : Nat) (p : Int × Int) :=
  if d = 0 then p.2 else if d = 1 then p.1 else p.1+p.2
def rowSum (b : List ((Int × Int) × Int)) (d : Nat) (k : Int) :=
  ((b.filter fun c => line d c.1 == k).map Prod.snd).sum
def target (r : Nat) := spanZ (3*r*(r+1)/2)
def putZ (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::putZ x ys
def sortedZ (l : List Int) := l.foldr putZ []
def reflectCell (c : (Int × Int) × Int) := ((-c.1.1,-c.1.2),-c.2)
def checkHex (r : Nat) (w : List Int) : Bool :=
  let b := board r w
  (grid r).length == (expandHalf w).length &&
  sortedZ (expandHalf w) == target r && b.reverse == b.map reflectCell &&
  (List.range 3).all fun d => (spanZ r).all fun k => rowSum b d k == 0

theorem put_perm (x : Int) (l : List Int) : (putZ x l).Perm (x::l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    rw [putZ]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

theorem sorted_perm (l : List Int) : (sortedZ l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (put_perm a (sortedZ l)).trans (ih.cons a)

def MagicHex (r : Nat) (w : List Int) : Prop :=
  let b := board r w
  b.map Prod.fst = grid r ∧ (b.map Prod.snd).Perm (target r) ∧
  b.reverse = b.map reflectCell ∧
  ∀ d : Nat, d < 3 → ∀ k ∈ spanZ r, rowSum b d k = 0

theorem hex_sound (r : Nat) (w : List Int) (h : checkHex r w = true) :
    MagicHex r w := by
  simp only [checkHex, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨len,vals⟩,sym⟩,rows⟩ := h
  refine ⟨List.map_fst_zip (Nat.le_of_eq len), ?_, sym, rows⟩
  unfold board
  rw [List.map_snd_zip (Nat.le_of_eq len.symm), ← vals]
  exact (sorted_perm _).symm

theorem prefix_rejected (r : Nat) (a b : List Int) (ne : b ≠ [])
    (h : checkHex r (a ++ b) = true) : checkHex r a = false := by
  have len : ∀ w, checkHex r w = true → (grid r).length = w.length + (w.length+1) := by
    intro w hw
    simp only [checkHex, Bool.and_eq_true, beq_iff_eq] at hw
    simpa [expandHalf] using hw.1.1.1
  cases e : checkHex r a with
  | false => rfl
  | true =>
    have h₁ := len a e
    have h₂ := len _ h
    have : b.length ≠ 0 := by simpa using ne
    rw [List.length_append] at h₂
    omega

def label (w : List Int) (i : Int) :=
  i.sign * w[(i.natAbs - 1)]?.getD 0

def negRow (l : List Int) := l.map fun x => -x
def pairs (ls : List (List Int)) := ls ++ ls.map negRow
def zeroRows (w : List Int) (ls : List (List Int)) : Bool :=
  ls.all fun l => (l.map (label w)).sum == 0

theorem label_odd (w : List Int) (i : Int) : label w (-i) = -label w i := by
  simp [label, Int.sign_neg, Int.neg_mul]

theorem half_test (w : List Int) (ls : List (List Int)) :
    zeroRows w (pairs ls) = true ↔ zeroRows w ls = true := by
  simp only [zeroRows, pairs, List.all_append, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro l hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  unfold negRow
  rw [sum_turn _ _ (label_odd w), h a ha]
  rfl

def solves (m : Nat) (w : List Int) (ls : List (List Int)) : Bool :=
  sortedZ (w.map fun i => Int.ofNat i.natAbs) == initial m && zeroRows w ls

theorem solves_sound (m : Nat) (w : List Int) (ls : List (List Int))
    (h : solves m w ls = true) :
    (w.map fun i => Int.ofNat i.natAbs).Perm (initial m) ∧
    ∀ l ∈ ls, (l.map (label w)).sum = 0 := by
  simp only [solves, zeroRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1 ▸ (sorted_perm _).symm, h.2⟩

def cycleId (h offset i : Nat) : Int :=
  let j : Int := Int.ofNat (offset + i%h + 1)
  if i%(2*h) < h then j else -j
def star (h : Nat) := pairs ((List.range h).map fun i =>
  [cycleId h 0 i, cycleId h h i, cycleId h h (i+1), cycleId h 0 (i+2)])

theorem odd_tips (h j : Nat) : 2*j ≠ 2*h+1 := by omega

theorem magic_stars :
    solves 6 [1,-3,-4,5,-2,6] (star 3) = true ∧
    solves 8 [1,5,8,6,-2,-7,-4,-3] (star 4) = true ∧
    solves 10 [1,4,-8,-6,5,-2,9,-7,10,-3] (star 5) = true := by
  decide +kernel

def solid (m : Nat) (faces : List (List Int)) :=
  pairs faces ++ (initial m).map fun i => [i,0,-i]

def cuboct := solid 6 [[1,3,5],[1,4,6],[2,3,-6],[2,4,-5],
  [1,2,3,4],[1,-2,5,6],[3,-4,5,-6]]
def rhomb := solid 7 [[1,2,4,5],[1,-2,6,7],[1,3,4,6],
  [1,-3,5,7],[2,3,4,-7],[2,-3,5,-6]]

theorem magic_cuboctahedron : solves 6 [1,2,3,-6,-4,5] cuboct = true := by
  decide +kernel
theorem magic_rhombic : solves 7 [1,5,6,-4,-2,-3,7] rhomb = true := by
  decide +kernel

theorem solid_reduction (w : List Int) (m : Nat) (faces : List (List Int)) :
    zeroRows w (solid m faces) = true ↔ zeroRows w faces = true := by
  have e : zeroRows w ((initial m).map fun i => [i,0,-i]) = true := by
    simp only [zeroRows, List.all_eq_true, beq_iff_eq]
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    have hz : label w 0 = 0 := by simp [label]
    simp [label_odd, hz]; omega
  rw [← half_test w faces]
  unfold zeroRows solid at *
  rw [List.all_append, e, Bool.and_true]

def spokes (r h : Nat) := (List.range h).map fun i =>
  (List.range r).map fun j => Int.ofNat (j*h+i+1)
def rings (r h : Nat) := (List.range r).map fun j =>
  (List.range h).map fun i => Int.ofNat (j*h+i+1)
def full (l : List Int) := l ++ negRow l
def circles (r h : Nat) :=
  (rings r h).map full ++ pairs (spokes r h) ++
    (spokes r h).map fun l => 0 :: full l

theorem circle_reduction (w : List Int) (r h : Nat) :
    zeroRows w (circles r h) = true ↔ zeroRows w (spokes r h) = true := by
  have e : ∀ l, ((full l).map (label w)).sum = 0 := by
    intro l
    unfold full negRow
    rw [List.map_append, List.sum_append, sum_turn _ _ (label_odd w)]
    omega
  have hz : label w 0 = 0 := by simp [label]
  rw [← half_test w (spokes r h)]
  simp [zeroRows, circles, List.all_append, List.all_eq_true, e, hz]

theorem magic_circles :
    solves 12 [1,2,3,4,5,8,9,7,-6,-10,-12,-11] (circles 3 4) = true := by
  decide +kernel

def normalCheck (r : Nat) (w : List Int) (m : Int) : Bool :=
  (grid r).length == w.length && sortedZ w == initial (3*r*(r+1)+1) &&
  (List.range 3).all fun d => (spanZ r).all fun k =>
    rowSum ((grid r).zip w) d k == m

theorem normal_examples : normalCheck 0 [1] 1 = true ∧
    normalCheck 2 [3,17,18,19,7,1,11,16,2,5,6,9,12,4,8,14,10,13,15] 38 = true := by
  decide +kernel

def w12 : List Int := [
  36,35,22,-182,69,85,27,-108,-28,-133,116,61,95,-163,-71,136,-3,-9,176,-131,-34,-74,
  -2,167,-87,55,-166,68,-179,-66,192,-123,191,-65,-180,154,147,49,-77,6,168,-53,38,-57,
  -41,-90,-153,-110,4,72,-175,88,183,120,-195,103,-155,125,-128,-63,-16,194,-82,54,94,107,
  137,-62,-189,76,-129,-164,145,-98,-101,197,-109,-31,134,-23,159,-10,-15,-13,198,-139,-1,173,
  187,111,75,-132,-96,130,-79,-172,-115,-44,45,81,122,-80,-113,-117,24,43,-151,135,86,93,
  157,-30,-78,112,100,12,21,26,-170,33,-165,-99,17,-142,20,-59,-32,58,-149,-174,40,196,
  118,70,-124,106,161,-84,5,11,-47,-188,-105,177,7,-73,158,114,185,-119,-144,-56,-19,25,
  148,-48,-18,-51,-143,14,186,104,-121,-141,-8,-171,50,-46,193,-29,-91,64,-97,-146,126,-160,
  178,-89,-156,-169,127,184,39,-52,190,138,-83,60,150,-152,-140,-102,-42,181,-37,67,-162,-92]

theorem magic_hexagon_order_twelve : MagicHex 11 w12 :=
  hex_sound _ _ (by decide +kernel)

def w13 : List Int := [
  -169,178,-164,15,91,-97,51,21,-79,80,161,26,-114,133,177,-52,34,13,104,-72,-216,100,
  -184,-181,-88,120,112,-31,-68,153,-176,135,170,-206,122,101,-162,198,23,-179,46,-126,-45,201,
  224,116,-125,-82,85,-19,-221,-159,-232,-117,5,189,213,-33,-208,-131,65,-186,209,188,142,-200,
  -171,160,70,-136,-78,118,230,37,-109,-59,-148,-29,-139,-55,-167,194,-12,-203,145,218,83,-129,
  168,-42,113,-96,158,-90,195,-103,-223,98,-77,-16,225,89,6,9,-108,152,-227,193,99,-84,
  3,-141,-121,211,-119,7,-76,204,174,183,-157,43,110,4,-229,71,-1,-196,-192,58,-146,172,
  -30,-17,-69,199,-20,-86,61,-115,163,-156,87,138,-180,182,-73,-106,-57,-107,123,-165,228,130,
  -215,60,-154,95,150,-28,-81,-53,39,14,226,-155,-173,94,-27,231,-185,144,-140,63,-35,202,
  -93,-47,105,-147,-74,-127,-56,-22,220,-102,-11,-18,-233,-67,205,-124,234,212,214,-207,-54,-10,
  137,-191,143,24,-210,41,-166,128,66,62,-217,25,48,2,-222,134,36,38,75,44,111,-197,
  40,49,151,-50,-32,92,187,-149,175,219,-8,132,64,190]

theorem magic_hexagon_order_thirteen : MagicHex 12 w13 :=
  hex_sound _ _ (by decide +kernel)

def w14 : List Int := [
  192,100,34,-129,22,258,-273,17,-267,76,-199,54,38,77,-56,-102,114,244,175,-263,-44,-46,
  -98,183,72,171,-104,-226,-20,-16,-271,123,45,-266,62,50,42,131,15,135,4,249,-251,125,
  -177,-95,68,18,-229,80,14,5,53,121,-255,141,-250,25,11,41,158,94,-48,108,118,-113,
  212,33,122,-201,140,145,139,-219,3,257,-208,-109,-264,-115,-61,-197,74,-88,96,-130,-47,-55,
  224,236,-182,75,-181,246,-151,-99,232,262,-254,-24,32,-265,-73,119,-205,12,-196,-103,148,230,
  112,-39,-241,153,-116,64,163,101,128,-35,260,142,270,-133,-97,-147,-78,-234,-143,-93,82,-152,
  -28,243,220,206,-31,9,-106,-155,-36,6,-269,195,-190,149,261,-52,-211,1,-132,-272,-194,184,
  217,203,90,225,79,-187,60,-127,-70,210,66,-58,168,-107,-69,71,-57,157,-237,154,252,87,
  -63,-120,-167,-189,-228,-180,105,84,191,214,37,-136,111,-169,110,-8,193,-7,-81,-227,-213,259,
  268,-221,-138,-239,176,59,-166,-91,156,-89,202,-173,2,13,253,-165,21,126,216,204,-235,92,
  -172,49,40,26,-240,233,159,-248,-117,-51,144,-238,-170,231,218,-160,19,-207,-162,65,188,-209,
  -134,29,23,83,150,-215,186,164,-245,-174,30,185,86,-124,179,43,67,-85,-10,-178,247,-146,
  256,223,-222,-198,-161,200,242,137,-27]

theorem magic_hexagon_order_fourteen : MagicHex 13 w14 :=
  hex_sound _ _ (by decide +kernel)

def w15 : List Int := [
  33,86,-190,-115,129,238,117,247,-276,177,283,-269,-101,-164,-195,180,-277,146,77,124,-58,-270,
  64,67,17,-282,240,89,-98,56,-75,-298,-73,-141,-21,291,253,289,-196,100,170,302,-48,-112,
  -138,-36,-151,-191,40,-51,202,300,-29,-130,-92,-90,-241,246,-168,288,-61,-285,-192,87,223,-47,
  204,299,-41,-273,-175,278,-183,83,165,-228,35,-206,-32,-30,127,6,142,-116,-55,26,-18,263,
  136,-76,313,176,-159,71,-226,-108,150,-37,-232,42,-237,3,-153,189,-123,-147,-227,-91,-69,122,
  255,-118,245,152,-53,-242,194,-14,-95,-72,-306,104,81,216,172,-107,-173,272,-178,214,148,292,
  113,-265,9,154,254,229,-120,-294,212,-293,-103,-203,-60,-244,-248,284,-163,-79,133,-161,15,-114,
  -307,181,-78,-62,-279,174,27,281,-169,224,220,275,-167,259,-93,-110,-7,12,261,236,-158,-182,
  260,199,-160,205,-80,13,125,82,-126,-225,-258,-280,22,-144,88,96,-54,-235,303,-213,-49,-57,
  85,-207,24,-221,10,31,109,145,-295,-102,149,-23,264,-305,312,243,-262,-68,105,187,140,-2,
  44,-38,-308,-155,99,-208,45,63,39,-111,266,-222,251,-215,-121,-257,-179,-70,231,84,287,46,
  -166,218,311,66,143,-52,219,-119,233,-296,-34,5,-209,-186,106,1,-162,310,4,-250,-290,-230,
  -156,-193,-50,271,217,65,301,309,43,184,188,-256,185,157,-268,59,97,-211,-137,201,11,-315,
  -297,-134,210,74,304,-20,28,-267,-131,16,252,171,-135,-200,234,128,-8,-94,314,132,139,239,
  286,-274,19,-249,-197,25,198]

theorem magic_hexagon_order_fifteen : MagicHex 14 w15 :=
  hex_sound _ _ (by decide +kernel)

#print axioms sum_perm
#print axioms sum_turn
#print axioms opposite_rows
#print axioms ranked_reduction
#print axioms edge_obstruction
#print axioms fixed_zero
#print axioms singleton_obstruction
#print axioms twice_total
#print axioms total_rows
#print axioms normal_orders
#print axioms put_perm
#print axioms sorted_perm
#print axioms hex_sound
#print axioms prefix_rejected
#print axioms label_odd
#print axioms half_test
#print axioms solves_sound
#print axioms odd_tips
#print axioms magic_stars
#print axioms magic_cuboctahedron
#print axioms magic_rhombic
#print axioms solid_reduction
#print axioms circle_reduction
#print axioms magic_circles
#print axioms normal_examples
#print axioms magic_hexagon_order_twelve
#print axioms magic_hexagon_order_thirteen
#print axioms magic_hexagon_order_fourteen
#print axioms magic_hexagon_order_fifteen

-- [moonshots_unified wrapper] closing lines
end Moonshots.M6
