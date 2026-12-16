/-
Alice dealt a polynomial to each guest. "One chair short!" cried the Hatter.
Alice seated Infinity, then swapped the tea labels. Any m guests still saw
every deal once, so even raising the bill to a power made no difference.
PUNCH LINE: clifford
Not claimed: Equal radii give a spherical design of strength four.
-/

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M3

variable {F : Type} [Lean.Grind.Field F]

def x : Option F → F
  | none => 1
  | some a => a

def y : Option F → F
  | none => 0
  | some _ => 1

def det (a b : Option F) := x b * y a - y b * x a

theorem apart {a b : Option F} (h : b ≠ a) : det a b ≠ 0 := by
  cases a <;> cases b <;> simp [det, x, y] <;> grind

def ev : List F → Option F → F
  | [], _ => 0
  | c :: w, z => c * y z ^ w.length + x z * ev w z

def form (n : Nat) (f : Option F → F) :=
  ∃ w : List F, w.length = n ∧ ∀ z, ev w z = f z

theorem combine (n : Nat) (u v : F) {f g : Option F → F}
    (hf : form n f) (hg : form n g) :
    form n (fun z => u * f z + v * g z) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  suffices ∀ (s t : List F), s.length = t.length →
      form s.length (fun z => u * ev s z + v * ev t z) by
    simpa only [ha, ea, eb] using this a b (ha.trans hb.symm)
  intro s
  induction s with
  | nil =>
    intro t ht
    cases t <;> simp_all [form, ev] <;> grind
  | cons c s ih =>
    rintro (_ | ⟨d,t⟩) ht
    · simp at ht
    simp only [List.length_cons, Nat.succ.injEq] at ht
    obtain ⟨w, hw, ew⟩ := ih t ht
    refine ⟨(u*c+v*d)::w, by simp [hw], fun z => ?_⟩
    simp only [ev, hw, ew, ht]
    grind

theorem factor {n : Nat} {f : Option F → F} (a : Option F) (h : form n f) :
    form (n+1) (fun z => det a z * f z) := by
  obtain ⟨w, hw, e⟩ := h
  have hx : form (n+1) (fun z => x z * f z) :=
    ⟨0::w, by simp [hw], fun z => by simp [ev, e]; grind⟩
  have hy : form (n+1) (fun z => y z * f z) := by
    refine ⟨w ++ [0], by simp [hw], fun z => ?_⟩
    dsimp only
    rw [← e]
    clear e hw
    induction w with
    | nil => simp [ev]; grind
    | cons c w ih =>
      simp only [List.cons_append, ev, List.length_append, List.length_singleton, Lean.Grind.Semiring.pow_succ, ih]
      grind
  obtain ⟨l, hl, el⟩ := combine (n+1) (y a) (-x a) hx hy
  exact ⟨l, hl, fun z => by rw [el]; unfold det; grind⟩

def roots : List (Option F) → Option F → F
  | [], _ => 1
  | a::s, z => det a z * roots s z

theorem product_form (s : List (Option F)) :
    form (s.length+1) (roots s) ∧ ∀ z, roots s z = 0 ↔ z ∈ s := by
  induction s with
  | nil =>
    exact ⟨⟨[1], rfl, by intro; simp [roots, ev]; grind⟩, by simp [roots]; grind⟩
  | cons a s ih =>
    refine ⟨factor a ih.1, fun z => ?_⟩
    rw [roots, List.mem_cons, ← ih.2]
    by_cases e : z = a
    · subst z; unfold det; grind
    · have := apart e; grind

theorem interpolate (s : List (Option F)) (hs : s.Nodup) (t : Option F → F) :
    ∃ f, form s.length f ∧ ∀ z ∈ s, f z = t z := by
  induction s generalizing t with
  | nil => exact ⟨ev [], ⟨[], rfl, fun _ => rfl⟩, by simp⟩
  | cons a s ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hs
    obtain ⟨f,hf,hz⟩ := ih hd (fun z => t z / det a z)
    obtain ⟨hg,gz⟩ := product_form s
    have ga : roots s a ≠ 0 := fun e => ha ((gz a).mp e)
    refine ⟨_, combine _ 1 (t a / roots s a) (factor a hf) hg, ?_⟩
    intro z hm
    rcases List.mem_cons.mp hm with rfl | hn
    · unfold det; grind
    · have ne : z ≠ a := by rintro rfl; contradiction
      rw [(gz z).mpr hn, hz z hn]; have := apart ne; grind

variable {A B : Type}

def words (E : List B) : Nat → List (List B)
  | 0 => [[]]
  | n+1 => E.flatMap fun b => (words E n).map (b :: ·)

theorem member {E : List B} (all : ∀ b, b ∈ E) (n : Nat) (w : List B) :
    w ∈ words E n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words, ih, all]

theorem distinct {E : List B} (nd : E.Nodup) (n : Nat) : (words E n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    generalize words E n = W at *
    induction E with
    | nil => simp
    | cons a s is =>
      obtain ⟨ha,hs⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, is hs, ?_⟩
      · clear is
        induction W with
        | nil => simp
        | cons w l il =>
          obtain ⟨hw,hl⟩ := List.nodup_cons.mp ih
          simp [hw, il hl]
      · simp only [List.mem_map, List.mem_flatMap]
        rintro _ ⟨w,_,rfl⟩ _ ⟨b,hb,t,_,rfl⟩ e
        exact ha ((List.cons.inj e).1.symm ▸ hb)

def readback [DecidableEq A] (o : B) : List A → List B → A → B
  | a::s, b::l, z => if z = a then b else readback o s l z
  | _, _, _ => o

theorem read_map [DecidableEq A] (o : B) (s : List A) (f : A → B) (a : A)
    (h : a ∈ s) : readback o s (s.map f) a = f a := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    by_cases ha : a = b
    · simp [readback, ha]
    · simp [readback, ha, ih ((List.mem_cons.mp h).resolve_left ha)]

theorem map_read [DecidableEq A] (o : B) {s : List A} {l : List B}
    (d : s.Nodup) (h : l.length = s.length) : s.map (readback o s l) = l := by
  induction s generalizing l with
  | nil => simp_all
  | cons a s ih =>
    cases l with
    | nil => contradiction
    | cons b l =>
      obtain ⟨ha,hs⟩ := List.nodup_cons.mp d
      rw [List.map_cons, show readback o (a::s) (b::l) a = b by simp [readback]]
      congr 1
      refine Eq.trans (List.map_inj_left.mpr ?_) (ih hs (by simpa using h))
      intro z hz
      have ne : z ≠ a := by rintro rfl; contradiction
      simp [readback, ne]

theorem cover {s t : List A} (d : s.Nodup) (h : s ⊆ t)
    (e : t.length = s.length) : t.Perm s := by
  classical
  induction s generalizing t with
  | nil => simp_all
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp d
    have ht := h (List.mem_cons_self (a := a) (l := s))
    apply (List.perm_cons_erase ht).trans
    apply List.Perm.cons
    apply ih hs
    · intro z hz
      have ne : z ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ hz))
    · simp [List.length_erase_of_mem ht, e]

def rich (W : List (List B)) (T : List B → A → B) (m : Nat) :=
  ∀ s : List A, s.Nodup → s.length = m → ∀ f : A → B,
    ∃ w ∈ W, ∀ a ∈ s, T w a = f a

theorem projection (o : B) {E : List B} (nd : E.Nodup) (all : ∀ b, b ∈ E)
    {m : Nat} {T : List B → A → B} (h : rich (words E m) T m)
    {s : List A} (d : s.Nodup) (l : s.length = m) :
    ((words E m).map fun w => s.map (T w)).Perm (words E m) := by
  classical
  apply cover (distinct nd m) _ (List.length_map ..)
  intro t ht
  obtain ⟨w,hw,he⟩ := h s d l (readback o s t)
  exact List.mem_map.mpr ⟨w, hw, (List.map_inj_left.mpr he).trans
    (map_read o d (((member all m t).mp ht).trans l.symm))⟩

def total (u : List A) (g : A → Int) := (u.map g).sum

theorem total_eq {u : List A} {f g : A → Int} (h : ∀ a, f a = g a) :
    total u f = total u g := by rw [funext h]

theorem total_perm {u v : List A} (g : A → Int) (h : u.Perm v) :
    total u g = total v g := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ h k => exact h.trans k

theorem pad {D : List A} (hd : D.Nodup) {m : Nat} (hm : m ≤ D.length)
    {s : List A} (hs : s.Nodup) (hl : s.length ≤ m) :
    ∃ t : List A, t.Nodup ∧ t.length = m ∧ s ⊆ t := by
  by_cases e : s.length = m
  · exact ⟨s, hs, e, fun _ h => h⟩
  have : ∃ a, a ∈ D ∧ a ∉ s := by
    apply Classical.byContradiction; intro h
    have inc : D ⊆ s := fun a ha => Classical.byContradiction fun hn => h ⟨a, ha, hn⟩
    have := hd.length_le_of_subset inc
    omega
  obtain ⟨a,_,ha⟩ := this
  obtain ⟨t,dt,lt,it⟩ := pad hd hm (List.nodup_cons.mpr ⟨ha,hs⟩) (by simp; omega)
  exact ⟨t,dt,lt,fun _ h => it (List.mem_cons_of_mem _ h)⟩
termination_by m - s.length
decreasing_by simp; omega

def bill (digit : A → B → Int) (r : List A) (f : A → B) :=
  1 + total r (fun a => digit a (f a))

theorem total_add (l : List A) (f g : A → Int) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l <;> simp [total] at * <;> omega

theorem step (W : List (List B)) (T : List B → A → B)
    (digit : A → B → Int) (r : List A) (p : Nat) (g : (A → B) → Int) :
    total W (fun w => bill digit r (T w) ^ (p+1) * g (T w)) =
    total W (fun w => bill digit r (T w) ^ p * g (T w)) +
    total r (fun a => total W (fun w =>
      bill digit r (T w) ^ p * (digit a (T w a) * g (T w)))) := by
  have aux (f : A → B) :
      bill digit r f ^ (p+1) * g f = bill digit r f ^ p * g f +
        total r (fun a => bill digit r f ^ p * (digit a (f a) * g f)) := by
    rw [Int.pow_succ, Int.mul_assoc]
    generalize bill digit r f ^ p = c
    unfold bill
    induction r with
    | nil => simp [total]
    | cons a s ih => simp [total] at *; grind
  simp only [aux, total_add]
  congr 1
  induction W with
  | nil => clear aux; induction r <;> simp [total] at * <;> omega
  | cons w l ih =>
    have cons {C : Type} (a : C) (s : List C) (f : C → Int) :
        total (a::s) f = f a + total s f := by simp [total]
    simp only [cons, total_add, ih]

theorem moments (o : B) {E : List B} (digit : A → B → Int) (nd : E.Nodup)
    (all : ∀ b, b ∈ E) {D : List A} (hd : D.Nodup) {m : Nat} (hm : m ≤ D.length)
    {T U : List B → A → B} (ht : rich (words E m) T m) (hu : rich (words E m) U m)
    (r : List A) (p : Nat) {s : List A} (hs : s.Nodup) (l : s.length + p ≤ m)
    (g : (A → B) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f') :
    total (words E m) (fun w => bill digit r (T w) ^ p * g (T w)) =
    total (words E m) (fun w => bill digit r (U w) ^ p * g (U w)) := by
  classical
  induction p generalizing s g with
  | zero =>
    obtain ⟨t,dt,lt,it⟩ := pad hd hm hs (by omega)
    have aux (V : List B → A → B) (hv : rich (words E m) V m) :
        total (words E m) (fun w => g (V w)) =
        total (words E m) (fun v => g (readback o t v)) := by
      refine Eq.trans ?_ (total_perm _ (projection o nd all hv dt lt))
      unfold total
      rw [List.map_map]
      congr 1
      apply List.map_inj_left.mpr
      intro w _
      exact hg _ _ (fun a ha => (read_map _ _ _ _ (it ha)).symm)
    simpa using (aux T ht).trans (aux U hu).symm
  | succ p ih =>
    rw [step, step, ih hs (by omega) g hg]
    congr 1
    apply total_eq
    intro a
    by_cases ha : a ∈ s
    · apply ih hs (by omega) (fun f => digit a (f a) * g f)
      intro f f' he
      rw [hg f f' he, he a ha]
    · apply ih (List.nodup_cons.mpr ⟨ha,hs⟩) (by simp; omega) (fun f => digit a (f a) * g f)
      intro f f' he
      rw [hg f f' (fun b hb => he b (by simp [hb])), he a (by simp)]

variable {E : List F} {m : Nat}

theorem full (all : ∀ b, b ∈ E) (m : Nat) : rich (words E m) ev m := by
  intro s hs l t
  obtain ⟨f,⟨w,hw,ew⟩,e⟩ := interpolate s hs t
  exact ⟨w, (member all m w).mpr (hw.trans l), fun z h => (ew z).trans (e z h)⟩

theorem mds (nd : E.Nodup) (all : ∀ b, b ∈ E) {s : List (Option F)}
    (hs : s.Nodup) (l : s.length = m) :
    ((words E m).map fun w => s.map (ev w)).Perm (words E m) :=
  projection 0 nd all (full all m) hs l

def deck (e : List F) := none :: e.map some

omit [Lean.Grind.Field F] in
theorem deck_ok (nd : E.Nodup) : (deck E).Nodup ∧ (deck E).length = E.length + 1 := by
  have h : (E.map some).Nodup := by
    induction E with
    | nil => simp
    | cons b e ih =>
      obtain ⟨hb,he⟩ := List.nodup_cons.mp nd
      simp [hb, ih he]
  simp [deck, h]

theorem clifford (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1)
    (digit : Option F → F → Int) (r : List (Option F)) (p : Nat)
    {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m)
    (g : (Option F → F) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f')
    (d : Option F → F) (fix : ∀ a ∈ r, d a = 0) :
    total (words E m) (fun w => bill digit r (ev w) ^ p * g (ev w)) =
    total (words E m) (fun w => bill digit r (ev w) ^ p * g (fun a => ev w a + d a)) := by
  let U := fun (w : List F) a => ev w a + d a
  have hu : rich (words E m) U m := by
    intro t dt lt f
    obtain ⟨w,hw,he⟩ := full all m t dt lt (fun a => f a - d a)
    exact ⟨w,hw,fun a ha => by unfold U; rw [he a ha]; grind⟩
  rw [moments 0 digit nd all (deck_ok nd).1 (by rw [(deck_ok nd).2]; exact hm)
    (full all m) hu r p hs l g hg]
  apply total_eq
  intro w
  have hb : bill digit r (U w) = bill digit r (ev w) := by
    unfold bill total
    congr 2
    apply List.map_inj_left.mpr
    intro a ha
    unfold U
    rw [fix a ha, Lean.Grind.Semiring.add_zero]
  rw [hb]

def fibre [DecidableEq F] (s : List (Option F)) (u f : Option F → F) : Int :=
  if s.map f = s.map u then 1 else 0

theorem slices [DecidableEq F] (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1)
    (digit : Option F → F → Int) (r : List (Option F)) (p : Nat)
    {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m)
    (dis : ∀ a ∈ r, a ∉ s) (u v : Option F → F) :
    total (words E m) (fun w => bill digit r (ev w) ^ p * fibre s u (ev w)) =
    total (words E m) (fun w => bill digit r (ev w) ^ p * fibre s v (ev w)) := by
  let d := fun a => if a ∈ s then u a - v a else 0
  rw [clifford nd all hm digit r p hs l (fibre s u)
    (by intro f f' e; unfold fibre; rw [List.map_inj_left.mpr e])
    d (by intro a ha; simp [d, dis a ha])]
  apply total_eq
  intro w
  unfold fibre
  simp only [List.map_inj_left]
  congr 1
  have h : (∀ a ∈ s, ev w a + d a = u a) ↔ (∀ a ∈ s, ev w a = v a) := by
    constructor <;> intro e a ha <;> specialize e a ha <;> simp [d, ha] at * <;> grind
  simp only [h]

theorem cauchy (s : List (Option F)) (a : Option F) (ha : a ∉ s) :
    ∃ w : List F, w.length = s.length+1 ∧ ev w a = roots s a ∧ ev w a ≠ 0 ∧
      (∀ z ∈ s, ev w z = 0) ∧
      ∀ z ∉ a::s, ev w z / roots (a::s) z = (det a z)⁻¹ := by
  obtain ⟨⟨w,h,e⟩,hz⟩ := product_form s
  refine ⟨w,h,e a,by rw [e]; exact fun he => ha ((hz a).mp he),fun z h' => (e z).trans ((hz z).mpr h'), ?_⟩
  intro z hn
  have ne : roots (a::s) z ≠ 0 := fun he => hn (((product_form _).2 z).mp he)
  rw [e, roots]
  rw [roots] at ne
  have hh := apart (show z ≠ a from fun he => hn (by simp [he]))
  grind

theorem unique {l : List A} {f : A → B} (h : (l.map f).Nodup)
    {a b : A} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (hz (List.mem_map.mpr ⟨_,hb,e.symm⟩))
    · exact False.elim (hz (List.mem_map.mpr ⟨_,ha1,e⟩))
    · exact ih hl ha1 hb

theorem distance (nd : E.Nodup) (all : ∀ b, b ∈ E) {s : List (Option F)}
    (hs : s.Nodup) (l : s.length = m) {u v : List F} (hu : u.length = m)
    (hv : v.length = m) (he : ∀ z ∈ s, ev u z = ev v z) : u = v :=
  unique ((mds nd all hs l).nodup_iff.mpr (distinct nd m))
    ((member all _ _).mpr hu) ((member all _ _).mpr hv) (List.map_inj_left.mpr he)

theorem no_descent (label : A → Int) (shift : A → A)
    (inj : ∀ a b, label a = label b → a = b) (a : A) (h : shift a ≠ a) :
    label (shift a) ≠ label a := fun e => h (inj _ _ e)

def radial (a b c u v : Int) := (4*a+b)*u + (b+4*c)*v
def quartic (a b c u v : Int) := a*u*u + b*u*v + c*v*v

theorem obstruction : (∀ u v, radial 1 (-4) 1 u v = 0) ∧
    ∀ n : Int, 0 < n → n * quartic 1 (-4) 1 1 1 ≠ 0 := by
  constructor
  · intro u v; unfold radial; grind
  · intro n hn; unfold quartic; omega

theorem nasik3 (a b c d e f g h i k : Int)
    (r : a+b+c=k) (u : a+d+g=k) (v : a+e+i=k) (w : a+f+h=k)
    (j : b+e+h=k) (l : b+f+g=k) (t : b+d+i=k) : a = b := by omega

def square (x y : Nat) := 1 + (x+2*y)%5 + 5*((2*x+y)%5)
def line (b u v : Nat) := ((List.range 5).map fun t =>
  square (u*t) (b+v*t)).sum

theorem nasik5 :
    (List.range' 1 25).all (fun n =>
      ((List.range 5).flatMap fun x => (List.range 5).map (square x)).contains n) = true ∧
    (List.range 5).all (fun b => ((List.range 5).map (square b)).sum == 65 &&
      line b 1 0 == 65 && line b 1 1 == 65 && line b 1 4 == 65) = true := by decide

def encode (m : Nat) (s : List (Option F)) (w : List F) :=
  if w.length = m then some (s.map (ev w)) else none

theorem reject (s : List (Option F)) (w : List F) (bad : w.length ≠ m) :
    encode m s w = none := by simp [encode,bad]

theorem cancellation (W : List A) (D : List B) (ne : D ≠ [])
    (f : A → Int) (h : A → B → Int) (zero : ∀ w, total D (h w) = 0)
    (eq : ∀ b, total W f = total W (fun w => h w b)) : total W f = 0 := by
  have sum : total D (fun b => total W (fun w => h w b)) = 0 := by
    clear eq
    induction W with
    | nil => clear ne zero; induction D <;> simp [total] at * <;> omega
    | cons a l ih =>
      have e (b : B) : total (a::l) (fun w => h w b) =
          h a b + total l (fun w => h w b) := by simp [total]
      simp only [e, total_add, zero, ih, Int.add_zero]
  have c (l : List B) : total l (fun b => total W (fun w => h w b)) =
      (l.length : Int) * total W f := by
    induction l with
    | nil => simp [total]
    | cons b l ih =>
      have e (g : B → Int) : total (b::l) g = g b + total l g := by simp [total]
      rw [e, ← eq, ih, List.length_cons]; grind
  rw [c] at sum
  have len : (D.length : Int) ≠ 0 := by cases D <;> simp_all <;> omega
  exact (Int.mul_eq_zero.mp sum).resolve_left len

theorem harmonic (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1)
    (digit : Option F → F → Int) (r : List (Option F)) (p : Nat)
    {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m)
    (g : (Option F → F) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f')
    (d : F → Option F → F) (fix : ∀ b a, a ∈ r → d b a = 0)
    (zero : ∀ f : Option F → F, total E (fun b => g (fun a => f a + d b a)) = 0) :
    total (words E m) (fun w => bill digit r (ev w) ^ p * g (ev w)) = 0 := by
  have ne : E ≠ [] := by intro e; have := all 0; simp [e] at this
  apply cancellation _ E ne _ (fun w b =>
    bill digit r (ev w) ^ p * g (fun a => ev w a + d b a)) _
    (fun b => clifford nd all hm digit r p hs l g hg (d b) (fix b))
  intro w
  have mul (u : List F) (c : Int) (f : F → Int) :
      total u (fun b => c * f b) = c * total u f := by
    induction u <;> simp [total] at * <;> grind
  rw [mul E _ (fun b => g (fun a => ev w a + d b a)), zero, Int.mul_zero]

def keep [DecidableEq B] (b : B) : List B → List (List B)
  | [] => []
  | a::s => if a = b then [s] else []

theorem gauge [DecidableEq F] (nd : E.Nodup) (all : ∀ b, b ∈ E)
    (a : Option F) (s : List (Option F)) (h : (a::s).Nodup) (b : F) :
    ((words E (s.length+1)).flatMap (fun w =>
      if ev w a = b then [s.map (ev w)] else [])).Perm (words E s.length) := by
  have aux (W : List (List F)) (l : List F) (d : l.Nodup) :
      (l.flatMap fun c => W.map (c::·)).flatMap (keep b) =
      if b ∈ l then W else [] := by
    induction l with
    | nil => simp
    | cons c l ih =>
      obtain ⟨hc,hl⟩ := List.nodup_cons.mp d
      rw [List.flatMap_cons, List.flatMap_append, ih hl, List.flatMap_map]
      by_cases e : c = b
      · subst c; simp [keep, hc]
      · simp [keep,e,Ne.symm e]
  have p := (mds nd all h rfl).flatMap_right (keep b)
  rw [List.flatMap_map, show (words E (a::s).length).flatMap (keep b) =
    words E s.length by rw [List.length_cons,words,aux _ _ nd,ite_eq_left (all b)]] at p
  exact p

theorem family (nd : E.Nodup) (all : ∀ b, b ∈ E) (size : 2*m ≤ E.length+1) :
    ∃ L : List (Option F), L.Nodup ∧ L.length = 2*m ∧
      ∀ s : List (Option F), s ⊆ L → s.Nodup → s.length = m →
        ((words E m).map fun w => s.map (ev w)).Perm (words E m) := by
  obtain ⟨d,e⟩ := deck_ok nd
  exact ⟨(deck E).take (2*m), d.sublist (List.take_sublist ..),
    by rw [List.length_take, e, Nat.min_eq_left size], fun _ _ h l => mds nd all h l⟩

theorem zonal (c : List Int) (r : Int) (h : c.sum = 0) :
    total c (fun a => a * r) = 0 := by
  have aux (l : List Int) : total l (fun a => a * r) = l.sum * r := by
    induction l <;> simp [total] at * <;> grind
  rw [aux, h, Int.zero_mul]

theorem odd_mode (s : List A) (u v : A → Nat)
    (h : (s.map fun a => u a + v a).sum % 2 = 1) : ∃ a, u a ≠ v a := by
  apply Classical.byContradiction
  intro hn
  have e : u = v := funext fun a => Classical.byContradiction fun ne => hn ⟨a,ne⟩
  have even (l : List A) : (l.map fun a => u a + v a).sum % 2 = 0 := by
    subst v
    induction l <;> simp <;> omega
  have := even s
  omega

theorem affine_limit {e s : List B} (all : ∀ b, b ∈ e) (d : s.Nodup)
    (size : e.length+1 = s.length) : False := by
  have := d.length_le_of_subset (show s ⊆ e from fun b _ => all b)
  omega

def sample := (words [0,1,2] 2).map fun w => match w with
  | [a,b] => some [a,(a+b)%3,(a+2*b)%3,b]
  | _ => none

theorem known_code : sample =
    [some [0,0,0,0],some [0,1,2,1],some [0,2,1,2],
     some [1,1,1,0],some [1,2,0,1],some [1,0,2,2],
     some [2,2,2,0],some [2,0,1,1],some [2,1,0,2]] := by decide

def radix (q : Nat) (d : A → Nat) : List A → Nat
  | [] => 0
  | a::s => d a + q * radix q d s

theorem labels (q : Nat) (d : A → Nat) (small : ∀ a, d a < q)
    (inj : ∀ a b, d a = d b → a = b) (s : List A) :
    1 + radix q d s ≤ q ^ s.length ∧
    ∀ t, t.length = s.length → 1 + radix q d s = 1 + radix q d t → s = t := by
  induction s with
  | nil =>
    constructor
    · simp [radix]
    · intro t h _; simp_all
  | cons a s ih =>
    have ha := small a
    constructor
    · rw [radix, List.length_cons, Nat.pow_succ, Nat.mul_comm (q ^ s.length)]
      have h := Nat.mul_le_mul_left q ih.1
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    · rintro (_ | ⟨b,t⟩) ht e
      · contradiction
      have hb := small b
      simp only [radix] at e
      have h : radix q d s = radix q d t := by
        apply Nat.le_antisymm <;> apply Nat.le_of_not_gt <;> intro hn
        · have h := Nat.mul_le_mul_left q hn
          rw [Nat.mul_succ] at h
          omega
        · have h := Nat.mul_le_mul_left q hn
          rw [Nat.mul_succ] at h
          omega
      rw [h] at e
      rw [inj a b (by omega), ih.2 t (by simpa using ht) (by rw [h])]

#print axioms labels
#print axioms affine_limit
#print axioms interpolate
#print axioms projection
#print axioms moments
#print axioms mds
#print axioms family
#print axioms distance
#print axioms cauchy
#print axioms clifford
#print axioms slices
#print axioms harmonic
#print axioms gauge
#print axioms no_descent
#print axioms zonal
#print axioms odd_mode
#print axioms obstruction
#print axioms nasik3
#print axioms nasik5
#print axioms reject
#print axioms known_code

-- [moonshots_unified wrapper] closing lines
end Moonshots.M3
