/-
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter)

THE TRIAL OF THE SEVEN MOONSHOTS. The King of Hearts presided; the White Rabbit read the charge:
"That seven shapes did claim to be magic along every line they own, at several powers at once."
"Consider your verdict," said the King. "Not yet!" said the Rabbit. "There are seven witnesses."

First witness, the Caterpillar, growing longer on every puff: every cube of every dimension with
all sides d, over any finite field, is perfectly multimagic once d is large enough; so are the
6-cube and the 7-cube, every box whose sides stay within a fixed ratio, and the d by 2d rectangle
along its rows and columns. On the way out he dropped two small refusals: a grid whose rows and
columns all add to the same b must be square, and two different pairs cannot share both their sum
and their sum of squares.
Second witness, the Mock Turtle, swimming down Sierpinski's stairs: on the digit-address lines of
every Good rule list the powers agree, and so do the simplex, pentachoron, carpet, Vicsek, dust and
Menger families of those addresses; and on a pentachoron edge of power-of-two length, the fourth
powers never balance.
Third witness, the Cheshire Cat on a Clifford torus: any m of its 2m points read every message once,
the tea bill is unchanged by shifting the unread places, a 5 by 5 Nasik square adds to 65 on all
its twenty lines, and a 3 by 3 one cannot.
Fourth witness, the Hatter, stirring two pots of a honeycomb: the festival theorem; every
non-trivial lattice line tastes the same at every power up to P; the clipped corners, the clipped
triangle and the unequal partitions taste different.
Fifth witness, the Dormouse, asleep in a hypertime crystal: the three searches say yes exactly when
a magic labelling exists, and the 2 by 2 binary grid cannot be magic in both axis directions.
Sixth witness, the Duchess, with hexagonal pepper pots: centred magic hexagons of orders 12, 13, 14
and 15, magic stars of 6, 8 and 10 points, a cuboctahedron, a rhombic dodecahedron and concentric
circles; and the consecutive-integer hexagon only of orders 1 and 3.
Seventh witness, the Gryphon, reading a Latin series backwards: the seating chart and the menu are
the same table read two ways, strength makes Latin, and XOR has strength one without being Latin.

"Sentence first, verdict afterwards!" cried the Queen. "No," said the kernel, which had read every
line of every witness, "verdict first, and the verdict is a conjunction." Nobody could shout
"Off with its proof!", because no unproved gap, no new postulate and no trusted evaluator had been brought into court.

PUNCH LINE: moonshots_ultra_funny_unified_multimagic. The verdict: every witness is exactly what it
says, and not one word more.
Not claimed: the "REFUTED for all sizes" verdict of the first answer (argued on paper), diagonals across unequal sides, boxes of unbounded aspect ratio, and a sharp threshold; the geometric identification of the digit-address families with the Euclidean Sierpinski gasket, carpet, Vicsek fractal and Menger sponge (the Vicsek theorem is an alias of the pentachoron one) and Euclidean straight-line magic on them; spherical-harmonic multimagic on S^(2m-1) beyond the finite tests, the torus Fourier and CP^(m-1) readings, and the general cyclic Nasik classification; the named-shape instances E8, Leech, FCC, BCC, A_n, D_n, hexagon and triangular lattices, the map from clipped shapes to the obstruction hypotheses, and any prescribed small order such as side 64; the general hypertime-crystal existence over every field and dimension, "every nonzero set works at an enlarged side", and walks with carries or knots; the geometric identification of the star, solid and circle incidence tables, and hexagons of order 16 and up; the map from the Latin and table abstractions to the original objects, the sharpness constructions, the counts, and the existence of a filling for every shape.
-/

import Moonshots.M1
import Moonshots.M2
import Moonshots.M3
import Moonshots.M4
import Moonshots.M5
import Moonshots.M6
import Moonshots.M7

/-! # Moonshots_Ultra_Funny_Unified_Multi_Magic (assembled 2026-12-15)

ONE master theorem: the conjunction of the machine-checked main results of seven verified answers
(modules Moonshots.M1 .. Moonshots.M7: each answer's own .lean file, unchanged except for one added
namespace line and its closing lines). Each conjunct is the statement of the named theorem, copied
verbatim from the answer, under the answer's own `open` lines, with the section variables it uses
written as leading binders (as Lean itself reports them). Only statements listed under `proved` by the
independent readers enter. -/

namespace MoonshotsUltraFunnyUnifiedMultiMagic

-- the binder names of the copied statements are kept verbatim; the unused-variable linter would flag each one
set_option linter.unusedVariables false in
theorem moonshots_ultra_funny_unified_multimagic :
    -- M1
    -- (M1) six
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (K : Type) [Field K] [Fintype K] (P : ℕ),
      ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin 6 => d)) ∧
    -- (M1) seven
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (K : Type) [Field K] [Fintype K] (P : ℕ),
      ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin 7 => d)) ∧
    -- (M1) cubes
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (K : Type) [Field K] [Fintype K] (D P : ℕ) [NeZero D],
      ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin D => d)) ∧
    -- (M1) allLargePowers
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (K : Type) [Field K] [Fintype K] (D P c : ℕ) [NeZero D],
      ∀ᶠ d : ℕ in atTop, ∀ w : Fin D → ℕ, (∀ i, d ≤ w i) →
      (∑ i, w i) ≤ c*d → Box K P w) ∧
    -- (M1) orthotopes
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ {P D d : ℕ} (K : Type) [Field K] [Fintype K] [NeZero D] (w : Fin D → ℕ) (hd : 0 < d) (lo : ∀ i, d ≤ w i) (h : 3^D * ((∑ i, w i)^P * Fintype.card K ^ P) + 1 < Fintype.card K ^ d),
      Box K P w) ∧
    -- (M1) rectangles
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (K : Type) [Field K] [Fintype K] (P : ℕ),
      ∀ᶠ d : ℕ in atTop, Box K P ![d,2*d]) ∧
    -- (M1) rawImpossible
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ {A B : Type} [Fintype A] [Fintype B] (C : A × B → ℕ) (b : ℕ) (hb : 0 < b) (hne : Fintype.card A ≠ Fintype.card B) (rows : ∀ x, ∑ y, C (x,y) = b) (cols : ∀ y, ∑ x, C (x,y) = b),
      False) ∧
    -- (M1) shortSide
    (open Moonshots.M1.Tea Finset Module Filter in open scoped BigOperators Classical in
      ∀ (a b c d : ℕ) (i : a ≠ c) (j : a ≠ d) (h : a+b=c+d) (g : a^2+b^2=c^2+d^2),
      False) ∧
    -- M2
    -- (M2) fractal_magic
    (open Moonshots.M2 List in
      ∀ {q p : ℕ} {t : List Moonshots.M2.Rule} (h : Good q t p),
      Perfect q t p) ∧
    -- (M2) canonical
    (open Moonshots.M2 List in
      ∀ (q n : Nat),
      Perfect q (schedule q n) n) ∧
    -- (M2) vector_magic
    (open Moonshots.M2 List in
      ∀ (b d : Nat) (hb : 0 < b) (s : List Bool),
      Perfect (b^d) (directions b d s) (s.count true)) ∧
    -- (M2) simplex
    (open Moonshots.M2 List in
      ∀ (D : Nat),
      Family (D+1) 1) ∧
    -- (M2) pentachoron
    (open Moonshots.M2 List in
      Family 5 1) ∧
    -- (M2) carpet
    (open Moonshots.M2 List in
      Family 2 3) ∧
    -- (M2) vicsek
    (open Moonshots.M2 List in
      Family 5 1) ∧
    -- (M2) dust
    (open Moonshots.M2 List in
      ∀ (D : Nat),
      Family 2 D) ∧
    -- (M2) menger
    (open Moonshots.M2 List in
      ∀ (b d : Nat) (hb : 0 < b),
      Family b d) ∧
    -- (M2) line_size
    (open Moonshots.M2 List in
      ∀ (q : Nat) (t : List Rule) (a : Nat),
      (line q t a).length = q^t.length) ∧
    -- (M2) run_sound
    (open Moonshots.M2 List in
      ∀ (b d : Nat) (s : List Bool) (a : Nat) (l : List Nat) (h : run b d s a = some l),
      l.length = (b^d)^s.length ∧ ∀ k, k ≤ s.count true →
      b^d * moment l k = moment (range' 1 ((b^d)^(s.length+1))) k) ∧
    -- (M2) rejection
    (open Moonshots.M2 List in
      ∀ (b d : Nat) (s : List Bool) (a : Nat),
      run b d s a = none ↔ b < 2 ∨ d = 0 ∨ b^d ≤ a) ∧
    -- (M2) edge_obstruction
    (open Moonshots.M2 List in
      ∀ (n m z : Nat) (hn : 0 < n) (hd : 5 ∣ n) (h : n*z = m * moment (range' 1 n) 4),
      5 ∣ m) ∧
    -- (M2) pentachoron_edge
    (open Moonshots.M2 List in
      ∀ (L k z : Nat),
      5^(L+1)*z ≠ 2^k * moment (range' 1 (5^(L+1))) 4) ∧
    -- M3
    -- (M3) family
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} (nd : E.Nodup) (all : ∀ b, b ∈ E) (size : 2*m ≤ E.length+1),
      ∃ L : List (Option F), L.Nodup ∧ L.length = 2*m ∧
      ∀ s : List (Option F), s ⊆ L → s.Nodup → s.length = m →
      ((words E m).map fun w => s.map (ev w)).Perm (words E m)) ∧
    -- (M3) distance
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} (nd : E.Nodup) (all : ∀ b, b ∈ E) {s : List (Option F)} (hs : s.Nodup) (l : s.length = m) {u v : List F} (hu : u.length = m) (hv : v.length = m) (he : ∀ z ∈ s, ev u z = ev v z),
      u = v) ∧
    -- (M3) mds
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} (nd : E.Nodup) (all : ∀ b, b ∈ E) {s : List (Option F)} (hs : s.Nodup) (l : s.length = m),
      ((words E m).map fun w => s.map (ev w)).Perm (words E m)) ∧
    -- (M3) cauchy
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] (s : List (Option F)) (a : Option F) (ha : a ∉ s),
      ∃ w : List F, w.length = s.length+1 ∧ ev w a = roots s a ∧ ev w a ≠ 0 ∧
      (∀ z ∈ s, ev w z = 0) ∧
      ∀ z ∉ a::s, ev w z / roots (a::s) z = (det a z)⁻¹) ∧
    -- (M3) labels
    (open Moonshots.M3 in
      ∀ {A : Type} (q : Nat) (d : A → Nat) (small : ∀ a, d a < q) (inj : ∀ a b, d a = d b → a = b) (s : List A),
      1 + radix q d s ≤ q ^ s.length ∧
      ∀ t, t.length = s.length → 1 + radix q d s = 1 + radix q d t → s = t) ∧
    -- (M3) clifford
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1) (digit : Option F → F → Int) (r : List (Option F)) (p : Nat) {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m) (g : (Option F → F) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f') (d : Option F → F) (fix : ∀ a ∈ r, d a = 0),
      total (words E m) (fun w => bill digit r (ev w) ^ p * g (ev w)) =
      total (words E m) (fun w => bill digit r (ev w) ^ p * g (fun a => ev w a + d a))) ∧
    -- (M3) slices
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} [DecidableEq F] (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1) (digit : Option F → F → Int) (r : List (Option F)) (p : Nat) {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m) (dis : ∀ a ∈ r, a ∉ s) (u v : Option F → F),
      total (words E m) (fun w => bill digit r (ev w) ^ p * fibre s u (ev w)) =
      total (words E m) (fun w => bill digit r (ev w) ^ p * fibre s v (ev w))) ∧
    -- (M3) harmonic
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} {m : ℕ} (nd : E.Nodup) (all : ∀ b, b ∈ E) (hm : m ≤ E.length + 1) (digit : Option F → F → Int) (r : List (Option F)) (p : Nat) {s : List (Option F)} (hs : s.Nodup) (l : s.length + p ≤ m) (g : (Option F → F) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f') (d : F → Option F → F) (fix : ∀ b a, a ∈ r → d b a = 0) (zero : ∀ f : Option F → F, total E (fun b => g (fun a => f a + d b a)) = 0),
      total (words E m) (fun w => bill digit r (ev w) ^ p * g (ev w)) = 0) ∧
    -- (M3) moments
    (open Moonshots.M3 in
      ∀ {A B : Type} (o : B) {E : List B} (digit : A → B → Int) (nd : E.Nodup) (all : ∀ b, b ∈ E) {D : List A} (hd : D.Nodup) {m : Nat} (hm : m ≤ D.length) {T U : List B → A → B} (ht : rich (words E m) T m) (hu : rich (words E m) U m) (r : List A) (p : Nat) {s : List A} (hs : s.Nodup) (l : s.length + p ≤ m) (g : (A → B) → Int) (hg : ∀ f f', (∀ a ∈ s, f a = f' a) → g f = g f'),
      total (words E m) (fun w => bill digit r (T w) ^ p * g (T w)) =
      total (words E m) (fun w => bill digit r (U w) ^ p * g (U w))) ∧
    -- (M3) zonal
    (open Moonshots.M3 in
      ∀ (c : List Int) (r : Int) (h : c.sum = 0),
      total c (fun a => a * r) = 0) ∧
    -- (M3) odd_mode
    (open Moonshots.M3 in
      ∀ {A : Type} (s : List A) (u v : A → Nat) (h : (s.map fun a => u a + v a).sum % 2 = 1),
      ∃ a, u a ≠ v a) ∧
    -- (M3) gauge
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {E : List F} [DecidableEq F] (nd : E.Nodup) (all : ∀ b, b ∈ E) (a : Option F) (s : List (Option F)) (h : (a::s).Nodup) (b : F),
      ((words E (s.length+1)).flatMap (fun w =>
      if ev w a = b then [s.map (ev w)] else [])).Perm (words E s.length)) ∧
    -- (M3) reject
    (open Moonshots.M3 in
      ∀ {F : Type} [Lean.Grind.Field F] {m : ℕ} (s : List (Option F)) (w : List F) (bad : w.length ≠ m),
      encode m s w = none) ∧
    -- (M3) known_code
    (open Moonshots.M3 in
      sample =
      [some [0,0,0,0],some [0,1,2,1],some [0,2,1,2],
      some [1,1,1,0],some [1,2,0,1],some [1,0,2,2],
      some [2,2,2,0],some [2,0,1,1],some [2,1,0,2]]) ∧
    -- (M3) nasik5
    (open Moonshots.M3 in
      (List.range' 1 25).all (fun n =>
      ((List.range 5).flatMap fun x => (List.range 5).map (square x)).contains n) = true ∧
      (List.range 5).all (fun b => ((List.range 5).map (square b)).sum == 65 &&
      line b 1 0 == 65 && line b 1 1 == 65 && line b 1 4 == 65) = true) ∧
    -- (M3) affine_limit
    (open Moonshots.M3 in
      ∀ {B : Type} {e s : List B} (all : ∀ b, b ∈ e) (d : s.Nodup) (size : e.length+1 = s.length),
      False) ∧
    -- (M3) no_descent
    (open Moonshots.M3 in
      ∀ {A : Type} (label : A → Int) (shift : A → A) (inj : ∀ a b, label a = label b → a = b) (a : A) (h : shift a ≠ a),
      label (shift a) ≠ label a) ∧
    -- (M3) obstruction
    (open Moonshots.M3 in
      (∀ u v, radial 1 (-4) 1 u v = 0) ∧
      ∀ n : Int, 0 < n → n * quartic 1 (-4) 1 1 1 ≠ 0) ∧
    -- (M3) nasik3
    (open Moonshots.M3 in
      ∀ (a b c d e f g h i k : Int) (r : a+b+c=k) (u : a+d+g=k) (v : a+e+i=k) (w : a+f+h=k) (j : b+e+h=k) (l : b+f+g=k) (t : b+d+i=k),
      a = b) ∧
    -- M4
    -- (M4) normal
    (open Moonshots.M4.Tea Finset in
      ∀ {R A : Type} {q : ℕ} [Fintype R] [Fintype A] (e : A ≃ Fin q) (l : List R) (all : ∀ i, i ∈ l) (len : l.length = Fintype.card R),
      ∃ E : (R → A) ≃ Fin (q ^ l.length), ∀ z, (E z).val = rank e z l) ∧
    -- (M4) wonderland
    (open Moonshots.M4.Tea Finset in
      ∀ {R A X : Type} {q P : ℕ} [AddCommGroup A] [AddCommGroup X] [Fintype X] (e : A ≃ Fin q) (l : List R) (c : ℕ) (B D : X → R → A) (hb : Strong P B) (hd : Strong P D) (a b : R → A) (k : ℕ) (hk : k ≤ P),
      ∑ x, (c + rank e (a + B x) l)^k = ∑ x, (c + rank e (b + D x) l)^k) ∧
    -- (M4) reversible
    (open Moonshots.M4.Tea Finset in
      ∀ {R K T : Type} [Field K] [Fintype T] (read : R → T → R),
      Function.Bijective (mix (K := K) read)) ∧
    -- (M4) linearMix
    (open Moonshots.M4.Tea Finset in
      ∀ {R K T : Type} [Field K] [Fintype T] (read : R → T → R) (z w : R → K × K),
      mix read (z + w) = mix read z + mix read w) ∧
    -- (M4) twoPots
    (open Moonshots.M4.Tea Finset in
      ∀ {R : Type} {P : ℕ} {K T L : Type} [Field K] [Fintype T] (read : R → T → R) (pos : R → L) (d : R → K) (h : Private read pos d P),
      Strong P (fun x => mix read (ray pos d x))) ∧
    -- (M4) lattice
    (open Moonshots.M4.Tea Finset in
      ∀ {P : ℕ} {K : Type} [Field K] {I U H : Type} [Field H] [Fintype I] [Fintype U] (slope : I × I × U ↪ H) (point : I × U ↪ H) (size : 2 * P < Fintype.card U) (v : I → K) (active : ∃ j, v j ≠ 0),
      Strong P (fun x => mix (tap slope point) (ray Prod.snd (fun r => v r.1) x))) ∧
    -- (M4) faithful
    (open Moonshots.M4.Tea Finset in
      ∀ {K : Type} [Field K] {I U H : Type} (v : I → K) (hv : ∃ i, v i ≠ 0) (a : Row I U H → K × K),
      Function.Injective (line v a)) ∧
    -- (M4) festival
    (open Moonshots.M4.Tea Finset in
      ∀ {q P : ℕ} {K : Type} [Field K] {I U H : Type} [Field H] [Fintype I] [Fintype U] (slope : I × I × U ↪ H) (point : I × U ↪ H) [Fintype H] [Fintype K] [DecidableEq I] [DecidableEq U] [DecidableEq H] (size : 2 * P < Fintype.card U) (e : K × K ≃ Fin q) (l : List (Row I U H)) (all : ∀ i, i ∈ l) (len : l.length = Fintype.card (Row I U H)),
      ∃ E : (Row I U H → K × K) ≃ Fin (q ^ l.length),
      (∀ z, (E z).val = rank e (mix (tap slope point) z) l) ∧
      ∀ v w : I → K, (∃ i, v i ≠ 0) → (∃ i, w i ≠ 0) →
      ∀ a b : Row I U H → K × K, ∀ c k : ℕ, k ≤ P →
      ∑ x, (c + (E (line v a x)).val)^k = ∑ x, (c + (E (line w b x)).val)^k) ∧
    -- (M4) corners
    (open Moonshots.M4.Tea Finset in
      ∀ {C : Type} (f : C → ℕ) (hf : Function.Injective f) (x y : C) (hne : x ≠ y),
      f x ^ 1 ≠ f y ^ 1) ∧
    -- (M4) triangle
    (open Moonshots.M4.Tea Finset in
      ∀ {C Z : Type} (x y : C → ℕ) (z : C → Z) (coords : ∀ i j, x i = x j → y i = y j → z i = z j → i = j) (n : ℕ) (hn : 0 < n) (bound : ∀ i, x i + y i ≤ n) (a b : C) (ha : x a = n) (hb : y b = n) (f : C → ℕ) (hf : Function.Injective f),
      ¬ ∃ m, ∀ l, Axis x y z l → (l.map (fun i => f i ^ 1)).sum = m) ∧
    -- (M4) partitions
    (open Moonshots.M4.Tea Finset in
      ∀ {C : Type} (f : C → ℕ) (p q : List (List C)) (cover : p.flatten.Perm q.flatten) (different : p.length ≠ q.length) (m : ℕ) (hm : m ≠ 0) (hp : ∀ l ∈ p, (l.map f).sum = m) (hq : ∀ l ∈ q, (l.map f).sum = m),
      False) ∧
    -- (M4) reject
    (open Moonshots.M4.Tea Finset in
      ∀ {B : Type} (n : ℕ) (xs : List B),
      frame n xs = none ↔ xs.length ≠ n) ∧
    -- (M4) properPrefix
    (open Moonshots.M4.Tea Finset in
      ∀ {B : Type} (n : ℕ) (xs ys : List B) (hy : ys ≠ []) (h : frame n (xs ++ ys) ≠ none),
      frame n xs = none) ∧
    -- M5
    -- (M5) full_line
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (laws : ActionLaws g) (v : Vec) (hv : Bound g.q g.d v) (x : Nat),
      Active g v ↔
      ∀ s < side g, ∀ t < side g, move g v s x = move g v t x → s = t) ∧
    -- (M5) slopeCriterion
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (P : Nat) (L v : Vec),
      passes g P L v = true ↔ Magic g P L v) ∧
    -- (M5) rejectZero
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (P : Nat) (L v : Vec) (h : ∀ i < g.d, v i = 0),
      passes g P L v = false) ∧
    -- (M5) hypertime_crystal
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (P : Nat) (V : List Vec) (count : Nat) (book : Op),
      solve g P V count book = true ↔
      ∃ a < count, Normal (size g) (book a) ∧ ∀ v ∈ V, Magic g P (book a) v) ∧
    -- (M5) linear_crystal
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (P : Nat) (V : List Vec),
      matrixSearch g P V = true ↔
      ∃ a < g.q ^ (width g * width g), Normal (size g) (matrixLabel g a) ∧
      ∀ v ∈ V, Magic g P (matrixLabel g a) v) ∧
    -- (M5) arbitrary_crystal
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (laws : ActionLaws g) (P : Nat) (V : List Vec),
      tableSearch g P V = true ↔
      ∃ L, Normal (size g) L ∧ ∀ v ∈ V, Magic g P L v) ∧
    -- (M5) powerLift
    (open Moonshots.M5.Crystal in
      ∀ (q b m n : Nat) (X Y : Op) (k : Nat) (f h : Vec) (hm : Mixed b m n X Y k f h),
      tot m (fun s => (pack q b (X s) + 1)^k * f s) =
      tot n (fun t => (pack q b (Y t) + 1)^k * h t)) ∧
    -- (M5) strength_magic
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (P : Nat) (L v : Vec) (hb : Bound g.q g.d v) (ha : Active g v) (hl : ∀ s < side g, ∀ x < size g, 1 ≤ L (move g v s x) ∧ L (move g v s x) ≤ size g) (cert : ∀ x < size g, Mixed (width g) (side g) (size g)
      (fun s => digit g.q (L (move g v s x) - 1)) (digit g.q) P
      (fun _ => size g) (fun _ => side g)),
      Magic g P L v) ∧
    -- (M5) integer_knot
    (open Moonshots.M5.Crystal in
      ∀ (g : Grid) (laws : ActionLaws g) (p : Nat) (hp : 0 < p) (hle : p ≤ g.q) (k : Nat → Int) (x : Nat),
      (∃ i < g.d, ¬ (p : Int) ∣ k i) ↔
      ∀ s < side g, ∀ t < side g, move g (knot p k) s x = move g (knot p k) t x → s = t) ∧
    -- (M5) binary_obstruction
    (open Moonshots.M5.Crystal in
      ∀ (L : Vec) (hn : Normal 4 L),
      ¬ (Magic (binary 1) 1 L (digit 2 1) ∧ Magic (binary 1) 1 L (digit 2 2))) ∧
    -- (M5) diagonal_example
    (open Moonshots.M5.Crystal in
      Normal 4 (matrixLabel (binary 1) 9) ∧
      Magic (binary 1) 1 (matrixLabel (binary 1) 9) (digit 2 3)) ∧
    -- (M5) momentCriterion
    (open Moonshots.M5.Crystal in
      ∀ (n m b : Nat) (F : Op),
      checkMoment n m b F = true ↔ ∀ x < n, tot m (fun s => F s x) = b) ∧
    -- M6
    -- (M6) opposite_rows
    (open Moonshots.M6 in
      ∀ {P L : Type} (t : P → P) (u : L → L) (rows : L → List P) (v : P → Int) (keep : L → Prop) (inc : ∀ i, (rows (u i)).Perm ((rows i).map t)) (odd : ∀ p, v (t p) = -v p) (cover : ∀ i, u i = i ∨ keep i ∨ keep (u i)),
      (∀ i, ((rows i).map v).sum = 0) ↔
      (∀ i, keep i → ((rows i).map v).sum = 0)) ∧
    -- (M6) ranked_reduction
    (open Moonshots.M6 in
      ∀ {P L : Type} (t : P → P) (u : L → L) (rows : L → List P) (v : P → Int) (rank : L → Nat) (inv : ∀ i, u (u i) = i) (inj : ∀ i j, rank i = rank j → i = j) (inc : ∀ i, (rows (u i)).Perm ((rows i).map t)) (odd : ∀ p, v (t p) = -v p),
      (∀ i, ((rows i).map v).sum = 0) ↔
      (∀ i, rank i < rank (u i) → ((rows i).map v).sum = 0)) ∧
    -- (M6) hex_sound
    (open Moonshots.M6 in
      ∀ (r : Nat) (w : List Int) (h : checkHex r w = true),
      MagicHex r w) ∧
    -- (M6) magic_hexagon_order_twelve
    (open Moonshots.M6 in
      MagicHex 11 w12) ∧
    -- (M6) magic_hexagon_order_thirteen
    (open Moonshots.M6 in
      MagicHex 12 w13) ∧
    -- (M6) magic_hexagon_order_fourteen
    (open Moonshots.M6 in
      MagicHex 13 w14) ∧
    -- (M6) magic_hexagon_order_fifteen
    (open Moonshots.M6 in
      MagicHex 14 w15) ∧
    -- (M6) normal_orders
    (open Moonshots.M6 in
      ∀ (r : Nat) (l : List (List Int)) (m : Int) (len : l.length = 2*r+1) (vals : l.flatten.Perm (initial (3*r*(r+1)+1))) (h : ∀ a ∈ l, a.sum = m),
      r = 0 ∨ r = 2) ∧
    -- (M6) magic_stars
    (open Moonshots.M6 in
      solves 6 [1,-3,-4,5,-2,6] (star 3) = true ∧
      solves 8 [1,5,8,6,-2,-7,-4,-3] (star 4) = true ∧
      solves 10 [1,4,-8,-6,5,-2,9,-7,10,-3] (star 5) = true) ∧
    -- (M6) magic_cuboctahedron
    (open Moonshots.M6 in
      solves 6 [1,2,3,-6,-4,5] cuboct = true) ∧
    -- (M6) magic_rhombic
    (open Moonshots.M6 in
      solves 7 [1,5,6,-4,-2,-3,7] rhomb = true) ∧
    -- (M6) magic_circles
    (open Moonshots.M6 in
      solves 12 [1,2,3,4,5,8,9,7,-6,-10,-12,-11] (circles 3 4) = true) ∧
    -- (M6) solid_reduction
    (open Moonshots.M6 in
      ∀ (w : List Int) (m : Nat) (faces : List (List Int)),
      zeroRows w (solid m faces) = true ↔ zeroRows w faces = true) ∧
    -- (M6) circle_reduction
    (open Moonshots.M6 in
      ∀ (w : List Int) (r h : Nat),
      zeroRows w (circles r h) = true ↔ zeroRows w (spokes r h) = true) ∧
    -- (M6) singleton_obstruction
    (open Moonshots.M6 in
      ∀ (v : Int → Int) (inj : ∀ x y, v x = v y → x = y) (h : ∀ i : Int, i = -1 ∨ i = 1 → ([i].map v).sum = 0),
      False) ∧
    -- (M6) edge_obstruction
    (open Moonshots.M6 in
      ∀ {P : Type} (v : P → Int) (inj : ∀ x y, v x = v y → x = y) (a b c : P) (ne : b ≠ c) (ab : v a + v b = 0) (ac : v a + v c = 0),
      False) ∧
    -- (M6) odd_tips
    (open Moonshots.M6 in
      ∀ (h j : Nat),
      2*j ≠ 2*h+1) ∧
    -- M7
    -- (M7) strength_molc
    (open Moonshots.M7 in
      ∀ {L X S I D F : Type} {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms) {line : L → S → X} {out : X → I → S} {read : S → D → F} (digits : List D) (sep : ∀ a b, (∀ j ∈ digits, read a j = read b j) → a = b) {P : Nat} (hp : digits.length ≤ P) (bij : Joint out) (h : Strength P line out read),
      Joint out ∧ Latin syms line out) ∧
    -- (M7) mix_joint
    (open Moonshots.M7 in
      Joint mix) ∧
    -- (M7) mix_linear
    (open Moonshots.M7 in
      ∀ (s t : Cell) (i : Bool),
      mix (plusC s t) i = plusW (mix s i) (mix t i)) ∧
    -- (M7) mix_strength
    (open Moonshots.M7 in
      Strength 1 axes mix bit) ∧
    -- (M7) mix_not_latin
    (open Moonshots.M7 in
      ¬ Latin words4 axes mix) ∧
    -- (M7) mix_uniform
    (open Moonshots.M7 in
      ∀ (l : Bool × W) (i j b : Bool),
      (words4.filter (fun t => bit (mix (axes l t) i) j == b)).length = 2) ∧
    -- (M7) strength_bound
    (open Moonshots.M7 in
      ∀ {L X S I D F : Type} {P : Nat} {line : L → S → X} {out : X → I → S} {read : S → D → F} (h : Strength P line out read) (syms : List S) (full : ∀ t, t ∈ syms) (l : L) (mask : List (I × D)) (hp : mask.length ≤ P) (targets : List (I → S)) (nd : (targets.map (fun y => mask.map (fun j => read (y j.1) j.2))).Nodup),
      targets.length ≤ syms.length) ∧
    -- (M7) latin_iff_blocks
    (open Moonshots.M7 in
      ∀ {L X S I D F : Type} {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms) (line : L → S → X) (out : X → I → S) (read : S → D → F) (digits : List D) (sep : ∀ a b, (∀ j ∈ digits, read a j = read b j) → a = b),
      Latin syms line out ↔ ∀ l i, Covers line out read l (digits.map (Prod.mk i))) ∧
    -- (M7) kernel_iff
    (open Moonshots.M7 in
      ∀ {L X S I : Type} {syms : List S} (ds : syms.Nodup) (full : ∀ t, t ∈ syms) (line : L → S → X) (out : X → I → S) (zero : S) (sub : S → S → S) (sz : ∀ x, sub x zero = x) (eq : ∀ x y, sub x y = zero ↔ x = y) (H : L → I → S → S) (aff : ∀ l i x y, sub (out (line l x) i) (out (line l y) i) = H l i (sub x y)),
      Latin syms line out ↔ ∀ l i x, H l i x = zero → x = zero) ∧
    -- (M7) joint_slice
    (open Moonshots.M7 in
      ∀ {X S I : Type} {out : X → I → S} (h : Joint out) (fixed : I → Bool) (y z : I → S),
      ∃! x, (∀ i, fixed i = true → out x i = y i) ∧
      (∀ i, fixed i = false → out x i = z i)) ∧
    -- (M7) no_cross
    (open Moonshots.M7 in
      ∀ {A B : Type} {labels : List B} (ds : labels.Nodup) (block : List A) (label : A → B) (hn : 1 < block.length) (many : block.length * block.length ≤ labels.length),
      ¬ (∀ b ∈ labels, ∃ x ∈ block, label x = b)) ∧
    -- (M7) all_meet_bound
    (open Moonshots.M7 in
      ∀ {A B : Type} {labels : List B} (ds : labels.Nodup) (block : List A) (label : A → B) (meet : ∀ b ∈ labels, ∃ x ∈ block, label x = b),
      labels.length ≤ block.length) ∧
    -- (M7) series_bijection
    (open Moonshots.M7 in
      ∀ {A B L : Type} {xs : List A} {ys : List B} {ea : A → A → Bool} {eb : B → B → Bool} (a : A) (b : B) (ha : ExactEq ea) (hb : ExactEq eb) (dx : xs.Nodup) (dy : ys.Nodup) (cost : L → A → B → Nat) (goal : L → Nat),
      (∀ f, Table xs ys cost goal f →
      Table ys xs (flipCost cost) goal (back xs a eb f) ∧
      ∀ x ∈ xs, back ys b ea (back xs a eb f) x = f x) ∧
      (∀ g, Table ys xs (flipCost cost) goal g →
      Table xs ys cost goal (back ys b ea g) ∧
      ∀ y ∈ ys, back xs a eb (back ys b ea g) y = g y)) ∧
    -- (M7) transport_table
    (open Moonshots.M7 in
      ∀ {A B L : Type} {xs : List A} {ys : List B} {e : B → B → Bool} {cost : L → A → B → Nat} {goal : L → Nat} {f : A → B} (a : A) (he : ExactEq e) (dy : ys.Nodup) (h : Table xs ys cost goal f),
      Table ys xs (flipCost cost) goal (back xs a e f)) ∧
    -- (M7) inverse_ok
    (open Moonshots.M7 in
      ∀ {A B : Type} {xs : List A} {ys : List B} {e : B → B → Bool} (a : A) (he : ExactEq e) (dy : ys.Nodup) {f : A → B} (p : (xs.map f).Perm ys),
      (∀ x ∈ xs, back xs a e f (f x) = x) ∧ ((ys.map (back xs a e f)).Perm xs)) ∧
    -- (M7) partition_iff
    (open Moonshots.M7 in
      ∀ {A L : Type} {cells : List A} {nums : List Nat} {e : A → A → Bool} (he : ExactEq e) (dc : cells.Nodup) (len : nums.length = cells.length) (onLine : L → A → Bool) (width : L → Nat) (g : Nat → A),
      Table nums cells (flipCost (lineCost onLine)) (target nums.length width) g ↔
      (∀ c ∈ cells, ∃! n, n ∈ nums ∧ g n = c) ∧
      ∀ l, (nums.map (fun n => if onLine l (g n) then 2*n else 0)).sum =
      width l * (nums.length + 1)) ∧
    -- (M7) check_iff
    (open Moonshots.M7 in
      ∀ {A B L : Type} (xs : List A) {ys : List B} (dy : ys.Nodup) {e : B → B → Bool} (he : ExactEq e) (ls : List L) (hl : ∀ l, l ∈ ls) (cost : L → A → B → Nat) (goal : L → Nat) (f : A → B),
      checkTable xs ys e ls cost goal f = true ↔ Table xs ys cost goal f) ∧
    -- (M7) line_parity
    (open Moonshots.M7 in
      ∀ {A L : Type} {cells : List A} {nums : List Nat} {onLine : L → A → Bool} {goal : L → Nat} {f : A → Nat} (h : Table cells nums (lineCost onLine) goal f) (l : L),
      ∃ k, goal l = 2 * k) ∧
    -- (M7) axis_iff
    (open Moonshots.M7 in
      ∀ {A : Type} {J : Type} {eqJ : J → J → Bool} (he : ExactEq eqJ) (dims : List J) (coord : A → J → Nat) (d : J) (p x : A),
      axis dims eqJ coord (d,p) x = true ↔
      ∀ j ∈ dims, j = d ∨ coord x j = coord p j) :=
  ⟨Moonshots.M1.Tea.six,
   Moonshots.M1.Tea.seven,
   Moonshots.M1.Tea.cubes,
   Moonshots.M1.Tea.allLargePowers,
   Moonshots.M1.Tea.orthotopes,
   Moonshots.M1.Tea.rectangles,
   Moonshots.M1.Tea.rawImpossible,
   Moonshots.M1.Tea.shortSide,
   Moonshots.M2.fractal_magic,
   Moonshots.M2.canonical,
   Moonshots.M2.vector_magic,
   Moonshots.M2.simplex,
   Moonshots.M2.pentachoron,
   Moonshots.M2.carpet,
   Moonshots.M2.vicsek,
   Moonshots.M2.dust,
   Moonshots.M2.menger,
   Moonshots.M2.line_size,
   Moonshots.M2.run_sound,
   Moonshots.M2.rejection,
   Moonshots.M2.edge_obstruction,
   Moonshots.M2.pentachoron_edge,
   Moonshots.M3.family,
   Moonshots.M3.distance,
   Moonshots.M3.mds,
   Moonshots.M3.cauchy,
   Moonshots.M3.labels,
   Moonshots.M3.clifford,
   Moonshots.M3.slices,
   Moonshots.M3.harmonic,
   Moonshots.M3.moments,
   Moonshots.M3.zonal,
   Moonshots.M3.odd_mode,
   Moonshots.M3.gauge,
   Moonshots.M3.reject,
   Moonshots.M3.known_code,
   Moonshots.M3.nasik5,
   Moonshots.M3.affine_limit,
   Moonshots.M3.no_descent,
   Moonshots.M3.obstruction,
   Moonshots.M3.nasik3,
   Moonshots.M4.Tea.normal,
   Moonshots.M4.Tea.wonderland,
   Moonshots.M4.Tea.reversible,
   Moonshots.M4.Tea.linearMix,
   Moonshots.M4.Tea.twoPots,
   Moonshots.M4.Tea.lattice,
   Moonshots.M4.Tea.faithful,
   Moonshots.M4.Tea.festival,
   Moonshots.M4.Tea.corners,
   Moonshots.M4.Tea.triangle,
   Moonshots.M4.Tea.partitions,
   Moonshots.M4.Tea.reject,
   Moonshots.M4.Tea.properPrefix,
   Moonshots.M5.Crystal.full_line,
   Moonshots.M5.Crystal.slopeCriterion,
   Moonshots.M5.Crystal.rejectZero,
   Moonshots.M5.Crystal.hypertime_crystal,
   Moonshots.M5.Crystal.linear_crystal,
   Moonshots.M5.Crystal.arbitrary_crystal,
   Moonshots.M5.Crystal.powerLift,
   Moonshots.M5.Crystal.strength_magic,
   Moonshots.M5.Crystal.integer_knot,
   Moonshots.M5.Crystal.binary_obstruction,
   Moonshots.M5.Crystal.diagonal_example,
   Moonshots.M5.Crystal.momentCriterion,
   Moonshots.M6.opposite_rows,
   Moonshots.M6.ranked_reduction,
   Moonshots.M6.hex_sound,
   Moonshots.M6.magic_hexagon_order_twelve,
   Moonshots.M6.magic_hexagon_order_thirteen,
   Moonshots.M6.magic_hexagon_order_fourteen,
   Moonshots.M6.magic_hexagon_order_fifteen,
   Moonshots.M6.normal_orders,
   Moonshots.M6.magic_stars,
   Moonshots.M6.magic_cuboctahedron,
   Moonshots.M6.magic_rhombic,
   Moonshots.M6.magic_circles,
   Moonshots.M6.solid_reduction,
   Moonshots.M6.circle_reduction,
   Moonshots.M6.singleton_obstruction,
   Moonshots.M6.edge_obstruction,
   Moonshots.M6.odd_tips,
   Moonshots.M7.strength_molc,
   Moonshots.M7.mix_joint,
   Moonshots.M7.mix_linear,
   Moonshots.M7.mix_strength,
   Moonshots.M7.mix_not_latin,
   Moonshots.M7.mix_uniform,
   Moonshots.M7.strength_bound,
   Moonshots.M7.latin_iff_blocks,
   Moonshots.M7.kernel_iff,
   Moonshots.M7.joint_slice,
   Moonshots.M7.no_cross,
   Moonshots.M7.all_meet_bound,
   Moonshots.M7.series_bijection,
   Moonshots.M7.transport_table,
   Moonshots.M7.inverse_ok,
   Moonshots.M7.partition_iff,
   Moonshots.M7.check_iff,
   Moonshots.M7.line_parity,
   Moonshots.M7.axis_iff⟩

end MoonshotsUltraFunnyUnifiedMultiMagic

#print axioms Moonshots.M1.Tea.six
#print axioms Moonshots.M1.Tea.seven
#print axioms Moonshots.M1.Tea.cubes
#print axioms Moonshots.M1.Tea.allLargePowers
#print axioms Moonshots.M1.Tea.orthotopes
#print axioms Moonshots.M1.Tea.rectangles
#print axioms Moonshots.M1.Tea.rawImpossible
#print axioms Moonshots.M1.Tea.shortSide
#print axioms Moonshots.M2.fractal_magic
#print axioms Moonshots.M2.canonical
#print axioms Moonshots.M2.vector_magic
#print axioms Moonshots.M2.simplex
#print axioms Moonshots.M2.pentachoron
#print axioms Moonshots.M2.carpet
#print axioms Moonshots.M2.vicsek
#print axioms Moonshots.M2.dust
#print axioms Moonshots.M2.menger
#print axioms Moonshots.M2.line_size
#print axioms Moonshots.M2.run_sound
#print axioms Moonshots.M2.rejection
#print axioms Moonshots.M2.edge_obstruction
#print axioms Moonshots.M2.pentachoron_edge
#print axioms Moonshots.M3.family
#print axioms Moonshots.M3.distance
#print axioms Moonshots.M3.mds
#print axioms Moonshots.M3.cauchy
#print axioms Moonshots.M3.labels
#print axioms Moonshots.M3.clifford
#print axioms Moonshots.M3.slices
#print axioms Moonshots.M3.harmonic
#print axioms Moonshots.M3.moments
#print axioms Moonshots.M3.zonal
#print axioms Moonshots.M3.odd_mode
#print axioms Moonshots.M3.gauge
#print axioms Moonshots.M3.reject
#print axioms Moonshots.M3.known_code
#print axioms Moonshots.M3.nasik5
#print axioms Moonshots.M3.affine_limit
#print axioms Moonshots.M3.no_descent
#print axioms Moonshots.M3.obstruction
#print axioms Moonshots.M3.nasik3
#print axioms Moonshots.M4.Tea.normal
#print axioms Moonshots.M4.Tea.wonderland
#print axioms Moonshots.M4.Tea.reversible
#print axioms Moonshots.M4.Tea.linearMix
#print axioms Moonshots.M4.Tea.twoPots
#print axioms Moonshots.M4.Tea.lattice
#print axioms Moonshots.M4.Tea.faithful
#print axioms Moonshots.M4.Tea.festival
#print axioms Moonshots.M4.Tea.corners
#print axioms Moonshots.M4.Tea.triangle
#print axioms Moonshots.M4.Tea.partitions
#print axioms Moonshots.M4.Tea.reject
#print axioms Moonshots.M4.Tea.properPrefix
#print axioms Moonshots.M5.Crystal.full_line
#print axioms Moonshots.M5.Crystal.slopeCriterion
#print axioms Moonshots.M5.Crystal.rejectZero
#print axioms Moonshots.M5.Crystal.hypertime_crystal
#print axioms Moonshots.M5.Crystal.linear_crystal
#print axioms Moonshots.M5.Crystal.arbitrary_crystal
#print axioms Moonshots.M5.Crystal.powerLift
#print axioms Moonshots.M5.Crystal.strength_magic
#print axioms Moonshots.M5.Crystal.integer_knot
#print axioms Moonshots.M5.Crystal.binary_obstruction
#print axioms Moonshots.M5.Crystal.diagonal_example
#print axioms Moonshots.M5.Crystal.momentCriterion
#print axioms Moonshots.M6.opposite_rows
#print axioms Moonshots.M6.ranked_reduction
#print axioms Moonshots.M6.hex_sound
#print axioms Moonshots.M6.magic_hexagon_order_twelve
#print axioms Moonshots.M6.magic_hexagon_order_thirteen
#print axioms Moonshots.M6.magic_hexagon_order_fourteen
#print axioms Moonshots.M6.magic_hexagon_order_fifteen
#print axioms Moonshots.M6.normal_orders
#print axioms Moonshots.M6.magic_stars
#print axioms Moonshots.M6.magic_cuboctahedron
#print axioms Moonshots.M6.magic_rhombic
#print axioms Moonshots.M6.magic_circles
#print axioms Moonshots.M6.solid_reduction
#print axioms Moonshots.M6.circle_reduction
#print axioms Moonshots.M6.singleton_obstruction
#print axioms Moonshots.M6.edge_obstruction
#print axioms Moonshots.M6.odd_tips
#print axioms Moonshots.M7.strength_molc
#print axioms Moonshots.M7.mix_joint
#print axioms Moonshots.M7.mix_linear
#print axioms Moonshots.M7.mix_strength
#print axioms Moonshots.M7.mix_not_latin
#print axioms Moonshots.M7.mix_uniform
#print axioms Moonshots.M7.strength_bound
#print axioms Moonshots.M7.latin_iff_blocks
#print axioms Moonshots.M7.kernel_iff
#print axioms Moonshots.M7.joint_slice
#print axioms Moonshots.M7.no_cross
#print axioms Moonshots.M7.all_meet_bound
#print axioms Moonshots.M7.series_bijection
#print axioms Moonshots.M7.transport_table
#print axioms Moonshots.M7.inverse_ok
#print axioms Moonshots.M7.partition_iff
#print axioms Moonshots.M7.check_iff
#print axioms Moonshots.M7.line_parity
#print axioms Moonshots.M7.axis_iff
#print axioms MoonshotsUltraFunnyUnifiedMultiMagic.moonshots_ultra_funny_unified_multimagic
