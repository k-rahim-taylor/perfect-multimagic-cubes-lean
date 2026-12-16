(*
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
*)

(* Moonshots_Ultra_Funny_Unified_Multi_Magic.v (Rocq twin, assembled 2026-12-15).
   ONE master theorem: the conjunction of the Rocq-checked main results of the seven answers M1..M7,
   each conjunct being the statement of the named theorem exactly as Rocq states it after its sections
   are closed (printed by Check @Mi.name). The modules M1.v..M7.v are the answers' .v files, unchanged. *)

From Moonshots Require M1 M2 M3 M4 M5 M6 M7.

Theorem moonshots_ultra_funny_unified_multimagic :
  (* M1 *)
  (* M1.six *)
  (forall q : nat, M1.prime q -> forall P : nat, exists t : nat, forall d : nat, t <= d -> M1.Box (M1.cube q 6 d) P) /\
  (* M1.seven *)
  (forall q : nat, M1.prime q -> forall P : nat, exists t : nat, forall d : nat, t <= d -> M1.Box (M1.cube q 7 d) P) /\
  (* M1.cubes *)
  (forall q : nat, M1.prime q -> forall D P : nat, exists t : nat, forall d : nat, t <= d -> M1.Box (M1.cube q D d) P) /\
  (* M1.allLargePowers *)
  (forall q : nat, M1.prime q -> forall P c b : nat, exists t : nat, forall d : nat, t <= d -> forall (B : M1.Board) (n : nat), M1.fits q B n d c -> n <= b * d -> M1.Box B P) /\
  (* M1.orthotopes *)
  (forall q : nat, M1.prime q -> forall (B : M1.Board) (n d c P : nat), M1.fits q B n d c -> 2 * (c * PeanoNat.Nat.pow (1 + n) P * PeanoNat.Nat.pow q P) < PeanoNat.Nat.pow q d -> M1.Box B P) /\
  (* M1.rectangles *)
  (forall q : nat, M1.prime q -> forall P : nat, exists t : nat, forall d : nat, t <= d -> M1.Box (M1.join q (M1.cube q 1 d) (M1.cube q 1 (2 * d))) P) /\
  (* M1.rawImpossible *)
  (forall (A B : Type) (E : list A) (F : list B) (C : A * B -> nat) (b : nat), 0 < b -> @length A E <> @length B F -> (forall x : A, @List.In A x E -> @M1.sum B F (fun y : B => C (x, y)) = b) -> (forall y : B, @List.In B y F -> @M1.sum A E (fun x : A => C (x, y)) = b) -> False) /\
  (* M1.shortSide *)
  (forall a b c d : nat, a <> c -> a <> d -> a + b = c + d -> PeanoNat.Nat.pow a 2 + PeanoNat.Nat.pow b 2 = PeanoNat.Nat.pow c 2 + PeanoNat.Nat.pow d 2 -> False) /\
  (* M2 *)
  (* M2.fractal_magic *)
  (forall (q : nat) (t : list M2.Rule) (p : nat), M2.Good q t p -> M2.Perfect q t p) /\
  (* M2.canonical *)
  (forall q n : nat, M2.Perfect q (M2.schedule q n) n) /\
  (* M2.vector_magic *)
  (forall b d : nat, 0 < b -> forall s : list bool, M2.Perfect (PeanoNat.Nat.pow b d) (M2.directions b d s) (@List.count_occ bool Bool.bool_dec s true)) /\
  (* M2.simplex *)
  (forall D : nat, M2.Family (S D) 1) /\
  (* M2.pentachoron *)
  (M2.Family 5 1) /\
  (* M2.carpet *)
  (M2.Family 2 3) /\
  (* M2.vicsek *)
  (M2.Family 5 1) /\
  (* M2.dust *)
  (forall D : nat, M2.Family 2 D) /\
  (* M2.menger *)
  (forall b d : nat, 0 < b -> M2.Family b d) /\
  (* M2.line_size *)
  (forall (q : nat) (t : list M2.Rule) (a : nat), @length nat (M2.line q t a) = PeanoNat.Nat.pow q (@length M2.Rule t)) /\
  (* M2.run_sound *)
  (forall (b d : nat) (s : list bool) (a : nat) (l : list nat), M2.run b d s a = @Some (list nat) l -> @length nat l = PeanoNat.Nat.pow (PeanoNat.Nat.pow b d) (@length bool s) /\ (forall k : nat, k <= @List.count_occ bool Bool.bool_dec s true -> PeanoNat.Nat.pow b d * M2.moment l k = M2.moment (ListDef.seq 1 (PeanoNat.Nat.pow (PeanoNat.Nat.pow b d) (S (@length bool s)))) k)) /\
  (* M2.rejection *)
  (forall (b d : nat) (s : list bool) (a : nat), M2.run b d s a = @None (list nat) <-> b < 2 \/ d = 0 \/ PeanoNat.Nat.pow b d <= a) /\
  (* M2.edge_obstruction *)
  (forall n m z : nat, 0 < n -> PeanoNat.Nat.divide 5 n -> n * z = m * M2.moment (ListDef.seq 1 n) 4 -> PeanoNat.Nat.divide 5 m) /\
  (* M2.pentachoron_edge *)
  (forall L k z : nat, PeanoNat.Nat.pow 5 (S L) * z <> PeanoNat.Nat.pow 2 k * M2.moment (ListDef.seq 1 (PeanoNat.Nat.pow 5 (S L))) 4) /\
  (* M3 *)
  (* M3.family *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> forall E : list F, @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall m : nat, 2 * m <= S (@length F E) -> exists L : list (option F), @List.NoDup (option F) L /\ @length (option F) L = 2 * m /\ (forall s : list (option F), @List.incl (option F) s L -> @List.NoDup (option F) s -> @length (option F) s = m -> @Permutation.Permutation (list F) (@ListDef.map (list F) (list F) (fun w : list F => @ListDef.map (option F) F (@M3.ev F O' I' add mul w) s) (@M3.words F E m)) (@M3.words F E m))) /\
  (* M3.distance *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> forall E : list F, @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall (m : nat) (s : list (option F)), @List.NoDup (option F) s -> @length (option F) s = m -> forall u v : list F, @length F u = m -> @length F v = m -> (forall z : option F, @List.In (option F) z s -> @M3.ev F O' I' add mul u z = @M3.ev F O' I' add mul v z) -> u = v) /\
  (* M3.mds *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> forall E : list F, @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall (m : nat) (s : list (option F)), @List.NoDup (option F) s -> @length (option F) s = m -> @Permutation.Permutation (list F) (@ListDef.map (list F) (list F) (fun w : list F => @ListDef.map (option F) F (@M3.ev F O' I' add mul w) s) (@M3.words F E m)) (@M3.words F E m)) /\
  (* M3.cauchy *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> list F -> forall (s : list (option F)) (a : option F), ~ @List.In (option F) a s -> exists w : list F, @length F w = S (@length (option F) s) /\ @M3.ev F O' I' add mul w a = @M3.roots F O' I' mul sub s a /\ @M3.ev F O' I' add mul w a <> O' /\ (forall z : option F, @List.In (option F) z s -> @M3.ev F O' I' add mul w z = O') /\ (forall z : option F, ~ @List.In (option F) z (a :: s) -> div (@M3.ev F O' I' add mul w z) (@M3.roots F O' I' mul sub (a :: s) z) = inv (@M3.det F O' I' mul sub a z))) /\
  (* M3.labels *)
  (forall (A : Type) (q : nat) (d : A -> nat), (forall a : A, d a < q) -> (forall a b : A, d a = d b -> a = b) -> forall s : list A, 1 + @M3.radix A q d s <= PeanoNat.Nat.pow q (@length A s) /\ (forall t : list A, @length A t = @length A s -> 1 + @M3.radix A q d s = 1 + @M3.radix A q d t -> s = t)) /\
  (* M3.clifford *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> forall E : list F, @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall m : nat, m <= S (@length F E) -> forall (digit : option F -> F -> BinNums.Z) (r : list (option F)) (p : nat) (s : list (option F)), @List.NoDup (option F) s -> @length (option F) s + p <= m -> forall g : (option F -> F) -> BinNums.Z, (forall f f' : option F -> F, (forall a : option F, @List.In (option F) a s -> f a = f' a) -> g f = g f') -> forall d : option F -> F, (forall a : option F, @List.In (option F) a r -> d a = O') -> @M3.total (list F) (@M3.words F E m) (fun w : list F => BinInt.Z.mul (M3.pay p (@M3.bill (option F) F digit r (@M3.ev F O' I' add mul w))) (g (@M3.ev F O' I' add mul w))) = @M3.total (list F) (@M3.words F E m) (fun w : list F => BinInt.Z.mul (M3.pay p (@M3.bill (option F) F digit r (@M3.ev F O' I' add mul w))) (g (fun a : option F => add (@M3.ev F O' I' add mul w a) (d a))))) /\
  (* M3.slices *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> forall (eqF : forall a b : F, {a = b} + {a <> b}) (E : list F), @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall m : nat, m <= S (@length F E) -> forall (digit : option F -> F -> BinNums.Z) (r : list (option F)) (p : nat) (s : list (option F)), @List.NoDup (option F) s -> @length (option F) s + p <= m -> (forall a : option F, @List.In (option F) a r -> ~ @List.In (option F) a s) -> forall u v : option F -> F, @M3.total (list F) (@M3.words F E m) (fun w : list F => BinInt.Z.mul (M3.pay p (@M3.bill (option F) F digit r (@M3.ev F O' I' add mul w))) (@M3.fibre F eqF s u (@M3.ev F O' I' add mul w))) = @M3.total (list F) (@M3.words F E m) (fun w : list F => BinInt.Z.mul (M3.pay p (@M3.bill (option F) F digit r (@M3.ev F O' I' add mul w))) (@M3.fibre F eqF s v (@M3.ev F O' I' add mul w)))) /\
  (* M3.harmonic *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> (forall a b : F, {a = b} + {a <> b}) -> forall E : list F, @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall m : nat, m <= S (@length F E) -> forall (digit : option F -> F -> BinNums.Z) (r : list (option F)) (p : nat) (s : list (option F)), @List.NoDup (option F) s -> @length (option F) s + p <= m -> forall g : (option F -> F) -> BinNums.Z, (forall f f' : option F -> F, (forall a : option F, @List.In (option F) a s -> f a = f' a) -> g f = g f') -> forall d : F -> option F -> F, (forall (b : F) (a : option F), @List.In (option F) a r -> d b a = O') -> (forall f : option F -> F, @M3.total F E (fun b : F => g (fun a : option F => add (f a) (d b a))) = BinNums.Z0) -> @M3.total (list F) (@M3.words F E m) (fun w : list F => BinInt.Z.mul (M3.pay p (@M3.bill (option F) F digit r (@M3.ev F O' I' add mul w))) (g (@M3.ev F O' I' add mul w))) = BinNums.Z0) /\
  (* M3.moments *)
  (forall A B : Type, (forall a b : A, {a = b} + {a <> b}) -> B -> forall (E : list B) (digit : A -> B -> BinNums.Z), @List.NoDup B E -> (forall b : B, @List.In B b E) -> forall D : list A, @List.NoDup A D -> forall m : nat, m <= @length A D -> forall T U : list B -> A -> B, @M3.rich A B (@M3.words B E m) T m -> @M3.rich A B (@M3.words B E m) U m -> forall (r : list A) (p : nat) (s : list A), @List.NoDup A s -> @length A s + p <= m -> forall g : (A -> B) -> BinNums.Z, (forall f f' : A -> B, (forall a : A, @List.In A a s -> f a = f' a) -> g f = g f') -> @M3.total (list B) (@M3.words B E m) (fun w : list B => BinInt.Z.mul (M3.pay p (@M3.bill A B digit r (T w))) (g (T w))) = @M3.total (list B) (@M3.words B E m) (fun w : list B => BinInt.Z.mul (M3.pay p (@M3.bill A B digit r (U w))) (g (U w)))) /\
  (* M3.zonal *)
  (forall (c : list BinNums.Z) (r : BinNums.Z), @List.fold_right BinNums.Z BinNums.Z BinInt.Z.add BinNums.Z0 c = BinNums.Z0 -> @M3.total BinNums.Z c (fun a : BinNums.Z => BinInt.Z.mul a r) = BinNums.Z0) /\
  (* M3.odd_mode *)
  (forall (A : Type) (s : list A) (u v : A -> nat), PeanoNat.Nat.modulo (List.list_sum (@ListDef.map A nat (fun a : A => u a + v a) s)) 2 = 1 -> exists a : A, u a <> v a) /\
  (* M3.gauge *)
  (forall (F : Type) (O' I' : F) (add mul sub : F -> F -> F) (opp : F -> F) (div : F -> F -> F) (inv : F -> F), @Field_theory.field_theory F O' I' add mul sub opp div inv (@eq F) -> forall (eqF : forall a b : F, {a = b} + {a <> b}) (E : list F), @List.NoDup F E -> (forall b : F, @List.In F b E) -> forall (a : option F) (s : list (option F)), @List.NoDup (option F) (a :: s) -> forall b : F, @Permutation.Permutation (list F) (@List.flat_map (list F) (list F) (fun w : list F => if eqF (@M3.ev F O' I' add mul w a) b then (@ListDef.map (option F) F (@M3.ev F O' I' add mul w) s :: @nil (list F))%list else @nil (list F)) (@M3.words F E (S (@length (option F) s)))) (@M3.words F E (@length (option F) s))) /\
  (* M3.reject *)
  (forall (F : Type) (O' I' : F) (add mul : F -> F -> F) (m : nat) (s : list (option F)) (w : list F), @length F w <> m -> @M3.encode F O' I' add mul m s w = @None (list F)) /\
  (* M3.nasik5 *)
  (@List.forallb nat (fun n : nat => @List.existsb nat (PeanoNat.Nat.eqb n) (@List.flat_map nat nat (fun x : nat => @ListDef.map nat nat (M3.square x) (ListDef.seq 0 5)) (ListDef.seq 0 5))) (ListDef.seq 1 25) = true /\ @List.forallb nat (fun b : nat => (PeanoNat.Nat.eqb (List.list_sum (@ListDef.map nat nat (M3.square b) (ListDef.seq 0 5))) 65 && PeanoNat.Nat.eqb (M3.line b 1 0) 65 && PeanoNat.Nat.eqb (M3.line b 1 1) 65 && PeanoNat.Nat.eqb (M3.line b 1 4) 65)%bool) (ListDef.seq 0 5) = true) /\
  (* M3.affine_limit *)
  (forall (B : Type) (e s : list B), (forall b : B, @List.In B b e) -> @List.NoDup B s -> S (@length B e) = @length B s -> False) /\
  (* M3.no_descent *)
  (forall (A : Type) (label : A -> BinNums.Z) (shift : A -> A), (forall a b : A, label a = label b -> a = b) -> forall a : A, shift a <> a -> label (shift a) <> label a) /\
  (* M3.obstruction *)
  ((forall u v : BinNums.Z, M3.radial (BinNums.Zpos BinNums.xH) (BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH))) (BinNums.Zpos BinNums.xH) u v = BinNums.Z0) /\ (forall n : BinNums.Z, BinInt.Z.lt BinNums.Z0 n -> BinInt.Z.mul n (M3.quartic (BinNums.Zpos BinNums.xH) (BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH))) (BinNums.Zpos BinNums.xH) (BinNums.Zpos BinNums.xH) (BinNums.Zpos BinNums.xH)) <> BinNums.Z0)) /\
  (* M3.nasik3 *)
  (forall a b c d e f g h i k : BinNums.Z, BinInt.Z.add (BinInt.Z.add a b) c = k -> BinInt.Z.add (BinInt.Z.add a d) g = k -> BinInt.Z.add (BinInt.Z.add a e) i = k -> BinInt.Z.add (BinInt.Z.add a f) h = k -> BinInt.Z.add (BinInt.Z.add b e) h = k -> BinInt.Z.add (BinInt.Z.add b f) g = k -> BinInt.Z.add (BinInt.Z.add b d) i = k -> a = b) /\
  (* M4 *)
  (* M4.normal *)
  (forall R A : Type, M4.EqDec R -> forall (q : nat) (e : A -> nat), 0 < q -> (forall a : A, e a < q) -> (forall a b : A, e a = e b -> a = b) -> (forall n : nat, n < q -> exists a : A, e a = n) -> forall l : list R, @List.NoDup R l -> (forall i : R, @List.In R i l) -> (forall z : R -> A, @M4.rank R A q e z l < PeanoNat.Nat.pow q (@length R l)) /\ (forall z y : R -> A, @M4.rank R A q e z l = @M4.rank R A q e y l -> @M4.same R A z y) /\ (forall n : nat, n < PeanoNat.Nat.pow q (@length R l) -> exists z : R -> A, @M4.rank R A q e z l = n)) /\
  (* M4.wonderland *)
  (forall (R X A : Type) (op sub : A -> A -> A), (forall u v x : A, op u x = op v (op x (sub u v))) -> (forall a x y : A, op (op a x) y = op (op a y) x) -> forall (xs : list X) (addX : X -> X -> X) (rel : X -> X -> Prop), @length X xs <> 0 -> (forall (t : X) (f : X -> nat), (forall x y : X, rel x y -> f x = f y) -> @M4.total X xs (fun x : X => f (addX x t)) = @M4.total X xs f) -> forall (P : nat) (B D : X -> R -> A), @M4.Strong R X A op addX rel P B -> @M4.Strong R X A op addX rel P D -> forall (a b : R -> A) (q c : nat) (e : A -> nat) (l : list R) (k : nat), k <= P -> @M4.total X xs (fun x : X => PeanoNat.Nat.pow (c + @M4.rank R A q e (@M4.plusV R A op a (B x)) l) k) = @M4.total X xs (fun x : X => PeanoNat.Nat.pow (c + @M4.rank R A q e (@M4.plusV R A op b (D x)) l) k)) /\
  (* M4.reversible *)
  (forall (K R T : Type) (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall (ts : list T) (read : R -> T -> R), (forall z : R -> K * K, @M4.same R (K * K) (@M4.back K R T zero add sub ts read (@M4.mix K R T zero add ts read z)) z) /\ (forall z : R -> K * K, @M4.same R (K * K) (@M4.mix K R T zero add ts read (@M4.back K R T zero add sub ts read z)) z)) /\
  (* M4.linearMix *)
  (forall (K R T : Type) (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall (ts : list T) (read : R -> T -> R) (z w : R -> K * K), @M4.same R (K * K) (@M4.mix K R T zero add ts read (@M4.plusV R (K * K) (@M4.pairAdd K add) z w)) (@M4.plusV R (K * K) (@M4.pairAdd K add) (@M4.mix K R T zero add ts read z) (@M4.mix K R T zero add ts read w))) /\
  (* M4.twoPots *)
  (forall (K R L T : Type) (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall divide : K -> K -> K, (forall a b : K, b <> zero -> mul b (divide a b) = a) -> forall (ts : list T) (read : R -> T -> R) (pos : R -> L) (d : R -> K), M4.EqDec L -> M4.EqDec R -> @List.NoDup T ts -> forall P : nat, @M4.Private K R L T zero ts read pos d P -> @M4.Strong R (L -> K * K) (K * K) (@M4.pairAdd K add) (@M4.plusV L (K * K) (@M4.pairAdd K add)) (@M4.same L (K * K)) P (fun x : L -> K * K => @M4.mix K R T zero add ts read (@M4.ray K R L mul pos d x))) /\
  (* M4.lattice *)
  (forall (I U H K : Type) (slope : I * (I * U) -> H) (point : I * U -> H) (z o : H) (a m s : H -> H -> H) (n : H -> H), @Ring_theory.ring_theory H z o a m s n (@eq H) -> (forall x y : H, m x y = z -> x = z \/ y = z) -> (forall x y : I * (I * U), slope x = slope y -> x = y) -> (forall x y : I * U, point x = point y -> x = y) -> M4.EqDec U -> M4.EqDec H -> M4.EqDec (@M4.Layer I U H) -> M4.EqDec (@M4.Row I U H) -> forall (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall divide : K -> K -> K, (forall x y : K, y <> zero -> mul y (divide x y) = x) -> forall (ts : list (I * U)) (us : list U), @List.NoDup (I * U) ts -> @List.NoDup U us -> (forall t : I * U, @List.In (I * U) t ts) -> forall P : nat, 2 * P < @length U us -> forall v : I -> K, (exists j : I, v j <> zero) -> @M4.Strong (@M4.Row I U H) (@M4.Layer I U H -> K * K) (K * K) (@M4.pairAdd K add) (@M4.plusV (@M4.Layer I U H) (K * K) (@M4.pairAdd K add)) (@M4.same (@M4.Layer I U H) (K * K)) P (fun x : @M4.Layer I U H -> K * K => @M4.mix K (@M4.Row I U H) (I * U) zero add ts (@M4.tap I U H slope point a m) (@M4.ray K (I * @M4.Layer I U H) (@M4.Layer I U H) mul (@snd I (@M4.Layer I U H)) (fun r : I * @M4.Layer I U H => v (@fst I (@M4.Layer I U H) r)) x))) /\
  (* M4.faithful *)
  (forall (I U H K : Type) (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall divide : K -> K -> K, (forall x y : K, y <> zero -> mul y (divide x y) = x) -> forall v : I -> K, (exists i : I, v i <> zero) -> forall (b : @M4.Row I U H -> K * K) (x y : @M4.Layer I U H -> K * K), @M4.same (@M4.Row I U H) (K * K) (@M4.line I U H K add mul v b x) (@M4.line I U H K add mul v b y) -> @M4.same (@M4.Layer I U H) (K * K) x y) /\
  (* M4.festival *)
  (forall (I U H K : Type) (slope : I * (I * U) -> H) (point : I * U -> H) (z o : H) (a m s : H -> H -> H) (n : H -> H), @Ring_theory.ring_theory H z o a m s n (@eq H) -> (forall x y : H, m x y = z -> x = z \/ y = z) -> (forall x y : I * (I * U), slope x = slope y -> x = y) -> (forall x y : I * U, point x = point y -> x = y) -> M4.EqDec U -> M4.EqDec H -> forall eqL : M4.EqDec (@M4.Layer I U H), M4.EqDec (@M4.Row I U H) -> forall (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K), @Ring_theory.ring_theory K zero one add mul sub neg (@eq K) -> forall divide : K -> K -> K, (forall x y : K, y <> zero -> mul y (divide x y) = x) -> forall (ts : list (I * U)) (us : list U), @List.NoDup (I * U) ts -> @List.NoDup U us -> (forall t : I * U, @List.In (I * U) t ts) -> forall digits : list (K * K), (forall x : K * K, @List.In (K * K) x digits) -> @List.NoDup (K * K) digits -> forall layers : list (@M4.Layer I U H), (forall i : @M4.Layer I U H, @List.In (@M4.Layer I U H) i layers) -> @List.NoDup (@M4.Layer I U H) layers -> forall rows : list (@M4.Row I U H), (forall i : @M4.Row I U H, @List.In (@M4.Row I U H) i rows) -> @List.NoDup (@M4.Row I U H) rows -> forall (q : nat) (e : K * K -> nat), (forall p : K * K, e p < q) -> (forall x y : K * K, e x = e y -> x = y) -> (forall b : nat, b < q -> exists x : K * K, e x = b) -> forall P : nat, 2 * P < @length U us -> (forall b : @M4.Row I U H -> K * K, @M4.label I U H K slope point a m zero add ts rows q e b < PeanoNat.Nat.pow q (@length (@M4.Row I U H) rows)) /\ (forall b c : @M4.Row I U H -> K * K, @M4.label I U H K slope point a m zero add ts rows q e b = @M4.label I U H K slope point a m zero add ts rows q e c -> @M4.same (@M4.Row I U H) (K * K) b c) /\ (forall n0 : nat, n0 < PeanoNat.Nat.pow q (@length (@M4.Row I U H) rows) -> exists b : @M4.Row I U H -> K * K, @M4.label I U H K slope point a m zero add ts rows q e b = n0) /\ @length (@M4.Layer I U H -> K * K) (@M4.samples I U H K eqL zero digits layers) = PeanoNat.Nat.pow (@length (K * K) digits) (@length (@M4.Layer I U H) layers) /\ @List.NoDup (@M4.Layer I U H) layers /\ (forall v w : I -> K, (exists i : I, v i <> zero) -> (exists i : I, w i <> zero) -> forall (b c : @M4.Row I U H -> K * K) (offset k : nat), k <= P -> @M4.total (@M4.Layer I U H -> K * K) (@M4.samples I U H K eqL zero digits layers) (fun x : @M4.Layer I U H -> K * K => PeanoNat.Nat.pow (offset + @M4.label I U H K slope point a m zero add ts rows q e (@M4.line I U H K add mul v b x)) k) = @M4.total (@M4.Layer I U H -> K * K) (@M4.samples I U H K eqL zero digits layers) (fun x : @M4.Layer I U H -> K * K => PeanoNat.Nat.pow (offset + @M4.label I U H K slope point a m zero add ts rows q e (@M4.line I U H K add mul w c x)) k))) /\
  (* M4.corners *)
  (forall (C : Type) (f : C -> nat), (forall a b : C, f a = f b -> a = b) -> forall x y : C, x <> y -> PeanoNat.Nat.pow (f x) 1 <> PeanoNat.Nat.pow (f y) 1) /\
  (* M4.triangle *)
  (forall (C Z : Type) (x y : C -> nat) (z : C -> Z), (forall i j : C, x i = x j -> y i = y j -> z i = z j -> i = j) -> forall n : nat, 0 < n -> (forall i : C, x i + y i <= n) -> forall a b : C, x a = n -> y b = n -> forall f : C -> nat, (forall i j : C, f i = f j -> i = j) -> ~ (exists m : nat, forall l : list C, @M4.Axis C Z x y z l -> @M4.total C l (fun i : C => PeanoNat.Nat.pow (f i) 1) = m)) /\
  (* M4.partitions *)
  (forall (C : Type) (f : C -> nat) (p q : list (list C)), @Permutation.Permutation C (@List.flat_map (list C) C (fun l : list C => l) p) (@List.flat_map (list C) C (fun l : list C => l) q) -> @length (list C) p <> @length (list C) q -> forall m : nat, m <> 0 -> (forall l : list C, @List.In (list C) l p -> @M4.total C l f = m) -> (forall l : list C, @List.In (list C) l q -> @M4.total C l f = m) -> False) /\
  (* M4.reject *)
  (forall (B : Type) (n : nat) (xs : list B), @M4.frame B n xs = @None (list B) <-> @length B xs <> n) /\
  (* M4.properPrefix *)
  (forall (B : Type) (n : nat) (xs ys : list B), ys <> @nil B -> @M4.frame B n (xs ++ ys) <> @None (list B) -> @M4.frame B n xs = @None (list B)) /\
  (* M5 *)
  (* M5.full_line *)
  (forall g : M5.Grid, M5.ActionLaws g -> forall v : M5.Vec, M5.Bound (M5.q g) (M5.d g) v -> forall x : nat, M5.Active g v <-> (forall s : nat, s < M5.side g -> forall t : nat, t < M5.side g -> M5.move g v s x = M5.move g v t x -> s = t)) /\
  (* M5.slopeCriterion *)
  (forall (g : M5.Grid) (P : nat) (L v : M5.Vec), M5.passes g P L v = true <-> M5.Magic g P L v) /\
  (* M5.rejectZero *)
  (forall (g : M5.Grid) (P : nat) (L v : M5.Vec), (forall i : nat, i < M5.d g -> v i = 0) -> M5.passes g P L v = false) /\
  (* M5.hypertime_crystal *)
  (forall (g : M5.Grid) (P : nat) (V : list M5.Vec) (count : nat) (book : M5.Op), M5.solve g P V count book = true <-> (exists a : nat, a < count /\ M5.Normal (M5.size g) (book a) /\ (forall v : M5.Vec, @List.In M5.Vec v V -> M5.Magic g P (book a) v))) /\
  (* M5.linear_crystal *)
  (forall (g : M5.Grid) (P : nat) (V : list M5.Vec), M5.matrixSearch g P V = true <-> (exists a : nat, a < PeanoNat.Nat.pow (M5.q g) (M5.width g * M5.width g) /\ M5.Normal (M5.size g) (M5.matrixLabel g a) /\ (forall v : M5.Vec, @List.In M5.Vec v V -> M5.Magic g P (M5.matrixLabel g a) v))) /\
  (* M5.arbitrary_crystal *)
  (forall g : M5.Grid, M5.ActionLaws g -> forall (P : nat) (V : list M5.Vec), M5.tableSearch g P V = true <-> (exists L : M5.Vec, M5.Normal (M5.size g) L /\ (forall v : M5.Vec, @List.In M5.Vec v V -> M5.Magic g P L v))) /\
  (* M5.powerLift *)
  (forall (q b m n : nat) (X Y : M5.Op) (k : nat) (f h : M5.Vec), M5.Mixed b m n X Y k f h -> M5.tot m (fun s : nat => PeanoNat.Nat.pow (M5.pack q b (X s) + 1) k * f s) = M5.tot n (fun t : nat => PeanoNat.Nat.pow (M5.pack q b (Y t) + 1) k * h t)) /\
  (* M5.strength_magic *)
  (forall (g : M5.Grid) (P : nat) (L v : M5.Vec), M5.Bound (M5.q g) (M5.d g) v -> M5.Active g v -> (forall s : nat, s < M5.side g -> forall x : nat, x < M5.size g -> 1 <= L (M5.move g v s x) <= M5.size g) -> (forall x : nat, x < M5.size g -> M5.Mixed (M5.width g) (M5.side g) (M5.size g) (fun s : nat => M5.digit (M5.q g) (L (M5.move g v s x) - 1)) (M5.digit (M5.q g)) P (fun _ : nat => M5.size g) (fun _ : nat => M5.side g)) -> M5.Magic g P L v) /\
  (* M5.integer_knot *)
  (forall g : M5.Grid, M5.ActionLaws g -> forall p : nat, 0 < p -> p <= M5.q g -> forall (k : nat -> BinNums.Z) (x : nat), (exists i : nat, i < M5.d g /\ ~ BinInt.Z.divide (BinInt.Z.of_nat p) (k i)) <-> (forall s : nat, s < M5.side g -> forall t : nat, t < M5.side g -> M5.move g (M5.knot p k) s x = M5.move g (M5.knot p k) t x -> s = t)) /\
  (* M5.binary_obstruction *)
  (forall L : M5.Vec, M5.Normal 4 L -> ~ (M5.Magic (M5.binary 1) 1 L (M5.digit 2 1) /\ M5.Magic (M5.binary 1) 1 L (M5.digit 2 2))) /\
  (* M5.diagonal_example *)
  (M5.Normal 4 (M5.matrixLabel (M5.binary 1) 9) /\ M5.Magic (M5.binary 1) 1 (M5.matrixLabel (M5.binary 1) 9) (M5.digit 2 3)) /\
  (* M5.momentCriterion *)
  (forall (n m b : nat) (F : M5.Op), M5.checkMoment n m b F = true <-> (forall x : nat, x < n -> M5.tot m (fun s : nat => F s x) = b)) /\
  (* M6 *)
  (* M6.opposite_rows *)
  (forall (P L : Type) (t : P -> P) (u : L -> L) (rows : L -> list P) (v : P -> BinNums.Z) (keep : L -> Prop), (forall i : L, @Permutation.Permutation P (rows (u i)) (@ListDef.map P P t (rows i))) -> (forall p : P, v (t p) = BinInt.Z.opp (v p)) -> (forall i : L, u i = i \/ keep i \/ keep (u i)) -> (forall i : L, M6.total (@ListDef.map P BinNums.Z v (rows i)) = BinNums.Z0) <-> (forall i : L, keep i -> M6.total (@ListDef.map P BinNums.Z v (rows i)) = BinNums.Z0)) /\
  (* M6.ranked_reduction *)
  (forall (P L : Type) (t : P -> P) (u : L -> L) (rows : L -> list P) (v : P -> BinNums.Z) (rank : L -> nat), (forall i : L, u (u i) = i) -> (forall i j : L, rank i = rank j -> i = j) -> (forall i : L, @Permutation.Permutation P (rows (u i)) (@ListDef.map P P t (rows i))) -> (forall p : P, v (t p) = BinInt.Z.opp (v p)) -> (forall i : L, M6.total (@ListDef.map P BinNums.Z v (rows i)) = BinNums.Z0) <-> (forall i : L, rank i < rank (u i) -> M6.total (@ListDef.map P BinNums.Z v (rows i)) = BinNums.Z0)) /\
  (* M6.hex_sound *)
  (forall (r : nat) (w : list BinNums.Z), M6.checkHex r w = true -> M6.MagicHex r w) /\
  (* M6.magic_hexagon_order_twelve *)
  (M6.MagicHex 11 M6.w12) /\
  (* M6.magic_hexagon_order_thirteen *)
  (M6.MagicHex 12 M6.w13) /\
  (* M6.magic_hexagon_order_fourteen *)
  (M6.MagicHex 13 M6.w14) /\
  (* M6.magic_hexagon_order_fifteen *)
  (M6.MagicHex 14 M6.w15) /\
  (* M6.normal_orders *)
  (forall (r : nat) (l : list (list BinNums.Z)) (m : BinNums.Z), @length (list BinNums.Z) l = 2 * r + 1 -> @Permutation.Permutation BinNums.Z (@List.concat BinNums.Z l) (M6.initial (3 * r * (r + 1) + 1)) -> (forall a : list BinNums.Z, @List.In (list BinNums.Z) a l -> M6.total a = m) -> r = 0 \/ r = 2) /\
  (* M6.magic_stars *)
  (M6.solves 6 (BinNums.Zpos BinNums.xH :: BinNums.Zneg (BinNums.xI BinNums.xH) :: BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: BinNums.Zneg (BinNums.xO BinNums.xH) :: BinNums.Zpos (BinNums.xO (BinNums.xI BinNums.xH)) :: @nil BinNums.Z) (M6.star 3) = true /\ M6.solves 8 (BinNums.Zpos BinNums.xH :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xO (BinNums.xO (BinNums.xO BinNums.xH))) :: BinNums.Zpos (BinNums.xO (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO BinNums.xH) :: BinNums.Zneg (BinNums.xI (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zneg (BinNums.xI BinNums.xH) :: @nil BinNums.Z) (M6.star 4) = true /\ M6.solves 10 (BinNums.Zpos BinNums.xH :: BinNums.Zpos (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xO (BinNums.xO BinNums.xH))) :: BinNums.Zneg (BinNums.xO (BinNums.xI BinNums.xH)) :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: BinNums.Zneg (BinNums.xO BinNums.xH) :: BinNums.Zpos (BinNums.xI (BinNums.xO (BinNums.xO BinNums.xH))) :: BinNums.Zneg (BinNums.xI (BinNums.xI BinNums.xH)) :: BinNums.Zpos (BinNums.xO (BinNums.xI (BinNums.xO BinNums.xH))) :: BinNums.Zneg (BinNums.xI BinNums.xH) :: @nil BinNums.Z) (M6.star 5) = true) /\
  (* M6.magic_cuboctahedron *)
  (M6.solves 6 (BinNums.Zpos BinNums.xH :: BinNums.Zpos (BinNums.xO BinNums.xH) :: BinNums.Zpos (BinNums.xI BinNums.xH) :: BinNums.Zneg (BinNums.xO (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: @nil BinNums.Z) M6.cuboct = true) /\
  (* M6.magic_rhombic *)
  (M6.solves 7 (BinNums.Zpos BinNums.xH :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xO (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zneg (BinNums.xO BinNums.xH) :: BinNums.Zneg (BinNums.xI BinNums.xH) :: BinNums.Zpos (BinNums.xI (BinNums.xI BinNums.xH)) :: @nil BinNums.Z) M6.rhomb = true) /\
  (* M6.magic_circles *)
  (M6.solves 12 (BinNums.Zpos BinNums.xH :: BinNums.Zpos (BinNums.xO BinNums.xH) :: BinNums.Zpos (BinNums.xI BinNums.xH) :: BinNums.Zpos (BinNums.xO (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xI (BinNums.xO BinNums.xH)) :: BinNums.Zpos (BinNums.xO (BinNums.xO (BinNums.xO BinNums.xH))) :: BinNums.Zpos (BinNums.xI (BinNums.xO (BinNums.xO BinNums.xH))) :: BinNums.Zpos (BinNums.xI (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xI BinNums.xH)) :: BinNums.Zneg (BinNums.xO (BinNums.xI (BinNums.xO BinNums.xH))) :: BinNums.Zneg (BinNums.xO (BinNums.xO (BinNums.xI BinNums.xH))) :: BinNums.Zneg (BinNums.xI (BinNums.xI (BinNums.xO BinNums.xH))) :: @nil BinNums.Z) (M6.circles 3 4) = true) /\
  (* M6.solid_reduction *)
  (forall (w : list BinNums.Z) (m : nat) (faces : list (list BinNums.Z)), M6.zeroRows w (M6.solid m faces) = true <-> M6.zeroRows w faces = true) /\
  (* M6.circle_reduction *)
  (forall (w : list BinNums.Z) (r h : nat), M6.zeroRows w (M6.circles r h) = true <-> M6.zeroRows w (M6.spokes r h) = true) /\
  (* M6.singleton_obstruction *)
  (forall v : BinNums.Z -> BinNums.Z, (forall x y : BinNums.Z, v x = v y -> x = y) -> (forall i : BinNums.Z, i = BinNums.Zneg BinNums.xH \/ i = BinNums.Zpos BinNums.xH -> M6.total (@ListDef.map BinNums.Z BinNums.Z v (i :: @nil BinNums.Z)) = BinNums.Z0) -> False) /\
  (* M6.edge_obstruction *)
  (forall (P : Type) (v : P -> BinNums.Z), (forall x y : P, v x = v y -> x = y) -> forall a b c : P, b <> c -> BinInt.Z.add (v a) (v b) = BinNums.Z0 -> BinInt.Z.add (v a) (v c) = BinNums.Z0 -> False) /\
  (* M6.odd_tips *)
  (forall h j : nat, 2 * j <> 2 * h + 1) /\
  (* M7 *)
  (* M7.strength_molc *)
  (forall (X I S L D F : Type) (syms : list S), @List.NoDup S syms -> (forall t : S, @List.In S t syms) -> forall (line : L -> S -> X) (out : X -> I -> S) (read : S -> D -> F) (digits : list D), (forall a b : S, (forall j : D, @List.In D j digits -> read a j = read b j) -> a = b) -> forall P : nat, @length D digits <= P -> @M7.Joint X I S out -> @M7.Strength X I S L D F P line out read -> @M7.Joint X I S out /\ @M7.Latin X I S L syms line out) /\
  (* M7.mix_joint *)
  (@M7.Joint M7.Cell bool M7.W M7.mix) /\
  (* M7.mix_linear *)
  (forall (s t : M7.Cell) (i : bool), M7.mix (M7.plusC s t) i = M7.plusW (M7.mix s i) (M7.mix t i)) /\
  (* M7.mix_strength *)
  (@M7.Strength M7.Cell bool M7.W (bool * M7.W) bool bool 1 M7.axes M7.mix M7.bit) /\
  (* M7.mix_not_latin *)
  (~ @M7.Latin M7.Cell bool M7.W (bool * M7.W) M7.words4 M7.axes M7.mix) /\
  (* M7.mix_uniform *)
  (forall (l : bool * M7.W) (i j b : bool), @length M7.W (@List.filter M7.W (fun t : M7.W => Bool.eqb (M7.bit (M7.mix (M7.axes l t) i) j) b) M7.words4) = 2) /\
  (* M7.strength_bound *)
  (forall (X I S L D F : Type) (P : nat) (line : L -> S -> X) (out : X -> I -> S) (read : S -> D -> F), @M7.Strength X I S L D F P line out read -> forall syms : list S, (forall t : S, @List.In S t syms) -> L -> forall mask : list (I * D), @length (I * D) mask <= P -> forall targets : list (I -> S), @List.NoDup (list F) (@ListDef.map (I -> S) (list F) (fun y : I -> S => @ListDef.map (I * D) F (fun j : I * D => read (y (@fst I D j)) (@snd I D j)) mask) targets) -> @length (I -> S) targets <= @length S syms) /\
  (* M7.latin_iff_blocks *)
  (forall (X I S L D F : Type) (syms : list S), @List.NoDup S syms -> (forall t : S, @List.In S t syms) -> forall (line : L -> S -> X) (out : X -> I -> S) (read : S -> D -> F) (digits : list D), (forall a b : S, (forall j : D, @List.In D j digits -> read a j = read b j) -> a = b) -> @M7.Latin X I S L syms line out <-> (forall (l : L) (i : I), @M7.Covers X I S L D F line out read l (@ListDef.map D (I * D) (@pair I D i) digits))) /\
  (* M7.kernel_iff *)
  (forall (X I S L : Type) (syms : list S), @List.NoDup S syms -> (forall t : S, @List.In S t syms) -> forall (line : L -> S -> X) (out : X -> I -> S) (zero : S) (sub : S -> S -> S), (forall x : S, sub x zero = x) -> (forall x y : S, sub x y = zero <-> x = y) -> forall H : L -> I -> S -> S, (forall (l : L) (i : I) (x y : S), sub (out (line l x) i) (out (line l y) i) = H l i (sub x y)) -> @M7.Latin X I S L syms line out <-> (forall (l : L) (i : I) (x : S), H l i x = zero -> x = zero)) /\
  (* M7.joint_slice *)
  (forall (X I S : Type) (out : X -> I -> S), @M7.Joint X I S out -> forall (fixed : I -> bool) (y z : I -> S), exists ! x : X, (forall i : I, fixed i = true -> out x i = y i) /\ (forall i : I, fixed i = false -> out x i = z i)) /\
  (* M7.no_cross *)
  (forall (A B : Type) (labels : list B), @List.NoDup B labels -> forall (block : list A) (label : A -> B), 1 < @length A block -> @length A block * @length A block <= @length B labels -> ~ (forall b : B, @List.In B b labels -> exists x : A, @List.In A x block /\ label x = b)) /\
  (* M7.all_meet_bound *)
  (forall (A B : Type) (labels : list B), @List.NoDup B labels -> forall (block : list A) (label : A -> B), (forall b : B, @List.In B b labels -> exists x : A, @List.In A x block /\ label x = b) -> @length B labels <= @length A block) /\
  (* M7.series_bijection *)
  (forall (A B L : Type) (xs : list A) (ys : list B) (ea : A -> A -> bool) (eb : B -> B -> bool) (a : A) (b : B), @M7.ExactEq A ea -> @M7.ExactEq B eb -> @List.NoDup A xs -> @List.NoDup B ys -> forall (cost : L -> A -> B -> nat) (goal : L -> nat), (forall f : A -> B, @M7.Table A B L xs ys cost goal f -> @M7.Table B A L ys xs (@M7.flipCost A B L cost) goal (@M7.back A B xs a eb f) /\ (forall x : A, @List.In A x xs -> @M7.back B A ys b ea (@M7.back A B xs a eb f) x = f x)) /\ (forall g : B -> A, @M7.Table B A L ys xs (@M7.flipCost A B L cost) goal g -> @M7.Table A B L xs ys cost goal (@M7.back B A ys b ea g) /\ (forall y : B, @List.In B y ys -> @M7.back A B xs a eb (@M7.back B A ys b ea g) y = g y))) /\
  (* M7.transport_table *)
  (forall (A B L : Type) (xs : list A) (ys : list B) (e : B -> B -> bool) (cost : L -> A -> B -> nat) (goal : L -> nat) (f : A -> B) (a : A), @M7.ExactEq B e -> @List.NoDup B ys -> @M7.Table A B L xs ys cost goal f -> @M7.Table B A L ys xs (@M7.flipCost A B L cost) goal (@M7.back A B xs a e f)) /\
  (* M7.inverse_ok *)
  (forall (A B : Type) (xs : list A) (ys : list B) (e : B -> B -> bool) (a : A), @M7.ExactEq B e -> @List.NoDup B ys -> forall f : A -> B, @Permutation.Permutation B (@ListDef.map A B f xs) ys -> (forall x : A, @List.In A x xs -> @M7.back A B xs a e f (f x) = x) /\ @Permutation.Permutation A (@ListDef.map B A (@M7.back A B xs a e f) ys) xs) /\
  (* M7.partition_iff *)
  (forall (A L : Type) (cells : list A) (nums : list nat) (e : A -> A -> bool), @M7.ExactEq A e -> @List.NoDup A cells -> @length nat nums = @length A cells -> forall (onLine : L -> A -> bool) (width : L -> nat) (g : nat -> A), @M7.Table nat A L nums cells (@M7.flipCost A nat L (@M7.lineCost L A onLine)) (@M7.target L (@length nat nums) width) g <-> (forall c : A, @List.In A c cells -> exists ! n : nat, @List.In nat n nums /\ g n = c) /\ (forall l : L, List.list_sum (@ListDef.map nat nat (fun n : nat => if onLine l (g n) then 2 * n else 0) nums) = width l * (@length nat nums + 1))) /\
  (* M7.check_iff *)
  (forall (A B L : Type) (xs : list A) (ys : list B), @List.NoDup B ys -> forall e : B -> B -> bool, @M7.ExactEq B e -> forall ls : list L, (forall l : L, @List.In L l ls) -> forall (cost : L -> A -> B -> nat) (goal : L -> nat) (f : A -> B), @M7.checkTable A B L xs ys e ls cost goal f = true <-> @M7.Table A B L xs ys cost goal f) /\
  (* M7.line_parity *)
  (forall (A L : Type) (cells : list A) (nums : list nat) (onLine : L -> A -> bool) (goal : L -> nat) (f : A -> nat), @M7.Table A nat L cells nums (@M7.lineCost L A onLine) goal f -> forall l : L, exists k : nat, goal l = 2 * k) /\
  (* M7.axis_iff *)
  (forall (A J : Type) (eqJ : J -> J -> bool), @M7.ExactEq J eqJ -> forall (dims : list J) (coord : A -> J -> nat) (d : J) (p x : A), @M7.axis A J dims eqJ coord (d, p) x = true <-> (forall j : J, @List.In J j dims -> j = d \/ coord x j = coord p j)).
Proof.
  exact (conj (@M1.six) (conj (@M1.seven) (conj (@M1.cubes) (conj (@M1.allLargePowers) (conj (@M1.orthotopes) (conj (@M1.rectangles) (conj (@M1.rawImpossible) (conj (@M1.shortSide) (conj (@M2.fractal_magic) (conj (@M2.canonical) (conj (@M2.vector_magic) (conj (@M2.simplex) (conj (@M2.pentachoron) (conj (@M2.carpet) (conj (@M2.vicsek) (conj (@M2.dust) (conj (@M2.menger) (conj (@M2.line_size) (conj (@M2.run_sound) (conj (@M2.rejection) (conj (@M2.edge_obstruction) (conj (@M2.pentachoron_edge) (conj (@M3.family) (conj (@M3.distance) (conj (@M3.mds) (conj (@M3.cauchy) (conj (@M3.labels) (conj (@M3.clifford) (conj (@M3.slices) (conj (@M3.harmonic) (conj (@M3.moments) (conj (@M3.zonal) (conj (@M3.odd_mode) (conj (@M3.gauge) (conj (@M3.reject) (conj (@M3.nasik5) (conj (@M3.affine_limit) (conj (@M3.no_descent) (conj (@M3.obstruction) (conj (@M3.nasik3) (conj (@M4.normal) (conj (@M4.wonderland) (conj (@M4.reversible) (conj (@M4.linearMix) (conj (@M4.twoPots) (conj (@M4.lattice) (conj (@M4.faithful) (conj (@M4.festival) (conj (@M4.corners) (conj (@M4.triangle) (conj (@M4.partitions) (conj (@M4.reject) (conj (@M4.properPrefix) (conj (@M5.full_line) (conj (@M5.slopeCriterion) (conj (@M5.rejectZero) (conj (@M5.hypertime_crystal) (conj (@M5.linear_crystal) (conj (@M5.arbitrary_crystal) (conj (@M5.powerLift) (conj (@M5.strength_magic) (conj (@M5.integer_knot) (conj (@M5.binary_obstruction) (conj (@M5.diagonal_example) (conj (@M5.momentCriterion) (conj (@M6.opposite_rows) (conj (@M6.ranked_reduction) (conj (@M6.hex_sound) (conj (@M6.magic_hexagon_order_twelve) (conj (@M6.magic_hexagon_order_thirteen) (conj (@M6.magic_hexagon_order_fourteen) (conj (@M6.magic_hexagon_order_fifteen) (conj (@M6.normal_orders) (conj (@M6.magic_stars) (conj (@M6.magic_cuboctahedron) (conj (@M6.magic_rhombic) (conj (@M6.magic_circles) (conj (@M6.solid_reduction) (conj (@M6.circle_reduction) (conj (@M6.singleton_obstruction) (conj (@M6.edge_obstruction) (conj (@M6.odd_tips) (conj (@M7.strength_molc) (conj (@M7.mix_joint) (conj (@M7.mix_linear) (conj (@M7.mix_strength) (conj (@M7.mix_not_latin) (conj (@M7.mix_uniform) (conj (@M7.strength_bound) (conj (@M7.latin_iff_blocks) (conj (@M7.kernel_iff) (conj (@M7.joint_slice) (conj (@M7.no_cross) (conj (@M7.all_meet_bound) (conj (@M7.series_bijection) (conj (@M7.transport_table) (conj (@M7.inverse_ok) (conj (@M7.partition_iff) (conj (@M7.check_iff) (conj (@M7.line_parity) (@M7.axis_iff))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.

Print Assumptions M1.six.
Print Assumptions M1.seven.
Print Assumptions M1.cubes.
Print Assumptions M1.allLargePowers.
Print Assumptions M1.orthotopes.
Print Assumptions M1.rectangles.
Print Assumptions M1.rawImpossible.
Print Assumptions M1.shortSide.
Print Assumptions M2.fractal_magic.
Print Assumptions M2.canonical.
Print Assumptions M2.vector_magic.
Print Assumptions M2.simplex.
Print Assumptions M2.pentachoron.
Print Assumptions M2.carpet.
Print Assumptions M2.vicsek.
Print Assumptions M2.dust.
Print Assumptions M2.menger.
Print Assumptions M2.line_size.
Print Assumptions M2.run_sound.
Print Assumptions M2.rejection.
Print Assumptions M2.edge_obstruction.
Print Assumptions M2.pentachoron_edge.
Print Assumptions M3.family.
Print Assumptions M3.distance.
Print Assumptions M3.mds.
Print Assumptions M3.cauchy.
Print Assumptions M3.labels.
Print Assumptions M3.clifford.
Print Assumptions M3.slices.
Print Assumptions M3.harmonic.
Print Assumptions M3.moments.
Print Assumptions M3.zonal.
Print Assumptions M3.odd_mode.
Print Assumptions M3.gauge.
Print Assumptions M3.reject.
Print Assumptions M3.nasik5.
Print Assumptions M3.affine_limit.
Print Assumptions M3.no_descent.
Print Assumptions M3.obstruction.
Print Assumptions M3.nasik3.
Print Assumptions M4.normal.
Print Assumptions M4.wonderland.
Print Assumptions M4.reversible.
Print Assumptions M4.linearMix.
Print Assumptions M4.twoPots.
Print Assumptions M4.lattice.
Print Assumptions M4.faithful.
Print Assumptions M4.festival.
Print Assumptions M4.corners.
Print Assumptions M4.triangle.
Print Assumptions M4.partitions.
Print Assumptions M4.reject.
Print Assumptions M4.properPrefix.
Print Assumptions M5.full_line.
Print Assumptions M5.slopeCriterion.
Print Assumptions M5.rejectZero.
Print Assumptions M5.hypertime_crystal.
Print Assumptions M5.linear_crystal.
Print Assumptions M5.arbitrary_crystal.
Print Assumptions M5.powerLift.
Print Assumptions M5.strength_magic.
Print Assumptions M5.integer_knot.
Print Assumptions M5.binary_obstruction.
Print Assumptions M5.diagonal_example.
Print Assumptions M5.momentCriterion.
Print Assumptions M6.opposite_rows.
Print Assumptions M6.ranked_reduction.
Print Assumptions M6.hex_sound.
Print Assumptions M6.magic_hexagon_order_twelve.
Print Assumptions M6.magic_hexagon_order_thirteen.
Print Assumptions M6.magic_hexagon_order_fourteen.
Print Assumptions M6.magic_hexagon_order_fifteen.
Print Assumptions M6.normal_orders.
Print Assumptions M6.magic_stars.
Print Assumptions M6.magic_cuboctahedron.
Print Assumptions M6.magic_rhombic.
Print Assumptions M6.magic_circles.
Print Assumptions M6.solid_reduction.
Print Assumptions M6.circle_reduction.
Print Assumptions M6.singleton_obstruction.
Print Assumptions M6.edge_obstruction.
Print Assumptions M6.odd_tips.
Print Assumptions M7.strength_molc.
Print Assumptions M7.mix_joint.
Print Assumptions M7.mix_linear.
Print Assumptions M7.mix_strength.
Print Assumptions M7.mix_not_latin.
Print Assumptions M7.mix_uniform.
Print Assumptions M7.strength_bound.
Print Assumptions M7.latin_iff_blocks.
Print Assumptions M7.kernel_iff.
Print Assumptions M7.joint_slice.
Print Assumptions M7.no_cross.
Print Assumptions M7.all_meet_bound.
Print Assumptions M7.series_bijection.
Print Assumptions M7.transport_table.
Print Assumptions M7.inverse_ok.
Print Assumptions M7.partition_iff.
Print Assumptions M7.check_iff.
Print Assumptions M7.line_parity.
Print Assumptions M7.axis_iff.
Print Assumptions moonshots_ultra_funny_unified_multimagic.
