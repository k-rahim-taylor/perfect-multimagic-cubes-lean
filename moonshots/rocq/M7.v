(*
Alice gave each tart a seat. The Hatter read the seating chart backwards
and got the menu. "Same bill," said Alice. "You only shuffled the sums."
The Queen asked for Latin. "Read a whole word, Your Majesty, not one letter!"
PUNCH LINE: series_bijection
Not claimed: existence of a filling for every shape.
*)
From Stdlib Require Import List Permutation PeanoNat Bool.
Import ListNotations.
Set Implicit Arguments.

Definition back {A B : Type} (xs : list A) (a : A) (e : B -> B -> bool)
    (f : A -> B) (y : B) :=
  match find (fun x => e (f x) y) xs with Some t => t | None => a end.

Definition ExactEq {B : Type} (e : B -> B -> bool) :=
  forall x y, e x y = true <-> x = y.

Theorem inverse_ok {A B : Type} {xs : list A} {ys : list B} {e : B -> B -> bool}
    (a : A) (he : ExactEq e) (dy : NoDup ys) {f : A -> B}
    (p : Permutation (map f xs) ys) :
    (forall x, In x xs -> back xs a e f (f x) = x) /\
    Permutation (map (back xs a e f) ys) xs.
Proof.
  assert (inj : forall l, NoDup (map f l) ->
    forall u v, In u l -> In v l -> f u = f v -> u = v).
  { induction l as [|z l IH]; simpl; intros dn u v hu hv eq; [contradiction|].
    inversion dn as [|? ? hn dt]; subst.
    destruct hu as [<-|hu], hv as [<-|hv]; auto.
    - exfalso; apply hn; rewrite eq; apply in_map; auto.
    - exfalso; apply hn; rewrite <- eq; apply in_map; auto. }
  assert (left : forall x, In x xs -> back xs a e f (f x) = x).
  { intros x hx; unfold back.
    destruct (find (fun t => e (f t) (f x)) xs) as [t|] eqn:h.
    - apply find_some in h as [ht et].
      exact (inj xs (Permutation_NoDup (Permutation_sym p) dy) t x ht hx
        (proj1 (he _ _) et)).
    - apply (find_none _ _ h x) in hx; rewrite (proj2 (he _ _) eq_refl) in hx.
      discriminate. }
  split; [exact left|].
  pose proof (Permutation_map (back xs a e f) (Permutation_sym p)) as q.
  rewrite map_map in q.
  rewrite (map_ext_in (fun x => back xs a e f (f x)) (fun x => x) xs left), map_id in q; exact q.
Qed.

Definition Table {A B L : Type} (xs : list A) (ys : list B)
    (cost : L -> A -> B -> nat) (goal : L -> nat) (f : A -> B) :=
  Permutation (map f xs) ys /\
  forall l, list_sum (map (fun x => cost l x (f x)) xs) = goal l.

Definition flipCost {A B L : Type} (cost : L -> A -> B -> nat)
    (l : L) (y : B) (x : A) := cost l x y.

Theorem transport_table {A B L : Type} {xs : list A} {ys : list B}
    {e : B -> B -> bool} {cost : L -> A -> B -> nat} {goal : L -> nat} {f : A -> B}
    (a : A) (he : ExactEq e) (dy : NoDup ys) (h : Table xs ys cost goal f) :
    Table ys xs (flipCost cost) goal (back xs a e f).
Proof.
  destruct h as [p h]; destruct (inverse_ok a he dy p) as [left q].
  split; [exact q|]; intro l.
  assert (same : forall u v, Permutation u v -> list_sum u = list_sum v).
  { intros u v hp; induction hp; simpl; unfold list_sum in *; simpl in *;
      try congruence. rewrite !Nat.add_assoc, (Nat.add_comm y x); reflexivity. }
  rewrite <- (same _ _ (Permutation_map (fun y => flipCost cost l y (back xs a e f y)) p)).
  rewrite map_map, <- (h l). f_equal. apply map_ext_in.
  intros x hx; unfold flipCost; rewrite left by assumption; reflexivity.
Qed.

Theorem series_bijection {A B L : Type} {xs : list A} {ys : list B}
    {ea : A -> A -> bool} {eb : B -> B -> bool} (a : A) (b : B)
    (ha : ExactEq ea) (hb : ExactEq eb) (dx : NoDup xs) (dy : NoDup ys)
    (cost : L -> A -> B -> nat) (goal : L -> nat) :
    (forall f, Table xs ys cost goal f ->
      Table ys xs (flipCost cost) goal (back xs a eb f) /\
      forall x, In x xs -> back ys b ea (back xs a eb f) x = f x) /\
    (forall g, Table ys xs (flipCost cost) goal g ->
      Table xs ys cost goal (back ys b ea g) /\
      forall y, In y ys -> back xs a eb (back ys b ea g) y = g y).
Proof.
  split.
  - intros f h; pose proof (transport_table a hb dy h) as k.
    split; [exact k|]; intros x hx.
    pose proof (Permutation_in _ (proj1 h) (in_map f xs x hx)) as m.
    pose proof (proj1 (inverse_ok b ha dx (proj1 k)) _ m) as r.
    rewrite (proj1 (inverse_ok a hb dy (proj1 h)) _ hx) in r; exact r.
  - intros g h; pose proof (transport_table b ha dx h) as k.
    split; [exact k|]; intros y hy.
    pose proof (Permutation_in _ (proj1 h) (in_map g ys y hy)) as m.
    pose proof (proj1 (inverse_ok a hb dy (proj1 k)) _ m) as r.
    rewrite (proj1 (inverse_ok b ha dx (proj1 h)) _ hy) in r; exact r.
Qed.

Definition lineCost {L A : Type} (onLine : L -> A -> bool) (l : L) (x : A) (n : nat) :=
  if onLine l x then 2 * n else 0.

Theorem all_meet_bound {A B : Type} {labels : list B} (ds : NoDup labels)
    (block : list A) (label : A -> B)
    (meet : forall b, In b labels -> exists x, In x block /\ label x = b) :
    length labels <= length block.
Proof.
  rewrite <- (length_map label block); apply NoDup_incl_length; auto.
  intros b hb; apply in_map_iff; destruct (meet b hb) as [x [hx e]]; now exists x.
Qed.

Definition Joint {X I S : Type} (out : X -> I -> S) :=
  forall y : I -> S, exists! x, forall i, out x i = y i.

Definition Latin {X I S L : Type} (syms : list S) (line : L -> S -> X)
    (out : X -> I -> S) :=
  forall l i, Permutation (map (fun t => out (line l t) i) syms) syms.

Definition Covers {X I S L D F : Type} (line : L -> S -> X) (out : X -> I -> S)
    (read : S -> D -> F) (l : L) (mask : list (I * D)) :=
  forall y : I -> S, exists t, forall j, In j mask ->
    read (out (line l t) (fst j)) (snd j) = read (y (fst j)) (snd j).

Definition Strength {X I S L D F : Type} (P : nat) (line : L -> S -> X)
    (out : X -> I -> S) (read : S -> D -> F) :=
  forall l mask, length mask <= P -> Covers line out read l mask.

Theorem latin_iff_blocks {X I S L D F : Type} {syms : list S}
    (ds : NoDup syms) (full : forall t, In t syms)
    (line : L -> S -> X) (out : X -> I -> S) (read : S -> D -> F) (digits : list D)
    (sep : forall a b, (forall j, In j digits -> read a j = read b j) -> a = b) :
    Latin syms line out <-> forall l i, Covers line out read l (map (pair i) digits).
Proof.
  split.
  - intros h l i y.
    pose proof (Permutation_in _ (Permutation_sym (h l i)) (full (y i))) as m.
    apply in_map_iff in m as [t [e _]].
    exists t; intros j hj; apply in_map_iff in hj as [d [<- _]]; simpl.
    now rewrite e.
  - intros h l i; apply Permutation_sym, NoDup_Permutation_bis; auto.
    + rewrite length_map; auto.
    + intros v _; apply in_map_iff.
      destruct (h l i (fun _ => v)) as [t ht].
      exists t; split; auto. apply sep; intros d hd.
      exact (ht (i,d) (in_map (pair i) digits d hd)).
Qed.

Theorem strength_molc {X I S L D F : Type} {syms : list S}
    (ds : NoDup syms) (full : forall t, In t syms)
    {line : L -> S -> X} {out : X -> I -> S} {read : S -> D -> F} (digits : list D)
    (sep : forall a b, (forall j, In j digits -> read a j = read b j) -> a = b)
    {P : nat} (hp : length digits <= P) (bij : Joint out)
    (h : Strength P line out read) : Joint out /\ Latin syms line out.
Proof.
  split; [exact bij|].
  apply (proj2 (latin_iff_blocks ds full line out read digits sep)).
  intros l i; apply h; now rewrite length_map.
Qed.

Theorem joint_slice {X I S : Type} {out : X -> I -> S} (h : Joint out)
    (fixed : I -> bool) (y z : I -> S) :
    exists! x, (forall i, fixed i = true -> out x i = y i) /\
               (forall i, fixed i = false -> out x i = z i).
Proof.
  destruct (h (fun i => if fixed i then y i else z i)) as [x [hx ux]].
  exists x; split.
  - split; intros i hi; rewrite hx, hi; reflexivity.
  - intros w [a b]; apply ux; intro i; destruct (fixed i) eqn:e; auto.
Qed.

Definition W := (bool * bool)%type.
Definition Cell := (W * W)%type.
Definition bit (w : W) (i : bool) := if i then snd w else fst w.
Definition axes (l : bool * W) (t : W) : Cell := if fst l then (snd l,t) else (t,snd l).
Definition words4 : list W := [(false,false);(false,true);(true,false);(true,true)].
Definition plusW (a b : W) : W := (xorb (fst a) (fst b), xorb (snd a) (snd b)).
Definition plusC (a b : Cell) : Cell := (plusW (fst a) (fst b), plusW (snd a) (snd b)).
Definition mix (s : Cell) (i : bool) : W :=
  let '((x,y),(u,v)) := s in
  if i then (xorb y u, xorb (xorb x y) u) else (xorb x u, xorb x v).
Definition undo (a b : W) : Cell :=
  let x := xorb (fst b) (snd b) in
  let u := xorb (fst a) x in
  ((x,xorb (fst b) u),(u,xorb (snd a) x)).

Theorem mix_linear (s t : Cell) (i : bool) :
    mix (plusC s t) i = plusW (mix s i) (mix t i).
Proof.
  destruct s as [[x y] [u v]], t as [[a b] [c d]], i; simpl; f_equal;
    repeat match goal with w : bool |- _ => first [clear w | destruct w] end; reflexivity.
Qed.

Theorem mix_joint : Joint mix.
Proof.
  assert (left : forall s, undo (mix s false) (mix s true) = s).
  { intros [[[] []] [[] []]]; reflexivity. }
  assert (right : forall a b, mix (undo a b) false = a /\ mix (undo a b) true = b).
  { intros [[] []] [[] []]; split; reflexivity. }
  intro y; exists (undo (y false) (y true)); split.
  - intros []; apply right.
  - intros s hs; specialize (left s); rewrite !hs in left; exact left.
Qed.

Theorem mix_strength : Strength 1 axes mix bit.
Proof.
  assert (one : forall l i j b, exists t, bit (mix (axes l t) i) j = b).
  { intros [[] [[] []]] [] [] [];
      first [exists (false,false); reflexivity | exists (true,false); reflexivity |
             exists (false,true); reflexivity]. }
  intros l mask hm y; destruct mask as [|[i j] [|a mask]].
  - exists (false,false); intros z hz; contradiction.
  - destruct (one l i j (bit (y i) j)) as [t ht].
    exists t; intros z [<-|hz]; [exact ht|contradiction].
  - simpl in hm; apply le_S_n in hm; inversion hm.
Qed.

Theorem mix_not_latin : ~ Latin words4 axes mix.
Proof.
  intro h.
  assert (m : In (false,true) words4) by (simpl; auto).
  pose proof (Permutation_in _ (Permutation_sym (h (false,(false,false)) false)) m) as r.
  simpl in r; intuition discriminate.
Qed.

Theorem strength_bound {X I S L D F : Type} {P : nat} {line : L -> S -> X}
    {out : X -> I -> S} {read : S -> D -> F} (h : Strength P line out read)
    (syms : list S) (full : forall t, In t syms) (l : L)
    (mask : list (I * D)) (hp : length mask <= P) (targets : list (I -> S))
    (nd : NoDup (map (fun y : I -> S =>
      map (fun j => read (y (fst j)) (snd j)) mask) targets)) :
    length targets <= length syms.
Proof.
  rewrite <- (length_map (fun y : I -> S =>
      map (fun j => read (y (fst j)) (snd j)) mask) targets).
  apply (all_meet_bound nd syms (fun t =>
      map (fun j => read (out (line l t) (fst j)) (snd j)) mask)).
  intros b hb; apply in_map_iff in hb as [y [<- _]].
  destruct (h l mask hp y) as [t ht].
  exists t; split; [apply full|apply map_ext_in; exact ht].
Qed.

Definition axis {A J : Type} (dims : list J) (eqJ : J -> J -> bool)
    (coord : A -> J -> nat) (l : J * A) (x : A) :=
  forallb (fun j => eqJ j (fst l) || Nat.eqb (coord x j) (coord (snd l) j)) dims.

Definition target {L : Type} (N : nat) (width : L -> nat) (l : L) := width l * (N+1).

Theorem partition_iff {A L : Type} {cells : list A} {nums : list nat}
    {e : A -> A -> bool} (he : ExactEq e) (dc : NoDup cells)
    (len : length nums = length cells) (onLine : L -> A -> bool)
    (width : L -> nat) (g : nat -> A) :
    Table nums cells (flipCost (lineCost onLine)) (target (length nums) width) g <->
    (forall c, In c cells -> exists! n, In n nums /\ g n = c) /\
    forall l, list_sum (map (fun n => if onLine l (g n) then 2*n else 0) nums) =
      width l * (length nums + 1).
Proof.
  split.
  - intros [p s]; split; [|exact s]; intros c hc.
    pose proof (Permutation_in _ (Permutation_sym p) hc) as m.
    apply in_map_iff in m as [n [<- hn]].
    exists n; split; [auto|intros k [hk eq]].
    pose proof (proj1 (inverse_ok 0 he dc p)) as left.
    specialize (left k hk); rewrite eq, (proj1 (inverse_ok 0 he dc p) n hn) in left.
    exact left.
  - intros [h s]; split; [|exact s].
    apply Permutation_sym, NoDup_Permutation_bis; [exact dc|rewrite length_map, len; auto|].
    intros c hc; apply in_map_iff; destruct (h c hc) as [n [[hn eq] _]]; now exists n.
Qed.

Definition checkTable {A B L : Type} (xs : list A) (ys : list B)
    (e : B -> B -> bool) (ls : list L)
    (cost : L -> A -> B -> nat) (goal : L -> nat) (f : A -> B) :=
  Nat.eqb (length xs) (length ys) &&
    forallb (fun y => existsb (fun x => e (f x) y) xs) ys &&
    forallb (fun l => Nat.eqb (list_sum (map (fun x => cost l x (f x)) xs)) (goal l)) ls.

Theorem check_iff {A B L : Type} (xs : list A) {ys : list B} (dy : NoDup ys)
    {e : B -> B -> bool} (he : ExactEq e) (ls : list L) (hl : forall l, In l ls)
    (cost : L -> A -> B -> nat) (goal : L -> nat) (f : A -> B) :
    checkTable xs ys e ls cost goal f = true <-> Table xs ys cost goal f.
Proof.
  unfold checkTable; rewrite !andb_true_iff, Nat.eqb_eq, !forallb_forall.
  split.
  - intros [[len h] s]; split.
    + apply Permutation_sym, NoDup_Permutation_bis; [exact dy|rewrite length_map, len; auto|].
      intros y hy; apply in_map_iff.
      specialize (h y hy); apply existsb_exists in h as [x [hx eq]].
      exists x; split; [now apply he|exact hx].
    + intro l; apply Nat.eqb_eq, s, hl.
  - intros [p s]; split.
    + split.
      * pose proof (Permutation_length p) as len; now rewrite length_map in len.
      * intros y hy; apply existsb_exists.
        pose proof (Permutation_in _ (Permutation_sym p) hy) as m.
        apply in_map_iff in m as [x [eq hx]].
        exists x; split; [exact hx|now apply he].
    + intros l _; apply Nat.eqb_eq, s.
Qed.

Theorem no_cross {A B : Type} {labels : list B} (ds : NoDup labels)
    (block : list A) (label : A -> B) (hn : 1 < length block)
    (many : length block * length block <= length labels) :
    ~ (forall b, In b labels -> exists x, In x block /\ label x = b).
Proof.
  intro h.
  assert (lt : length block * 1 < length block * length block).
  { apply Nat.mul_lt_mono_pos_l; [exact (Nat.lt_trans _ _ _ (Nat.lt_0_succ 0) hn)|exact hn]. }
  rewrite Nat.mul_1_r in lt.
  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ lt
    (Nat.le_trans _ _ _ many (all_meet_bound ds block label h)))).
Qed.

Theorem line_parity {A L : Type} {cells : list A} {nums : list nat}
    {onLine : L -> A -> bool} {goal : L -> nat} {f : A -> nat}
    (h : Table cells nums (lineCost onLine) goal f) (l : L) :
    exists k, goal l = 2 * k.
Proof.
  rewrite <- (proj2 h l); clear h.
  induction cells as [|c cs [k hk]].
  - exists 0; reflexivity.
  - exists ((if onLine l c then f c else 0) + k).
    rewrite Nat.mul_add_distr_l, <- hk.
    unfold lineCost; destruct (onLine l c) eqn:e; simpl; rewrite e; reflexivity.
Qed.

Theorem axis_iff {A J : Type} {eqJ : J -> J -> bool} (he : ExactEq eqJ)
    (dims : list J) (coord : A -> J -> nat) (d : J) (p x : A) :
    axis dims eqJ coord (d,p) x = true <->
    forall j, In j dims -> j = d \/ coord x j = coord p j.
Proof.
  unfold axis; rewrite forallb_forall; simpl.
  split; intros h j hj; specialize (h j hj).
  - now rewrite orb_true_iff, (he j d), Nat.eqb_eq in h.
  - now rewrite orb_true_iff, (he j d), Nat.eqb_eq.
Qed.

Theorem kernel_iff {X I S L : Type} {syms : list S}
    (ds : NoDup syms) (full : forall t, In t syms)
    (line : L -> S -> X) (out : X -> I -> S) (zero : S) (sub : S -> S -> S)
    (sz : forall x, sub x zero = x) (eq : forall x y, sub x y = zero <-> x = y)
    (H : L -> I -> S -> S)
    (aff : forall l i x y, sub (out (line l x) i) (out (line l y) i) = H l i (sub x y)) :
    Latin syms line out <-> forall l i x, H l i x = zero -> x = zero.
Proof.
  assert (listed : FinFun.Listing syms) by (split; assumption).
  split.
  - intros h l i x hx.
    pose proof (Permutation_NoDup (Permutation_sym (h l i)) ds) as nd.
    apply (proj2 (FinFun.Injective_carac listed _) nd).
    apply (proj1 (eq _ _)); now rewrite aff, sz, hx.
  - intros h l i; apply Permutation_map_same_l.
    + apply (proj1 (FinFun.Injective_carac listed _)).
      intros x y e; apply (proj1 (eq _ _)), (h l i).
      rewrite <- aff; now apply (proj2 (eq _ _)).
    + intros t _; apply full.
Qed.

Theorem mix_uniform (l : bool * W) (i j b : bool) :
    length (filter (fun t => Bool.eqb (bit (mix (axes l t) i) j) b) words4) = 2.
Proof.
  destruct l as [[] [[] []]], i, j, b; reflexivity.
Qed.
Print Assumptions inverse_ok.
Print Assumptions transport_table.
Print Assumptions series_bijection.
Print Assumptions all_meet_bound.
Print Assumptions latin_iff_blocks.
Print Assumptions strength_molc.
Print Assumptions joint_slice.
Print Assumptions mix_linear.
Print Assumptions mix_joint.
Print Assumptions mix_strength.
Print Assumptions mix_not_latin.
Print Assumptions strength_bound.
Print Assumptions partition_iff.
Print Assumptions check_iff.
Print Assumptions no_cross.
Print Assumptions line_parity.
Print Assumptions axis_iff.
Print Assumptions kernel_iff.
Print Assumptions mix_uniform.
From Stdlib Require Import Extraction ExtrOcamlBasic.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "
Alice gave each tart a seat. The Hatter read the seating chart backwards
and got the menu. ""Same bill,"" said Alice. ""You only shuffled the sums.""
The Queen asked for Latin. ""Read a whole word, Your Majesty, not one letter!""
PUNCH LINE: series_bijection
Not claimed: existence of a filling for every shape.
".
Extraction "Series.ml" back lineCost flipCost axis target checkTable axes mix undo bit plusC.
