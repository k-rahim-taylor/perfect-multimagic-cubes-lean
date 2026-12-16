(*
Alice asked the Queen to check both rows. "Off with the other one!"
The Cat grinned. "Its sum is the negative of this one. Even a row
that meets itself must agree with its own negative. What a lot of
nothing we have proved!"
PUNCH LINE: opposite_rows
Not claimed: every symmetric board has a solution.
*)
From Stdlib Require Import List ZArith Lia Permutation Bool Extraction ExtrOcamlBasic.
Import ListNotations.
Open Scope Z_scope.
Definition total := fold_right Z.add 0.

Theorem sum_perm (a b : list Z) : Permutation a b -> total a = total b.
Proof.
  intro h. induction h; unfold total in *; cbn [fold_right]; lia.
Qed.

Theorem sum_turn {P : Type} (t : P -> P) (v : P -> Z)
    (odd : forall p, v (t p) = -v p) (l : list P) :
    total (map v (map t l)) = -total (map v l).
Proof.
  induction l; unfold total in *; cbn [map fold_right]; [reflexivity|].
  rewrite odd, IHl. lia.
Qed.

Theorem opposite_rows {P L : Type} (t : P -> P) (u : L -> L)
    (rows : L -> list P) (v : P -> Z) (keep : L -> Prop)
    (inc : forall i, Permutation (rows (u i)) (map t (rows i)))
    (odd : forall p, v (t p) = -v p)
    (cover : forall i, u i = i \/ keep i \/ keep (u i)) :
    (forall i, total (map v (rows i)) = 0) <->
    (forall i, keep i -> total (map v (rows i)) = 0).
Proof.
  split; [auto|]. intros h i.
  pose proof (sum_perm _ _ (Permutation_map v (inc i))) as e.
  rewrite (sum_turn t v odd) in e.
  destruct (cover i) as [a|[a|a]].
  - rewrite a in e. lia.
  - apply h, a.
  - rewrite (h _ a) in e. lia.
Qed.

Theorem ranked_reduction {P L : Type} (t : P -> P) (u : L -> L)
    (rows : L -> list P) (v : P -> Z) (rank : L -> nat)
    (inv : forall i, u (u i) = i) (inj : forall i j, rank i = rank j -> i = j)
    (inc : forall i, Permutation (rows (u i)) (map t (rows i)))
    (odd : forall p, v (t p) = -v p) :
    (forall i, total (map v (rows i)) = 0) <->
    (forall i, (rank i < rank (u i))%nat -> total (map v (rows i)) = 0).
Proof.
  apply (opposite_rows t u rows v (fun i => (rank i < rank (u i))%nat) inc odd).
  intro i. rewrite inv.
  destruct (Nat.eq_dec (rank (u i)) (rank i)) as [e|e].
  - left. apply inj, e.
  - right. lia.
Qed.

Theorem edge_obstruction {P : Type} (v : P -> Z)
    (inj : forall x y, v x = v y -> x = y) (a b c : P) (ne : b <> c)
    (ab : v a + v b = 0) (ac : v a + v c = 0) : False.
Proof. apply ne, inj. lia. Qed.

Theorem fixed_zero {P : Type} (t : P -> P) (v : P -> Z)
    (odd : forall p, v (t p) = -v p) (x : P) (h : t x = x) : v x = 0.
Proof. specialize (odd x). rewrite h in odd. lia. Qed.

Theorem singleton_obstruction (v : Z -> Z)
    (inj : forall x y, v x = v y -> x = y)
    (h : forall i : Z, i = -1 \/ i = 1 -> total (map v [i]) = 0) : False.
Proof.
  pose proof (h (-1) (or_introl eq_refl)) as a.
  pose proof (h 1 (or_intror eq_refl)) as b.
  unfold total in *. cbn [map fold_right] in a,b.
  assert (-1 = 1) by (apply inj; lia). lia.
Qed.

Definition initial (n : nat) := map (fun i => Z.of_nat i+1) (seq 0 n).

Theorem twice_total (n : nat) : 2*total (initial n) = Z.of_nat n*(Z.of_nat n+1).
Proof.
  induction n; [reflexivity|].
  unfold initial, total in *. rewrite seq_S, map_app, fold_right_app.
  cbn [map fold_right Nat.add]. rewrite Z.add_0_r.
  assert (e : forall (l : list Z) x, fold_right Z.add x l =
    fold_right Z.add 0 l + x).
  { intros l x. induction l; cbn [fold_right]; lia. }
  rewrite e, Nat2Z.inj_succ. nia.
Qed.

Theorem total_rows (l : list (list Z)) (m : Z)
    (h : forall a, In a l -> total a = m) :
    total (concat l) = Z.of_nat (length l)*m.
Proof.
  induction l as [|a l ih]; [reflexivity|].
  specialize (ih (fun b hb => h b (or_intror hb))).
  specialize (h a (or_introl eq_refl)).
  cbn [concat length]. rewrite Nat2Z.inj_succ.
  unfold total in *. rewrite fold_right_app.
  assert (e : forall (s : list Z) x, fold_right Z.add x s =
    fold_right Z.add 0 s + x).
  { intros s x. induction s; cbn [fold_right]; lia. }
  rewrite e. nia.
Qed.

Theorem normal_orders (r : nat) (l : list (list Z)) (m : Z)
    (len : length l = (2*r+1)%nat)
    (vals : Permutation (concat l) (initial (3*r*(r+1)+1)))
    (h : forall a, In a l -> total a = m) : r = 0%nat \/ r = 2%nat.
Proof.
  pose proof (twice_total (3*r*(r+1)+1)) as e.
  rewrite <- (sum_perm _ _ vals), (total_rows l m h), len in e.
  repeat rewrite Nat2Z.inj_add in e. repeat rewrite Nat2Z.inj_mul in e.
  repeat rewrite Nat2Z.inj_add in e.
  change (Z.of_nat 1) with 1 in e. change (Z.of_nat 2) with 2 in e.
  change (Z.of_nat 3) with 3 in e.
  set (d := 2*Z.of_nat r+1).
  set (k := 32*m - 9*d^3 - 18*d).
  assert (eq : d*k = 5).
  { match type of e with ?x = ?y =>
      replace (d*k) with (16*(x-y)+5) by (unfold k,d; ring)
    end. rewrite e. ring. }
  clear e. clearbody k.
  assert (hd : d >= 1) by (unfold d; lia).
  assert (hk : k >= 1) by nia.
  assert (d = 1 \/ d = 3 \/ d = 5) by (unfold d in *; nia).
  destruct H as [H|[H|H]]; [unfold d in H|rewrite H in eq|unfold d in H]; lia.
Qed.

Definition spanZ (r : nat) :=
  map (fun i => Z.of_nat i - Z.of_nat r) (seq 0 (2*r+1)).
Definition grid (r : nat) := flat_map (fun y =>
  map (fun x => (x,y)) (filter (fun x => Z.abs (x+y) <=? Z.of_nat r) (spanZ r))) (spanZ r).
Definition expandHalf (w : list Z) := w ++ 0 :: map Z.opp (rev w).
Definition board r w := combine (grid r) (expandHalf w).
Definition line (d : nat) (p : Z*Z) :=
  match d with O => snd p | S O => fst p | _ => fst p + snd p end.
Definition cell := ((Z*Z)*Z)%type.
Definition rowSum (b : list cell) (d : nat) (k : Z) :=
  total (map snd (filter (fun c => line d (fst c) =? k) b)).
Definition target (r : nat) := spanZ (3*r*(r+1)/2).
Fixpoint putZ (x : Z) (l : list Z) :=
  match l with
  | [] => [x]
  | y::ys => if x <=? y then x::y::ys else y::putZ x ys
  end.
Definition sortedZ := fold_right putZ [].
Definition reflectCell (c : cell) := ((-fst (fst c),-snd (fst c)),-snd c).
Definition cell_dec (a b : cell) : {a=b}+{a<>b}.
Proof. unfold cell in *. repeat decide equality. Defined.
Definition same {A : Type} (d : forall a b : A, {a=b}+{a<>b}) (l k : list A) :=
  if list_eq_dec d l k then true else false.
Definition checkHex (r : nat) (w : list Z) :=
  let b := board r w in
  Nat.eqb (length (grid r)) (length (expandHalf w)) &&
  same Z.eq_dec (sortedZ (expandHalf w)) (target r) &&
  same cell_dec (rev b) (map reflectCell b) &&
  forallb (fun d => forallb (fun k => rowSum b d k =? 0) (spanZ r)) (seq 0 3).

Theorem put_perm (x : Z) (l : list Z) : Permutation (putZ x l) (x::l).
Proof.
  induction l as [|y l ih]; cbn [putZ]; [constructor; constructor|].
  destruct (x <=? y); [apply Permutation_refl|].
  eapply Permutation_trans; [apply perm_skip, ih|apply perm_swap].
Qed.

Theorem sorted_perm (l : list Z) : Permutation (sortedZ l) l.
Proof.
  induction l; [constructor|].
  unfold sortedZ. cbn [fold_right].
  eapply Permutation_trans; [apply put_perm|apply perm_skip, IHl].
Qed.

Definition MagicHex (r : nat) (w : list Z) : Prop :=
  let b := board r w in
  map fst b = grid r /\ Permutation (map snd b) (target r) /\
  rev b = map reflectCell b /\
  forall d : nat, (d < 3)%nat -> forall k, In k (spanZ r) -> rowSum b d k = 0.

Theorem hex_sound (r : nat) (w : list Z) (h : checkHex r w = true) : MagicHex r w.
Proof.
  unfold checkHex, same in h. repeat rewrite andb_true_iff in h.
  destruct h as [[[len vals] sy] rows]. apply Nat.eqb_eq in len.
  destruct (list_eq_dec Z.eq_dec (sortedZ (expandHalf w)) (target r)) as [eq|]; [|discriminate].
  destruct (list_eq_dec cell_dec (rev (board r w)) (map reflectCell (board r w)))
    as [sym|]; [|discriminate].
  assert (proj : forall (a : list (Z*Z)) (b : list Z), length a = length b ->
    map fst (combine a b) = a /\ map snd (combine a b) = b).
  { induction a as [|x a ih]; intros [|y b] e; try discriminate; [auto|].
    injection e as e. destruct (ih b e) as [u v]. cbn. now rewrite u,v. }
  destruct (proj _ _ len) as [p q].
  unfold MagicHex. split; [exact p|]. split.
  - unfold board. rewrite q, <-eq. apply Permutation_sym, sorted_perm.
  - split; [exact sym|]. intros d hd k hk.
    rewrite forallb_forall in rows. specialize (rows d (proj2 (in_seq 3 0 d) (ltac:(lia)))).
    rewrite forallb_forall in rows. apply Z.eqb_eq, rows, hk.
Qed.

Theorem prefix_rejected (r : nat) (a b : list Z) (ne : b <> [])
    (h : checkHex r (a ++ b) = true) : checkHex r a = false.
Proof.
  assert (len : forall w, checkHex r w = true ->
    length (grid r) = (length w + (length w + 1))%nat).
  { intros w hw. unfold checkHex in hw. repeat rewrite andb_true_iff in hw.
    destruct hw as [[[e _] _] _]. apply Nat.eqb_eq in e.
    unfold expandHalf in e. rewrite length_app in e. cbn [length] in e.
    rewrite length_map, length_rev in e. lia. }
  destruct (checkHex r a) eqn:e; [|reflexivity].
  pose proof (len _ h) as h1. pose proof (len _ e) as h2.
  rewrite length_app in h1. destruct b; [contradiction|]. cbn [length] in h1. lia.
Qed.

Definition label (w : list Z) (i : Z) :=
  Z.sgn i * nth (Z.to_nat (Z.abs i) - 1) w 0.
Definition negRow := map Z.opp.
Definition pairs (ls : list (list Z)) := ls ++ map negRow ls.
Definition zeroRows (w : list Z) (ls : list (list Z)) :=
  forallb (fun l => total (map (label w) l) =? 0) ls.

Theorem label_odd (w : list Z) (i : Z) : label w (-i) = -label w i.
Proof. unfold label. rewrite Z.sgn_opp, Z.abs_opp. ring. Qed.

Theorem half_test (w : list Z) (ls : list (list Z)) :
    zeroRows w (pairs ls) = true <-> zeroRows w ls = true.
Proof.
  unfold zeroRows, pairs. rewrite forallb_app, andb_true_iff.
  split; [tauto|]. intro h. split; [exact h|].
  rewrite forallb_forall in *. intros l hl.
  apply in_map_iff in hl. destruct hl as [a [<- ha]].
  specialize (h a ha). apply Z.eqb_eq in h. unfold negRow.
  rewrite (sum_turn _ _ (label_odd w)), h. reflexivity.
Qed.

Definition solves (m : nat) (w : list Z) (ls : list (list Z)) :=
  same Z.eq_dec (sortedZ (map Z.abs w)) (initial m) && zeroRows w ls.

Theorem solves_sound (m : nat) (w : list Z) (ls : list (list Z))
    (h : solves m w ls = true) :
    Permutation (map Z.abs w) (initial m) /\
    forall l, In l ls -> total (map (label w) l) = 0.
Proof.
  unfold solves, same, zeroRows in h.
  rewrite andb_true_iff, forallb_forall in h. destruct h as [a b].
  destruct (list_eq_dec Z.eq_dec (sortedZ (map Z.abs w)) (initial m)) as [e|];
    [|discriminate].
  split; [rewrite <- e; apply Permutation_sym, sorted_perm|].
  intros l hl. apply Z.eqb_eq, b, hl.
Qed.

Definition cycleId (h offset i : nat) :=
  let j := Z.of_nat (offset + i mod h + 1) in
  if Nat.ltb (i mod (2*h)) h then j else -j.
Definition star (h : nat) := pairs (map (fun i =>
  [cycleId h 0 i; cycleId h h i; cycleId h h (i+1); cycleId h 0 (i+2)]) (seq 0 h)).

Theorem odd_tips (h j : nat) : (2*j <> 2*h+1)%nat.
Proof. lia. Qed.

Theorem magic_stars :
    solves 6 [1;-3;-4;5;-2;6] (star 3) = true /\
    solves 8 [1;5;8;6;-2;-7;-4;-3] (star 4) = true /\
    solves 10 [1;4;-8;-6;5;-2;9;-7;10;-3] (star 5) = true.
Proof. vm_compute. repeat split. Qed.

Definition solid (m : nat) (faces : list (list Z)) :=
  pairs faces ++ map (fun i => [i;0;-i]) (initial m).
Definition cuboct := solid 6 [[1;3;5];[1;4;6];[2;3;-6];[2;4;-5];
  [1;2;3;4];[1;-2;5;6];[3;-4;5;-6]].
Definition rhomb := solid 7 [[1;2;4;5];[1;-2;6;7];[1;3;4;6];
  [1;-3;5;7];[2;3;4;-7];[2;-3;5;-6]].

Theorem magic_cuboctahedron : solves 6 [1;2;3;-6;-4;5] cuboct = true.
Proof. vm_compute. reflexivity. Qed.
Theorem magic_rhombic : solves 7 [1;5;6;-4;-2;-3;7] rhomb = true.
Proof. vm_compute. reflexivity. Qed.

Theorem solid_reduction (w : list Z) (m : nat) (faces : list (list Z)) :
    zeroRows w (solid m faces) = true <-> zeroRows w faces = true.
Proof.
  rewrite <- (half_test w faces). unfold zeroRows, solid.
  rewrite forallb_app, andb_true_iff.
  split; [tauto|]. intro e. split; [exact e|].
  rewrite forallb_forall. intros l hl. apply in_map_iff in hl.
  destruct hl as [i [<- _]]. apply Z.eqb_eq. unfold total.
  cbn [map fold_right]. rewrite label_odd.
  change (label w 0) with 0. lia.
Qed.

Definition spokes (r h : nat) := map (fun i =>
  map (fun j => Z.of_nat (j*h+i+1)) (seq 0 r)) (seq 0 h).
Definition rings (r h : nat) := map (fun j =>
  map (fun i => Z.of_nat (j*h+i+1)) (seq 0 h)) (seq 0 r).
Definition full (l : list Z) := l ++ negRow l.
Definition circles (r h : nat) :=
  map full (rings r h) ++ pairs (spokes r h) ++
    map (fun l => 0 :: full l) (spokes r h).

Theorem circle_reduction (w : list Z) (r h : nat) :
    zeroRows w (circles r h) = true <-> zeroRows w (spokes r h) = true.
Proof.
  assert (e : forall l, total (map (label w) (full l)) = 0).
  { intro l. unfold full, negRow. rewrite map_app.
    assert (f : forall a b, total (a ++ b) = total a + total b).
    { intros a b. induction a; unfold total in *; cbn [app fold_right]; lia. }
    rewrite f, (sum_turn _ _ (label_odd w)). lia. }
  rewrite <- (half_test w (spokes r h)). unfold zeroRows, circles.
  rewrite !forallb_app, !andb_true_iff. split; [tauto|]. intro a.
  split; [|split; [exact a|]]; rewrite forallb_forall; intros l hl;
    apply in_map_iff in hl; destruct hl as [i [<- _]]; apply Z.eqb_eq.
  - apply e.
  - change (label w 0 + total (map (label w) (full i)) = 0).
    rewrite e. reflexivity.
Qed.

Theorem magic_circles :
    solves 12 [1;2;3;4;5;8;9;7;-6;-10;-12;-11] (circles 3 4) = true.
Proof. vm_compute. reflexivity. Qed.

Definition normalCheck (r : nat) (w : list Z) (m : Z) :=
  Nat.eqb (length (grid r)) (length w) &&
  same Z.eq_dec (sortedZ w) (initial (3*r*(r+1)+1)) &&
  forallb (fun d => forallb (fun k =>
    rowSum (combine (grid r) w) d k =? m) (spanZ r)) (seq 0 3).

Theorem normal_examples : normalCheck 0 [1] 1 = true /\
    normalCheck 2 [3;17;18;19;7;1;11;16;2;5;6;9;12;4;8;14;10;13;15] 38 = true.
Proof. vm_compute. split; reflexivity. Qed.

Definition w12 : list Z := [
  36;35;22;-182;69;85;27;-108;-28;-133;116;61;95;-163;-71;136;-3;-9;176;-131;-34;-74;-2;167;-87;55;-166;68;-179;-66;192;-123;191;-65;-180;154;147;49;-77;6;168;-53;38;-57;-41;-90;-153;-110;4;72;-175;88;183;120;-195;103;-155;125;-128;-63;-16;194;-82;54;94;107;137;-62;-189;76;-129;-164;145;-98;-101;197;-109;-31;134;-23;159;-10;-15;-13;198;-139;-1;173;187;111;75;-132;-96;130;-79;-172;-115;-44;45;81;122;-80;-113;-117;24;43;-151;135;86;93;157;-30;-78;112;100;12;21;26;-170;33;-165;-99;17;-142;20;-59;-32;58;-149;-174;40;196;118;70;-124;106;161;-84;5;11;-47;-188;-105;177;7;-73;158;114;185;-119;-144;-56;-19;25;148;-48;-18;-51;-143;14;186;104;-121;-141;-8;-171;50;-46;193;-29;-91;64;-97;-146;126;-160;178;-89;-156;-169;127;184;39;-52;190;138;-83;60;150;-152;-140;-102;-42;181;-37;67;-162;-92].

Theorem magic_hexagon_order_twelve : MagicHex 11 w12.
Proof. apply hex_sound. vm_compute. reflexivity. Qed.

Definition w13 : list Z := [
  -169;178;-164;15;91;-97;51;21;-79;80;161;26;-114;133;177;-52;34;13;104;-72;-216;100;-184;-181;-88;120;112;-31;-68;153;-176;135;170;-206;122;101;-162;198;23;-179;46;-126;-45;201;224;116;-125;-82;85;-19;-221;-159;-232;-117;5;189;213;-33;-208;-131;65;-186;209;188;142;-200;-171;160;70;-136;-78;118;230;37;-109;-59;-148;-29;-139;-55;-167;194;-12;-203;145;218;83;-129;168;-42;113;-96;158;-90;195;-103;-223;98;-77;-16;225;89;6;9;-108;152;-227;193;99;-84;3;-141;-121;211;-119;7;-76;204;174;183;-157;43;110;4;-229;71;-1;-196;-192;58;-146;172;-30;-17;-69;199;-20;-86;61;-115;163;-156;87;138;-180;182;-73;-106;-57;-107;123;-165;228;130;-215;60;-154;95;150;-28;-81;-53;39;14;226;-155;-173;94;-27;231;-185;144;-140;63;-35;202;-93;-47;105;-147;-74;-127;-56;-22;220;-102;-11;-18;-233;-67;205;-124;234;212;214;-207;-54;-10;137;-191;143;24;-210;41;-166;128;66;62;-217;25;48;2;-222;134;36;38;75;44;111;-197;40;49;151;-50;-32;92;187;-149;175;219;-8;132;64;190].

Theorem magic_hexagon_order_thirteen : MagicHex 12 w13.
Proof. apply hex_sound. vm_compute. reflexivity. Qed.

Definition w14 : list Z := [
  192;100;34;-129;22;258;-273;17;-267;76;-199;54;38;77;-56;-102;114;244;175;-263;-44;-46;-98;183;72;171;-104;-226;-20;-16;-271;123;45;-266;62;50;42;131;15;135;4;249;-251;125;-177;-95;68;18;-229;80;14;5;53;121;-255;141;-250;25;11;41;158;94;-48;108;118;-113;212;33;122;-201;140;145;139;-219;3;257;-208;-109;-264;-115;-61;-197;74;-88;96;-130;-47;-55;224;236;-182;75;-181;246;-151;-99;232;262;-254;-24;32;-265;-73;119;-205;12;-196;-103;148;230;112;-39;-241;153;-116;64;163;101;128;-35;260;142;270;-133;-97;-147;-78;-234;-143;-93;82;-152;-28;243;220;206;-31;9;-106;-155;-36;6;-269;195;-190;149;261;-52;-211;1;-132;-272;-194;184;217;203;90;225;79;-187;60;-127;-70;210;66;-58;168;-107;-69;71;-57;157;-237;154;252;87;-63;-120;-167;-189;-228;-180;105;84;191;214;37;-136;111;-169;110;-8;193;-7;-81;-227;-213;259;268;-221;-138;-239;176;59;-166;-91;156;-89;202;-173;2;13;253;-165;21;126;216;204;-235;92;-172;49;40;26;-240;233;159;-248;-117;-51;144;-238;-170;231;218;-160;19;-207;-162;65;188;-209;-134;29;23;83;150;-215;186;164;-245;-174;30;185;86;-124;179;43;67;-85;-10;-178;247;-146;256;223;-222;-198;-161;200;242;137;-27].

Theorem magic_hexagon_order_fourteen : MagicHex 13 w14.
Proof. apply hex_sound. vm_compute. reflexivity. Qed.

Definition w15 : list Z := [
  33;86;-190;-115;129;238;117;247;-276;177;283;-269;-101;-164;-195;180;-277;146;77;124;-58;-270;64;67;17;-282;240;89;-98;56;-75;-298;-73;-141;-21;291;253;289;-196;100;170;302;-48;-112;-138;-36;-151;-191;40;-51;202;300;-29;-130;-92;-90;-241;246;-168;288;-61;-285;-192;87;223;-47;204;299;-41;-273;-175;278;-183;83;165;-228;35;-206;-32;-30;127;6;142;-116;-55;26;-18;263;136;-76;313;176;-159;71;-226;-108;150;-37;-232;42;-237;3;-153;189;-123;-147;-227;-91;-69;122;255;-118;245;152;-53;-242;194;-14;-95;-72;-306;104;81;216;172;-107;-173;272;-178;214;148;292;113;-265;9;154;254;229;-120;-294;212;-293;-103;-203;-60;-244;-248;284;-163;-79;133;-161;15;-114;-307;181;-78;-62;-279;174;27;281;-169;224;220;275;-167;259;-93;-110;-7;12;261;236;-158;-182;260;199;-160;205;-80;13;125;82;-126;-225;-258;-280;22;-144;88;96;-54;-235;303;-213;-49;-57;85;-207;24;-221;10;31;109;145;-295;-102;149;-23;264;-305;312;243;-262;-68;105;187;140;-2;44;-38;-308;-155;99;-208;45;63;39;-111;266;-222;251;-215;-121;-257;-179;-70;231;84;287;46;-166;218;311;66;143;-52;219;-119;233;-296;-34;5;-209;-186;106;1;-162;310;4;-250;-290;-230;-156;-193;-50;271;217;65;301;309;43;184;188;-256;185;157;-268;59;97;-211;-137;201;11;-315;-297;-134;210;74;304;-20;28;-267;-131;16;252;171;-135;-200;234;128;-8;-94;314;132;139;239;286;-274;19;-249;-197;25;198].

Theorem magic_hexagon_order_fifteen : MagicHex 14 w15.
Proof. apply hex_sound. vm_compute. reflexivity. Qed.

Print Assumptions sum_perm.
Print Assumptions sum_turn.
Print Assumptions opposite_rows.
Print Assumptions ranked_reduction.
Print Assumptions edge_obstruction.
Print Assumptions fixed_zero.
Print Assumptions singleton_obstruction.
Print Assumptions twice_total.
Print Assumptions total_rows.
Print Assumptions normal_orders.
Print Assumptions put_perm.
Print Assumptions sorted_perm.
Print Assumptions hex_sound.
Print Assumptions prefix_rejected.
Print Assumptions label_odd.
Print Assumptions half_test.
Print Assumptions solves_sound.
Print Assumptions odd_tips.
Print Assumptions magic_stars.
Print Assumptions magic_cuboctahedron.
Print Assumptions magic_rhombic.
Print Assumptions solid_reduction.
Print Assumptions circle_reduction.
Print Assumptions magic_circles.
Print Assumptions normal_examples.
Print Assumptions magic_hexagon_order_twelve.
Print Assumptions magic_hexagon_order_thirteen.
Print Assumptions magic_hexagon_order_fourteen.
Print Assumptions magic_hexagon_order_fifteen.

Set Extraction Output Directory ".".
Set Extraction File Comment "Alice asked the Queen to check both rows. ""Off with the other one!""
The Cat grinned. ""Its sum is the negative of this one. Even a row
that meets itself must agree with its own negative. What a lot of
nothing we have proved!""
PUNCH LINE: opposite_rows
Not claimed: every symmetric board has a solution.".
Extraction "Verified.ml" checkHex solves star cuboct rhomb circles normalCheck w12 w13 w14 w15.

