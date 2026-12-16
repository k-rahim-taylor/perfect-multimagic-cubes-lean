(*
Alice asked for equal shares of the powered tarts. The Hatter dealt each tray
in a different order. "The lower powers already agree," he said, "and the
highest visits every seat once." "So the secret is changing places!"
PUNCH LINE: fractal_magic
Not claimed: The address lines are straight lines in Euclidean space.
*)
From Stdlib Require Import List Arith Lia Permutation Extraction.
Import ListNotations.

Definition Rule := nat -> nat -> nat.
Definition digits := seq 0.
Definition columns (q : nat) (r : Rule) :=
  forall b, b < q -> Permutation (map (fun a => r a b) (digits q)) (digits q).
Definition rows (q : nat) (r : Rule) :=
  forall a, a < q -> Permutation (map (r a) (digits q)) (digits q).

Inductive Good (q : nat) : list Rule -> nat -> Prop :=
| base : Good q [] 0
| keep r t p : columns q r -> Good q t p -> Good q (r::t) p
| lift r t p : columns q r -> rows q r -> Good q t p -> Good q (r::t) (S p).

Fixpoint line (q : nat) (t : list Rule) (a : nat) : list nat :=
  match t with
  | [] => [1+a]
  | r::s => flat_map (fun b => map (fun x => b * q^(S (length s)) + x)
                                    (line q s (r a b))) (digits q)
  end.

Fixpoint total (l : list nat) (f : nat -> nat) :=
  match l with [] => 0 | a::s => f a + total s f end.
Definition moment l k := total l (fun x => x^k).

Lemma bindPerm (l : list nat) (f g : nat -> list nat) :
  (forall i, In i l -> Permutation (f i) (g i)) ->
  Permutation (flat_map f l) (flat_map g l).
Proof.
  induction l; simpl; intros H; [reflexivity|].
  apply Permutation_app; [apply H | apply IHl]; auto.
Qed.

Lemma distribute (l : list nat) (f g : nat -> list nat) :
  Permutation (flat_map (fun i => f i ++ g i) l) (flat_map f l ++ flat_map g l).
Proof.
  induction l as [|a l IH]; simpl; [reflexivity|].
  rewrite <- !app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head, IH|].
  rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma transposePerm (u v : list nat) (f : nat -> nat -> list nat) :
  Permutation (flat_map (fun i => flat_map (f i) v) u)
              (flat_map (fun j => flat_map (fun i => f i j) u) v).
Proof.
  induction u as [|a u IH]; simpl.
  - induction v; simpl; auto.
  - eapply Permutation_trans; [apply Permutation_app_head, IH|].
    symmetry. apply (distribute v (f a) (fun j => flat_map (fun i => f i j) u)).
Qed.

Lemma map_seq_add a n m : map (fun x => a+x) (seq n m) = seq (a+n) m.
Proof.
  revert n; induction m; intro n; simpl; [reflexivity|].
  now rewrite IHm, Nat.add_succ_r.
Qed.

Lemma blocks n m :
  flat_map (fun b => map (fun x => b*m+x) (seq 1 m)) (digits n) = seq 1 (m*n).
Proof.
  unfold digits. induction n as [|n IH].
  - rewrite Nat.mul_0_r. reflexivity.
  - rewrite seq_S, flat_map_app, IH, Nat.mul_succ_r, seq_app.
    cbn [flat_map]. rewrite app_nil_r, map_seq_add.
    f_equal. f_equal. lia.
Qed.

Lemma bind_map (l : list nat) (f : nat -> nat) (g : nat -> list nat) :
  flat_map g (map f l) = flat_map (fun x => g (f x)) l.
Proof. induction l; simpl; congruence. Qed.

Lemma map_bind (l : list nat) (f : nat -> list nat) (g : nat -> nat) :
  map g (flat_map f l) = flat_map (fun x => map g (f x)) l.
Proof. induction l; simpl; [reflexivity|now rewrite map_app, IHl]. Qed.

Lemma in_digits q i : In i (digits q) <-> i < q.
Proof. unfold digits. rewrite in_seq. lia. Qed.

Lemma extend_cover q r t (hc : columns q r)
    (ih : Permutation (flat_map (line q t) (digits q)) (seq 1 (q^S (length t)))) :
    Permutation (flat_map (line q (r::t)) (digits q)) (seq 1 (q^S (length (r::t)))).
Proof.
  cbn [length]. rewrite Nat.pow_succ_r' at 1.
  rewrite Nat.mul_comm, <- blocks.
  eapply Permutation_trans with
    (l' := flat_map (fun j => flat_map (fun i =>
      map (fun x => j*q^S (length t)+x) (line q t (r i j))) (digits q)) (digits q)).
  - exact (transposePerm (digits q) (digits q)
      (fun i j => map (fun x => j*q^S (length t)+x) (line q t (r i j)))).
  - apply bindPerm. intros j hj.
    pose proof (Permutation_flat_map (line q t) (hc j (proj1 (in_digits q j) hj))) as H.
    rewrite bind_map in H. rewrite <- map_bind.
    apply Permutation_map. exact (Permutation_trans H ih).
Qed.

Theorem cover q t p (h : Good q t p) :
    Permutation (flat_map (line q t) (digits q)) (seq 1 (q^S (length t))).
Proof.
  induction h.
  - cbn [length]. rewrite Nat.pow_1_r. 
    rewrite <- seq_shift. unfold digits. generalize (seq 0 q).
    intro l; induction l; simpl; [reflexivity|now constructor].
  - now apply extend_cover.
  - now apply extend_cover.
Qed.

Lemma tot_perm l s (h : Permutation l s) f : total l f = total s f.
Proof. induction h; simpl; lia. Qed.

Lemma tot_app l s f : total (l++s) f = total l f + total s f.
Proof. induction l; simpl; lia. Qed.

Lemma tot_bind l (f : nat -> list nat) g :
  total (flat_map f l) g = total l (fun i => total (f i) g).
Proof. induction l; simpl; [reflexivity|now rewrite tot_app, IHl]. Qed.

Lemma tot_map l f g : total (map f l) g = total l (fun i => g (f i)).
Proof. induction l; simpl; congruence. Qed.

Lemma tot_congr l f g : (forall x, In x l -> f x = g x) -> total l f = total l g.
Proof.
  induction l; simpl; intro H; [reflexivity|].
  f_equal; [apply H|apply IHl]; auto.
Qed.

Lemma tot_const l c : total l (fun _ => c) = length l * c.
Proof. induction l; simpl; congruence. Qed.

Lemma linear l f g c :
  total l (fun x => c*f x + g x) = c*total l f + total l g.
Proof. induction l; simpl; [lia|rewrite IHl; ring]. Qed.

Definition mix l c j k := total l (fun x => x^j * (c+x)^k).

Lemma splitMix l c j k :
    mix l c j (S k) = c * mix l c j k + mix l c (S j) k.
Proof.
  unfold mix. rewrite <- linear. apply tot_congr. intros.
  rewrite !Nat.pow_succ_r'. ring.
Qed.

Lemma shift l s c j k (h : forall i, i < j+k -> moment l i = moment s i) :
    mix l c j k + moment s (j+k) = mix s c j k + moment l (j+k).
Proof.
  revert j h. induction k as [|k IH]; intros j h.
  - rewrite Nat.add_0_r. unfold mix, moment.
    rewrite Nat.add_comm. f_equal; apply tot_congr; intros; simpl; ring.
  - pose proof (IH j ltac:(intros; apply h; lia)) as A.
    pose proof (IH (S j) ltac:(intros; apply h; lia)) as B.
    rewrite (h (j+k) ltac:(lia)) in A. apply Nat.add_cancel_r in A.
    replace (S j + k) with (j + S k) in B by lia.
    rewrite !splitMix, A. lia.
Qed.

Lemma tot_add l f g : total l (fun x => f x + g x) = total l f + total l g.
Proof. induction l; simpl; lia. Qed.

Definition EqualAt q t k :=
  forall a b, a < q -> b < q -> moment (line q t a) k = moment (line q t b) k.

Lemma mix_zero l c k : mix l c 0 k = total l (fun x => (c+x)^k).
Proof. unfold mix. apply tot_congr; intros. apply Nat.mul_1_l. Qed.

Lemma step_equal q r t (hc : columns q r) k
    (low : forall i, i < k -> EqualAt q t i) (top : rows q r \/ EqualAt q t k) :
    EqualAt q (r::t) k.
Proof.
  intros a b ha hb.
  set (f := fun i j => moment (line q t (r i j)) k).
  assert (bound : forall i j, i < q -> In j (digits q) -> r i j < q).
  { intros i j hi hj. apply in_digits.
    eapply Permutation_in; [apply hc, in_digits; exact hj|].
    apply in_map_iff. exists i. split; [reflexivity|now apply in_digits]. }
  assert (same : total (digits q) (f a) = total (digits q) (f b)).
  { destruct top as [hr|he].
    - pose proof (tot_perm _ _ (Permutation_trans (hr a ha) (Permutation_sym (hr b hb)))
                     (fun i => moment (line q t i) k)) as H.
      rewrite !tot_map in H. exact H.
    - apply tot_congr. intros j hj. unfold f. apply he; now apply bound. }
  apply Nat.add_cancel_r with (p := total (digits q) (f b)).
  rewrite <- same at 2.
  unfold moment. cbn [line]. rewrite !tot_bind, <- !tot_add.
  apply tot_congr. intros j hj. rewrite !tot_map. unfold f.
  pose proof (shift (line q t (r a j)) (line q t (r b j)) (j*q^S (length t)) 0 k
    ltac:(intros i hi; apply low; [lia|now apply bound|now apply bound])) as H.
  rewrite !mix_zero in H.
  exact H.
Qed.

Theorem balance q t p (h : Good q t p) k (hk : k <= p) : EqualAt q t k.
Proof.
  revert k hk. induction h as [|r t p hc ht IH|r t p hc hr ht IH]; intros k hk.
  - assert (k = 0) by lia. subst. intros a b ha hb. reflexivity.
  - apply step_equal; [exact hc|intros; apply IH; lia|right; now apply IH].
  - apply step_equal; [exact hc|intros; apply IH; lia|now left].
Qed.

Definition Perfect q t p :=
  Permutation (flat_map (line q t) (digits q)) (seq 1 (q^S (length t))) /\
  forall a, a < q -> forall k, k <= p ->
    q * moment (line q t a) k = moment (seq 1 (q^S (length t))) k.

Theorem fractal_magic q t p (h : Good q t p) : Perfect q t p.
Proof.
  split; [exact (cover q t p h)|]. intros a ha k hk. unfold moment.
  rewrite <- (tot_perm _ _ (cover q t p h)), tot_bind.
  symmetry. transitivity (total (digits q) (fun _ => moment (line q t a) k)).
  - apply tot_congr. intros b hb. apply (balance q t p h k hk); [now apply in_digits|exact ha].
  - rewrite tot_const. unfold digits. now rewrite length_seq.
Qed.

Definition rotateDigit (q : nat) : Rule :=
  fun a b => if a+b <? q then a+b else a+b-q.

Lemma cycle_perm q a (ha : a < q) :
  Permutation (map (rotateDigit q a) (digits q)) (digits q).
Proof.
  unfold digits. replace q with (q-a+a) at 2 by lia.
  rewrite seq_app, map_app, Nat.add_0_l.
  assert (L : map (rotateDigit q a) (seq 0 (q-a)) = seq a (q-a)).
  { replace (seq a (q-a)) with (map (fun x => a+x) (seq 0 (q-a)))
      by now rewrite map_seq_add, Nat.add_0_r.
    apply map_ext_in. intros i hi. apply in_seq in hi.
    unfold rotateDigit. destruct (a+i <? q) eqn:E; [reflexivity|apply Nat.ltb_ge in E; lia]. }
  assert (R : map (rotateDigit q a) (seq (q-a) a) = seq 0 a).
  { rewrite <- (Nat.add_0_r (q-a)) at 1. rewrite <- map_seq_add, map_map.
    rewrite <- (map_id (seq 0 a)) at 2. apply map_ext_in. intros i hi.
    unfold rotateDigit. destruct (a+(q-a+i) <? q) eqn:E; [apply Nat.ltb_lt in E|]; lia. }
  rewrite L, R. eapply Permutation_trans; [apply Permutation_app_comm|].
  replace q with (a+(q-a)) at 2 by lia. rewrite seq_app. reflexivity.
Qed.

Definition schedule q n := repeat (rotateDigit q) n.

Theorem canonical q n : Perfect q (schedule q n) n.
Proof.
  apply fractal_magic. induction n; [constructor|].
  apply lift; [|exact (cycle_perm q)|exact IHn].
  intros b hb. replace (map (fun a => rotateDigit q a b) (digits q))
    with (map (rotateDigit q b) (digits q)).
  - now apply cycle_perm.
  - apply map_ext. intro i. unfold rotateDigit. now rewrite Nat.add_comm.
Qed.

Fixpoint vectorAdd (b d : nat) : Rule :=
  match d with
  | 0 => fun _ _ => 0
  | S e => fun a x =>
      vectorAdd b e (a/b) (x/b) * b + rotateDigit b (a mod b) (x mod b)
  end.

Lemma grid n b :
    flat_map (fun i => map (fun j => i*b+j) (digits b)) (digits n) = digits (n*b).
Proof.
  unfold digits. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, flat_map_app, IH, Nat.mul_succ_l, seq_app.
  cbn [flat_map]. rewrite app_nil_r, map_seq_add, Nat.add_0_r. reflexivity.
Qed.

Lemma vector_rows b d (hb : 0 < b) : rows (b^d) (vectorAdd b d).
Proof.
  induction d as [|d IH]; intros a ha.
  - change (Permutation [0] [0]). reflexivity.
  - rewrite Nat.pow_succ_r', Nat.mul_comm in ha |- *.
    assert (ha' : a/b < b^d).
    { apply Nat.Div0.div_lt_upper_bound. now rewrite Nat.mul_comm. }
    pose proof (Permutation_flat_map (fun i => map (fun j => i*b+j) (digits b))
      (IH _ ha')) as H.
    rewrite <- grid, map_bind. eapply Permutation_trans; [|exact H].
    rewrite bind_map. apply bindPerm. intros i _.
    pose proof (Permutation_map (fun j => vectorAdd b d (a/b) i * b + j)
      (cycle_perm b (a mod b) (Nat.mod_upper_bound a b ltac:(lia)))) as E.
    eapply Permutation_trans; [|exact E]. rewrite !map_map.
    apply Permutation_refl'. apply map_ext_in. intros j hj.
    apply in_digits in hj. cbn [vectorAdd].
    rewrite Nat.div_add_l by lia. rewrite (Nat.div_small j b hj).
    rewrite Nat.add_0_r, (Nat.add_comm (i*b) j), Nat.Div0.mod_add, (Nat.mod_small j b hj).
    reflexivity.
Qed.

Lemma vector_comm b d a x : vectorAdd b d a x = vectorAdd b d x a.
Proof.
  revert a x. induction d; intros; [reflexivity|].
  cbn [vectorAdd]. rewrite IHd. unfold rotateDigit.
  now rewrite (Nat.add_comm (a mod b) (x mod b)).
Qed.

Fixpoint directions b d (s : list bool) : list Rule :=
  match s with
  | [] => []
  | bit::t => (if bit then vectorAdd b d else fun a _ => a) :: directions b d t
  end.

Theorem vector_magic b d (hb : 0 < b) s :
    Perfect (b^d) (directions b d s) (count_occ Bool.bool_dec s true).
Proof.
  apply fractal_magic. induction s as [|bit s IH]; [constructor|].
  destruct bit.
  - apply lift; [|exact (vector_rows b d hb)|exact IH].
    intros x hx. replace (map (fun a => vectorAdd b d a x) (digits (b^d)))
      with (map (vectorAdd b d x) (digits (b^d))).
    + exact (vector_rows b d hb x hx).
    + apply map_ext. intro i. apply vector_comm.
  - apply keep; [|exact IH]. intros x _.
    change (Permutation (map (fun a => a) (digits (b^d))) (digits (b^d))).
    rewrite map_id. reflexivity.
Qed.

Definition run b d s a :=
  if andb (2 <=? b) (andb (0 <? d) (a <? b^d)) then
    Some (line (b^d) (directions b d s) a)
  else None.

Theorem rejection b d s a :
    run b d s a = None <-> b < 2 \/ d = 0 \/ b^d <= a.
Proof.
  unfold run. destruct (Nat.leb_spec0 2 b); destruct (Nat.ltb_spec0 0 d);
    destruct (Nat.ltb_spec0 a (b^d)); simpl;
    split; intros; try discriminate; try reflexivity; lia.
Qed.

Definition Family b d :=
  forall s, Perfect (b^d) (directions b d s) (count_occ Bool.bool_dec s true).

Theorem simplex D : Family (S D) 1.
Proof. exact (vector_magic (S D) 1 ltac:(lia)). Qed.
Theorem pentachoron : Family 5 1.
Proof. exact (simplex 4). Qed.
Theorem carpet : Family 2 3.
Proof. exact (vector_magic 2 3 ltac:(lia)). Qed.
Theorem vicsek : Family 5 1.
Proof. exact pentachoron. Qed.
Theorem dust D : Family 2 D.
Proof. exact (vector_magic 2 D ltac:(lia)). Qed.
Theorem menger b d (hb : 0 < b) : Family b d.
Proof. exact (vector_magic b d hb). Qed.

Theorem line_size q t a : length (line q t a) = q^length t.
Proof.
  revert a. induction t as [|r t IH]; intro a; [reflexivity|].
  cbn [line length]. rewrite Nat.pow_succ_r'.
  assert (len : length (digits q) = q) by (unfold digits; apply length_seq).
  transitivity (length (digits q) * q^length t); [|now rewrite len].
  clear len. generalize (digits q). intro l.
  induction l; cbn [length flat_map]; [reflexivity|].
  rewrite length_app, length_map, IH, IHl, Nat.mul_succ_l. lia.
Qed.

Theorem run_sound b d s a l (h : run b d s a = Some l) :
  length l = (b^d)^length s /\ forall k, k <= count_occ Bool.bool_dec s true ->
    b^d * moment l k = moment (seq 1 ((b^d)^S (length s))) k.
Proof.
  unfold run in h. destruct (Nat.leb_spec0 2 b); destruct (Nat.ltb_spec0 0 d);
    destruct (Nat.ltb_spec0 a (b^d)) as [ha|ha]; try discriminate.
  injection h as h. subst l.
  assert (len : forall u, length (directions b d u) = length u).
  { intro u. induction u; simpl; congruence. }
  split; [now rewrite line_size, len|].
  pose proof (proj2 (vector_magic b d ltac:(lia) s) a ha) as H.
  now rewrite len in H.
Qed.

Definition factor4 n := 6*n^3 + 15*n^2 + 10*n.

Lemma fourth n : 30 * moment (seq 1 n) 4 + n = n * (n * factor4 n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  rewrite seq_S.
  assert (H : moment (seq 1 n ++ [1+n]) 4 = moment (seq 1 n) 4 + (1+n)^4).
  { unfold moment. rewrite tot_app. cbn [total]. now rewrite Nat.add_0_r. }
  rewrite H. unfold factor4 in *.
  replace (30 * (moment (seq 1 n) 4 + (1+n)^4) + S n)
    with ((30 * moment (seq 1 n) 4 + n) + 30*(1+n)^4 + 1) by ring.
  rewrite IH. replace (S n) with (n+1) by lia. rewrite !Nat.pow_succ_r', !Nat.pow_0_r. ring.
Qed.

Theorem edge_obstruction n m z (hn : 0 < n) (hd : (Nat.divide 5 n))
    (h : n*z = m * moment (seq 1 n) 4) : (Nat.divide 5 m).
Proof.
  assert (e : 30*z + m = m * (n * factor4 n)).
  { apply (Nat.mul_cancel_l _ _ n ltac:(lia)).
    replace (n * (30*z + m)) with (30*(n*z) + m*n) by ring.
    rewrite h. transitivity (m * (30 * moment (seq 1 n) 4 + n)); [ring|].
    rewrite fourth. ring. }
  destruct hd as [t ht].
  assert (e' : 30*z + m = 5 * (m * (t * factor4 n))).
  { rewrite e, ht. ring. }
  exists (m * (t * factor4 n) - 6*z). lia.
Qed.

Theorem pentachoron_edge L k z :
    5^S L*z <> 2^k * moment (seq 1 (5^S L)) 4.
Proof.
  intro h.
  assert (h2 : 2^k mod 5 <> 0).
  { clear h. induction k; [discriminate|].
    rewrite Nat.pow_succ_r', Nat.Div0.mul_mod.
    pose proof (Nat.mod_upper_bound (2^k) 5 ltac:(lia)).
    remember (2^k mod 5) as x. assert (x=1 \/ x=2 \/ x=3 \/ x=4) by lia.
    destruct H0 as [->|[->|[->| ->]]]; discriminate. }
  apply h2. apply Nat.Lcm0.mod_divide.
  eapply edge_obstruction; [| |exact h].
  - pose proof (Nat.pow_nonzero 5 (S L) ltac:(lia)). lia.
  - exists (5^L). rewrite Nat.pow_succ_r'. ring.
Qed.

Print Assumptions fractal_magic.
Print Assumptions canonical.
Print Assumptions vector_magic.
Print Assumptions simplex.
Print Assumptions pentachoron.
Print Assumptions carpet.
Print Assumptions vicsek.
Print Assumptions dust.
Print Assumptions menger.
Print Assumptions line_size.
Print Assumptions run_sound.
Print Assumptions rejection.
Print Assumptions edge_obstruction.
Print Assumptions pentachoron_edge.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "
Alice asked for equal shares of the powered tarts. The Hatter dealt each tray
in a different order. ""The lower powers already agree,"" he said, ""and the
highest visits every seat once."" ""So the secret is changing places!""
PUNCH LINE: fractal_magic
Not claimed: The address lines are straight lines in Euclidean space.
".
Extraction "Model.ml" run.
