(*
"All these watches agree," said the Rabbit. "On average," said Alice.
She paired every tick with every tock and added up the products.
"Off with the averages!" cried the Queen. The sum of squared errors
was zero, so even the Hatter had to be on time.
PUNCH LINE: hypertime_crystal
Not claimed: The first passing matrix is efficient to find.
*)
From Stdlib Require Import List Arith Lia PeanoNat Bool Extraction.
Import ListNotations.
Definition Vec := nat -> nat.
Definition Op := nat -> nat -> nat.
Fixpoint tot (n:nat) (f:Vec) : nat :=
  match n with 0 => 0 | S i => tot i f + f i end.

Lemma congrTot (n:nat) (f g:Vec) (h:forall i, i<n -> f i=g i) :
  tot n f = tot n g.
Proof.
  induction n; [reflexivity|]. cbn [tot]. rewrite IHn, h; auto with arith.
Qed.

Lemma plusTot (n:nat) (f g:Vec) :
  tot n (fun i => f i + g i) = tot n f + tot n g.
Proof. induction n; cbn [tot]; lia. Qed.

Lemma timesTot (n c:nat) (f:Vec) :
  tot n (fun i => c * f i) = c * tot n f.
Proof. induction n; cbn [tot]; [ring|]. rewrite IHn. ring. Qed.

Lemma constTot (n c:nat) : tot n (fun _ => c) = n * c.
Proof. induction n; cbn [tot]; [ring|]. rewrite IHn. ring. Qed.

Lemma swapTot (m n:nat) (f:Op) :
  tot m (fun i => tot n (f i)) = tot n (fun j => tot m (fun i => f i j)).
Proof.
  induction m; cbn [tot].
  - rewrite constTot. ring.
  - rewrite IHm, plusTot. reflexivity.
Qed.

Lemma squareTest (n b:nat) (f:Vec) :
  tot n (fun x => f x * f x) + n * (b*b) = 2*b * tot n f <->
    forall x, x<n -> f x = b.
Proof.
  assert (aux:forall m,
    2*b * tot m f <= tot m (fun x => f x * f x) + m * (b*b) /\
    (tot m (fun x => f x * f x) + m * (b*b) = 2*b * tot m f ->
      forall x, x<m -> f x = b)).
  { induction m as [|m [h ih]]; cbn [tot].
    - rewrite Nat.mul_0_r. split; [apply Nat.le_0_l|intros; lia].
    -
    assert (j:2*b*f m <= f m*f m + b*b) by (destruct (Nat.le_ge_cases (f m) b); nia).
    rewrite (Nat.mul_succ_l m), Nat.mul_add_distr_l.
    split; [lia|]. intros e x hx.
    destruct (Nat.eq_dec x m) as [->|ne].
      + assert (f m*f m+b*b=2*b*f m) by lia. destruct (Nat.lt_trichotomy (f m) b) as [l|[l|l]]; nia.
      + apply ih; lia. }
  split; [exact (proj2 (aux n))|]. intro h.
  rewrite (congrTot n _ (fun _ => b*b)), (congrTot n f (fun _ => b) h);
    [rewrite !constTot; ring|intros; rewrite h by assumption; reflexivity].
Qed.

Definition corr (n:nat) (F:Op) (s t:nat) := tot n (fun x => F s x * F t x).
Definition energy (n m:nat) (F:Op) := tot m (fun s => tot m (corr n F s)).
Definition mass (n m:nat) (F:Op) := tot m (fun s => tot n (F s)).

Lemma energyEq (n m:nat) (F:Op) :
  energy n m F = tot n (fun x => tot m (fun s => F s x) * tot m (fun s => F s x)).
Proof.
  unfold energy, corr.
  transitivity (tot m (fun s => tot n (fun x => F s x * tot m (fun t => F t x)))).
  - apply congrTot. intros s _. rewrite swapTot. apply congrTot. intros x _. apply timesTot.
  - rewrite swapTot. apply congrTot. intros x _. rewrite <- timesTot.
    apply congrTot. intros s _. apply Nat.mul_comm.
Qed.

Definition checkMoment (n m b:nat) (F:Op) :=
  Nat.eqb (energy n m F + n * (b*b)) (2*b * mass n m F).

Theorem momentCriterion (n m b:nat) (F:Op) :
  checkMoment n m b F = true <-> forall x, x<n -> tot m (fun s => F s x) = b.
Proof.
  unfold checkMoment, mass. rewrite Nat.eqb_eq, energyEq, (swapTot m n F).
  apply squareTest.
Qed.

Fixpoint digit (q x i:nat) {struct i} : nat :=
  match i with 0 => x mod q | S j => digit q (x/q) j end.
Fixpoint pack (q n:nat) (f:Vec) {struct n} : nat :=
  match n with 0 => 0 | S k => f 0 + q * pack q k (fun i => f (S i)) end.
Definition Bound (q n:nat) (f:Vec) := forall i, i<n -> f i<q.

Lemma digitBound (q:nat) (hq:0<q) (x i:nat) : digit q x i < q.
Proof.
  revert x. induction i; intro x; cbn [digit].
  - apply Nat.mod_upper_bound. lia.
  - apply IHi.
Qed.

Lemma unpack (q n:nat) (hq:0<q) (f:Vec) (hf:Bound q n f) :
  forall i, i<n -> digit q (pack q n f) i = f i.
Proof.
  revert f hf. induction n; intros f hf i hi; [lia|].
  pose proof (hf 0 ltac:(lia)) as h. destruct i; cbn [digit pack].
  - rewrite Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small; lia.
  - rewrite Nat.mul_comm, Nat.div_add, Nat.div_small by lia.
    change (digit q (pack q n (fun j => f (S j))) i = f (S i)).
    apply (IHn (fun j => f (S j))); [intros j hj; apply hf|]; lia.
Qed.

Lemma rebuild (q n x:nat) (hx:x<q^n) : pack q n (digit q x) = x.
Proof.
  revert x hx. induction n; intros x hx.
  - cbn in *. lia.
  - rewrite Nat.pow_succ_r' in hx. cbn [pack digit].
    change (x mod q + q * pack q n (digit q (x/q)) = x).
    rewrite IHn; [rewrite Nat.add_comm; symmetry; apply Nat.div_mod|apply Nat.Div0.div_lt_upper_bound]; nia.
Qed.

Record Grid := grid { q:nat; d:nat; m:nat; add:Op; mul:Op }.
Definition width (g:Grid) := d g * m g.
Definition size (g:Grid) := q g ^ width g.
Definition side (g:Grid) := q g ^ m g.
Definition shift (g:Grid) (v:Vec) (s x r:nat) :=
  add g (digit (q g) x r) (mul g (v (r / m g)) (digit (q g) s (r mod m g))).
Definition move (g:Grid) (v:Vec) (s x:nat) := pack (q g) (width g) (shift g v s x).
Definition Active (g:Grid) (v:Vec) := exists i, i<d g /\ v i<>0.

Definition ActionLaws (g:Grid) :=
  1<q g /\ 0<m g /\
  (forall a b c, a<q g -> b<q g -> c<q g -> add g a (mul g b c)<q g) /\
  (forall a b c e, a<q g -> b<q g -> c<q g -> e<q g ->
    (add g a (mul g b c) = add g a (mul g b e) <-> b=0 \/ c=e)).

Lemma packCongr (q n:nat) (f h:Vec) (he:forall i, i<n -> f i=h i) :
  pack q n f = pack q n h.
Proof.
  revert f h he. induction n; intros f h he; [reflexivity|].
  cbn [pack]. rewrite he by lia. f_equal. f_equal. apply IHn. intros. apply he. lia.
Qed.

Theorem full_line (g:Grid) (laws:ActionLaws g) (v:Vec) (hv:Bound (q g) (d g) v)
    (x:nat) : Active g v <->
      forall s, s<side g -> forall t, t<side g -> move g v s x = move g v t x -> s=t.
Proof.
  destruct laws as [hq [hm [closed cancel]]].
  pose proof (digitBound (q g) ltac:(lia)) as db.
  assert (ax:forall r, r<width g -> r / m g < d g).
  { unfold width. intros. apply Nat.Div0.div_lt_upper_bound; nia. }
  assert (ok:forall s, Bound (q g) (width g) (shift g v s x)).
  { intros s r hr. unfold shift. apply closed; auto. }
  split.
  - intros [i [hi hn]] s hs t ht eq.
    assert (hd:forall j, j<m g -> digit (q g) s j = digit (q g) t j).
    { intros j hj.
      assert (hr:j+i*m g<width g) by (unfold width; nia).
      pose proof (f_equal (fun z => digit (q g) z (j+i*m g)) eq) as e.
      unfold move in e. cbn beta in e.
      rewrite (unpack (q g) _ ltac:(lia) _ (ok s) _ hr),
        (unpack (q g) _ ltac:(lia) _ (ok t) _ hr) in e.
      unfold shift in e. rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small in e by lia.
      rewrite Nat.add_0_l in e.
      apply cancel in e; auto. tauto. }
    unfold side in hs,ht. rewrite <- (rebuild _ _ _ hs), <- (rebuild _ _ _ ht).
    apply packCongr. exact hd.
  - intros inj.
    assert (h:1<side g) by (unfold side; apply Nat.pow_gt_1; lia).
    destruct (existsb (fun i => negb (Nat.eqb (v i) 0)) (seq 0 (d g))) eqn:e.
    + apply existsb_exists in e. destruct e as [i [hi hn]].
      apply in_seq in hi. apply negb_true_iff, Nat.eqb_neq in hn. exists i. lia.
    + exfalso. apply (Nat.neq_0_succ 0). apply inj; try lia. apply packCongr. intros r hr.
      unfold shift. apply cancel; auto. left.
      destruct (Nat.eq_dec (v (r / m g)) 0) as [hz|hn]; auto.
      assert (p:existsb (fun i => negb (Nat.eqb (v i) 0)) (seq 0 (d g))=true).
      { apply existsb_exists. exists (r/m g). split.
        - apply in_seq. specialize (ax r hr). lia.
        - apply negb_true_iff, Nat.eqb_neq. exact hn. }
      congruence.
Qed.

Definition allB (n:nat) (p:nat->bool) := forallb p (seq 0 n).
Definition anyB (n:nat) (p:nat->bool) := existsb p (seq 0 n).

Lemma allSpec (n:nat) (p:nat->bool) :
  allB n p = true <-> forall i, i<n -> p i = true.
Proof.
  unfold allB. rewrite forallb_forall.
  split; intros h i hi; apply h; [apply in_seq|apply in_seq in hi]; lia.
Qed.
Lemma anySpec (n:nat) (p:nat->bool) :
  anyB n p = true <-> exists i, i<n /\ p i = true.
Proof.
  unfold anyB. rewrite existsb_exists.
  split; intros [i [hi h]]; exists i; split; auto; [apply in_seq in hi|apply in_seq]; lia.
Qed.

Definition Normal (n:nat) (L:Vec) :=
  (forall x, x<n -> 1<=L x /\ L x<=n /\ forall y, y<n -> L x=L y -> x=y) /\
  (forall y, y<n -> exists x, x<n /\ L x=y+1).
Definition normalB (n:nat) (L:Vec) :=
  allB n (fun x => (1 <=? L x) && (L x <=? n) &&
    allB n (fun y => negb (L x =? L y) || (x =? y))) &&
  allB n (fun y => anyB n (fun x => L x =? y+1)).

Lemma normalSpec (n:nat) (L:Vec) : normalB n L = true <-> Normal n L.
Proof.
  unfold normalB, Normal. rewrite andb_true_iff, !allSpec.
  split; intros [a b]; split.
  - intros x hx. specialize (a x hx). rewrite !andb_true_iff, !Nat.leb_le, allSpec in a.
    destruct a as [[h l] e]. repeat split; auto. intros y hy eq.
    specialize (e y hy). rewrite eq, Nat.eqb_refl in e. apply Nat.eqb_eq. exact e.
  - intros y hy. specialize (b y hy). apply anySpec in b. destruct b as [x [hx e]].
    exists x. rewrite Nat.eqb_eq in e. auto.
  - intros x hx. rewrite !andb_true_iff, !Nat.leb_le, allSpec.
    destruct (a x hx) as [h [l e]]. split; auto. intros y hy.
    rewrite orb_true_iff, negb_true_iff, Nat.eqb_neq, Nat.eqb_eq.
    destruct (Nat.eq_dec (L x) (L y)); auto.
  - intros y hy. apply anySpec. destruct (b y hy) as [x [hx e]].
    exists x. rewrite Nat.eqb_eq. auto.
Qed.

Definition lineSum (g:Grid) (L v:Vec) (k x:nat) :=
  tot (side g) (fun s => L (move g v s x) ^ k).
Definition target (g:Grid) (k:nat) :=
  side g * tot (size g) (fun y => (y+1)^k).
Definition Magic (g:Grid) (P:nat) (L v:Vec) :=
  Bound (q g) (d g) v /\ Active g v /\
  forall k, k<P -> forall x, x<size g -> size g * lineSum g L v (k+1) x = target g (k+1).
Definition passes (g:Grid) (P:nat) (L v:Vec) :=
  allB (d g) (fun i => v i <? q g) &&
  (anyB (d g) (fun i => negb (v i =? 0)) &&
  allB P (fun k => checkMoment (size g) (side g) (target g (k+1))
    (fun s x => size g * L (move g v s x) ^ (k+1)))).

Theorem slopeCriterion (g:Grid) (P:nat) (L v:Vec) :
  passes g P L v = true <-> Magic g P L v.
Proof.
  unfold passes, Magic, Bound, Active, lineSum.
  rewrite !andb_true_iff, !allSpec, anySpec.
  split; intros [a [[i [hi b]] c]]; split.
  - intros j hj. apply Nat.ltb_lt. auto.
  - split; [exists i; rewrite negb_true_iff, Nat.eqb_neq in b; auto|].
    intros k hk x hx. specialize (c k hk). rewrite momentCriterion in c.
    specialize (c x hx). rewrite timesTot in c. exact c.
  - intros j hj. apply Nat.ltb_lt. auto.
  - split; [exists i; rewrite negb_true_iff, Nat.eqb_neq; auto|].
    intros k hk. rewrite momentCriterion. intros x hx. rewrite timesTot. auto.
Qed.

Theorem rejectZero (g:Grid) (P:nat) (L v:Vec) (h:forall i, i<d g -> v i=0) :
  passes g P L v = false.
Proof.
  destruct (passes g P L v) eqn:e; auto.
  apply slopeCriterion in e. destruct e as [_ [[i [hi hn]] _]]. contradiction (hn (h i hi)).
Qed.

Definition solve (g:Grid) (P:nat) (V:list Vec) (count:nat) (book:Op) :=
  anyB count (fun a => normalB (size g) (book a) && forallb (passes g P (book a)) V).

Theorem hypertime_crystal (g:Grid) (P:nat) (V:list Vec) (count:nat) (book:Op) :
  solve g P V count book = true <->
    exists a, a<count /\ Normal (size g) (book a) /\ forall v, In v V -> Magic g P (book a) v.
Proof.
  unfold solve. rewrite anySpec. split.
  - intros [a [ha h]]. rewrite andb_true_iff, normalSpec, forallb_forall in h.
    exists a. split; auto. split; [tauto|]. intros v hv. apply slopeCriterion. apply h. auto.
  - intros [a [ha [h l]]]. exists a. split; auto.
    rewrite andb_true_iff, normalSpec, forallb_forall. split; auto.
    intros v hv. apply slopeCriterion. auto.
Qed.

Fixpoint dot (g:Grid) (a x r j:nat) {struct j} : nat :=
  match j with
  | 0 => 0
  | S i => add g (dot g a x r i)
      (mul g (digit (q g) a (r * width g + i)) (digit (q g) x i))
  end.
Definition matrixLabel (g:Grid) (a x:nat) :=
  1 + pack (q g) (width g) (fun r => dot g a x r (width g)).
Definition matrixSearch (g:Grid) (P:nat) (V:list Vec) :=
  solve g P V (q g ^ (width g * width g)) (matrixLabel g).

Theorem linear_crystal (g:Grid) (P:nat) (V:list Vec) :
  matrixSearch g P V = true <->
    exists a, a<q g ^ (width g * width g) /\ Normal (size g) (matrixLabel g a) /\
      forall v, In v V -> Magic g P (matrixLabel g a) v.
Proof. apply hypertime_crystal. Qed.

Definition tableLabel (g:Grid) (a x:nat) := digit (size g) a x + 1.
Definition tableSearch (g:Grid) (P:nat) (V:list Vec) :=
  solve g P V (size g ^ size g) (tableLabel g).

Lemma packBound (q n:nat) (f:Vec) (hf:Bound q n f) : pack q n f < q^n.
Proof.
  revert f hf. induction n; intros f hf; [cbn; lia|].
  specialize (IHn (fun i => f (S i)) ltac:(intros i hi; apply hf; lia)).
  specialize (hf 0 ltac:(lia)). rewrite Nat.pow_succ_r'. cbn [pack]. nia.
Qed.

Lemma moveBound (g:Grid) (laws:ActionLaws g) (v:Vec) (hv:Bound (q g) (d g) v)
    (s x:nat) : move g v s x < size g.
Proof.
  destruct laws as [hq [hm [closed _]]].
  apply packBound. intros r hr. unfold shift. apply closed.
  - apply digitBound. lia.
  - apply hv. unfold width in hr. apply Nat.Div0.div_lt_upper_bound; nia.
  - apply digitBound. lia.
Qed.

Theorem arbitrary_crystal (g:Grid) (laws:ActionLaws g) (P:nat) (V:list Vec) :
  tableSearch g P V = true <->
    exists L, Normal (size g) L /\ forall v, In v V -> Magic g P L v.
Proof.
  unfold tableSearch. rewrite hypertime_crystal. split.
  - intros [a [_ ha]]. exists (tableLabel g a). exact ha.
  - intros [L [h good]].
    assert (hp:0<size g).
    { unfold size. pose proof (proj1 laws). apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. }
    set (f:=fun i => L i - 1).
    assert (hf:Bound (size g) (size g) f).
    { intros i hi. pose proof (proj1 h i hi). unfold f. lia. }
    set (a:=pack (size g) (size g) f).
    assert (he:forall i, i<size g -> tableLabel g a i = L i).
    { intros i hi. unfold tableLabel, a. rewrite (unpack _ _ hp f hf i hi).
      unfold f. pose proof (proj1 h i hi). lia. }
    exists a. split; [apply packBound; exact hf|]. split.
    + split.
      * intros i hi. rewrite he by assumption.
        destruct (proj1 h i hi) as [hl [hu hj]]. repeat split; auto.
        intros j hj'. rewrite he by assumption. auto.
      * intros j hj. destruct (proj2 h j hj) as [i [hi e]].
        exists i. rewrite he by assumption. auto.
    + intros v hv. destruct (good v hv) as [hb [ha hs]].
      split; [exact hb|]. split; [exact ha|]. intros k hk x hx.
      rewrite <- (hs k hk x hx). f_equal. apply congrTot. intros s _.
      rewrite he; [reflexivity|apply moveBound; assumption].
Qed.

Fixpoint Mixed (b m n:nat) (X Y:Op) (k:nat) (f h:Vec) {struct k} : Prop :=
  match k with
  | 0 => tot m f = tot n h
  | S j => Mixed b m n X Y j f h /\
      forall i, i<b -> Mixed b m n X Y j (fun s => X s i * f s) (fun t => Y t i * h t)
  end.

Lemma packLinear (q b m n:nat) (X Y:Op) (f h:Vec)
    (hd:forall i, i<b -> tot m (fun s => X s i * f s) = tot n (fun t => Y t i * h t)) :
    tot m (fun s => pack q b (X s) * f s) = tot n (fun t => pack q b (Y t) * h t).
Proof.
  revert X Y hd. induction b; intros X Y hd; cbn [pack].
  - cbn. rewrite !constTot. ring.
  - specialize (IHb (fun s i => X s (S i)) (fun t i => Y t (S i))
      ltac:(intros i hi; apply hd; lia)).
    transitivity (tot m (fun s => X s 0 * f s + q*(pack q b (fun i => X s (S i)) * f s))).
    + apply congrTot. intros. ring.
    + transitivity (tot n (fun t => Y t 0 * h t + q*(pack q b (fun i => Y t (S i)) * h t))).
      * rewrite !plusTot, !timesTot, IHb, hd by lia. reflexivity.
      * apply congrTot. intros. ring.
Qed.

Theorem powerLift (q b m n:nat) (X Y:Op) (k:nat) (f h:Vec)
    (hm:Mixed b m n X Y k f h) :
    tot m (fun s => (pack q b (X s) + 1)^k * f s) =
    tot n (fun t => (pack q b (Y t) + 1)^k * h t).
Proof.
  revert f h hm. induction k; intros f h hm.
  - transitivity (tot m f); [apply congrTot; intros; rewrite Nat.pow_0_r, Nat.mul_1_l; reflexivity|].
    transitivity (tot n h); [exact hm|apply congrTot; intros; rewrite Nat.pow_0_r, Nat.mul_1_l; reflexivity].
  - destruct hm as [hc hd].
    set (F:=fun s => (pack q b (X s)+1)^k*f s).
    set (H:=fun t => (pack q b (Y t)+1)^k*h t).
    assert (e:tot m (fun s => pack q b (X s) * F s) =
              tot n (fun t => pack q b (Y t) * H t)).
    { apply packLinear. intros i hi. specialize (IHk _ _ (hd i hi)).
      etransitivity; [|etransitivity; [exact IHk|]]; apply congrTot; intros; unfold F,H; ring. }
    transitivity (tot m (fun s => pack q b (X s) * F s + F s)).
    + apply congrTot. intros. unfold F. rewrite Nat.pow_succ_r'. ring.
    + transitivity (tot n (fun t => pack q b (Y t) * H t + H t)).
      * rewrite !plusTot, e. f_equal. apply IHk. exact hc.
      * apply congrTot. intros. unfold H. rewrite Nat.pow_succ_r'. ring.
Qed.

Theorem strength_magic (g:Grid) (P:nat) (L v:Vec)
    (hb:Bound (q g) (d g) v) (ha:Active g v)
    (hl:forall s, s<side g -> forall x, x<size g -> 1<=L (move g v s x) /\ L (move g v s x)<=size g)
    (cert:forall x, x<size g -> Mixed (width g) (side g) (size g)
      (fun s => digit (q g) (L (move g v s x) - 1)) (digit (q g)) P
      (fun _ => size g) (fun _ => side g)) : Magic g P L v.
Proof.
  split; [exact hb|]. split; [exact ha|]. intros k hk x hx.
  set (C:=fun r => Mixed (width g) (side g) (size g)
      (fun s => digit (q g) (L (move g v s x) - 1)) (digit (q g)) r
      (fun _ => size g) (fun _ => side g)).
  assert (down:forall r, k+1<=r -> C r -> C (k+1)).
  { induction r; [lia|]. intros hr h. destruct (Nat.eq_dec (k+1) (S r)) as [he|ne].
    - rewrite he. exact h.
    - apply IHr; [lia|]. exact (proj1 h). }
  pose proof (down P ltac:(lia) (cert x hx)) as e. unfold C in e.
  apply (powerLift (q g)) in e. unfold lineSum, target.
  rewrite <- !timesTot. etransitivity; [|etransitivity; [exact e|]].
  - apply congrTot. intros s hs. specialize (hl s hs x hx).
    assert (lt:L (move g v s x)-1<size g) by lia.
    unfold size in lt. rewrite (rebuild _ _ _ lt), Nat.sub_add by lia. ring.
  - apply congrTot. intros y hy. unfold size in hy. rewrite (rebuild _ _ _ hy). ring.
Qed.

From Stdlib Require Import ZArith.
Definition knot (p:nat) (k:nat->Z) : Vec := fun i => Z.to_nat (Z.modulo (k i) (Z.of_nat p)).

Theorem integer_knot (g:Grid) (laws:ActionLaws g) (p:nat)
    (hp:0<p) (hle:p<=q g) (k:nat->Z) (x:nat) :
    (exists i, i<d g /\ ~ (Z.of_nat p | k i)%Z) <->
      forall s, s<side g -> forall t, t<side g ->
        move g (knot p k) s x = move g (knot p k) t x -> s=t.
Proof.
  assert (pos:(0 < Z.of_nat p)%Z) by lia.
  assert (hb:Bound (q g) (d g) (knot p k)).
  { intros i _. pose proof (Z.mod_pos_bound (k i) _ pos). unfold knot. lia. }
  rewrite <- (full_line g laws _ hb x).
  assert (e:forall i, knot p k i <> 0 <-> ~ (Z.of_nat p | k i)%Z).
  { intro i. pose proof (Z.mod_pos_bound (k i) _ pos). unfold knot.
    rewrite <- Z.mod_divide by lia. lia. }
  split; intros [i [hi hn]]; exists i; split; auto; apply e; auto.
Qed.

Definition binary (m:nat) := grid 2 2 m (fun a b => (a+b) mod 2) (fun a b => (a*b) mod 2).

Theorem binary_obstruction (L:Vec) (hn:Normal 4 L) :
    ~ (Magic (binary 1) 1 L (digit 2 1) /\ Magic (binary 1) 1 L (digit 2 2)).
Proof.
  intros [[_ [_ a]] [_ [_ b]]].
  specialize (a 0 ltac:(lia) 0 ltac:(change (0<4); lia)).
  specialize (b 0 ltac:(lia) 0 ltac:(change (0<4); lia)).
  change (4 * (0 + L 0 ^ 1 + L 1 ^ 1) = 20) in a.
  change (4 * (0 + L 0 ^ 1 + L 2 ^ 1) = 20) in b.
  rewrite !Nat.pow_1_r in a,b.
  destruct (proj1 hn 1 ltac:(lia)) as [_ [_ h]]. specialize (h 2 ltac:(lia)). lia.
Qed.

Theorem diagonal_example :
    Normal 4 (matrixLabel (binary 1) 9) /\
    Magic (binary 1) 1 (matrixLabel (binary 1) 9) (digit 2 3).
Proof.
  rewrite <- normalSpec, <- slopeCriterion. vm_compute. split; reflexivity.
Qed.

Print Assumptions momentCriterion.
Print Assumptions full_line.
Print Assumptions slopeCriterion.
Print Assumptions rejectZero.
Print Assumptions hypertime_crystal.
Print Assumptions linear_crystal.
Print Assumptions arbitrary_crystal.
Print Assumptions powerLift.
Print Assumptions strength_magic.
Print Assumptions integer_knot.
Print Assumptions binary_obstruction.
Print Assumptions diagonal_example.

From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatBigInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "
""All these watches agree,"" said the Rabbit. ""On average,"" said Alice.
She paired every tick with every tock and added up the products.
""Off with the averages!"" cried the Queen. The sum of squared errors
was zero, so even the Hatter had to be on time.
PUNCH LINE: hypertime_crystal
Not claimed: The first passing matrix is efficient to find.
".
Extraction "Model.ml" binary digit pack move matrixLabel tableLabel normalB
  lineSum passes solve matrixSearch tableSearch.
