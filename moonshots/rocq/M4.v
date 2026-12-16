(*
Alice gave each guest a private teaspoon and stirred the two pots in turn.
"How do I undo that?" asked the Hatter. "Unstir the second one first."
The Queen tasted P spoonfuls. Every line tasted alike. "Who switched my tea?"
"Only the spoons," said Alice. "I merely permuted them."
PUNCH LINE: wonderland
Not claimed: Carry-free lines trace every Euclidean chord.
*)
From Stdlib Require Import List Arith Lia Permutation Ring.
Import ListNotations.
Set Implicit Arguments.

Definition EqDec (A : Type) := forall x y : A, {x=y}+{x<>y}.
Definition same {R A} (x y : R -> A) := forall i, x i = y i.
Definition plusV {R A} (op : A -> A -> A) (x y : R -> A) i := op (x i) (y i).
Definition put {R A} (eq : EqDec R) (z : R -> A) i a j :=
  if eq j i then a else z j.

Fixpoint rank {R A} (q : nat) (e : A -> nat) (z : R -> A) (l : list R) :=
  match l with
  | [] => 0
  | i::w => e (z i) + q * rank q e z w
  end.

Section Encoding.
Context {R A : Type} (eq : EqDec R) (q : nat) (e : A -> nat).
Hypotheses (pos : 0 < q) (small : forall a, e a < q)
  (inj : forall a b, e a = e b -> a = b)
  (onto : forall n, n < q -> exists a, e a = n).

Lemma rank_ext l (x y : R -> A) :
  (forall i, In i l -> x i = y i) -> rank q e x l = rank q e y l.
Proof.
  induction l as [|i w ih]; simpl; intros h; auto.
  rewrite (h i), ih; auto.
Qed.

Theorem normal (l : list R) (nd : NoDup l) (all : forall i, In i l) :
  (forall z, rank q e z l < q ^ length l) /\
  (forall z y, rank q e z l = rank q e y l -> same z y) /\
  (forall n, n < q ^ length l -> exists z, rank q e z l = n).
Proof.
  split.
  - intro z. clear nd all. induction l as [|i w ih]; simpl; try lia.
    pose proof (small (z i)). nia.
  - split.
    + intros z y h i. specialize (all i). clear nd.
      induction l as [|j w ih]; simpl in *; try contradiction.
      pose proof (small (z j)). pose proof (small (y j)).
      assert (rank q e z w = rank q e y w) by nia.
      destruct all as [->|hi]; [apply inj; nia|auto].
    + clear all. induction nd as [|i w hi _ ih]; intros n hn; simpl in *.
      * destruct (onto pos) as [a _]. exists (fun _ => a). simpl. lia.
      * destruct (onto (Nat.mod_upper_bound n q ltac:(lia))) as [a ha].
        destruct (ih (n/q) ltac:(pose proof (Nat.div_mod n q ltac:(lia)); nia)) as [z hz].
        exists (put eq z i a).
        rewrite (rank_ext w (put eq z i a) z), hz.
        -- unfold put. destruct (eq i i); try contradiction.
           rewrite ha. pose proof (Nat.div_mod n q ltac:(lia)). lia.
        -- intros j hj. unfold put. destruct (eq j i); subst; intuition.
Qed.
End Encoding.

Fixpoint total {X} (l : list X) (f : X -> nat) :=
  match l with [] => 0 | x::w => f x + total w f end.
Lemma extSum {X} (l : list X) f g :
  (forall x, f x = g x) -> total l f = total l g.
Proof. intros h. induction l; simpl; congruence. Qed.
Lemma sumPlus {X} (l : list X) f g :
  total l (fun x => f x + g x) = total l f + total l g.
Proof. induction l; simpl; lia. Qed.
Lemma sumTimes {X} (l : list X) f n :
  total l (fun x => f x * n) = total l f * n.
Proof. induction l; simpl; nia. Qed.
Lemma swapSum {X} (l m : list X) (f : X -> X -> nat) :
  total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)).
Proof.
  induction l; simpl.
  - induction m; simpl; auto.
  - rewrite sumPlus, IHl. reflexivity.
Qed.
Lemma constantSum {X} (l : list X) (f : X -> nat) n :
  (forall x, f x = n) -> total l f = length l * n.
Proof. intros h. induction l; simpl; auto. Qed.

Section Moments.
Context {R X A : Type} (op sub : A -> A -> A).
Hypothesis move : forall u v x, op u x = op v (op x (sub u v)).
Hypothesis commute : forall a x y, op (op a x) y = op (op a y) x.
Variable xs : list X.
Variable addX : X -> X -> X.
Variable rel : X -> X -> Prop.
Hypothesis nonempty : length xs <> 0.
Hypothesis uniform : forall t f, (forall x y, rel x y -> f x = f y) ->
  total xs (fun x => f (addX x t)) = total xs f.

Definition Strong (P : nat) (B : X -> R -> A) :=
  (forall x y, rel x y -> same (B x) (B y)) /\
  (forall x y, same (B (addX x y)) (plusV op (B x) (B y))) /\
  forall s : list R, length s <= P -> forall z : R -> A,
    exists x, forall i, In i s -> B x i = z i.

Variable P : nat.
Variables B D : X -> R -> A.
Hypotheses (hb : Strong P B) (hd : Strong P D).
Variables a b : R -> A.
Local Notation "x ++' y" := (plusV op x y) (at level 60, right associativity).

Lemma shift M (hm : Strong P M) s (h : length s <= P) (g : (R -> A) -> nat)
    (hg : forall u v, (forall i, In i s -> u i = v i) -> g u = g v) u v :
    total xs (fun x => g (u ++' M x)) = total xs (fun x => g (v ++' M x)).
Proof.
  destruct hm as [he [ha hs]].
  destruct (hs s h (plusV sub u v)) as [t ht].
  rewrite <- (uniform t (fun x => g (v ++' M x))).
  - apply extSum. intro x. apply hg. intros i hi. unfold plusV.
    rewrite ha. unfold plusV. rewrite ht by auto. apply move.
  - intros x y hxy. apply hg. intros i _. unfold plusV. rewrite (he x y hxy). auto.
Qed.

Lemma average s (h : length s <= P) g
    (hg : forall u v, (forall i, In i s -> u i = v i) -> g u = g v) :
    total xs (fun x => g (a ++' B x)) = total xs (fun x => g (b ++' D x)).
Proof.
  apply (proj1 (Nat.mul_cancel_l _ _ _ nonempty)).
  transitivity (total xs (fun y => total xs (fun x => g ((a ++' D y) ++' B x)))).
  - symmetry. apply constantSum. intro y. eapply shift; eauto.
  - rewrite (swapSum xs xs (fun y x => g ((a ++' D y) ++' B x))).
    apply constantSum. intro x.
    transitivity (total xs (fun y => g ((a ++' B x) ++' D y))).
    + apply extSum. intro y. apply hg. intros i _. apply commute.
    + eapply shift; eauto.
Qed.

Variables (q c : nat) (e : A -> nat) (l : list R).
Let F z := c + rank q e z l.
Let U x := a ++' B x.
Let V x := b ++' D x.

Lemma expansion (u v : X -> nat)
    (h : total xs u = total xs v)
    (hh : forall i, total xs (fun x => u x * e (U x i)) =
                     total xs (fun x => v x * e (V x i))) :
    total xs (fun x => u x * F (U x)) = total xs (fun x => v x * F (V x)).
Proof.
  assert (aux : forall w, total xs (fun x => u x * rank q e (U x) w) =
                          total xs (fun x => v x * rank q e (V x) w)).
  { induction w as [|i w ih]; simpl.
    - rewrite !sumTimes, h. reflexivity.
    - transitivity (total xs (fun x => u x * e (U x i) + u x * rank q e (U x) w * q)).
      + apply extSum. intro. ring.
      + rewrite sumPlus, sumTimes, hh, ih, <- sumTimes, <- sumPlus.
        apply extSum. intro. ring. }
  unfold F.
  transitivity (total xs (fun x => u x * c + u x * rank q e (U x) l)).
  - apply extSum. intro. ring.
  - rewrite sumPlus, sumTimes, h, aux, <- sumTimes, <- sumPlus.
    apply extSum. intro. ring.
Qed.

Lemma moments n (s : list R) (h : length s + n <= P) (g : (R -> A) -> nat)
    (hg : forall u v, (forall i, In i s -> u i = v i) -> g u = g v) :
    total xs (fun x => g (U x) * F (U x)^n) =
    total xs (fun x => g (V x) * F (V x)^n).
Proof.
  revert s h g hg. induction n as [|n ih]; intros.
  - simpl. rewrite !sumTimes. f_equal. eapply average; eauto; lia.
  - transitivity (total xs (fun x => g (U x) * F (U x)^n * F (U x))).
    + apply extSum. intro. rewrite Nat.pow_succ_r'. ring.
    + transitivity (total xs (fun x => g (V x) * F (V x)^n * F (V x))).
      * apply expansion.
        -- apply (ih s); auto; lia.
        -- intro i.
           transitivity (total xs (fun x => g (U x) * e (U x i) * F (U x)^n)).
           ++ apply extSum. intro. ring.
           ++ rewrite (ih (i::s) ltac:(simpl; lia) (fun z => g z * e (z i))).
              ** apply extSum. intro. ring.
              ** intros u v huv. rewrite (hg u v), (huv i); simpl in *; auto.
      * apply extSum. intro. rewrite Nat.pow_succ_r'. ring.
Qed.

Theorem wonderland k (hk : k <= P) :
  total xs (fun x => (c + rank q e (a ++' B x) l)^k) =
  total xs (fun x => (c + rank q e (b ++' D x) l)^k).
Proof.
  pose proof (moments k [] hk (fun _ => 1) ltac:(auto)) as h.
  transitivity (total xs (fun x => 1 * F (U x)^k)).
  - apply extSum. intro. symmetry. apply Nat.mul_1_l.
  - rewrite h. apply extSum. intro. apply Nat.mul_1_l.
Qed.
End Moments.

Theorem corners {C : Type} (f : C -> nat) (hf : forall a b, f a = f b -> a = b)
    (x y : C) (hne : x <> y) : f x ^ 1 <> f y ^ 1.
Proof. rewrite !Nat.pow_1_r. auto. Qed.

Lemma total_flat {A B} (l : list A) (f : A -> list B) g :
  total (flat_map f l) g = total l (fun i => total (f i) g).
Proof.
  assert (app : forall a b, total (a ++ b) g = total a g + total b g).
  { intros a b. induction a; simpl; lia. }
  induction l; simpl; auto. rewrite app, IHl. auto.
Qed.

Section Enumeration.
Context {L A : Type} (eq : EqDec L) (digits : list A).
Fixpoint enumerate (l : list L) (z : L -> A) :=
  match l with
  | [] => [z]
  | i::w => flat_map (fun a => enumerate w (put eq z i a)) digits
  end.

Lemma countWords l z : length (enumerate l z) = length digits ^ length l.
Proof.
  revert z. induction l as [|i l ih]; intros; simpl; auto.
  generalize digits at 1 2. intro d. induction d; simpl; auto.
  rewrite length_app, ih, IHd. reflexivity.
Qed.

Variable op : A -> A -> A.
Hypothesis perm : forall a, Permutation (map (fun x => op x a) digits) digits.

Lemma translate l (all : forall i, In i l) z t f
    (hf : forall x y, same x y -> f x = f y) :
    total (enumerate l z) (fun x => f (plusV op x t)) = total (enumerate l z) f.
Proof.
  assert (one : forall a g, total digits (fun x => g (op x a)) = total digits g).
  { intros a g. transitivity (total (map (fun x => op x a) digits) g).
    - clear perm. induction digits; simpl; congruence.
    - assert (pr : forall m n, Permutation m n -> total m g = total n g).
      { intros m n h. induction h; simpl; lia. } apply pr, perm. }
  assert (aux : forall w x y, (forall i, ~ In i w -> op (x i) (t i) = y i) ->
     total (enumerate w x) (fun u => f (plusV op u t)) = total (enumerate w y) f).
  { induction w as [|i w ih]; intros x y h; simpl.
    - f_equal. apply hf. intro j. apply h. auto.
    - rewrite !total_flat, <- (one (t i) (fun a => total (enumerate w (put eq y i a)) f)).
      apply extSum. intro a. apply ih. intros j hj. unfold put.
      destruct (eq j i); subst; auto. apply h. simpl. intuition. }
  apply aux. intros i hi. contradiction (hi (all i)).
Qed.
End Enumeration.

Section Shears.
Context {K R L T : Type}.
Variables (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K).
Hypothesis laws : ring_theory zero one add mul sub neg eq.
Add Ring TeaRing : laws.
Local Infix "+" := add.
Local Infix "-" := sub.
Local Infix "*" := mul.
Variable divide : K -> K -> K.
Hypothesis cancel : forall a b, b <> zero -> b * divide a b = a.
Variable ts : list T.
Variable read : R -> T -> R.
Variable pos : R -> L.
Variable d : R -> K.
Definition pairAdd (x y : K * K) := (fst x + fst y, snd x + snd y).
Definition pairSub (x y : K * K) := (fst x - fst y, snd x - snd y).

Lemma pairMove (u v x : K * K) :
  pairAdd u x = pairAdd v (pairAdd x (pairSub u v)).
Proof. unfold pairAdd, pairSub; simpl. f_equal; ring. Qed.
Lemma pairCommute (a x y : K * K) :
  pairAdd (pairAdd a x) y = pairAdd (pairAdd a y) x.
Proof. unfold pairAdd; simpl. f_equal; ring. Qed.

Fixpoint sigma (l : list T) (f : T -> K) :=
  match l with [] => zero | u::w => f u + sigma w f end.
Definition stir (y : R -> K) r := sigma ts (fun t => y (read r t)).
Definition leftPot (z : R -> K * K) r :=
  fst (z r) + stir (fun i => snd (z i)) r.
Definition mix (z : R -> K * K) r :=
  (leftPot z r, snd (z r) + stir (leftPot z) r).
Definition rightBack (z : R -> K * K) r :=
  snd (z r) - stir (fun i => fst (z i)) r.
Definition back (z : R -> K * K) r :=
  (fst (z r) - stir (rightBack z) r, rightBack z r).

Lemma stirExt x y : same x y -> same (stir x) (stir y).
Proof.
  intros h i. unfold stir. induction ts as [|t w ih]; simpl; auto. rewrite h, ih. auto.
Qed.
Lemma stirAdd x y :
  same (stir (plusV add x y)) (plusV add (stir x) (stir y)).
Proof.
  intro i. unfold stir, plusV. induction ts as [|t w ih]; simpl; [ring|rewrite ih; ring].
Qed.
Lemma mixExt x y : same x y -> same (mix x) (mix y).
Proof.
  intros h i. assert (hl : same (leftPot x) (leftPot y)).
  { intro j. unfold leftPot. rewrite h. f_equal. apply stirExt. intro k. rewrite h. auto. }
  unfold mix. rewrite hl, h, (stirExt hl). auto.
Qed.

Theorem reversible : (forall z, same (back (mix z)) z) /\
                     (forall z, same (mix (back z)) z).
Proof.
  split; intros z i.
  - assert (h : same (rightBack (mix z)) (fun j => snd (z j))).
    { intro j. unfold rightBack, mix; simpl. change (snd (z j) + stir (leftPot z) j - stir (leftPot z) j = snd (z j)). ring. }
    unfold back. rewrite h, (stirExt h). unfold mix, leftPot. simpl.
    destruct (z i). simpl. f_equal; ring.
  - assert (h : same (leftPot (back z)) (fun j => fst (z j))).
    { intro j. unfold leftPot, back; simpl. change (fst (z j) - stir (rightBack z) j + stir (rightBack z) j = fst (z j)). ring. }
    unfold mix. rewrite h, (stirExt h). unfold back, rightBack. simpl.
    destruct (z i). simpl. f_equal; ring.
Qed.

Theorem linearMix (z w : R -> K * K) :
  same (mix (plusV pairAdd z w)) (plusV pairAdd (mix z) (mix w)).
Proof.
  assert (h : same (leftPot (plusV pairAdd z w)) (plusV add (leftPot z) (leftPot w))).
  { intro i. unfold leftPot, plusV, pairAdd; simpl.
    pose proof (stirAdd (fun j => snd (z j)) (fun j => snd (w j)) i) as h1. unfold plusV in h1. rewrite h1.
    unfold plusV. ring. }
  intro i. unfold mix. rewrite h, (stirExt h), stirAdd.
  unfold plusV, pairAdd, mix. simpl. f_equal; ring.
Qed.

Definition V (x : L -> K) r := d r * x (pos r).
Definition ray (x : L -> K * K) r :=
  (V (fun j => fst (x j)) r, V (fun j => snd (x j)) r).
Definition Private (p : nat) := forall s : list R, length s <= p -> forall r,
  exists t, In t ts /\ d (read r t) <> zero /\
    (forall i, In i s -> pos i <> pos (read r t)) /\
    forall i, In i s -> forall u, pos (read i u) = pos (read r t) -> i=r /\ u=t.

Lemma sigmaZero l f : (forall t, In t l -> f t = zero) -> sigma l f = zero.
Proof.
  induction l; simpl; intros h; auto. rewrite h, IHl; auto. ring.
Qed.
Lemma sigmaOne l f t : NoDup l -> In t l ->
  (forall u, u <> t -> f u = zero) -> sigma l f = f t.
Proof.
  intros nd. induction nd as [|a l ha _ ih]; simpl; intros hi h; try contradiction.
  destruct hi as [->|hi].
  - rewrite sigmaZero; [ring|]. intros u hu. apply h. congruence.
  - rewrite (h a ltac:(congruence)), ih; auto. ring.
Qed.

Context (eqL : EqDec L) (eqR : EqDec R) (nd : NoDup ts).
Variable P : nat.
Hypothesis priv : Private P.

Lemma solve (s : list R) (hs : length s <= P) (w : R -> K) :
  exists x, (forall i, In i s -> x (pos i) = zero) /\
    forall i, In i s -> stir (V x) i = w i.
Proof.
  assert (aux : forall a, incl a s -> exists x,
     (forall i, In i s -> x (pos i) = zero) /\
     forall i, In i a -> stir (V x) i = w i).
  { induction a as [|r a ih]; intro ha.
    - exists (fun _ => zero). simpl. tauto.
    - destruct (ih ltac:(intros j hj; apply ha; right; auto)) as [x [hz hx]].
      destruct (priv s hs r) as [t [ht [hn [safe uniq]]]].
      set (p := pos (read r t)).
      set (v := w r - stir (V x) r).
      set (b := fun j => if eqL j p then divide v (d (read r t)) else zero).
      exists (plusV add x b). split.
      + intros i hi. unfold plusV, b. rewrite hz by auto.
        destruct (eqL (pos i) p); [exfalso; eapply safe; eauto|ring].
      + intros i hi. assert (hi' := ha i hi).
        assert (dist : same (V (plusV add x b)) (plusV add (V x) (V b))).
        { intro j. unfold V, plusV. ring. }
        rewrite (stirExt dist), stirAdd. unfold plusV.
        destruct (eqR i r) as [->|ne].
        * assert (hb : stir (V b) r = v).
          { unfold stir. rewrite (sigmaOne (fun u => V b (read r u)) nd ht).
            - unfold V, b, p. destruct (eqL _ _); [apply cancel; auto|congruence].
            - intros u hu. unfold V, b. destruct (eqL _ _) as [e|]; [|ring].
              exfalso. apply hu. exact (proj2 (uniq r hi' u e)). }
          rewrite hb. unfold v. ring.
        * assert (hb : stir (V b) i = zero).
          { apply sigmaZero. intros u _. unfold V, b. destruct (eqL _ _) as [e|]; [|ring].
            exfalso. apply ne. exact (proj1 (uniq i hi' u e)). }
          rewrite hb, hx; [ring|]. destruct hi; congruence. }
  apply aux, incl_refl.
Qed.

Theorem twoPots : Strong pairAdd (plusV pairAdd) same P (fun x => mix (ray x)).
Proof.
  split.
  - intros x y h. apply mixExt. intro i. unfold ray, V. rewrite h. auto.
  - split.
    + intros x y i. rewrite <- (linearMix (ray x) (ray y) i).
      apply mixExt. intro j. unfold ray, V, plusV, pairAdd; simpl. f_equal; ring.
    + intros s hs z.
      destruct (solve s hs (fun i => fst (z i))) as [y [_ hy]].
      destruct (solve s hs (fun i => snd (z i) - (V y i + stir (stir (V y)) i)))
        as [x [hx hx']].
      exists (fun j => (x j,y j)). intros i hi.
      change ((V x i + stir (V y) i, V y i + stir (plusV add (V x) (stir (V y))) i) = z i).
      rewrite stirAdd. unfold plusV. rewrite hx', hy by auto.
      assert (hxi : V x i = zero) by (unfold V; rewrite hx by auto; ring).
      rewrite hxi. destruct (z i); simpl. f_equal; ring.
Qed.
End Shears.

Lemma avoid {U R : Type} (eqU : EqDec U) (us : list U) (nd : NoDup us)
    (s : list R) (sz : 2 * length s < length us)
    (blocked : R -> U) (bad : R -> U -> Prop)
    (dec : forall i u, {bad i u}+{~bad i u})
    (thin : forall i a b, bad i a -> bad i b -> a=b) :
    exists u, In u us /\ forall i, In i s -> blocked i <> u /\ ~bad i u.
Proof.
  assert (cover : exists w, length w <= 2 * length s /\
    forall i, In i s -> forall u, In u us -> blocked i = u \/ bad i u -> In u w).
  { clear sz. induction s as [|i s ih].
    - exists []. simpl. intuition.
    - destruct ih as [w [hw h]].
      destruct (Exists_dec (bad i) us (dec i)) as [yes|no].
      + apply Exists_exists in yes. destruct yes as [a [_ ha]].
        exists (blocked i::a::w). split; [simpl; lia|].
        intros j [<-|hj] u hu he.
        * destruct he; [left;auto|right;left;eapply thin; eauto].
        * right. right. eauto.
      + exists (blocked i::w). split; [simpl; lia|].
        intros j [<-|hj] u hu he.
        * destruct he; [left;auto|]. exfalso. apply no. apply Exists_exists. eauto.
        * right. eauto. }
  destruct cover as [w [hw h]].
  destruct (Exists_dec (fun u => ~ In u w) us
    (fun u => match in_dec eqU u w with
     | left a => right (fun b => b a) | right b => left b end)) as [yes|no].
  - apply Exists_exists in yes. destruct yes as [u [hu good]].
    exists u. split; auto. intros i hi. split; intro e; apply good; eapply h; eauto.
  - assert (hinc : incl us w).
    { intros u hu. destruct (in_dec eqU u w); auto. exfalso. apply no.
      apply Exists_exists. eauto. }
    pose proof (NoDup_incl_length nd hinc). lia.
Qed.

Section Geometry.
Context {I U H K : Type}.
Definition Layer := ((I * U) * H)%type.
Definition Row := (I * Layer)%type.
Variables (slope : I * (I * U) -> H) (point : I * U -> H).
Variables (z o : H) (a m s : H -> H -> H) (n : H -> H).
Hypothesis hlaws : ring_theory z o a m s n eq.
Add Ring Auxiliary : hlaws.
Hypothesis domain : forall x y, m x y = z -> x = z \/ y = z.
Hypothesis sl : forall x y, slope x = slope y -> x = y.
Hypothesis pt : forall x y, point x = point y -> x = y.
Definition grad (r : Row) := slope (fst r, fst (snd r)).
Definition height (r : Row) t := a (snd (snd r)) (m (grad r) (point t)).
Definition tap (r : Row) (t : I * U) : Row := (fst t, (t, height r t)).

Lemma intersect i r t u : i <> r ->
  height i t = height r t -> height i u = height r u -> t = u.
Proof.
  unfold height. intros ne ht hu.
  assert (hh : m (s (grad i) (grad r)) (s (point t) (point u)) = z).
  { transitivity (s (s (a (snd (snd i)) (m (grad i) (point t)))
                       (a (snd (snd r)) (m (grad r) (point t))))
                    (s (a (snd (snd i)) (m (grad i) (point u)))
                       (a (snd (snd r)) (m (grad r) (point u))))).
    - ring.
    - rewrite ht, hu. ring. }
  assert (diff : forall x y, s x y = z -> x=y).
  { intros x y he. transitivity (a (s x y) y); [ring|rewrite he; ring]. }
  destruct (domain hh) as [he|he]; [|apply pt, diff; auto].
  apply diff in he. rewrite he in ht.
  assert (e : snd (snd i) = snd (snd r)).
  { transitivity (s (a (snd (snd i)) (m (grad r) (point t))) (m (grad r) (point t)));
      [ring|rewrite ht; ring]. }
  apply sl in he. destruct i as [i [b c]], r as [r [d f]]; simpl in *.
  congruence.
Qed.

Variables (eqU : EqDec U) (eqH : EqDec H) (eqL : EqDec Layer) (eqR : EqDec Row).
Variables (zero one : K) (add mul sub : K -> K -> K) (neg : K -> K).
Hypothesis laws : ring_theory zero one add mul sub neg eq.
Variable divide : K -> K -> K.
Hypothesis cancel : forall x y, y <> zero -> mul y (divide x y) = x.
Variables (ts : list (I * U)) (us : list U).
Hypotheses (nt : NoDup ts) (nu : NoDup us) (all : forall t, In t ts).

Theorem lattice P (size : 2 * P < length us) (v : I -> K) (active : exists j, v j <> zero) :
  Strong (pairAdd add) (plusV (pairAdd add)) same P
    (fun x => mix zero add ts tap (ray mul (@snd I Layer) (fun r => v (fst r)) x)).
Proof.
  apply (@twoPots K Row Layer _ zero one add mul sub neg laws divide cancel ts tap
    snd (fun r => v (fst r)) eqL eqR nt).
  intros w hw r. destruct active as [j hj].
  set (bad := fun i u => i <> r /\ height i (j,u) = height r (j,u)).
  assert (dec : forall i u, {bad i u}+{~bad i u}).
  { intros i u. unfold bad. destruct (eqR i r), (eqH (height i (j,u)) (height r (j,u))); intuition. }
  assert (thin : forall i b c, bad i b -> bad i c -> b=c).
  { intros i b c [ne h] [_ g]. pose proof (intersect ne h g). congruence. }
  destruct (avoid eqU nu w ltac:(lia) (fun i => snd (fst (snd i))) bad dec thin)
    as [u [_ good]].
  exists (j,u). split; [apply all|]. split; [exact hj|]. split.
  - intros i hi e. apply (proj1 (good i hi)). exact (f_equal (fun l => snd (fst l)) e).
  - intros i hi t e. change ((t,height i t) = ((j,u),height r (j,u))) in e.
    injection e as et eh. subst t. split; auto.
    destruct (eqR i r); auto. exfalso. apply (proj2 (good i hi)). split; auto.
Qed.

Definition line (v : I -> K) (b : Row -> K*K) (x : Layer -> K*K) :=
  plusV (pairAdd add) b (ray mul (@snd I Layer) (fun r => v (fst r)) x).
Add Ring Cells : laws.

Theorem faithful v (hv : exists i, v i <> zero) b x y :
  same (line v b x) (line v b y) -> same x y.
Proof.
  destruct hv as [i hi]. intros h j. specialize (h (i,j)).
  assert (inj : forall p u w, add p (mul (v i) u) = add p (mul (v i) w) -> u=w).
  { intros p u w e. set (inv := divide one (v i)).
    assert (undo : forall t, mul inv (sub (add p (mul (v i) t)) p) = t).
    { intro t. transitivity (mul (mul (v i) inv) t); [ring|].
      unfold inv. rewrite cancel by auto. ring. }
    rewrite <- (undo u), <- (undo w), e. reflexivity. }
  unfold line, plusV, pairAdd, ray, V in h. simpl in h.
  destruct (x j), (y j). simpl in h. injection h as h1 h2.
  f_equal; eapply inj; eauto.
Qed.

Variable digits : list (K*K).
Hypotheses (full : forall x, In x digits) (nodup : NoDup digits).
Lemma digitShift b : Permutation (map (fun x => pairAdd add x b) digits) digits.
Proof.
  assert (undo : forall x, pairSub sub (pairAdd add x b) b = x).
  { intros [x y]. unfold pairSub, pairAdd. simpl. f_equal; ring. }
  apply NoDup_Permutation; auto.
  - clear full. induction nodup as [|x l h _ ih]; simpl; constructor; auto.
    intro he. apply in_map_iff in he. destruct he as [y [e hy]].
    apply h. rewrite <- (undo x), <- e, undo. auto.
    apply ih. inversion nodup. auto.
  - intro x. split; auto. intro. apply in_map_iff. exists (pairSub sub x b).
    split; auto. destruct x. unfold pairAdd, pairSub. simpl. f_equal; ring.
Qed.

Variable layers : list Layer.
Hypotheses (allL : forall i, In i layers) (ndL : NoDup layers).
Definition samples := enumerate eqL digits layers (fun _ => (zero,zero)).
Variable rows : list Row.
Hypotheses (allR : forall i, In i rows) (ndR : NoDup rows).
Variable q : nat.
Variable e : K*K -> nat.
Hypotheses (small : forall p, e p < q)
  (inj : forall x y, e x = e y -> x=y)
  (onto : forall b, b < q -> exists x, e x=b).
Definition label (b : Row -> K*K) := rank q e (mix zero add ts tap b) rows.

Theorem festival P (size : 2 * P < length us) :
  (forall b, label b < q ^ length rows) /\
  (forall b c, label b = label c -> same b c) /\
  (forall n, n < q ^ length rows -> exists b, label b = n) /\
  length samples = length digits ^ length layers /\ NoDup layers /\
  forall v w : I -> K, (exists i, v i <> zero) -> (exists i, w i <> zero) ->
  forall b c : Row -> K*K, forall offset k, k <= P ->
    total samples (fun x => (offset + label (line v b x))^k) =
    total samples (fun x => (offset + label (line w c x))^k).
Proof.
  pose proof (small (zero,zero)).
  destruct (@normal _ _ eqR q e ltac:(lia) small inj onto rows ndR allR)
    as [hsmall [hinj honto]].
  destruct (@reversible _ _ _ _ _ _ _ _ _ laws ts tap) as [left right].
  split; [intro; apply hsmall|]. split.
  - intros b c he j. apply hinj in he.
    rewrite <- (left b j), <- (left c j).
    generalize (mix zero add ts tap b) (mix zero add ts tap c) he.
    intros x y h.
    assert (hr : same (rightBack zero add sub ts tap x) (rightBack zero add sub ts tap y)).
    { intro r. unfold rightBack. rewrite h. f_equal. apply stirExt. intro i. rewrite h. auto. }
    unfold back. rewrite h, hr. f_equal. f_equal. apply stirExt. exact hr.
  - split.
    + intros u hu. destruct (honto u hu) as [x hx].
      exists (back zero add sub ts tap x). unfold label. rewrite <- hx.
      apply rank_ext. intros j _. apply right.
    + split; [apply countWords|]. split; [exact ndL|].
      intros v w hv hw b c offset k hk.
      pose proof (@wonderland _ _ _ _ _ (@pairMove _ _ _ _ _ _ _ laws)
        (@pairCommute _ _ _ _ _ _ _ laws) samples (plusV (pairAdd add)) same
        ltac:(unfold samples; rewrite countWords; apply Nat.pow_nonzero;
          pose proof (full (zero,zero)); destruct digits; simpl in *; [contradiction|discriminate])
        (@translate _ _ eqL digits _ digitShift layers allL (fun _ => (zero,zero)))
        P _ _ (lattice P size v hv) (lattice P size w hw)
        (mix zero add ts tap b) (mix zero add ts tap c) q offset e rows k hk) as h.
      eapply eq_trans; [|eapply eq_trans; [exact h|]];
        apply extSum; intro x; unfold label, line; f_equal; f_equal;
        apply rank_ext; intros i _; [idtac|symmetry]; apply (linearMix laws).
Qed.
End Geometry.

Definition Axis {C Z : Type} (x y : C -> nat) (z : C -> Z) (l : list C) :=
  NoDup l /\ exists a : C, (forall b, In b l <-> x b = x a /\ z b = z a) \/
    (forall b, In b l <-> y b = y a /\ z b = z a).

Theorem triangle {C Z : Type} (x y : C -> nat) (z : C -> Z)
    (coords : forall i j, x i = x j -> y i = y j -> z i = z j -> i = j)
    (n : nat) (hn : 0 < n) (bound : forall i, x i + y i <= n)
    (a b : C) (ha : x a = n) (hb : y b = n)
    (f : C -> nat) (hf : forall i j, f i = f j -> i = j) :
    ~ exists m, forall l, Axis x y z l -> total l (fun i => f i ^ 1) = m.
Proof.
  intros [m h]. pose proof (bound a). pose proof (bound b).
  assert (u : Axis x y z [a]).
  { split; [repeat constructor; auto|]. exists a. left. intro i. simpl.
    pose proof (bound i). split.
    - intros [->|[]]. auto.
    - intros [e g]. left. apply coords; auto; lia. }
  assert (v : Axis x y z [b]).
  { split; [repeat constructor; auto|]. exists b. right. intro i. simpl.
    pose proof (bound i). split.
    - intros [->|[]]. auto.
    - intros [e g]. left. apply coords; auto; lia. }
  pose proof (h _ u). pose proof (h _ v). simpl in *.
  assert (a = b) by (apply hf; lia). subst. lia.
Qed.

Theorem allWords {L A : Type} (eqL : EqDec L) (digits : list A)
    (full : forall a, In a digits) (l : list L) (all : forall i, In i l) (z : L -> A) :
    forall y, exists x, In x (enumerate eqL digits l z) /\ same x y.
Proof.
  intro y. assert (aux : forall w u, (forall i, ~ In i w -> u i = y i) ->
    exists x, In x (enumerate eqL digits w u) /\ same x y).
  { induction w as [|i w ih]; intros u h.
    - exists u. split; [left; auto|]. intro j. apply h. auto.
    - destruct (ih (put eqL u i (y i))) as [x [hx he]].
      + intros j hj. unfold put. destruct (eqL j i); subst; auto. apply h. simpl. intuition.
      + exists x. split; auto. simpl. apply in_flat_map. exists (y i). auto. }
  apply aux. intros i hi. contradiction (hi (all i)).
Qed.

Theorem once {L A : Type} (eqL : EqDec L) (digits : list A)
    (full : forall a, In a digits) (l : list L) (all : forall i, In i l)
    (nd : NoDup l) (z : L -> A) (default : A) (e : A -> nat)
    (small : forall a, e a < length digits)
    (inj : forall a b, e a = e b -> a=b)
    (onto : forall n, n < length digits -> exists a, e a=n) :
    Permutation (seq 0 (length digits ^ length l))
      (map (fun x => rank (length digits) e x l) (enumerate eqL digits l z)).
Proof.
  pose proof (small default) as hp.
  destruct (@normal _ _ eqL (length digits) e ltac:(lia) small inj onto l nd all)
    as [h1 [_ h2]].
  set (rs := map (fun x => rank (length digits) e x l) (enumerate eqL digits l z)).
  assert (inc : incl (seq 0 (length digits ^ length l)) rs).
  { intros n hn. apply in_seq in hn.
    destruct (h2 n ltac:(lia)) as [y hy].
    destruct (@allWords _ _ eqL digits full l all z y) as [x [hx he]].
    apply in_map_iff. exists x. split; auto. rewrite <- hy. apply rank_ext. auto. }
  apply NoDup_Permutation; [apply seq_NoDup| |].
  - eapply NoDup_incl_NoDup; [apply seq_NoDup| |exact inc].
    unfold rs. rewrite length_map, countWords, length_seq. auto.
  - intro n. split; [apply inc|]. intro h. apply in_map_iff in h.
    destruct h as [x [<- _]]. apply in_seq. specialize (h1 x). lia.
Qed.

Definition frame {B : Type} (n : nat) (xs : list B) :=
  if Nat.eqb (length xs) n then Some xs else None.
Theorem reject {B : Type} n (xs : list B) :
    frame n xs = None <-> length xs <> n.
Proof.
  unfold frame. destruct (Nat.eqb_spec (length xs) n); intuition congruence.
Qed.
Theorem properPrefix {B : Type} n (xs ys : list B) (hy : ys <> [])
    (h : frame n (xs ++ ys) <> None) : frame n xs = None.
Proof.
  apply reject. intro e. apply h. apply reject. rewrite length_app.
  destruct ys; simpl; [contradiction|lia].
Qed.
Print Assumptions allWords.
Print Assumptions once.
Print Assumptions reject.
Print Assumptions properPrefix.
Theorem partitions {C : Type} (f : C -> nat) (p q : list (list C))
    (cover : Permutation (flat_map (fun l => l) p) (flat_map (fun l => l) q))
    (different : length p <> length q) (m : nat) (hm : m <> 0)
    (hp : forall l, In l p -> total l f = m) (hq : forall l, In l q -> total l f = m) : False.
Proof.
  assert (count : forall s, (forall l, In l s -> total l f = m) ->
    total (flat_map (fun l => l) s) f = length s * m).
  { intro s. rewrite total_flat. induction s; simpl; intros h; auto.
    }
  assert (preserve : forall a b, Permutation a b -> total a f = total b f).
  { intros a b h. induction h; simpl; lia. }
  pose proof (preserve _ _ cover) as e. rewrite (count _ hp), (count _ hq) in e.
  apply different. nia.
Qed.
Print Assumptions partitions.

Print Assumptions normal.
Print Assumptions wonderland.
Print Assumptions reversible.
Print Assumptions linearMix.
Print Assumptions twoPots.
Print Assumptions lattice.
Print Assumptions corners.
Print Assumptions faithful.
Print Assumptions festival.
Print Assumptions triangle.
Print Assumptions countWords.
Print Assumptions translate.

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatBigInt.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "
Alice gave each guest a private teaspoon and stirred the two pots in turn.
""How do I undo that?"" asked the Hatter. ""Unstir the second one first.""
The Queen tasted P spoonfuls. Every line tasted alike. ""Who switched my tea?""
""Only the spoons,"" said Alice. ""I merely permuted them.""
PUNCH LINE: wonderland
Not claimed: Carry-free lines trace every Euclidean chord.
".
Extraction "Tea.ml" frame tap line samples label rank mix back total.
