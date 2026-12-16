(*
Alice asked for equal helpings on every tea tray. The Queen counted cups.
Alice counted bad digit choices, dodged them, and slid each tray round
until the digits agreed. "Equal helpings per cup!" cried the Dormouse.
PUNCH LINE: allLargePowers
Not claimed: a sharp threshold or equal totals for unequal lengths.
*)
From Stdlib Require Import Arith List Permutation PeanoNat Lia Arith.Compare_dec.
Set Warnings "-deprecated-syntactic-definition".
Import ListNotations.
Set Implicit Arguments.
Local Open Scope nat_scope.
Definition sum {A} (l:list A) (f:A->nat) := list_sum (map f l).
Lemma se {A} (l:list A) (f g:A->nat) :
  (forall x, In x l -> f x = g x) -> sum l f = sum l g.
Proof. intro H. unfold sum. now rewrite (map_ext_in _ _ _ H). Qed.
Lemma sp {A} (l l':list A) (f:A->nat) :
  Permutation l l' -> sum l f = sum l' f.
Proof. induction 1; unfold sum in *; simpl in *; lia. Qed.
Lemma sm {A B} (l:list A) (f:A->B) g :
  sum (map f l) g = sum l (fun x=>g(f x)).
Proof. unfold sum. now rewrite map_map. Qed.
Lemma sc {A} (l:list A) n : sum l (fun _=>n) = length l * n.
Proof. unfold sum. induction l; simpl; lia. Qed.
Lemma sa {A} (l:list A) (f g:A->nat) :
  sum l (fun x=>f x + g x) = sum l f + sum l g.
Proof. unfold sum. induction l; simpl; lia. Qed.
Lemma sl {A} (l:list A) n (f:A->nat) :
  sum l (fun x=>n*f x) = n * sum l f.
Proof. unfold sum. induction l; simpl; nia. Qed.
Lemma sr {A} (l:list A) n (f:A->nat) :
  sum l (fun x=>f x*n) = sum l f * n.
Proof. unfold sum. induction l; simpl; nia. Qed.
Lemma swap {A B} (l:list A) (r:list B) (f:A->B->nat) :
  sum l (fun x=>sum r (f x)) = sum r (fun y=>sum l (fun x=>f x y)).
Proof. induction l; [change (0=sum r (fun _=>0)); rewrite sc; lia|].
  change (sum r (f a) + sum l (fun x=>sum r (f x)) = sum r (fun y=>f a y + sum l (fun x=>f x y))).
  rewrite sa, IHl. reflexivity. Qed.
Lemma sle {A} (l:list A) (f g:A->nat) :
  (forall x, In x l -> f x <= g x) -> sum l f <= sum l g.
Proof. unfold sum. induction l; simpl; intros; [lia|].
  apply Nat.add_le_mono; auto. Qed.
Lemma sapp {A} (l r:list A) f : sum (l++r) f = sum l f + sum r f.
Proof. unfold sum. rewrite map_app. induction (map f l); simpl; lia. Qed.
Lemma sprod {A B} (l:list A) (r:list B) (f:A*B->nat) :
  sum (list_prod l r) f = sum l (fun x=>sum r (fun y=>f (x,y))).
Proof. induction l; [reflexivity|]. simpl list_prod. rewrite sapp, sm, IHl. reflexivity. Qed.
Lemma plen {A B} (l:list A) (r:list B) :
  length (list_prod l r) = length l * length r.
Proof. induction l; [reflexivity|]. simpl. now rewrite length_app,length_map,IHl. Qed.
Lemma ndmap {A B} (l:list A) (f:A->B) :
  (forall x y, In x l -> In y l -> f x = f y -> x=y) ->
  NoDup l -> NoDup (map f l).
Proof. intros H N. induction N; simpl; constructor.
  - intro T. apply in_map_iff in T as [y [e I]]. apply H0. rewrite (H x y); simpl; auto.
  - apply IHN. intros. apply H; simpl; auto.
Qed.
Lemma ndprod {A B} (l:list A) (r:list B) :
  NoDup l -> NoDup r -> NoDup (list_prod l r).
Proof. intros H G. induction H; [constructor|]. simpl. apply NoDup_app; repeat split; auto.
  - apply ndmap; [intros;congruence|auto].
  - intros [u v] h k. apply in_map_iff in h as [w [e _]].
    inversion e; subst. apply in_prod_iff in k. tauto.
Qed.
Definition bit (n:nat) := if n =? 0 then 1 else 0.
Definition hit {A} (fs:list (A->nat)) x := forallb (fun f=> f x =? 0) fs.
Lemma hit_spec {A} (fs:list (A->nat)) x :
  hit fs x = true <-> forall f, In f fs -> f x = 0.
Proof. unfold hit. rewrite forallb_forall. setoid_rewrite Nat.eqb_eq. tauto. Qed.
Definition kernel {A} (l:list A) fs := filter (hit fs) l.
Lemma weight {A} (l:list A) fs (f:A->nat) :
  length (kernel l (f::fs)) = sum (kernel l fs) (fun x=>bit(f x)).
Proof.
  unfold kernel,sum,bit,hit. induction l; simpl; auto.
  destruct (f a =? 0) eqn:ha, (forallb (fun g=>g a =? 0) fs) eqn:h; simpl; try rewrite h; simpl;
    try rewrite ha; try congruence.
all: simpl in IHl |- *; lia.
Qed.
Definition digits q := seq 0 q.
Definition prime q := 1 < q /\ forall x, 0 < x < q ->
  Permutation (map (fun a=>a*x mod q) (digits q)) (digits q).
Lemma di q x : In x (digits q) <-> x < q.
Proof. unfold digits. rewrite in_seq. lia. Qed.
Lemma dl q : length (digits q) = q.
Proof. apply length_seq. Qed.
Lemma bsum q : 0 < q -> sum (digits q) bit = 1.
Proof.
 destruct q; [lia|]. intros. change (1 + sum (seq 1 q) bit = 1).
 rewrite (se _ bit (fun _=>0)),sc; [lia|].
 intros x h. apply in_seq in h. unfold bit. destruct x; [lia|auto].
Qed.
Section F.
Variable q:nat.
Hypothesis pq:prime q.
Let pos : 0<q := Nat.lt_trans _ 1 _ Nat.lt_0_1 (proj1 pq).
Local Notation "a +' b" := ((a+b) mod q) (at level 50).
Lemma rot t : Permutation (map (fun x=>x +' t) (digits q)) (digits q).
Proof.
 apply NoDup_Permutation_bis.
 - apply ndmap; [|apply seq_NoDup]. intros x y a b e. apply di in a,b.
   apply (f_equal (fun z=>(z+(q-t mod q)) mod q)) in e.
   cbn beta in e. rewrite !Nat.add_mod_idemp_l in e by lia.
   assert (H: forall u, u<q -> (u+t+(q-t mod q)) mod q=u).
   { intros u h. replace (u+t+(q-t mod q)) with (u+(t/q+1)*q)
      by (pose proof (Nat.div_mod t q ltac:(lia)); pose proof (Nat.mod_upper_bound t q ltac:(lia));nia).
     rewrite Nat.mod_add by lia. apply Nat.mod_small. auto. }
   now rewrite H,H in e by auto.
 - rewrite length_map. auto.
 - intros y h. apply in_map_iff in h as [x [<- _]]. apply di,Nat.mod_upper_bound. lia.
Qed.
Lemma shiftone t : sum (digits q) (fun x=>bit (x +' t))=1.
Proof. rewrite <- sm, (sp bit (rot t)), bsum; auto. Qed.
End F.
Definition cyclic q (x y:nat) := (x+y) mod q.
Record Laws (q:nat) (op:nat->nat->nat) : Prop := {
 cardinal : 1<q;
 zeroL : forall x, x<q -> op 0 x=x;
 zeroR : forall x, x<q -> op x 0=x;
 exchange : forall x y z, op x (op y z)=op y (op x z);
 translation : forall t, Permutation (map (fun x=>op x t) (digits q)) (digits q)
}.
Lemma modular q (p:prime q) : Laws q (cyclic q).
Proof.
 constructor;unfold cyclic.
 - exact (proj1 p).
 - intros;apply Nat.mod_small;auto.
 - intros;rewrite Nat.add_0_r,Nat.mod_small;auto.
 - intros;rewrite !Nat.add_mod_idemp_r by (pose proof (proj1 p);lia). f_equal;lia.
 - apply rot;auto.
Qed.
Section General.
Variable q:nat.
Variable op:nat->nat->nat.
Hypothesis laws:Laws q op.
Let pos : 0<q := Nat.lt_trans _ 1 _ Nat.lt_0_1 (cardinal laws).
Local Infix "+'" := op (at level 50).
Context {A:Type} (o:A) (add:A->A->A) (E:list A).
Definition plane (l:list A) := NoDup l /\ In o l /\ incl l E /\
  forall x, In x l -> Permutation (map (add x) l) l.
Definition lin (f:A->nat) := f o=0 /\ (forall x, In x E -> f x < q) /\
  forall x y, In x E -> In y E -> f (add x y)= f x +' f y.
Variable pool:list (A->nat).
Definition random := pool <> [] /\ (forall f, In f pool -> lin f) /\
  forall x, In x E -> x<>o -> forall t,
    q * sum pool (fun f=>bit (f x +' t)) = length pool.
Definition inc (fs:list (A->nat)) l f :=
  exists x, In x (kernel l fs) /\ f x <> 0.
Definition bad fs l (f:A->nat) :=
  if forallb (fun x=> f x =? 0) (kernel l fs) then 1 else 0.
Lemma bad0 fs l f : bad fs l f = 0 <-> inc fs l f.
Proof.
 unfold bad,inc. destruct (forallb _ _) eqn:h.
 - rewrite forallb_forall in h. split; [lia|]. intros [x [u v]].
   specialize (h x u). apply Nat.eqb_eq in h. contradiction.
 - split; auto. intros _. destruct (existsb (fun x=>negb (f x =? 0)) (kernel l fs)) eqn:e.
   + apply existsb_exists in e as [x [a b]]. exists x. rewrite Bool.negb_true_iff,Nat.eqb_neq in b. auto.
   + exfalso. apply Bool.not_true_iff_false in h. apply h,forallb_forall.
     intros x u. destruct (f x =? 0) eqn:g; auto.
     apply Bool.not_true_iff_false in e. exfalso. apply e,existsb_exists. exists x. rewrite g. auto.
Qed.
Lemma closed l x y : plane l -> In x l -> In y l -> In (add x y) l.
Proof. intros [_ [_ [_ T]]] a b. eapply Permutation_in; [apply T;exact a|]. apply in_map;auto. Qed.
Lemma kplane fs l : plane l -> incl fs pool -> random -> plane (kernel l fs).
Proof.
 intros [N [Z [U T]]] I [_ [L _]]. unfold kernel. repeat split.
 - apply NoDup_filter; auto.
 - apply filter_In. split; auto. apply hit_spec. intros f i. exact (proj1 (L _ (I _ i))).
 - intros x h. apply filter_In in h. apply U. tauto.
 - intros x h. apply filter_In in h as [a b]. rewrite hit_spec in b.
   apply NoDup_Permutation_bis.
   + apply ndmap.
     * intros y z hy hz. apply filter_In in hy,hz.
       pose proof (Permutation_NoDup (Permutation_sym (T x a)) N) as G.
       revert G. clear -hy hz. generalize (add x) as g. intros g G.
       destruct hy as [hy _],hz as [hz _].
       revert hy hz G. induction l; simpl; [tauto|].
       intros [<-|u] [e|v] H W; inversion H; subst; auto.
       -- exfalso. apply H2. rewrite W. apply in_map;auto.
       -- exfalso. apply H2. rewrite <-W. apply in_map;auto.
     * apply NoDup_filter;auto.
   + rewrite length_map. auto.
   + intros y hy. apply in_map_iff in hy as [z [<- hz]]. apply filter_In in hz as [c d].
     apply filter_In. split.
     * exact (Permutation_in _ (T x a) (in_map (add x) l z c)).
     * rewrite hit_spec in d. apply hit_spec. intros f i.
       rewrite (proj2 (proj2 (L _ (I _ i))) _ _ (U _ a) (U _ c)), b,d by auto.
       apply (zeroL laws). auto.
Qed.
Variable lines:list (list A).
Definition scalable l := forall fs, incl fs pool -> forall f, In f pool ->
 inc fs l f -> forall t, t<q -> exists y, In y (kernel l fs) /\ f y=t.
Hypothesis Scale : forall l, In l (E::lines) -> plane l -> scalable l.
Lemma row fs l f : scalable l -> incl fs pool -> In f pool -> plane (kernel l fs) -> lin f ->
 q * length (kernel l (f::fs)) =
 length (kernel l fs) + (q-1) * length (kernel l fs) * bad fs l f.
Proof.
 intros S I i H F. rewrite weight. destruct (Nat.eq_dec (bad fs l f) 0) as [b|b].
 - rewrite b, Nat.mul_0_r,Nat.add_0_r. apply bad0 in b.
   pose proof (S _ I _ i b) as G. destruct H as [N [Z [U T]]].
   destruct F as [_ [_ L]].
   rewrite <- (dl q) at 1. rewrite <- sc.
   transitivity (sum (digits q) (fun t=>sum (kernel l fs) (fun x=>bit(t +' f x)))).
   + apply se. intros t ht. apply di in ht. destruct (G _ ht) as [y [hy e]].
     rewrite <- (sp _ (T _ hy)),sm. apply se. intros x hx.
     now rewrite L, e by auto.
   + rewrite swap.
     transitivity (sum (kernel l fs) (fun _=>1)).
     * apply se. intros x _.
       rewrite <-sm, (sp bit (translation laws (f x))), bsum;auto.
     * rewrite sc. lia.
 - unfold bad in *. destruct (forallb _ _) eqn:e; [|lia].
   rewrite forallb_forall in e.
   rewrite (se _ _ (fun _=>1)),sc; [nia|].
   intros x hx. unfold bit. now rewrite e by auto.
Qed.
Lemma count fs l : In l (E::lines) -> plane l -> incl fs pool -> random ->
  length (kernel l fs) * sum pool (bad fs l) <= length pool.
Proof.
 intros D H I R. pose proof (kplane H I R) as K.
 destruct R as [_ [L C]]. pose proof K as [N [Z [U T]]].
 set (M:=kernel l fs) in *.
 assert (h:q * sum pool (fun f=>length (kernel l (f::fs))) =
    length pool * length M + (q-1) * length M * sum pool (bad fs l)).
 { rewrite <-sl. rewrite (se _ _ (fun f=>length M + (q-1)*length M*bad fs l f)),sa,sc,sl;auto.
   intros. apply row;auto. }
 rewrite (se pool _ (fun f=>sum M (fun x=>bit (f x)))) in h by (intros; apply weight). rewrite swap,<-sl in h.
 apply in_split in Z as [a [b e]]. rewrite e,sapp in h.
 assert (V:forall l', incl l' M -> ~In o l' ->
    sum l' (fun x=>q*sum pool (fun f=>bit (f x))) = length l' * length pool).
 { intros l' i n. rewrite <-sc. apply se. intros x hx.
   rewrite <- C with (x:=x) (t:=0) at 1 by (auto;congruence).
   f_equal. apply se. intros f hf. rewrite (zeroR laws);auto.
   apply (proj1 (proj2 (L _ hf))),U,i;auto. }
 rewrite e in N. apply NoDup_remove_2 in N. rewrite in_app_iff in N.
 assert (A1:incl a M) by (rewrite e;apply incl_appl;auto;apply incl_refl).
 assert (B1:incl b M) by (rewrite e;apply incl_appr;apply incl_tl;apply incl_refl).
 rewrite (V a A1) in h by tauto.
 change (length a * length pool + (q*sum pool (fun f=>bit (f o)) +
   sum b (fun x=>q*sum pool (fun f=>bit (f x)))) = length pool * length (a++o::b) + (q-1)*length (a++o::b)*sum pool (bad fs l)) in h.
 rewrite (V b B1) in h by tauto. rewrite (se pool (fun f=>bit (f o)) (fun _=>1)),sc,length_app in h by (intros f i;rewrite (proj1 (L _ i));auto).
 simpl length in h. rewrite e,length_app. simpl length.
 pose proof (cardinal laws). apply Nat.mul_le_mono_pos_l with (p:=q-1); [lia|]. nia.
Qed.
Hypothesis R:random.
Lemma ksize fs l : In l (E::lines) -> plane l -> incl fs pool ->
  length l <= q^length fs * length (kernel l fs).
Proof.
 intros D H. induction fs as [|f fs IH];intro I.
 - unfold kernel. rewrite filter_true by reflexivity. simpl. lia.
 - apply incl_cons_inv in I as [i j]. specialize (IH j).
   pose proof (row (Scale D H) j i (kplane H j R) (proj1 (proj2 R) _ i)) as e.
   simpl length. rewrite Nat.pow_succ_r'. eapply Nat.le_trans;[exact IH|]. rewrite (Nat.mul_comm q), <-Nat.mul_assoc. apply Nat.mul_le_mono_l. rewrite e;apply Nat.le_add_r.
Qed.
Fixpoint words (fs:list (A->nat)) k :=
 match k with 0=>[[]] | S j=>[] :: map (fun p=>fst p :: snd p) (list_prod fs (words fs j)) end.
Lemma cover fs k gs : In gs (words fs k) <-> incl gs fs /\ length gs<=k.
Proof.
 revert gs. induction k; intros [|g gs]; simpl; try (split;intros;[split;[apply incl_nil_l|lia]|auto];fail).
 - split; [intros [e|e];[discriminate|contradiction]|intros;lia].
 - rewrite in_map_iff. split.
   + intros [e|[[a b] [e i]]];[discriminate|]. simpl in e. inversion e;subst.
     rewrite in_prod_iff,IHk in i. split; [apply incl_cons;tauto|lia].
   + intros [i h]. apply incl_cons_inv in i. right. exists (g,gs).
     rewrite in_prod_iff,IHk. simpl. split;auto. split;[tauto|]. split;[tauto|lia].
Qed.
Lemma wsize fs k : length (words fs k) <= (1+length fs)^k.
Proof.
 induction k; [simpl;auto|]. simpl length. rewrite length_map,plen,Nat.pow_succ_r'.
 pose proof (Nat.pow_nonzero (1+length fs) k ltac:(lia)). nia.
Qed.

Variable P n m:nat.
Hypothesis Whole: plane E.
Hypothesis Size:length E=q^n.
Hypothesis Valid:forall l, In l lines -> plane l /\ q^m<=length l.
Hypothesis Bound:2*(length lines * (1+n)^P * q^P)<q^m.
Definition charge gs l f := if length gs <? P then bad gs l f else 0.
Definition cost fs f := bad fs E f +
 sum lines (fun l=>sum (words fs P) (fun gs=>charge gs l f)).
Lemma pick fs : incl fs pool -> length fs<n ->
 exists f, In f pool /\ cost fs f = 0.
Proof.
 intros I J.
 assert (G:q * sum pool (bad fs E)<=length pool).
 { eapply Nat.le_trans;[|apply (count (or_introl eq_refl) Whole I R)]. apply Nat.mul_le_mono_r.
   pose proof (ksize (or_introl eq_refl) Whole I) as K. rewrite Size in K.
   apply Nat.mul_le_mono_pos_l with (p:=q^length fs);[apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia|].
   rewrite Nat.mul_comm, <-Nat.pow_succ_r'. eapply Nat.le_trans;[|exact K].
   apply Nat.pow_le_mono_r;lia. }
 assert (H:q^m * sum pool (fun f=>sum lines (fun l=>sum (words fs P) (fun gs=>bad gs l f))) <=
           length lines * (1+n)^P * q^P * length pool).
 { rewrite swap,<-sl.
   replace (length lines * (1+n)^P * q^P * length pool)
     with (length lines * ((1+n)^P * (q^P * length pool))) by ring.
   rewrite <-sc. apply sle. intros l i. destruct (Valid _ i) as [L U].
   rewrite swap,<-sl.
   eapply Nat.le_trans;[|apply Nat.mul_le_mono_r; eapply Nat.le_trans;
     [apply (wsize fs P)|apply Nat.pow_le_mono_l;lia]].
   rewrite <-sc. apply sle. intros gs j. apply cover in j as [c d].
   assert (B:incl gs pool) by (eapply incl_tran;eauto).
   pose proof (ksize (or_intror i) L B) as K. pose proof (count (or_intror i) L B R) as T.
   eapply Nat.le_trans;[apply Nat.mul_le_mono_r; exact (Nat.le_trans _ _ _ U K)|].
   rewrite <-Nat.mul_assoc. apply Nat.mul_le_mono;auto. apply Nat.pow_le_mono_r;lia. }
 assert (M:sum pool (cost fs)<length pool).
 { unfold cost. rewrite sa.
   eapply Nat.le_lt_trans with (m:=sum pool (bad fs E) +
     sum pool (fun f=>sum lines (fun l=>sum (words fs P) (fun gs=>bad gs l f)))).
   { apply Nat.add_le_mono_l. apply sle;intros. apply sle;intros. apply sle;intros.
     unfold charge. destruct (_ <? _);lia. }
   pose proof Bound as V. pose proof (cardinal laws).
   assert (W:0<length pool) by (destruct R as [r _];destruct pool; simpl;[contradiction|lia]).
   apply Nat.mul_lt_mono_pos_l with (p:=2*q^m); [nia|].
   assert (Y: q^m*(2*sum pool (bad fs E))<=q^m*length pool) by (apply Nat.mul_le_mono_l;nia).
   assert (T:2*(length lines * (1+n)^P * q^P)*length pool<q^m*length pool) by (apply Nat.mul_lt_mono_pos_r;auto). nia. }
 clear -M. induction pool as [|f fs' IH]; [inversion M|].
 change (cost fs f+sum fs' (cost fs)<S(length fs')) in M.
 destruct (Nat.eq_dec (cost fs f) 0); [exists f;simpl;auto|].
 destruct (IH ltac:(lia)) as [g [a b]]. exists g;simpl;auto.
Qed.
Lemma zeroed {B} (l:list B) (f:B->nat) x : In x l -> sum l f = 0 -> f x = 0.
Proof. clear Bound Size. unfold sum. induction l; simpl; [tauto|]. intros [<-|i] e; [lia|apply IHl;auto;lia]. Qed.
Lemma trim (f:A->nat) fs gs : incl gs (f::fs) ->
 incl gs fs \/ exists us, incl us fs /\ length us<length gs /\ incl gs (f::us).
Proof. clear Bound Size.
 induction gs;intro H;[left;apply incl_nil_l|].
 apply incl_cons_inv in H as [[e|i] j]; destruct (IHgs j) as [k|[us [u [v w]]]].
 - subst. right. exists gs. split;auto. split;[simpl;lia|apply incl_refl].
 - subst. right. exists us. split;auto. split;[simpl;lia|apply incl_cons;simpl;auto].
 - left;apply incl_cons;auto.
 - right. exists (a::us). split;[apply incl_cons;auto|]. split;[simpl;lia|].
   intros b [<-|b1]. simpl;auto. destruct (w _ b1);simpl;auto.
Qed.
Definition rich (fs:list (A->nat)) l := forall z, In z E -> exists y, In y l /\
  forall f, In f fs -> f y = f z.
Fixpoint code (fs:list (A->nat)) (x:A) :=
 match fs with []=>0 | f::gs=>f x+q*code gs x end.
Definition full fs := forall t, t<q^length fs -> exists x, In x E /\ code fs x=t.
Lemma extend fs l f y t : In l (E::lines) -> In f pool -> plane l -> incl fs pool -> lin f -> inc fs l f ->
 In y l -> t<q -> exists x, In x l /\ f x=t /\ forall g, In g fs -> g x=g y.
Proof.
 intros D0 i H I F B Y T. pose proof (kplane H I R) as K.
 apply di in T. apply (Permutation_in _ (Permutation_sym (translation laws (f y)))) in T.
 apply in_map_iff in T as [u [<- U]]. apply di in U.
 destruct (Scale D0 H I i B U) as [z [Z W]]. apply filter_In in Z as [V J].
 rewrite hit_spec in J. exists (add z y).
 split;[eapply closed;eauto|].
 destruct H as [_ [_ [D _]]]. split.
 - now rewrite (proj2 (proj2 F)),W by auto.
 - intros g G. destruct (proj1 (proj2 R) _ (I _ G)) as [_ [b c]].
   rewrite c,J by auto. apply (zeroL laws),b,D;auto.
Qed.
Lemma code_eq fs x y : (forall g, In g fs -> g x=g y) -> code fs x=code fs y.
Proof. induction fs;simpl;intros;auto. rewrite IHfs,H;auto. Qed.
Definition Good fs := incl fs pool /\ full fs /\
  forall l, In l lines -> forall gs, incl gs fs -> length gs<=P -> rich gs l.
Fixpoint build k : list (A->nat) :=
 match k with 0=>[] | S j=> let fs:=build j in
 match find (fun f=>cost fs f =? 0) pool with Some f=>f::fs |None=>fs end end.
Theorem buildGood k : Good (build k).
Proof.
 clear Bound Size.
 induction k.
 - split;[apply incl_nil_l|]. split.
   + intros t h. exists o. split;[exact (proj1 (proj2 Whole))|simpl in h |- *;lia].
   + intros l h gs i _ z _. exists o. split;[exact (proj1 (proj2 (proj1 (Valid _ h))))|].
     intros g G. contradiction (i _ G).
 - simpl build. destruct (find _ pool) as [f|] eqn:T;[|exact IHk].
   destruct IHk as [i [a b]].
   apply find_some in T as [F H]. apply Nat.eqb_eq in H.
   pose proof (proj1 (proj2 R) _ F) as L. unfold cost in H.
   split;[apply incl_cons;auto|]. split.
   + intros t h. simpl length in h. rewrite Nat.pow_succ_r' in h.
     destruct (a (t/q) ltac:(apply Nat.div_lt_upper_bound;nia)) as [y [Y E1]].
     destruct (extend y (or_introl eq_refl) F Whole i L (proj1 (bad0 (build k) E f) ltac:(lia)) Y
       (Nat.mod_upper_bound t q ltac:(lia))) as [x [X [V W]]].
     exists x. split;auto. simpl. rewrite V,(code_eq _ W), E1. pose proof (Nat.div_mod t q ltac:(lia)). lia.
   + intros l h gs g d z Z. destruct (trim g) as [old|[us [u [v w]]]];[exact (b l h gs old d z Z)|].
     destruct (b l h us u ltac:(lia) _ Z) as [y [Y A1]].
     assert (I:incl us pool) by (eapply incl_tran;eauto).
     assert (B:inc us l f).
     { apply bad0. replace (bad us l f) with (charge us l f) by (unfold charge;rewrite (proj2 (Nat.ltb_lt (length us) P) ltac:(lia));auto).
       eapply (zeroed _ (fun gs=>charge gs l f)); [apply (proj2 (cover (build k) P us));split;[exact u|lia]|].
       eapply (zeroed _ (fun l=>sum (words (build k) P) (fun gs=>charge gs l f)));[exact h|]. lia. }
     destruct (extend y (or_intror h) F (proj1 (Valid _ h)) I L B Y (proj1 (proj2 L) _ Z))
       as [x [X [U W]]]. exists x. split;auto. intros r r1. destruct (w _ r1) as [<-|r2];auto.
     rewrite W,A1;auto.
Qed.
Theorem sufficient k : k<=n -> length (build k)=k /\ Good (build k).
Proof.
 intro J. split;[|apply buildGood]. induction k;auto.
 specialize (IHk ltac:(lia)). simpl build. destruct (find _ pool) as [f|] eqn:T.
 - simpl;lia.
 - destruct (pick (proj1 (buildGood k)) ltac:(lia)) as [g [h u]].
   pose proof (find_none _ _ T _ h) as V. cbn beta in V. rewrite u in V. discriminate.
Qed.
Definition Fair (C:A->nat) l := forall a, In a E -> forall k, k<=P ->
  length E * sum l (fun x=> C (add a x)^k) = length l * sum E (fun x=>C x^k).
Hypothesis Com:forall x y, In x E -> In y E -> add x y=add y x.
Lemma slide fs l a b k : Good fs -> In l lines -> In a E -> In b E ->
 forall gs, incl gs fs -> length gs+k<=P ->
 forall g:A->nat, (forall x y, (forall f, In f gs -> f x=f y) -> g x=g y) ->
 sum l (fun x=>g (add a x)*code fs (add a x)^k) =
 sum l (fun x=>g (add b x)*code fs (add b x)^k).
Proof.
 clear Bound Size Scale. intros [I [_ G]] D U V. pose proof (proj1 (Valid _ D)) as L.
 pose proof L as [_ [_ [B T]]]. induction k;intros gs J K g F.
 - destruct (G l D gs J ltac:(lia) _ V) as [y [Y W]].
   destruct (G l D gs J ltac:(lia) _ U) as [z [Z X]].
   rewrite <- (sp (fun x=>g (add a x)*_) (T _ Y)),
     <- (sp (fun x=>g (add b x)*_) (T _ Z)),!sm.
   apply se. intros x h. simpl. rewrite !Nat.mul_1_r. apply F. intros f i.
   destruct (proj1 (proj2 R) _ (I _ (J _ i))) as [_ [_ M]].
   rewrite !M by (auto;apply B;eapply closed;eauto).
   rewrite W,X by auto. apply (exchange laws).
 - assert (H:forall hs, incl hs fs ->
   sum l (fun x=>g (add a x)* (code hs (add a x)*code fs (add a x)^k)) =
   sum l (fun x=>g (add b x)* (code hs (add b x)*code fs (add b x)^k))).
   { induction hs as [|f hs A1];intro Q.
     - transitivity (sum l (fun _=>0)); [|symmetry];apply se;intros;simpl code;ring.
     - apply incl_cons_inv in Q as [i j].
       assert (e:forall t, sum l (fun x=>g (add t x)*(code (f::hs) (add t x)*code fs (add t x)^k)) =
          sum l (fun x=>g (add t x)*f (add t x)*code fs (add t x)^k) +
          q*sum l (fun x=>g (add t x)*(code hs (add t x)*code fs (add t x)^k))).
       { intro t. rewrite <-sl,<-sa. apply se. intros. simpl code. ring. }
       rewrite !e,A1 by auto. f_equal. apply IHk with (gs:=f::gs) (g:=fun x=>g x*f x).
       + apply incl_cons;auto.
       + simpl;lia.
       + intros x y h. rewrite (h f) by (simpl;auto). rewrite (F x y) by (intros;apply h;simpl;auto). auto. }
   apply H,incl_refl.
Qed.
Theorem fromGood fs : length fs=n -> Good fs ->
  Permutation (map (code fs) E) (digits (length E)) /\
  forall l, In l lines -> Fair (code fs) l.
Proof.
 clear Bound Scale. intros N H. split.
 - symmetry. apply NoDup_Permutation_bis;[apply seq_NoDup|rewrite length_map,dl;auto|].
   intros t i. apply di in i. rewrite Size,<-N in i.
   destruct (proj1 (proj2 H) _ i) as [x [X e]]. apply in_map_iff. eauto.
 - intros l D a U k K. rewrite <-sc.
   transitivity (sum E (fun b=>sum l (fun x=>code fs (add b x)^k))).
   + apply se. intros b V.
     pose proof (@slide fs l a b k H D U V [] (incl_nil_l _) K (fun _=>1) ltac:(auto)) as e.
     simpl in e. rewrite !sa in e. lia.
   + rewrite swap,<-sc. apply se. intros x h.
     pose proof (proj1 (proj2 (proj2 (proj1 (Valid _ D)))) _ h) as X.
     rewrite <- (sp (fun y=>code fs y^k) (proj2 (proj2 (proj2 Whole)) _ X)),sm.
     apply se. intros b v. rewrite Com by auto. auto.
Qed.
Definition Magic := exists C, Permutation (map C E) (digits (length E)) /\
  forall l, In l lines -> Fair C l.
Theorem solved : Magic.
Proof. destruct (sufficient (le_n n)) as [e h]. exists (code (build n)). apply fromGood;auto. Qed.
End General.
Lemma onto q (pq:prime q) {A:Type} (o:A) add E l f :
 plane o add E l -> lin q (cyclic q) o add E f -> (exists x, In x l /\ f x<>0) ->
 forall t, t<q -> exists y, In y l /\ f y=t.
Proof.
 pose proof (proj1 pq) as pos. intros H [Z [B L]] [x [a b]] t c.
 unfold cyclic in L. destruct H as [N [O [U T]]].
 assert (G:forall n, exists y, In y l /\ f y=n*f x mod q).
 { induction n.
   - exists o. split;auto. rewrite Z. symmetry. apply Nat.mod_small;lia.
   - destruct IHn as [y [Y e]]. exists (add x y). split.
     + exact (Permutation_in _ (T _ a) (in_map _ _ _ Y)).
     + rewrite L, e,Nat.add_mod_idemp_r by (auto;try lia). reflexivity. }
 pose proof (B _ (U _ a)).
 pose proof (proj2 pq (f x) ltac:(lia)) as P.
 apply di in c. apply (Permutation_in _ (Permutation_sym P)) in c.
 apply in_map_iff in c as [n [<- _]]. apply G.
Qed.

Lemma primeScale q (pq:prime q) {A:Type} (o:A) add E pool
 (R:random q (cyclic q) o add E pool) l :
 plane o add E l -> scalable q pool l.
Proof.
 intros H fs I f i B.
 eapply onto;[exact pq|eapply kplane;[apply modular;exact pq|exact H|exact I|exact R]|exact (proj1 (proj2 R) f i)|exact B].
Qed.

Theorem scalarScale q {A:Type} (pool:list (A->nat)) l
  (mul:nat->nat->nat) (scale:nat->A->A)
  (z:forall a,a<q -> mul a 0=0)
  (units:forall x,0<x<q -> Permutation (map (fun a=>mul a x) (digits q)) (digits q))
  (cl:forall a x,a<q -> In x l -> In (scale a x) l)
  (linear:forall f,In f pool -> forall x,In x l -> f x<q /\
    forall a,a<q -> f (scale a x)=mul a (f x)) : scalable q pool l.
Proof.
 intros fs I f i [x [h e]] t T. apply filter_In in h as [u v]. rewrite hit_spec in v.
 destruct (linear f i x u) as [a b].
 apply di in T. apply (Permutation_in _ (Permutation_sym (units (f x) ltac:(lia)))) in T.
 apply in_map_iff in T as [r [<- w]]. apply di in w. exists (scale r x). split;auto.
 apply filter_In. split;auto. apply hit_spec. intros g G.
 rewrite (proj2 (linear _ (I _ G) _ u)),v,z;auto.
Qed.
Theorem uniformByShift q op (laws:Laws q op) {A:Type} o add (E:list A) pool
 (ne:pool<>[]) (linear:forall f,In f pool -> lin q op o add E f)
 (shift:forall x, In x E -> x<>o -> forall a, a<q ->
   exists h,Permutation (map h pool) pool /\ forall f, In f pool -> (h f) x=op a (f x))
 (assoc:forall a b c,op (op a b) c=op a (op b c)) :
 random q op o add E pool.
Proof.
 split;auto. split;auto. intros x i e t.
 rewrite <- (dl q) at 1. rewrite <-sc.
 transitivity (sum (digits q) (fun a=>sum pool (fun f=>bit (op a (op (f x) t))))).
 - apply se. intros a A1. apply di in A1. destruct (shift _ i e _ A1) as [h [U V]].
   rewrite <-(sp _ U),sm. apply se. intros f F. rewrite V,assoc;auto.
 - rewrite swap. transitivity (sum pool (fun _=>1)).
   + apply se. intros f _. rewrite <-sm,(sp bit (translation laws _)),bsum;[auto|pose proof (cardinal laws);lia].
   + rewrite sc. lia.
Qed.
Section Growth.
Variable q:nat.
Hypothesis hp:1<q.
Lemma grow r : S r<=q^r.
Proof. induction r;[simpl;auto|].  rewrite Nat.pow_succ_r'. nia. Qed.
Lemma threshold P c b : exists t, forall d, t<=d -> forall n,
 n<=b*d -> 2*(c*(1+n)^P*q^P)<q^d.
Proof.
 set (a:=1+b*(P+1)). set (k:=2*(c*a^P*q^P)).
 exists (k*(P+1)). intros d H n J. assert (pos:0<q) by lia.
 set (r:=d/(P+1)). assert (u:k<=r) by (apply Nat.div_le_lower_bound;nia).
 pose proof (Nat.div_mod d (P+1) ltac:(lia)) as e.
 pose proof (Nat.mod_upper_bound d (P+1) ltac:(lia)) as v. fold r in e.
 assert (w:1+n<=a*q^r).
 { eapply Nat.le_trans;[|apply Nat.mul_le_mono_l;apply grow]. unfold a. nia. }
 eapply Nat.le_lt_trans with (m:=2*(c*(a*q^r)^P*q^P)).
 - repeat apply Nat.mul_le_mono;auto. apply Nat.pow_le_mono_l;auto.
 - rewrite Nat.pow_mul_l. replace (2*(c*(a^P*(q^r)^P)*q^P)) with (k*(q^r)^P) by (unfold k;ring).
   eapply Nat.lt_le_trans with (m:=q^r*(q^r)^P).
   + apply Nat.mul_lt_mono_pos_r.
     * apply Nat.neq_0_lt_0,Nat.pow_nonzero,Nat.pow_nonzero;lia.
     * pose proof (grow r);lia.
   + rewrite <-Nat.pow_mul_r,<-Nat.pow_add_r. apply Nat.pow_le_mono_r;nia.
Qed.
End Growth.
Theorem fieldPowers q op (h:Laws q op) P c b :
 exists t,forall d,t<=d -> forall n,n<=b*d ->
 forall (A:Type) (o:A) add E pool lines, length lines<=c ->
 (forall l,In l (E::lines) -> plane o add E l -> scalable q pool l) ->
 random q op o add E pool -> plane o add E E -> length E=q^n ->
 (forall l,In l lines -> plane o add E l /\ q^d<=length l) ->
 (forall x y,In x E -> In y E -> add x y=add y x) -> Magic add E lines P.
Proof.
 destruct (threshold (cardinal h) P c b) as [t L]. exists t.
 intros d D n N A o add E pool lines C S R H V G W.
 eapply (@solved q op h A o add E pool lines S R P n d);auto.
 eapply Nat.le_lt_trans;[|exact (L d D n N)]. repeat apply Nat.mul_le_mono;auto.
Qed.
Record Space := mk {
 carrier :> Type; zero : carrier; plus : carrier->carrier->carrier;
 neg : carrier->carrier; pts:list carrier; rows:list (carrier->nat) }.
Arguments mk _ _ _ _ _ _ : clear implicits.
Definition OK q (X:Space) n :=
 (forall x:X, x=zero X \/ x<>zero X) /\
 length (pts X)=q^n /\ plane (zero X) (plus X) (pts X) (pts X) /\
 random q (cyclic q) (zero X) (plus X) (pts X) (rows X) /\
 (forall x y, In x (pts X) -> In y (pts X) -> plus X x y=plus X y x) /\
 plus X (zero X) (zero X)=zero X /\ neg X (zero X)=zero X /\
 (forall x, In x (pts X) -> In (neg X x) (pts X)) /\
 (forall x y, In x (pts X) -> In y (pts X) ->
   neg X (plus X x y)=plus X (neg X x) (neg X y)) /\
 (forall x y, In x (pts X) -> In y (pts X) -> neg X x=neg X y -> x=y).
Lemma ndi {A B} (l:list A) (f:A->B) :
  NoDup (map f l) -> forall x y, In x l -> In y l -> f x=f y -> x=y.
Proof.
 induction l;simpl;[tauto|]. intros H x y [<-|i] [e|j] E; inversion H;subst;auto.
 - exfalso. apply H2. rewrite E. apply in_map;auto.
 - exfalso. apply H2. rewrite <-E. apply in_map;auto.
Qed.
Lemma perm_of {A} (l:list A) (f:A->A) :
 NoDup l -> (forall x, In x l -> In (f x) l) ->
 (forall x y, In x l -> In y l -> f x=f y -> x=y) -> Permutation (map f l) l.
Proof.
 intros N C I. apply NoDup_Permutation_bis; [apply ndmap;auto|rewrite length_map;auto|].
 intros x h. apply in_map_iff in h as [y [<- i]]. auto.
Qed.
Lemma cancel {A} (o:A) add E l x : plane o add E l -> In x l ->
 forall y z, In y l -> In z l -> add x y=add x z -> y=z.
Proof. intros [N [_ [_ T]]] i. apply ndi. exact (Permutation_NoDup (Permutation_sym (T _ i)) N). Qed.
Definition one := mk unit tt (fun _ _=>tt) (fun _=>tt) [tt] [fun _=>0].
Lemma trivial q : prime q -> OK q one 0.
Proof.
 intros [h _]. unfold OK,plane,random,lin,cyclic. simpl.
 repeat split;try constructor; simpl;auto;try lia;try congruence.
 all: intros;repeat match goal with H:_ \/ False |- _ =>destruct H as [H|[]];subst end;auto;try congruence.
 - destruct x;auto.
 - constructor.
 - destruct a;auto.
 - lia.
 - symmetry;apply Nat.mod_small;lia.
Qed.
Definition atom q := mk nat 0 (fun x y=>(x+y) mod q)
  (fun x=>x*(q-1) mod q) (digits q) (map (fun a x=>a*x mod q) (digits q)).
Section Product.
Variable q:nat.
Hypothesis p:prime q.
Let pos : 0<q := Nat.lt_trans _ 1 _ Nat.lt_0_1 (proj1 p).
Lemma scale c x y :
 c*((x+y) mod q) mod q = (c*x mod q + c*y mod q) mod q.
Proof. rewrite Nat.mul_mod_idemp_r, Nat.add_mod_idemp_l,Nat.add_mod_idemp_r,Nat.mul_add_distr_l by lia. auto. Qed.
Lemma atom_ok : OK q (atom q) 1.
Proof.
 assert (N:NoDup (digits q)) by apply seq_NoDup.
 pose proof (proj2 p (q-1) ltac:(pose proof (proj1 p);lia)) as V.
 unfold OK. cbn [atom pts plus zero neg rows]. split;[intro x;destruct (Nat.eq_dec x 0);auto|]. split;[rewrite dl; simpl;lia|].
 split.
 - split;auto. split;[apply di;auto|]. split;[apply incl_refl|].
   intros x _. eapply Permutation_trans;[|apply (rot p x)].
   enough (h: map (fun y=>(x+y) mod q) (digits q)=map (fun y=>(y+x) mod q) (digits q)) by (rewrite <-h;apply Permutation_refl). apply map_ext. intros. rewrite Nat.add_comm. auto.
 - split.
   + split;[intro e;apply (f_equal (@length _)) in e;rewrite length_map,dl in e;simpl in e;lia|].
     split.
     * intros f i. apply in_map_iff in i as [a [<- _]].
       split;[rewrite Nat.mul_0_r,Nat.mod_0_l;lia|].
       split;[intros;apply Nat.mod_upper_bound;lia|intros;apply scale].
     * intros x i h t. apply di in i. rewrite length_map,sm,dl.
       pose proof (proj2 p x ltac:(lia)) as T.
       rewrite <- (sm _ (fun a=>a*x mod q) (fun u=>bit ((u+t) mod q))).
       rewrite (sp _ T), (shiftone p). lia.
   + repeat split;intros;try rewrite Nat.mod_0_l by lia;auto.
     * now rewrite Nat.add_comm.
     * apply di,Nat.mod_upper_bound;lia.
     * rewrite (Nat.mul_comm _ (q-1)),scale,!(Nat.mul_comm (q-1)). reflexivity.
     * eapply ndi;[exact (Permutation_NoDup (Permutation_sym V) N)|eauto|eauto|auto].
Qed.
Definition tensor (X Y:Space) := mk (X*Y)%type (zero X,zero Y)
 (fun x y=>(plus X (fst x) (fst y),plus Y (snd x) (snd y)))
 (fun x=>(neg X (fst x),neg Y (snd x))) (list_prod (pts X) (pts Y))
 (map (fun p x=>(fst p (fst x) + snd p (snd x)) mod q) (list_prod (rows X) (rows Y))).
Lemma tensor_ok X Y n m : OK q X n -> OK q Y m -> OK q (tensor X Y) (n+m).
Proof.
intros [exx [a [b [[r [f g]] [c [d [e [h [i j]]]]]]]]]
        [eyy [A [B [[R [F G]] [C [D [E [H [I J]]]]]]]]].
 pose proof b as [N [Z [_ T]]]. pose proof B as [N' [Z' [_ T']]].
 unfold OK. cbn [tensor carrier pts zero plus neg rows].
 split;[intros [x y];destruct (exx x),(eyy y);[left|right|right|right];congruence|].
 split;[rewrite plen,a,A,Nat.pow_add_r;auto|].
 split.
 - split;[apply ndprod;auto|]. split;[apply in_prod;auto|]. split;[apply incl_refl|].
   intros [x y] u. apply in_prod_iff in u as [u v]. apply perm_of;[apply ndprod;auto| |].
   + intros [z w] l. apply in_prod_iff in l as [l k]. simpl. apply in_prod; eapply closed;eauto.
   + intros [s t] [z w] l k eq. rewrite in_prod_iff in l,k. simpl in eq. injection eq as ex ey.
     f_equal; [apply (cancel x b u)|apply (cancel y B v)];tauto.
 - split.
   + split.
     * intro eq. apply (f_equal (@length _)) in eq. rewrite length_map,plen in eq.
       destruct (rows X),(rows Y); simpl in *;congruence.
     * split.
       -- intros l u. apply in_map_iff in u as [[s t] [<- w]]. apply in_prod_iff in w as [w v].
          destruct (f _ w) as [sx [sv sz]],(F _ v) as [tx [tv tz]]. split.
          ++ simpl. rewrite sx,tx,Nat.mod_0_l by lia. auto.
          ++ split; [intros;apply Nat.mod_upper_bound;lia|].
             intros [x y] [z l] u k. rewrite in_prod_iff in u,k. simpl.
             rewrite sz,tz by tauto. unfold cyclic. rewrite !Nat.add_mod_idemp_l,!Nat.add_mod_idemp_r by lia.
             f_equal;ring.
       -- intros [x y] u v t. apply in_prod_iff in u as [u w].
          rewrite sm,length_map,sprod,plen. cbn [fst snd].
          assert (fx: (x=zero X \/ x<>zero X) -> q *
            sum (rows X) (fun s=>sum (rows Y) (fun r=>bit (((s x + r y) mod q+t) mod q))) =
            length (rows X)*length (rows Y)).
          { intros [->|xx].
            - rewrite <-sl,<-sc. apply se. intros s _.
              rewrite <- (G _ w ltac:(congruence) (s (zero X)+t)) at 1.
              f_equal. apply se. intros. unfold cyclic. rewrite Nat.add_mod_idemp_l by lia. f_equal. f_equal. lia.
            - rewrite swap,<-sl,(Nat.mul_comm (length (rows X))),<-sc. apply se. intros s _.
              rewrite <- (g _ u xx (s y+t)) at 1. f_equal. apply se. intros.
              unfold cyclic. rewrite Nat.add_mod_idemp_l by lia. f_equal;f_equal;lia. }
          apply fx.
          apply exx.
   + split.
     * intros [x y] [z w] l k. rewrite in_prod_iff in l,k. simpl. rewrite c,C by tauto. auto.
     * split; [simpl;now rewrite d,D|]. split;[simpl;now rewrite e,E|]. split.
       -- intros [x y] u. rewrite in_prod_iff in u. apply in_prod; simpl;auto; [apply h|apply H];tauto.
       -- split; intros [x y] [z w] l k; rewrite in_prod_iff in l,k; simpl.
          ++ rewrite i,I by tauto. auto.
          ++ intro eq. injection eq as eq1 eq2. f_equal; [apply j|apply J];tauto.
Qed.
Fixpoint power (X:Space) n := match n with
 |0=>one | S k=>tensor X (power X k) end.
Lemma power_ok X m n : OK q X m -> OK q (power X n) (n*m).
Proof. intro h. induction n; [apply trivial;auto|]. simpl. apply tensor_ok;auto. Qed.
Inductive sign := still | up | down.
Definition step (X:Space) s : X->X :=
  match s with still=>fun _=>zero X |up=>fun x=>x|down=>neg X end.
Fixpoint dirs (X:Space) n : list (bool * (X->power X n)) :=
 match n return list (bool * (X->power X n)) with
 | 0=>[(false,fun _=>tt)]
 | S k=>map (fun t=>
   (match fst t with still=>fst (snd t) | _=>true end,
    fun x=>(step X (fst t) x, snd (snd t) x)))
    (list_prod [still;up;down] (dirs X k))
 end.
Definition emb (X Y:Space) (f:X->Y) a :=
 f (zero X)=zero Y /\
 (forall x, In x (pts X) -> In (f x) (pts Y)) /\
 (forall x y, In x (pts X) -> In y (pts X) -> f (plus X x y)=plus Y (f x) (f y)) /\
 (a=true -> forall x y, In x (pts X) -> In y (pts X) -> f x=f y -> x=y).
Lemma dir_ok X n m : OK q X m -> forall a f, In (a,f) (dirs X n) -> @emb X (power X n) f a.
Proof.
 intros [_ [_ [[N [Z _]] [_ [_ [D [E [H [I J]]]]]]]]]. induction n;intros a f u.
 - simpl in u. destruct u as [e|[]]. inversion e;subst.
   repeat split;simpl;auto;discriminate.
 - cbn [dirs] in u. apply in_map_iff in u as [[s [b g]] [e h]].
   apply in_prod_iff in h as [_ h]. destruct (IHn _ _ h) as [z [t [r v]]].
   destruct s;inversion e;subst;unfold emb;cbn [power step tensor pts zero plus fst snd];
   repeat split;intros;try rewrite z;try rewrite D;try rewrite E;
   try rewrite r by auto;try rewrite I by auto;auto;try (apply in_prod;auto).
   + apply v;auto;congruence.
   + congruence.
   + apply J;auto;congruence.
Qed.
Lemma image_plane (X Y:Space) (f:X->Y) : plane (zero X) (plus X) (pts X) (pts X) ->
 @emb X Y f true -> plane (zero Y) (plus Y) (pts Y) (map f (pts X)).
Proof.
 intros [N [Z [_ T]]] [e [H [L J]]]. split;[apply ndmap;auto|].
 split;[rewrite <-e;apply in_map;auto|]. split.
 - intros y i. apply in_map_iff in i as [x [<- h]]. auto.
 - intros y i. apply in_map_iff in i as [x [<- h]].
   eapply Permutation_trans;[|exact (Permutation_map f (T x h))].
   rewrite !map_map. replace (map (fun z=>plus Y (f x) (f z)) (pts X)) with
    (map (fun z=>f (plus X x z)) (pts X)); [apply Permutation_refl|].
   apply map_ext_in;auto.
Qed.
Record Board := bd {base:Space; paths:list (list base)}.
Definition fits (B:Board) n d c := OK q (base B) n /\ length (paths B)<=c /\
 forall l, In l (paths B) -> plane (zero (base B)) (plus (base B)) (pts (base B)) l /\ q^d<=length l.
Definition cube D m := let X:=power (atom q) m in
 @bd (power X D) (map (fun t=>map (snd t) (pts X)) (filter fst (dirs X D))).
Lemma cubefit D m d : d<=m -> fits (cube D m) (D*m) d (3^D).
Proof.
 intro h. set (X:=power (atom q) m). assert (O:OK q X m).
 { unfold X. replace m with (m*1) at 2 by lia. apply power_ok,atom_ok. }
 unfold fits,cube. fold X. cbn [base paths]. split; [apply power_ok;auto|]. split.
 - rewrite length_map. eapply Nat.le_trans;[apply filter_length_le|].
   induction D; [auto|]. cbn [dirs]. rewrite length_map,plen. simpl. lia.
 - intros l i. apply in_map_iff in i as [[a f] [<- u]].
   apply filter_In in u as [u v]. simpl in v. subst a.
   pose proof O as [a [b [c z]]]. split.
   + apply image_plane;auto. eapply dir_ok;eauto.
   + rewrite length_map,b. apply Nat.pow_le_mono_r;lia.
Qed.
Definition join (A B:Board) :=
 @bd (tensor (base A) (base B))
 (map (map (fun x=>(x,zero (base B)))) (paths A) ++
  map (map (fun y=>(zero (base A),y))) (paths B)).
Lemma subimage (X Y:Space) l (f:X->Y) : plane (zero X) (plus X) (pts X) l ->
 @emb X Y f true -> plane (zero Y) (plus Y) (pts Y) (map f l).
Proof.
 intros [N [Z [U T]]] [e [H [L J]]]. split;[apply ndmap;auto|].
 split;[rewrite <-e;apply in_map;auto|]. split.
 - intros y i. apply in_map_iff in i as [x [<- h]]. auto.
 - intros y i. apply in_map_iff in i as [x [<- h]].
   eapply Permutation_trans;[|exact (Permutation_map f (T x h))].
   rewrite !map_map. replace (map (fun z=>plus Y (f x) (f z)) l) with
    (map (fun z=>f (plus X x z)) l); [apply Permutation_refl|].
   apply map_ext_in;auto.
Qed.
Theorem joinfit A B n m d c r : fits A n d c -> fits B m d r ->
  fits (join A B) (n+m) d (c+r).
Proof.
 intros [X [u v]] [Y [w z]]. unfold fits,join. cbn [base paths]. split;[apply tensor_ok;auto|].
 split;[rewrite length_app,!length_map;lia|].
 pose proof X as [_ [_ [[_ [a _]] [_ [_ [b _]]]]]].
 pose proof Y as [_ [_ [[_ [e _]] [_ [_ [f _]]]]]].
 intros l i. apply in_app_iff in i as [i|i];apply in_map_iff in i as [k [<- h]].
 - destruct (v _ h) as [N Q]. split;[|rewrite length_map;auto].
   apply (subimage (X:=base A) (Y:=tensor (base A) (base B)) N).
   unfold emb;cbn [tensor pts plus zero fst snd]. repeat split;intros;auto;try apply in_prod;auto;congruence.
 - destruct (z _ h) as [N Q]. split;[|rewrite length_map;auto].
   apply (subimage (X:=base B) (Y:=tensor (base A) (base B)) N).
   unfold emb;cbn [tensor pts plus zero fst snd]. repeat split;intros;auto;try apply in_prod;auto;congruence.
Qed.
Definition Box B P := Magic (plus (base B)) (pts (base B)) (paths B) P.
Theorem orthotopes B n d c P : fits B n d c ->
 2*(c*(1+n)^P*q^P)<q^d -> Box B P.
Proof.
 intros [[_ [a [b [g [h _]]]]] [u v]] H.
 eapply (@solved q _ (modular p) _ _ _ _ _ _ (fun l _ => @primeScale q p _ _ _ _ _ g l) g P n d);auto.
 eapply Nat.le_lt_trans; [|exact H]. repeat apply Nat.mul_le_mono;auto.
Qed.
Theorem allLargePowers P c b : exists t, forall d, t<=d -> forall B n,
 fits B n d c -> n<=b*d -> Box B P.
Proof.
 destruct (threshold (proj1 p) P c b) as [t H]. exists t.
 intros d D B n F J. apply (orthotopes P F). exact (H d D n J).
Qed.
Theorem cubes D P : exists t, forall d, t<=d -> Box (cube D d) P.
Proof.
 destruct (allLargePowers P (3^D) D) as [t H]. exists t. intros d h.
 exact (H d h _ _ (cubefit D (le_n d)) (le_n _)).
Qed.
End Product.
Theorem primeDigits q : 1<q -> (forall r, Nat.divide r q -> r=1 \/ r=q) -> prime q.
Proof.
 intros h a. split;auto. intros x b. apply perm_of; [apply seq_NoDup|intros;apply di,Nat.mod_upper_bound;lia|].
 assert (g:Nat.gcd q x=1).
 { destruct (a _ (Nat.gcd_divide_l q x));auto.
   pose proof (Nat.divide_pos_le _ _ ltac:(exact (proj1 b)) (Nat.gcd_divide_r q x));lia. }
 assert (G:forall y z, y<q -> y*x mod q=z*x mod q -> y<=z).
 { intros y z Y E. destruct (le_dec y z);auto.
   assert (k:Nat.divide q (y-z)).
   { apply (Nat.gauss q x);auto. rewrite Nat.mul_sub_distr_l,!(Nat.mul_comm x).
     exists ((y*x)/q-(z*x)/q). rewrite Nat.mul_sub_distr_r.
     pose proof (Nat.div_mod (y*x) q ltac:(lia)).
     pose proof (Nat.div_mod (z*x) q ltac:(lia)). nia. }
   pose proof (Nat.divide_pos_le q (y-z) ltac:(lia) k). lia. }
 intros y z Y Z E. apply di in Y,Z. apply Nat.le_antisymm;auto.
Qed.
Theorem unequal u v b N M : 0<M -> u<>v -> N*b=u*M -> N*b=v*M -> False.
Proof. nia. Qed.
Lemma mlc x y z : x*(y*z)=y*(x*z). Proof. ring. Qed.
Section Compose.
Context {A B:Type} (a:A->A->A) (b:B->B->B) (E:list A) (F:list B)
  (l:list A) (r:list B) (P:nat) (C:A->nat) (D:B->nat).
Definition pair (x:A*B) := C (fst x)*length F + D (snd x).
Definition paired (x y:A*B) := (a (fst x) (fst y),b (snd x) (snd y)).
Lemma pair_perm : Permutation (map C E) (digits (length E)) ->
 Permutation (map D F) (digits (length F)) ->
 Permutation (map pair (list_prod E F)) (digits (length (list_prod E F))).
Proof.
 intros U V. symmetry. apply NoDup_Permutation_bis;[apply seq_NoDup|rewrite length_map,dl;auto|].
 intros t h. apply di in h. rewrite plen in h.
 assert (p:0<length F) by nia.
 assert (X:In (t/length F) (map C E)) by
   (apply (Permutation_in _ (Permutation_sym U)),di,Nat.div_lt_upper_bound;nia).
 assert (Y:In (t mod length F) (map D F)) by
   (apply (Permutation_in _ (Permutation_sym V)),di,Nat.mod_upper_bound;lia).
 apply in_map_iff in X as [x [H I]],Y as [y [J K]].
 apply in_map_iff. exists (x,y). split;[|apply in_prod;auto].
 unfold pair;simpl. rewrite H,J. pose proof (Nat.div_mod t (length F) ltac:(lia));nia.
Qed.
Theorem compose : Fair a E P C l -> Fair b F P D r ->
 Fair paired (list_prod E F) P pair (list_prod l r).
Proof.
 intros H G [x y] I k K. apply in_prod_iff in I as [X Y].
 assert (Q:forall j i u, i+u+j<=P ->
 length E*length F*sum (list_prod l r) (fun t=>
   C (a x (fst t))^i*D (b y (snd t))^u*pair (paired (x,y) t)^j) =
 length l*length r*sum (list_prod E F) (fun t=>
   C (fst t)^i*D (snd t)^u*pair t^j)).
 { induction j;intros i u W.
   - rewrite !sprod. simpl. 
     assert (s:forall (L:list A) (R:list B) (f:A->nat) (g:B->nat),
      sum L (fun z=>sum R (fun w=>f z*g w*1))=sum L f*sum R g).
     { intros. rewrite <-sr. apply se. intros. rewrite sr,sl. ring. }
     rewrite (s l r (fun z=> C (a x z)^i) (fun w=>D (b y w)^u)),
       (s E F (fun z=>C z^i) (fun w=>D w^u)).
     specialize (H x X i ltac:(lia)). specialize (G y Y u ltac:(lia)).
     rewrite <-Nat.mul_assoc,(mlc (length F)),Nat.mul_assoc,H,G. ring.
   - assert (s:forall (L:list (A*B)) (f:A*B->nat) (g:A*B->nat) (h:A*B->nat),
       (forall t,h t=f t*length F+g t) ->
       sum L (fun t=>f t^i*g t^u*h t^S j)=
       length F*sum L (fun t=>f t^S i*g t^u*h t^j)+sum L (fun t=>f t^i*g t^S u*h t^j)).
     { intros L f g h w. rewrite <-sl,<-sa. apply se. intros t _. rewrite !Nat.pow_succ_r',w. ring. }
     rewrite (s _ (fun t=>C (a x (fst t))) (fun t=>D (b y (snd t))) (fun t=>pair (paired (x,y) t)) ltac:(reflexivity)),
       (s _ (fun t=>C (fst t)) (fun t=>D (snd t)) pair ltac:(reflexivity)).
     rewrite !Nat.mul_add_distr_l, (mlc _ (length F)),(mlc (length l*length r) (length F)),
       (IHj (S i) u),(IHj i (S u)) by lia. auto. }
 rewrite !plen. specialize (Q k 0 0 ltac:(lia)).
 simpl in Q. rewrite !sa,!sc in Q. nia.
Qed.
End Compose.
Section Curve.
Context (q:nat) (p:prime q) {A:Type} (o:A) (add:A->A->A) E pool
 (R:random q (cyclic q) o add E pool) (l:list A) (H:plane o add E l)
 (P:nat) (fs:list (A->nat)) (U:incl fs pool)
 (a b:(A->nat)->nat).
Definition factors (x:nat) (T:list (A->nat)) :=
 fold_right (fun f t=>((x+q-a f)*t) mod q) 1 T.
Lemma prodnz x y : 0<x<q -> 0<y<q -> 0<x*y mod q<q.
Proof.
 intros X Y. pose proof (proj2 p y Y) as G. split; [|apply Nat.mod_upper_bound;lia].
 destruct (Nat.eq_dec (x*y mod q) 0) as [e|e];[|lia].
 assert (W:x=0).
 { eapply ndi with (f:=fun u=>u*y mod q) (l:=digits q).
   - apply (Permutation_NoDup (Permutation_sym G)),seq_NoDup.
   - apply di;lia.
   - apply di;lia.
   - rewrite e,Nat.mul_0_l,Nat.mod_0_l;lia. }
 lia.
Qed.
Hypothesis values : forall f, In f fs -> a f<q /\ 0<b f<q.
Hypothesis distinct : forall f g, In f fs -> In g fs -> a f=a g -> f=g.
Hypothesis span : forall T, incl T fs -> length T<P -> exists x, In x l /\
 forall f, In f fs -> f x=b f * factors (a f) T mod q.
Lemma factor0 T g : In g T -> factors (a g) T=0.
Proof.
 pose proof (proj1 p). unfold factors. induction T as [|f T IHT]; simpl;[tauto|].
 intros [<-|i].
 - replace (a f + q - a f) with q by lia. rewrite Nat.mul_comm,Nat.mod_mul;lia.
 - rewrite (IHT i),Nat.mul_0_r,Nat.mod_0_l;lia.
Qed.
Lemma nz T f : incl T fs -> In f fs -> ~In f T -> 0<factors (a f) T<q.
Proof.
 intros I F N. pose proof (proj1 p). pose proof (values _ F).
 unfold factors. induction T as [|g T IH]; [simpl;lia|].
 apply incl_cons_inv in I as [i j]. simpl in N. simpl fold_right.
 pose proof (values _ i).
 assert (a f<>a g) by (intro e;apply N;left;symmetry;auto).
 rewrite <-Nat.mul_mod_idemp_l by lia. apply prodnz;[|apply IH;tauto].
 destruct (le_dec (a g) (a f)).
 - replace (a f + q - a g) with (a f - a g+1*q) by lia.
   rewrite Nat.mod_add,Nat.mod_small;lia.
 - rewrite Nat.mod_small;lia.
Qed.
Theorem vandermonde T : incl T fs -> length T<=P -> rich E T l.
Proof.
 induction T as [|f T IH];intros I N z Z.
 - exists o. split;[exact (proj1 (proj2 H))|simpl;tauto].
 - apply incl_cons_inv in I as [i j]. simpl in N.
   destruct (IH j ltac:(lia) _ Z) as [y [Y t]].
   destruct (Nat.eq_dec (f y) (f z)) as [e|e].
   + exists y. split;auto. intros g [<-|u];auto.
   + assert (K:inc T l f).
     { destruct (span j N) as [x [X L]]. exists x. split.
       - apply filter_In. split;auto. apply hit_spec. intros g u.
         pose proof (proj1 p).
         rewrite L, factor0,Nat.mul_0_r,Nat.mod_0_l by (auto;lia). auto.
       - rewrite L by auto.
         pose proof (prodnz (proj2 (values _ i)) (nz f j i ltac:(intro k;auto))). lia. }
     pose proof (proj1 (proj2 R) _ (U _ i)) as L.
     destruct (@extend q _ (modular p) A o add E pool [l] (fun u _ => @primeScale q p _ _ _ _ _ R u) R T l f y (f z) (or_intror (or_introl eq_refl)) (U _ i) H
        (incl_tran j U) L K Y (proj1 (proj2 L) _ Z)) as [x [X [e1 e2]]].
     exists x. split;auto. intros g [<-|u];auto. rewrite e2,t;auto.
Qed.
End Curve.
Theorem crt {E S B:Type} (phi:E->S->B) (M T:E->E) (A Z:S->B->B)
 (inj:forall x y, (forall s, phi x s=phi y s) -> x=y)
 (onto:forall v:S->B, exists x, forall s, phi x s=v s)
 (h:forall x s, phi (M x) s=A s (phi x s))
 (t:forall x s, phi (T x) s=Z s (phi x s))
 (c:forall s v, A s (Z s v)=Z s (A s v))
 (inv:S->B->B) (left:forall s v, inv s (A s v)=v)
 (right:forall s v, A s (inv s v)=v) :
 (forall x y, M x=M y -> x=y) /\ (forall y,exists x,M x=y) /\
 forall x, M (T x)=T (M x).
Proof.
 repeat split.
 - intros x y e. apply inj; intro s.
   rewrite <-(left s (phi x s)),<-(left s (phi y s)), <- !h,e. auto.
 - intro y. destruct (onto (fun s=>inv s (phi y s))) as [x X]. exists x.
   apply inj. intro s. rewrite h,X,right. auto.
 - intro x. apply inj. intro s. rewrite h,t,t,h,c. auto.
Qed.
Theorem rectangles q (p:prime q) P :
 exists t,forall d,t<=d -> Box (join q (cube q 1 d) (cube q 1 (2*d))) P.
Proof.
 destruct (allLargePowers p P 6 3) as [t H]. exists t. intros d v.
 eapply H;[exact v| |].
 - assert (show_le:forall x,x<=2*x) by (intros;lia).
   pose proof (joinfit p (cubefit p 1 (le_n d))
       (cubefit p 1 (show_le d))) as W. exact W.
 - lia.
Qed.
Theorem six q (p:prime q) P :
 exists t,forall d,t<=d -> Box (cube q 6 d) P.
Proof. apply cubes;auto. Qed.
Theorem seven q (p:prime q) P :
 exists t,forall d,t<=d -> Box (cube q 7 d) P.
Proof. apply cubes;auto. Qed.
Theorem rawImpossible {A B} (E:list A) (F:list B) (C:A*B->nat) b :
 0<b -> length E<>length F ->
 (forall x, In x E -> sum F (fun y=>C(x,y))=b) ->
 (forall y, In y F -> sum E (fun x=>C(x,y))=b) -> False.
Proof.
 intros h n r c. pose proof (swap E F (fun x y=>C(x,y))) as e.
 cbn beta in e. rewrite (se E _ (fun _=>b) r),(se F _ (fun _=>b) c),!sc in e. nia.
Qed.
Section Two.
Context {V:Type} (add sub:V->V->V) (A B:V->V).
Hypothesis comm:forall x y,add x y=add y x.
Hypothesis medial:forall x y u v,add (add x y) (add u v)=add (add x u) (add y v).
Hypothesis cross:forall x y u v,sub (add x y) (add u v)=sub (sub x v) (sub u y).
Hypothesis recover:forall x y,add (add x y) (sub x y)=add x x.
Hypothesis cancelL:forall x y z,add x y=add x z -> y=z.
Hypothesis odd:forall x y,add x x=add y y -> x=y.
Hypotheses (aa:forall x y,A (add x y)=add (A x) (A y))
 (ba:forall x y,B (add x y)=add (B x) (B y))
 (asub:forall x y,A (sub x y)=sub (A x) (A y))
 (bsub:forall x y,B (sub x y)=sub (B x) (B y)).
Definition circ (t:V*V) := (add (A (fst t)) (B (snd t)),add (B (fst t)) (A (snd t))).
Theorem circulant (L:list (V*V)) (nd:NoDup L) (cl:forall t,In t L -> In (circ t) L)
 (hp:forall x y,add (A x) (B x)=add (A y) (B y) -> x=y)
 (hm:forall x y,sub (A x) (B x)=sub (A y) (B y) -> x=y) :
 Permutation (map circ L) L /\ forall t, circ (snd t,fst t)=(snd (circ t),fst (circ t)).
Proof.
 split.
 - apply perm_of;auto. intros [x y] [u v] _ _ e.
   unfold circ in e. simpl in e. injection e as a b.
   assert (s:add x y=add u v).
   { apply hp. rewrite !aa,!ba,(comm (B x) (B y)),(comm (B u) (B v)).
     rewrite medial,(medial (A u)),a,(comm (A y)),(comm (A v)),b. auto. }
   assert (d:sub x y=sub u v).
   { apply hm. rewrite !asub,!bsub,<-cross,<-cross,a,b. auto. }
   assert (x=u) by (apply odd;rewrite <-(recover x y),<-(recover u v),s,d;auto).
   subst. f_equal. eapply cancelL;exact s.
 - intros [x y]. unfold circ;simpl. f_equal;apply comm.
Qed.
End Two.

Definition finish q n {A} (E:list A) (fs:list (A->nat)) :=
 if length fs =? n then Some (map (code q fs) E) else None.
Theorem rejectPrefix q n {A} (E:list A) fs gs t :
 gs<>[] -> finish q n E (fs++gs)=Some t -> finish q n E fs=None.
Proof.
 unfold finish. rewrite length_app. destruct gs;[tauto|].
 simpl length. intros _. destruct (length fs+S (length gs) =? n) eqn:e;[|discriminate].
 apply Nat.eqb_eq in e. rewrite (proj2 (Nat.eqb_neq (length fs) n) ltac:(lia)). auto.
Qed.
Definition generate q (B:Board) n P :=
 let X:=base B in
 finish q n (pts X) (build (pts X) (rows X) (paths B) P n).
Theorem sound q (p:prime q) B n m c P t :
 fits q B n m c -> generate q B n P=Some t ->
 exists C, t=map C (pts (base B)) /\ Permutation t (digits (length (pts (base B)))) /\
  forall l,In l (paths B) -> Fair (plus (base B)) (pts (base B)) P C l.
Proof.
 intros [[_ [a [b [g [h _]]]]] [_ v]].
 unfold generate,finish. destruct (length _ =? n) eqn:e;[|discriminate].
 intro u. inversion u;subst. apply Nat.eqb_eq in e.
 eexists;split;[reflexivity|].
 exact (@fromGood q _ (modular p) _ _ _ _ _ _ g P n m b a v h _ e
   (@buildGood q _ (modular p) _ _ _ _ _ _ (fun l _ => @primeScale q p _ _ _ _ _ g l) g P m b v n)).
Qed.
Definition run q D d P := generate q (cube q D d) (D*d) P.
Definition runPair q i d j e P :=
 generate q (join q (cube q i d) (cube q j e)) (i*d+j*e) P.
Section Number.
Variable q:nat.
Local Notation X := (power q (atom q)).
Fixpoint index d : X d->nat :=
 match d return X d->nat with
 |0=>fun _=>0
 |S k=>pair (pts (X k)) (fun x:nat=>x) (index k)
 end.
Fixpoint top d : X d :=
 match d return X d with 0=>tt | S k=>(q-1,top k) end.
Lemma labels d : Permutation (map (index d) (pts (X d))) (digits (length (pts (X d)))).
Proof.
 induction d;[apply Permutation_refl|].
 apply (@pair_perm nat (X d) (digits q) (pts (X d)) (fun x=>x) (index d));auto.
 rewrite dl,map_id. auto.
Qed.
Lemma complement x : x<q -> (q-1+x*(q-1) mod q) mod q=q-1-x.
Proof.
 intro h. rewrite Nat.add_mod_idemp_r by lia.
 replace (q-1+x*(q-1)) with (q-1-x+x*q) by nia.
 rewrite Nat.mod_add,Nat.mod_small;lia.
Qed.
Theorem numbering d : Permutation (map (index d) (pts (X d))) (digits (length (pts (X d)))) /\
 forall x,In x (pts (X d)) ->
 index d (plus (X d) (top d) (neg (X d) x)) + index d x + 1 = length (pts (X d)).
Proof.
 split;[apply labels|]. induction d;[reflexivity|].
 intros [x y] h. change (In (x,y) (list_prod (digits q) (pts (X d)))) in h.
 apply in_prod_iff in h as [i j]. apply di in i. specialize (IHd _ j).
 change ((q-1+x*(q-1) mod q) mod q * length (pts (X d)) +
   index d (plus (X d) (top d) (neg (X d) y)) +
   (x * length (pts (X d)) + index d y)+1 =
   length (list_prod (digits q) (pts (X d)))).
 rewrite complement,plen,dl by auto. nia.
Qed.
End Number.
Theorem shortSide (a b c d:nat) :
 a<>c -> a<>d -> a+b=c+d -> a^2+b^2=c^2+d^2 -> False.
Proof.
 intros i j h g. pose proof (f_equal (fun x=>x*x) h) as H. pose proof (f_equal (fun x=>a*x) h) as K. cbn beta in H,K. rewrite !Nat.pow_2_r in g. assert (w:a*a+c*d=a*(c+d)) by nia.
 destruct (le_dec a c),(le_dec a d);nia.
Qed.
Print Assumptions scalarScale.
Print Assumptions uniformByShift.
Print Assumptions fieldPowers.
Print Assumptions shortSide.
Print Assumptions numbering.
Print Assumptions primeDigits.
Print Assumptions count.
Print Assumptions buildGood.
Print Assumptions sufficient.
Print Assumptions fromGood.
Print Assumptions solved.
Print Assumptions atom_ok.
Print Assumptions tensor_ok.
Print Assumptions cubefit.
Print Assumptions joinfit.
Print Assumptions orthotopes.
Print Assumptions allLargePowers.
Print Assumptions cubes.
Print Assumptions six.
Print Assumptions seven.
Print Assumptions rectangles.
Print Assumptions pair_perm.
Print Assumptions compose.
Print Assumptions vandermonde.
Print Assumptions crt.
Print Assumptions circulant.
Print Assumptions unequal.
Print Assumptions rawImpossible.
Print Assumptions rejectPrefix.
Print Assumptions sound.
From Stdlib Require Import Extraction ExtrOcamlBasic.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "
Alice asked for equal helpings on every tea tray. The Queen counted cups.
Alice counted bad digit choices, dodged them, and slid each tray round
until the digits agreed. ""Equal helpings per cup!"" cried the Dormouse.
PUNCH LINE: allLargePowers
Not claimed: a sharp threshold or equal totals for unequal lengths.
".
Extraction "Model.ml" run runPair.
