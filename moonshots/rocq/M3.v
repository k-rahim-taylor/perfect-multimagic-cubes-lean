(*
Alice dealt a polynomial to each guest. "One chair short!" cried the Hatter.
Alice seated Infinity, then swapped the tea labels. Any m guests still saw
every deal once, so even raising the bill to a power made no difference.
PUNCH LINE: clifford
Not claimed: Equal radii give a spherical design of strength four.
*)
From Stdlib Require Import List ZArith Lia Field Permutation Extraction.
Import ListNotations.
Set Implicit Arguments.
Section Code.
Variable F : Type.
Variable O' I' : F.
Variable add mul sub : F -> F -> F.
Variable opp : F -> F.
Variable div : F -> F -> F.
Variable inv : F -> F.
Hypothesis laws : field_theory O' I' add mul sub opp div inv eq.
Add Field finite_laws : laws.
Local Infix "+" := add.
Local Infix "*" := mul.
Local Infix "-" := sub.
Local Infix "/" := div.
Definition x (a:option F) := match a with None => I' | Some b => b end.
Definition y (a:option F) := match a with None => O' | Some _ => I' end.
Definition det (a b:option F) := x b * y a - y b * x a.
Lemma apart a b : b <> a -> det a b <> O'.
Proof.
  intros h e. destruct a,b; unfold det,x,y in e.
  - apply h. f_equal. replace f0 with ((f0*I'-I'*f)+f) by ring. rewrite e. ring.
  - apply (F_1_neq_0 laws). rewrite <-e. ring.
  - apply (F_1_neq_0 laws). replace I' with (O'-(f*O'-I'*I')) by ring.
    rewrite e. ring.
  - contradiction.
Qed.
Fixpoint power (z:F) (n:nat) := match n with 0 => I' | S k => power z k * z end.
Fixpoint ev (w:list F) (z:option F) :=
  match w with [] => O' | c::t => c * power (y z) (length t) + x z * ev t z end.
Definition form n (f:option F -> F) :=
  exists w, length w = n /\ forall z, ev w z = f z.
Lemma combine n u v f g : form n f -> form n g ->
  form n (fun z => u * f z + v * g z).
Proof.
  intros [a [ha ea]] [b [hb eb]].
  assert (H:forall s t, length s = length t ->
    form (length s) (fun z => u * ev s z + v * ev t z)).
  { induction s as [|c s ih]; intros [|d t] ht; try discriminate.
    - exists []; split; [reflexivity|intro; simpl; ring].
    - simpl in ht. injection ht as ht. destruct (ih t ht) as [w [hw ew]].
      exists ((u*c+v*d)::w); simpl. split; [now rewrite hw|].
      intro z. rewrite hw, ew, ht. ring. }
  destruct (H a b ltac:(congruence)) as [w [hw ew]].
  exists w. split; [congruence|intro z; now rewrite ew, ea, eb].
Qed.
Lemma factor n f a : form n f -> form (S n) (fun z => det a z * f z).
Proof.
  intros [w [hw e]].
  assert (hx:form (S n) (fun z => x z * f z)).
  { exists (O'::w). simpl. split; [congruence|intro z; rewrite e; ring]. }
  assert (hy:form (S n) (fun z => y z * f z)).
  { exists (w++[O']). split; [rewrite length_app; simpl; lia|].
    intro z. rewrite <- e. clear e hw hx. induction w as [|c w ih]; simpl; [ring|].
    rewrite length_app, Nat.add_1_r. simpl. rewrite ih. ring. }
  destruct (combine (y a) (opp (x a)) hx hy) as [l [hl el]].
  exists l. split; [assumption|intro z; rewrite el; unfold det; ring].
Qed.
Lemma separator (s:list (option F)) a : ~ In a s ->
    exists f, form (S (length s)) f /\ f a <> O' /\ forall z, In z s -> f z = O'.
Proof.
  induction s as [|b s ih]; intro h.
  - exists (fun _ => I'). split.
    + exists [I']; split; [reflexivity|intro; simpl; ring].
    + split; [exact (F_1_neq_0 laws)|contradiction].
  - destruct (ih ltac:(simpl in h; tauto)) as [f [hf [ha hz]]].
    exists (fun z => det b z * f z). split; [now apply factor|]. split.
    + assert (hd:det b a <> O') by (apply apart; simpl in h; intuition).
      intro he. apply (F_1_neq_0 laws).
      replace I' with ((det b a*f a)/(det b a*f a)) by (field; auto).
      rewrite he, (Fdiv_def laws). ring.
    + intros z [<-|hs]; [unfold det|rewrite hz by assumption]; ring.
Qed.
Theorem interpolate s (hs:NoDup s) (t:option F -> F) :
    exists f, form (length s) f /\ forall z, In z s -> f z = t z.
Proof.
  revert t. induction hs as [|a s ha hd ih]; intro t.
  - exists (ev []); split; [exists []; auto|contradiction].
  - destruct (ih (fun z => t z / det a z)) as [f [hf hz]].
    destruct (separator s a ha) as [g [hg [ga gz]]].
    eexists. split; [exact (combine I' (t a / g a) (factor a hf) hg)|].
    intros z [<-|hn].
    + unfold det. field. auto.
    + rewrite (hz z hn), (gz z hn).
      assert (ne:det a z <> O') by (apply apart; congruence).
      field. auto.
Qed.
End Code.

Section Arrays.
Context {A B : Type}.
Variable eqA : forall a b:A, {a=b}+{a<>b}.
Variable zero : B.
Fixpoint readback (s:list A) (l:list B) (a:A) :=
  match s,l with
  | b::t,c::r => if eqA a b then c else readback t r a
  | _,_ => zero
  end.
Lemma read_map s (f:A->B) a :
  In a s -> readback s (map f s) a = f a.
Proof.
  induction s as [|b s ih]; simpl; [tauto|].
  destruct (eqA a b); intuition congruence.
Qed.
Lemma map_read s (l:list B) : NoDup s -> length l = length s ->
    map (readback s l) s = l.
Proof.
  intros h. revert l. induction h as [|a s ha hd ih]; intros [|b l] e; try discriminate.
  - reflexivity.
  - simpl. destruct (eqA a a); [|contradiction]. f_equal.
    transitivity (map (readback s l) s); [|apply ih; simpl in e; lia].
    apply map_ext_in. intros z hz. destruct (eqA z a); congruence.
Qed.
Variable E:list B.
Fixpoint words n : list (list B) :=
  match n with
  | 0 => [[]]
  | S k => flat_map (fun b => map (cons b) (words k)) E
  end.
Lemma member (all:forall b,In b E) n w : In w (words n) <-> length w=n.
Proof.
  revert w. induction n; intro w; simpl.
  - destruct w; simpl; intuition congruence.
  - rewrite in_flat_map. split.
    + intros [b [_ h]]. apply in_map_iff in h as [t [<- ht]].
      apply IHn in ht. simpl; lia.
    + destruct w; [discriminate|]. intros e. exists b. split; [apply all|].
      apply in_map. apply IHn. simpl in e; lia.
Qed.
Lemma distinct (nd:NoDup E) n : NoDup (words n).
Proof.
  induction n as [|n ih]; simpl; [repeat constructor; simpl; auto|].
  remember (words n) as w. clear Heqw. rename ih into hw. generalize E nd. intros U H. induction H as [|b l hb hd il]; simpl.
  - constructor.
  - apply NoDup_app; [|assumption|].
    + clear il. induction hw; simpl; constructor; auto.
      intro h. apply in_map_iff in h as [t [e ht]]. congruence.
    + intros z hz h. apply in_map_iff in hz as [t [<- _]].
      apply in_flat_map in h as [c [hc h]]. apply in_map_iff in h as [u [e _]]. congruence.
Qed.
Definition rich (W:list (list B)) (T:list B->A->B) m :=
  forall s:list A, NoDup s -> length s=m ->
  forall f:A->B, exists w, In w W /\ forall a, In a s -> T w a = f a.
Theorem projection (nd:NoDup E) (all:forall b, In b E) m T
    (h:rich (words m) T m) s (d:NoDup s) (l:length s=m) :
    Permutation (map (fun w => map (T w) s) (words m)) (words m).
Proof.
  symmetry. apply NoDup_Permutation_bis; [now apply distinct|rewrite length_map; lia|].
  intros t ht. destruct (h s d l (readback s t)) as [w [hw he]].
  apply in_map_iff. exists w. split; [|assumption].
  rewrite (map_ext_in _ _ _ he). apply map_read; [assumption|].
  rewrite l. now apply member.
Qed.

Definition total {C:Type} (u:list C) (g:C->Z) := fold_right Z.add 0%Z (map g u).
Lemma total_eq {C:Type} (u:list C) (f g:C->Z) :
  (forall c, f c = g c) -> total u f = total u g.
Proof. intros h. unfold total. now rewrite (map_ext _ _ h). Qed.
Lemma total_perm {C:Type} (u v:list C) (g:C->Z) :
  Permutation u v -> total u g = total v g.
Proof. intro h. induction h; simpl; unfold total in *; simpl in *; lia. Qed.
Lemma local_sum (nd:NoDup E) (all:forall b, In b E) m T
    (h:rich (words m) T m) s (d:NoDup s) (l:length s=m)
    (g:(A->B)->Z) (hg:forall f f', (forall a, In a s -> f a=f' a) -> g f=g f') :
    total (words m) (fun w => g (T w)) = total (words m) (fun t => g (readback s t)).
Proof.
  transitivity (total (map (fun w => map (T w) s) (words m)) (fun t => g (readback s t))); [|apply total_perm; now apply projection].
  unfold total. rewrite map_map. f_equal. apply map_ext. intro w.
  apply hg. intros a ha. symmetry. now apply read_map.
Qed.
Lemma pad (D:list A) (hd:NoDup D) m (hm:m<=length D) (s:list A)
    (hs:NoDup s) (hl:length s<=m) :
    exists t, NoDup t /\ length t=m /\ incl s t.
Proof.
  assert (fresh:forall u:list A, length u<m -> exists a, ~In a u).
  { intros u hu.
    assert (search:forall l:list A, incl l u \/ exists a, ~In a u).
    { induction l as [|a l ih].
      - left. intros b h. contradiction.
      - destruct (in_dec eqA a u).
        + destruct ih as [h|h]; [left; now apply incl_cons|now right].
        + right; now exists a. }
    destruct (search D) as [h|h]; [pose proof (NoDup_incl_length hd h); lia|exact h]. }
  remember (m - length s)%nat as k. revert s hs hl Heqk.
  induction k as [|k ih]; intros s hs hl e.
  - exists s; repeat split; auto using incl_refl; lia.
  - destruct (fresh s ltac:(lia)) as [a ha].
    destruct (ih (a::s) (NoDup_cons _ ha hs) ltac:(simpl; lia) ltac:(simpl; lia))
      as [t [ht [lt it]]]. exists t. repeat split; auto.
    apply incl_cons_inv in it. tauto.
Qed.
Variable digit:A->B->Z.
Fixpoint bill (r:list A) (f:A->B) : Z :=
  match r with [] => 1%Z | a::t => (digit a (f a) + bill t f)%Z end.
Fixpoint pay (p:nat) (z:Z) : Z := match p with 0 => 1%Z | S k => (z * pay k z)%Z end.
Lemma total_add {C:Type} (u:list C) (f g:C->Z) :
  total u (fun a => (f a+g a)%Z) = (total u f + total u g)%Z.
Proof. induction u; unfold total in *; simpl in *; lia. Qed.
Lemma total_cons {C:Type} (a:C) u (f:C->Z) : total (a::u) f = (f a + total u f)%Z.
Proof. reflexivity. Qed.
Lemma split_bill (r:list A) (w:list (list B)) (T:list B->A->B) (g:(A->B)->Z) :
  total w (fun v => (bill r (T v) * g (T v))%Z) =
  (total w (fun v => g (T v)) +
  total r (fun a => total w (fun v => (digit a (T v a) * g (T v))%Z)))%Z.
Proof.
  induction r as [|a r ih].
  - unfold total at 3. cbn [map fold_right]. rewrite Z.add_0_r. apply total_eq. intro. simpl bill. ring.
  - rewrite total_cons. simpl bill.
    transitivity (total w (fun v => (digit a (T v a)*g (T v) + bill r (T v)*g (T v))%Z)).
    + apply total_eq; intro; ring.
    + rewrite total_add, ih. ring.
Qed.
Theorem moments (nd:NoDup E) (all:forall b,In b E) (D:list A) (hd:NoDup D)
    m (hm:m<=length D) T U (ht:rich (words m) T m) (hu:rich (words m) U m)
    (r:list A) p (s:list A) (hs:NoDup s) (l:length s+p<=m)
    (g:(A->B)->Z) (hg:forall f f', (forall a, In a s -> f a=f' a) -> g f=g f') :
    total (words m) (fun w => (pay p (bill r (T w)) * g (T w))%Z) =
    total (words m) (fun w => (pay p (bill r (U w)) * g (U w))%Z).
Proof.
  revert s hs l g hg. induction p as [|p ih]; intros s hs l g hg.
  - destruct (pad hd hm hs ltac:(lia)) as [t [dt [lt it]]].
    transitivity (total (words m) (fun v => (1 * g (readback t v))%Z)).
    + apply (local_sum nd all ht dt lt (fun f => (1*g f)%Z)).
      intros f f' he. rewrite (hg f f' (fun a h => he a (it a h))). reflexivity.
    + symmetry. apply (local_sum nd all hu dt lt (fun f => (1*g f)%Z)).
      intros f f' he. rewrite (hg f f' (fun a h => he a (it a h))). reflexivity.
  - assert (step:forall V:list B->A->B,
      total (words m) (fun w => (pay (S p) (bill r (V w))*g (V w))%Z) =
      (total (words m) (fun w => (pay p (bill r (V w))*g (V w))%Z) +
      total r (fun a => total (words m) (fun w =>
        (pay p (bill r (V w))*(digit a (V w a)*g (V w)))%Z)))%Z).
    { intro V. transitivity (total (words m) (fun w =>
        (bill r (V w)*(pay p (bill r (V w))*g (V w)))%Z)).
      + apply total_eq; intro; simpl pay; ring.
      + rewrite (split_bill r (words m) V (fun f => (pay p (bill r f)*g f)%Z)).
        f_equal. apply total_eq. intro. apply total_eq. intro. ring. }
    rewrite step, step. f_equal.
    + apply (ih s hs ltac:(lia) g hg).
    + apply total_eq. intro a. destruct (in_dec eqA a s) as [ha|ha].
      * apply (ih s hs ltac:(lia) (fun f => (digit a (f a)*g f)%Z)).
        intros f f' he. now rewrite (hg f f' he), (he a ha).
      * apply (ih (a::s) (NoDup_cons _ ha hs) ltac:(simpl;lia)
                 (fun f => (digit a (f a)*g f)%Z)).
        intros f f' he. rewrite (hg f f' (fun z h => he z (or_intror h))).
        now rewrite (he a (or_introl eq_refl)).
Qed.
End Arrays.

Section Geometry.
Context {F : Type}.
Variable O' I' : F.
Variable add mul sub : F -> F -> F.
Variable opp : F -> F.
Variable div : F -> F -> F.
Variable inv : F -> F.
Hypothesis laws : field_theory O' I' add mul sub opp div inv eq.
Add Field geo_laws : laws.
Variable eqF : forall a b:F, {a=b}+{a<>b}.
Definition eqP (a b:option F) : {a=b}+{a<>b}.
Proof. decide equality. Defined.
Variable E:list F.
Hypothesis nd:NoDup E.
Hypothesis all:forall b,In b E.
Let V := ev O' I' add mul.
Theorem full m : rich (words E m) V m.
Proof.
  intros s hs l t.
  destruct (interpolate laws hs t) as [f [[w [hw ew]] e]].
  exists w. split; [apply (member E all); congruence|].
  intros z hz. unfold V. rewrite ew. now apply e.
Qed.
Theorem mds m s (hs:NoDup s) (l:length s=m) :
  Permutation (map (fun w => map (V w) s) (words E m)) (words E m).
Proof. exact (projection eqP O' nd all (@full m) hs l). Qed.
Definition deck := None :: map (@Some F) E.
Lemma deck_ok : NoDup deck /\ length deck = S (length E).
Proof.
  unfold deck. split; [|simpl; now rewrite length_map].
  constructor.
  - intro h. apply in_map_iff in h as [z [h _]]. discriminate.
  - generalize E nd. intros l h. induction h; simpl; constructor; auto.
    intro he. apply in_map_iff in he as [z [he hz]]. congruence.
Qed.
Theorem clifford m (hm:m<=S (length E)) (digit:option F->F->Z)
    (r:list (option F)) p s (hs:NoDup s) (l:length s+p<=m)
    (g:(option F->F)->Z) (hg:forall f f', (forall a, In a s -> f a=f' a) -> g f=g f')
    (d:option F->F) (fixr:forall a, In a r -> d a=O') :
    total (words E m) (fun w => (pay p (bill digit r (V w))*g (V w))%Z) =
    total (words E m) (fun w => (pay p (bill digit r (V w))*g (fun a => add (V w a) (d a)))%Z).
Proof.
  pose (U:=fun w a => add (V w a) (d a)).
  assert (hu:rich (words E m) U m).
  { intros t dt lt f. destruct (@full m t dt lt (fun a => sub (f a) (d a))) as [w [hw he]].
    exists w. split; [assumption|]. intros a ha. unfold U. rewrite he by assumption. ring. }
  destruct deck_ok as [hd le].
  rewrite (moments eqP O' digit nd all hd (m:=m) ltac:(lia) (@full m) hu r p hs l g hg).
  apply total_eq. intro w.
  assert (hb:bill digit r (U w) = bill digit r (V w)).
  { induction r as [|a r ih]; [reflexivity|]. simpl.
    rewrite ih by (intros;apply fixr; now right).
    replace (U w a) with (V w a); [reflexivity|].
    unfold U. rewrite fixr by now left. ring. }
  now rewrite hb.
Qed.
Definition fibre (s:list (option F)) (u f:option F->F) : Z :=
  if list_eq_dec eqF (map f s) (map u s) then 1%Z else 0%Z.
Lemma map_same (s:list (option F)) (u f:option F->F) :
  map f s = map u s -> forall a, In a s -> f a = u a.
Proof.
  induction s; simpl; [tauto|]. intro e. injection e as e h.
  intros z [<-|hz]; [exact e|auto].
Qed.
Theorem slices m (hm:m<=S (length E)) (digit:option F->F->Z)
    (r:list (option F)) p s (hs:NoDup s) (l:length s+p<=m)
    (dis:forall a, In a r -> ~In a s) (u v:option F->F) :
    total (words E m) (fun w => (pay p (bill digit r (V w))*fibre s u (V w))%Z) =
    total (words E m) (fun w => (pay p (bill digit r (V w))*fibre s v (V w))%Z).
Proof.
  pose (d:=fun a => if in_dec eqP a s then sub (u a) (v a) else O').
  assert (fixr:forall a, In a r -> d a=O').
  { intros a ha. unfold d. destruct (in_dec eqP a s); [now apply dis in ha|reflexivity]. }
  assert (hg:forall f f', (forall a, In a s -> f a=f' a) -> fibre s u f=fibre s u f').
  { intros f f' h. unfold fibre. now rewrite (map_ext_in _ _ _ h). }
  rewrite (clifford hm digit r p hs l (fibre s u) hg d fixr).
  apply total_eq. intro w.
  assert (de:forall a, In a s -> d a = sub (u a) (v a)).
  { intros a ha. unfold d. destruct (in_dec eqP a s); tauto. }
  unfold fibre. destruct (list_eq_dec _ _ _) as [h|h], (list_eq_dec _ _ _) as [e|e];
    try reflexivity; exfalso.
  - apply e. apply map_ext_in. intros a ha. pose proof (map_same _ _ _ h a ha) as he.
    change (add (V w a) (d a) = u a) in he.
    rewrite de in he by assumption. replace (V w a) with
      (sub (add (V w a) (sub (u a) (v a))) (sub (u a) (v a))) by ring.
    rewrite he. ring.
  - apply h. apply map_ext_in. intros a ha. rewrite (map_same _ _ _ e a ha), de by assumption. ring.
Qed.

Fixpoint roots (s:list (option F)) (z:option F) :=
  match s with
  | [] => I'
  | a::t => mul (det O' I' mul sub a z) (roots t z)
  end.
Lemma product_form s :
  form O' I' add mul (S (length s)) (roots s) /\
    forall z, roots s z = O' <-> In z s.
Proof.
  induction s as [|a s [ih hz]].
  - split.
    + exists [I']; split; [reflexivity|intro; simpl; ring].
    + intro z; simpl. split; [apply (F_1_neq_0 laws)|tauto].
  - split; [exact (factor laws a ih)|].
    intro z. simpl. split.
    + intro he. destruct (eqP z a); [left;auto|right].
      pose proof (apart laws n) as ne. apply hz.
      replace (roots s z) with
        (div (mul (det O' I' mul sub a z) (roots s z)) (det O' I' mul sub a z))
        by (field; auto).
      rewrite he, (Fdiv_def laws). ring.
    + intros [<-|h]; [unfold det|rewrite (proj2 (hz z) h)]; ring.
Qed.
Theorem cauchy s a (ha:~In a s) :
  exists w, length w=S (length s) /\ V w a = roots s a /\ V w a <> O' /\
    (forall z, In z s -> V w z=O') /\
    forall z, ~In z (a::s) -> div (V w z) (roots (a::s) z) = inv (det O' I' mul sub a z).
Proof.
  destruct (product_form s) as [[w [h e]] hz].
  exists w. unfold V. repeat split; auto.
  - rewrite e,hz. exact ha.
  - intros z h'. rewrite e,hz. assumption.
  - intros z hn. simpl in hn. rewrite e. simpl.
    assert (hd:det O' I' mul sub a z <> O') by (apply (apart laws); intuition).
    assert (hr:roots s z <> O') by (rewrite hz;tauto).
    field; auto.
Qed.
Lemma unique {A B:Type} (l:list A) (f:A->B) (h:NoDup (map f l)) a b :
    In a l -> In b l -> f a=f b -> a=b.
Proof.
  induction l as [|z l ih]; [contradiction|].
  inversion h as [|? ? hn hd]; subst. intros [<-|ha] [e|hb] he.
  - congruence.
  - exfalso. apply hn. rewrite he. now apply in_map.
  - subst b. exfalso. apply hn. rewrite <- he. now apply in_map.
  - auto.
Qed.
Theorem distance m s (hs:NoDup s) (l:length s=m) (u v:list F)
    (hu:length u=m) (hv:length v=m) (he:forall z, In z s -> V u z = V v z) : u=v.
Proof.
  apply (unique (words E m) (fun w => map (V w) s)).
  - apply (Permutation_NoDup (Permutation_sym (mds hs l))). now apply distinct.
  - now apply (member E all).
  - now apply (member E all).
  - now apply map_ext_in.
Qed.
Lemma cancellation {A B:Type} (W:list A) (D:list B) (ne:D<>[])
    (f:A->Z) (h:A->B->Z) (zero:forall w, total D (h w) = 0%Z)
    (equal:forall b, total W f = total W (fun w => h w b)) : total W f = 0%Z.
Proof.
  assert (sum:total D (fun b => total W (fun w => h w b)) = 0%Z).
  { clear equal. induction W as [|a l ih].
    - clear ne zero. induction D; unfold total in *; simpl in *; auto.
    - change (total D (fun b => (h a b + total l (fun w => h w b))%Z) = 0%Z).
      rewrite total_add,zero,ih. reflexivity. }
  assert (c:forall l:list B, total l (fun b => total W (fun w => h w b)) =
      (Z.of_nat (length l)*total W f)%Z).
  { induction l as [|b l ih]; [reflexivity|].
    rewrite total_cons, <-equal, ih, length_cons, Nat2Z.inj_succ. ring. }
  rewrite c in sum. apply Z.mul_eq_0 in sum. destruct D; [contradiction|]. rewrite length_cons, Nat2Z.inj_succ in sum. lia.
Qed.
Theorem harmonic m (hm:m<=S (length E)) (digit:option F->F->Z)
    (r:list (option F)) p s (hs:NoDup s) (l:length s+p<=m)
    (g:(option F->F)->Z) (hg:forall f f', (forall a, In a s -> f a=f' a) -> g f=g f')
    (d:F->option F->F) (fixr:forall b a, In a r -> d b a=O')
    (zero:forall f:option F->F, total E (fun b => g (fun a => add (f a) (d b a)))=0%Z) :
    total (words E m) (fun w => (pay p (bill digit r (V w))*g (V w))%Z) = 0%Z.
Proof.
  assert (ne:E<>[]) by (pose proof (all O');intro e;rewrite e in *;contradiction).
  apply (cancellation (words E m) ne _
    (fun w b => (pay p (bill digit r (V w))*g (fun a => add (V w a) (d b a)))%Z)).
  - intro w. assert (sc:forall (u:list F) (c:Z) (f:F->Z),
        total u (fun b => (c*f b)%Z) = (c*total u f)%Z).
    { induction u; intros; [unfold total; simpl; ring|].
      rewrite total_cons, total_cons, IHu. ring. }
    rewrite (sc E _ (fun b => g (fun a => add (V w a) (d b a)))), zero. ring.
  - intro b. exact (clifford hm digit r p hs l g hg (d b) (fixr b)).
Qed.
Definition encode m (s:list (option F)) (w:list F) :=
  if Nat.eqb (length w) m then Some (map (V w) s) else None.
Theorem reject m s w (bad:length w<>m) : encode m s w = None.
Proof. unfold encode. rewrite (proj2 (Nat.eqb_neq _ _) bad). reflexivity. Qed.
Definition keep (b:F) (l:list F) :=
  match l with [] => [] | a::t => if eqF a b then [t] else [] end.
Theorem gauge a s (h:NoDup (a::s)) (b:F) :
    Permutation (flat_map (fun w =>
      if eqF (V w a) b then [map (V w) s] else []) (words E (S (length s))))
      (words E (length s)).
Proof.
  assert (aux:forall (W:list (list F)) (l:list F), NoDup l ->
    flat_map (keep b) (flat_map (fun c => map (cons c) W) l) =
    if in_dec eqF b l then W else []).
  { intros W l d. induction d as [|c l hc hd ih]; [reflexivity|].
    simpl flat_map. rewrite flat_map_app, ih.
    assert (block:flat_map (keep b) (map (cons c) W) = if eqF c b then W else []).
    { clear ih. destruct (eqF c b) as [e|e]; induction W; simpl; try reflexivity; destruct (eqF c b); simpl; congruence. }
    rewrite block. destruct (eqF c b), (in_dec eqF b l), (in_dec eqF b (c::l));
      simpl in *; try rewrite app_nil_r; intuition congruence. }
  pose proof (Permutation_flat_map (keep b) (mds h eq_refl)) as p.
  assert (right:flat_map (keep b) (words E (length (a::s))) = words E (length s)).
  { simpl. rewrite aux by assumption. destruct (in_dec eqF b E); auto. exfalso; auto. }
  rewrite right in p.
  assert (left:forall W, flat_map (keep b) (map (fun w => map (V w) (a::s)) W) =
    flat_map (fun w => if eqF (V w a) b then [map (V w) s] else []) W).
  { induction W as [|w W ih]; [reflexivity|]. simpl in ih |- *. now rewrite ih. }
  rewrite left in p. exact p.
Qed.
Theorem family m (size:2*m<=S (length E)) :
   exists L:list (option F), NoDup L /\ length L=2*m /\
     forall s, incl s L -> NoDup s -> length s=m ->
     Permutation (map (fun w => map (V w) s) (words E m)) (words E m).
Proof.
  destruct deck_ok as [d e]. exists (firstn (2*m) deck). repeat split.
  - apply (NoDup_app_remove_r _ (skipn (2*m) deck)). now rewrite firstn_skipn.
  - apply firstn_length_le. lia.
  - intros. now apply mds.
Qed.
End Geometry.

Theorem no_descent {A:Type} (label:A->Z) (shift:A->A)
    (inj:forall a b, label a = label b -> a=b) (a:A) (h:shift a<>a) :
    label (shift a) <> label a.
Proof. intro e. apply h. now apply inj. Qed.

Open Scope Z_scope.
Definition radial (a b c u v:Z) := (4*a+b)*u+(b+4*c)*v.
Definition quartic (a b c u v:Z) := a*u*u+b*u*v+c*v*v.
Theorem obstruction : (forall u v, radial 1 (-4) 1 u v = 0) /\
    forall n:Z, 0<n -> n*quartic 1 (-4) 1 1 1 <> 0.
Proof. unfold radial,quartic. split; intros; [ring|lia]. Qed.
Theorem nasik3 (a b c d e f g h i k:Z)
    (r:a+b+c=k) (u:a+d+g=k) (v:a+e+i=k) (w:a+f+h=k)
    (j:b+e+h=k) (l:b+f+g=k) (t:b+d+i=k) : a=b.
Proof. lia. Qed.
Close Scope Z_scope.

Definition square (x y:nat) := 1 + (x+2*y) mod 5 + 5*((2*x+y) mod 5).
Definition line (b u v:nat) := list_sum (map (fun t => square (u*t) (b+v*t)) (seq 0 5)).
Theorem nasik5 :
  forallb (fun n => existsb (Nat.eqb n)
    (flat_map (fun x => map (square x) (seq 0 5)) (seq 0 5))) (seq 1 25) = true /\
  forallb (fun b => Nat.eqb (list_sum (map (square b) (seq 0 5))) 65 &&
    Nat.eqb (line b 1 0) 65 && Nat.eqb (line b 1 1) 65 &&
    Nat.eqb (line b 1 4) 65)%bool (seq 0 5) = true.
Proof. split; reflexivity. Qed.

Theorem zonal (c:list Z) (r:Z) (h:fold_right Z.add 0%Z c=0%Z) :
    total c (fun a => (a*r)%Z) = 0%Z.
Proof.
  assert (aux:forall l:list Z, total l (fun a => (a*r)%Z) =
    (fold_right Z.add 0%Z l*r)%Z).
  { induction l; unfold total in *; simpl in *; [reflexivity|rewrite IHl; ring]. }
  rewrite aux,h. reflexivity.
Qed.
Theorem odd_mode {A:Type} (s:list A) (u v:A->nat)
    (h:list_sum (map (fun a => u a+v a) s) mod 2=1) : exists a, u a <> v a.
Proof.
  induction s as [|a s ih]; [discriminate|].
  destruct (Nat.eq_dec (u a) (v a)) as [e|ne]; [|now exists a].
  apply ih. change ((u a+v a+list_sum (map (fun a => u a+v a) s)) mod 2=1) in h.
  replace (u a+v a) with (v a*2) in h by lia.
  rewrite Nat.add_comm, Nat.Div0.mod_add in h by lia. exact h.
Qed.

Definition sample := map
  (encode 0 1 (fun a b => (a+b) mod 3) (fun a b => (a*b) mod 3)
    2 [Some 0;Some 1;Some 2;None]) (words [0;1;2] 2).
Example known_code : sample =
  [Some [0;0;0;0];Some [0;1;2;1];Some [0;2;1;2];
   Some [1;1;1;0];Some [1;2;0;1];Some [1;0;2;2];
   Some [2;2;2;0];Some [2;0;1;1];Some [2;1;0;2]].
Proof. reflexivity. Qed.

Theorem affine_limit {B:Type} (e s:list B) (all:forall b, In b e) (d:NoDup s)
    (size:S (length e)=length s) : False.
Proof. pose proof (NoDup_incl_length d (l':=e) (fun b _ => all b)). lia. Qed.

Fixpoint radix {A:Type} (q:nat) (d:A->nat) (s:list A) :=
  match s with [] => 0 | a::t => d a+q*radix q d t end.
Theorem labels {A:Type} (q:nat) (d:A->nat) (small:forall a, d a<q)
    (inj:forall a b,d a=d b -> a=b) (s:list A) :
    1+radix q d s <= q^length s /\
    forall t, length t=length s -> 1+radix q d s=1+radix q d t -> s=t.
Proof.
  induction s as [|a s [bound ih]].
  - split; [simpl;auto|intros [|b l]; congruence || discriminate].
  - split.
    + cbn [length Nat.pow radix]. specialize (small a). nia.
    + intros [|b t] ht e; [discriminate|].
      simpl length in ht. cbn [radix] in e.
      pose proof (small a). pose proof (small b).
      assert (h:radix q d s=radix q d t) by nia.
      f_equal; [apply inj|apply ih]; congruence || lia.
Qed.
Print Assumptions labels.
Print Assumptions affine_limit.
Print Assumptions interpolate.
Print Assumptions projection.
Print Assumptions moments.
Print Assumptions mds.
Print Assumptions family.
Print Assumptions distance.
Print Assumptions cauchy.
Print Assumptions clifford.
Print Assumptions slices.
Print Assumptions harmonic.
Print Assumptions gauge.
Print Assumptions no_descent.
Print Assumptions zonal.
Print Assumptions odd_mode.
Print Assumptions obstruction.
Print Assumptions nasik3.
Print Assumptions nasik5.
Print Assumptions reject.
Print Assumptions known_code.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Set Extraction File Comment "Alice dealt a polynomial to each guest. ""One chair short!"" cried the Hatter.
Alice seated Infinity, then swapped the tea labels. Any m guests still saw
every deal once, so even raising the bill to a power made no difference.
PUNCH LINE: clifford
Not claimed: Equal radii give a spherical design of strength four.".
Extraction "Code.ml" sample encode words radix bill pay square line.
