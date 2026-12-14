(*
The proof, as a joke (Alice in Wonderland metaphorologicalaughter; Contrary Rigor, rule 6)

The Queen of Hearts had a cube with p^m cells on every side, p a prime of at least seventeen, and she demanded that every row,
every column, every pillar, every diagonal of every square slice and all four great diagonals (3n^2 + 6n + 4 lines in all)
give the same total, and the same total of squares, of cubes, and so on up to the P-th powers.
"Write each cell's address in base p," said the Hatter, "and stir the digits with my matrix. Each of its rows is a point of the
moment curve (1, t, t^2, ..., t^(m-1)) times one of three weights: (1,3,9), (9,1,3) or (3,9,1)."
"But walking a line backwards spoils the digits," said Alice.
"Not at all," said the Queen. "Counting down from p^m - 1 just turns every digit d into p - 1 - d. Nobody ever borrows."
"And which way do you walk?" asked the Caterpillar.
"Each step goes -1, 0 or +1 along each axis," said Alice, "so every digit of the answer moves by (d1 + 3 d2 + 9 d3) times a
point of the curve. And d1 + 3 d2 + 9 d3 is a balanced-ternary numeral with a digit that is not zero, so it is never zero;
and it is at most 13, smaller than seventeen, so the prime cannot swallow it either."
"Then Vandermonde shuffles the deck," said the Dormouse, waking up. "Any m points of the moment curve are independent, so on
every line any m digits of the answer run through all their values equally often."
"And digits that are shuffled that fairly," said Alice, "give equal sums of k-th powers for every k up to m. So every line
agrees, all the way up to P."
The Queen worked out the matrix's determinant, 676, which is 4 times 169 and no multiple of any prime from seventeen upwards,
so every number from 1 to n^3 turned up exactly once.
"What a perfectly ridiculous cube," she said.
"Precisely," said Alice. PUNCH LINE: perfectCube (and primeOrder; infiniteOrders for a garden that never ends).

Plainly: for every prime p >= 17 and every m with 1 <= m and 3m <= p, this file proves that the cube of order n = p^m defined
here is a bijection onto 1..n^3, and that for every P <= m all 3n^2 + 6n + 4 Boyer lines (rows, columns, pillars, the main
diagonals of every orthogonal slice, the 4 space diagonals) have equal sums of k-th powers for k = 1..P (perfectCube,
primeOrder). So for every P there are infinitely many orders with a perfect P-multimagic cube (infiniteOrders). Bertrand's
postulate places such an order within a factor 2^m above any target size (sizeBound).
What is NOT claimed: that p >= 17 or 3m <= p is necessary (smaller primes need other weights); anything about broken
(pandiagonal, Nasik) diagonals; and novelty against all literature. Finite-field linear maps were used for multimagic SQUARES
by Derksen, Eggermont and van den Essen (2007), and our literature check for cubes is not finished. Standard axioms only, with
no sorry, admit, native_decide or new axiom.
*)
From Coq Require Import ZArith Znumtheory List Permutation Lia Ring.
Import ListNotations.
Open Scope Z_scope.
Set Implicit Arguments.

Definition total {A} (l:list A) (f:A->Z) :=
  fold_right (fun x s => f x + s) 0 l.
Lemma extT {A} (l:list A) (f g:A->Z) :
  (forall x, In x l -> f x = g x) -> total l f = total l g.
Proof. induction l; simpl; intros; auto. rewrite H, IHl; simpl; auto. Qed.
Lemma addT {A} (l:list A) (f g:A->Z) :
  total l (fun x => f x + g x) = total l f + total l g.
Proof. induction l; simpl; lia. Qed.
Lemma mulT {A} (l:list A) (a:Z) (f:A->Z) :
  total l (fun x => a * f x) = a * total l f.
Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.
Lemma swapT {A B} (l:list A) (r:list B) (f:A->B->Z) :
 total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)).
Proof.
 induction l; simpl.
 - induction r; simpl; auto.
 - change (total r (f a) + total l (fun x => total r (f x)) = total r (fun y => f a y + total l (fun x => f x y))).
   rewrite addT, IHl. reflexivity.
Qed.
Lemma permT {A} (l r:list A) (f:A->Z) :
  Permutation l r -> total l f = total r f.
Proof. intro H; induction H; simpl; lia. Qed.
Lemma mapT {A B} (l:list A) (f:A->B) (g:B->Z) :
 total (map f l) g = total l (fun x => g (f x)).
Proof. induction l; simpl; congruence. Qed.

Fixpoint power (a:Z) (n:nat) := match n with O=>1 | S k=> a*power a k end.
Section OA.
Context {X I:Type} (xs:list X) (is:list I) (m:nat).
Variable (a b:X->I->Z).
Hypothesis unif : forall s, incl s is -> (length s <= m)%nat ->
 forall F:list Z -> Z,
 total xs (fun x => F (map (a x) s)) = total xs (fun x => F (map (b x) s)).
Definition score (c:X->I->Z) x := 1 + total is (c x).
Theorem uniformPowers k : forall s, incl s is -> (k+length s <= m)%nat ->
 forall F:list Z -> Z,
 total xs (fun x => F (map (a x) s) * power (score a x) k) =
 total xs (fun x => F (map (b x) s) * power (score b x) k).
Proof.
 induction k; intros s H B F.
 - simpl power. apply (@unif s H B (fun l => F l * 1)).
 - assert (step:forall c:X->I->Z,
     total xs (fun x => F (map (c x) s) * power (score c x) (S k)) =
     total xs (fun x => F (map (c x) s) * power (score c x) k) +
     total is (fun i => total xs (fun x => (F (map (c x) s) * c x i) * power (score c x) k))).
   { intro c. rewrite <- (swapT xs is (fun x i => (F (map (c x) s) * c x i) * power (score c x) k)).
     rewrite <- addT. apply extT. intros x _.
     rewrite (extT is _ (fun i => (F (map (c x) s) * power (score c x) k) * c x i)) by (intros;ring).
     rewrite mulT. simpl power. unfold score. ring. }
   rewrite step,step. f_equal.
   + apply IHk; auto; lia.
   + apply extT. intros i Hi. refine (@IHk (i::s) _ _ (fun l => F (tl l)*hd 0 l)).
     * intros j [<-|Hj];auto.
     * simpl;lia.
Qed.
End OA.

Lemma ndmap {A B} (f:A->B) (l:list A) : NoDup l ->
 (forall x y, In x l -> In y l -> f x=f y -> x=y) -> NoDup (map f l).
Proof.
 induction 1; simpl; intros; constructor.
 - intro E. apply in_map_iff in E as [y [e h]]. apply H. replace x with y; auto.
 - apply IHNoDup. intros;apply H1; simpl;auto.
Qed.
Definition enum n := map Z.of_nat (seq 0 (Z.to_nat n)).
Lemma inside x n : In x (enum n) <-> 0 <= x < n.
Proof.
 unfold enum. rewrite in_map_iff. split.
 - intros [a [<- h]]. apply in_seq in h. lia.
 - intro h. exists (Z.to_nat x). rewrite in_seq. lia.
Qed.
Lemma lenE n : length (enum n) = Z.to_nat n.
Proof. unfold enum. rewrite map_length,seq_length. auto. Qed.
Lemma ndE n : NoDup (enum n).
Proof. apply ndmap;[apply seq_NoDup|intros;lia]. Qed.

Section Field.
Variable p:Z.
Hypothesis hp:prime p.
Hypothesis big:17<=p.
Lemma pos:0<p. Proof. lia. Qed.
Lemma small z : -p<z<p -> (p|z) -> z=0.
Proof. intros H [k E]. destruct (Z.lt_trichotomy k 0) as [h|[h|h]];nia. Qed.
Lemma cancel a b : ~(p|a) -> (p|a*b) -> (p|b).
Proof. intros N H. destruct (prime_mult _ hp _ _ H); tauto. Qed.
Lemma md a b : a mod p = b mod p <-> (p|a-b).
Proof.
 rewrite <- Z.mod_divide by lia. rewrite Zminus_mod.
 split; intro h.
 - rewrite h,Z.sub_diag,Z.mod_0_l;lia.
 - apply Z.mod_divide in h;[|lia].
   pose proof (Z.mod_pos_bound a p pos). pose proof (Z.mod_pos_bound b p pos).
   apply small in h;lia.
Qed.

Definition tail (f:nat->Z) i := f (S i).
Fixpoint ev n (f:nat->Z) t :=
 match n with O=>0 | S k=>f O+t*ev k (tail f) t end.
Fixpoint quotient n (f:nat->Z) a (i:nat) : Z :=
 match n with O=>0 | S k=> match i with
 | O => ev (S k) (tail f) a
 | S j => quotient k (tail f) a j end end.
Lemma diff n f a t : ev (S n) f t - ev (S n) f a =
 (t-a)*ev n (quotient n f a) t.
Proof.
 revert f. induction n;intro f.
 - simpl;ring.
 - specialize (IHn (tail f)).
   change (f O + t*ev (S n) (tail f) t - (f O+a*ev (S n) (tail f) a) =
    (t-a)*(ev (S n) (tail f) a+t*ev n (quotient n (tail f) a) t)).
   replace (ev (S n) (tail f) t) with ((t-a)*ev n (quotient n (tail f) a) t + ev (S n) (tail f) a) by lia. ring.
Qed.
Lemma recover n f a : (p|ev (S n) f a) ->
 (forall i,(i<n)%nat -> (p|quotient n f a i)) ->
 forall i,(i<S n)%nat -> (p|f i).
Proof.
 revert f. induction n;intros f H Q [|i] hi;try lia.
 - simpl in H. replace (f O) with (f O+a*0) by ring; auto.
 - specialize (Q O ltac:(lia)).
   change (p|ev (S n) (tail f) a) in Q.
   destruct Q as [u U]. destruct H as [v V].
   change (f O+a*ev (S n) (tail f) a=v*p) in V.
   exists (v-a*u). rewrite U in V.
   replace (f O) with (v*p-a*(u*p)) by lia. ring.
 - apply (IHn (tail f)); auto.
   + exact (Q O ltac:(lia)).
   + intros j hj. exact (Q (S j) ltac:(lia)).
   + lia.
Qed.

Lemma vandermonde l : NoDup l -> Forall (fun t=>0<=t<p) l ->
 forall f, (forall t, In t l -> (p|ev (length l) f t)) ->
 forall i, (i<length l)%nat -> (p|f i).
Proof.
 induction 1 as [|a l N D IH]; intros B f E; simpl;[intros;lia|].
 inversion B as [|? ? A C]; subst.
 apply (@recover (length l) f a); [apply E;left;auto|].
 apply IH; auto. intros t T.
 apply (cancel (a:=t-a)).
 - intro H. assert (0<=t<p) by (rewrite Forall_forall in C;auto).
   apply small in H;[apply N;replace a with t by lia;auto|lia].
 - rewrite <- diff. apply Z.divide_sub_r;apply E;simpl;auto.
Qed.

Fixpoint digit (x:Z) i :=
 match i with O=>x mod p | S j=>digit (x/p) j end.
Lemma d0 x i : 0<=digit x i<p.
Proof. revert x;induction i; intro; simpl; [apply Z.mod_pos_bound;lia|auto]. Qed.
Lemma pp m : 0 < power p m.
Proof. induction m;simpl;nia. Qed.
Lemma down m x : 0<=x<power p (S m) -> 0<=x/p<power p m.
Proof. simpl;intros. split;[apply Z.div_pos|apply Z.div_lt_upper_bound];nia. Qed.
Lemma identical m x y : 0<=x<power p m -> 0<=y<power p m ->
 (forall i,(i<m)%nat -> (p|digit x i-digit y i)) -> x=y.
Proof.
 revert x y; induction m;intros x y X Y E;[simpl in *;lia|].
 assert (x/p=y/p) by (apply IHm;[apply down|apply down|intros i hi;apply (E (S i))];auto;lia).
 specialize (E O ltac:(lia)). simpl in E. apply small in E; [|pose proof (d0 x O); pose proof (d0 y O); simpl in *;lia].
 pose proof (Z.div_mod x p ltac:(lia)). pose proof (Z.div_mod y p ltac:(lia)).
 match goal with A:x=_ |- _ => rewrite H in A end. lia.
Qed.
Lemma revD m x : 0<=x<power p m ->
 forall i,(i<m)%nat -> digit (power p m-1-x) i = p-1-digit x i.
Proof.
 revert x. induction m;intros x X i hi;[lia|].
 pose proof (Z.mod_pos_bound x p pos).
 assert (A:power p (S m)-1-x = p*(power p m-1-x/p)+(p-1-x mod p)).
 { simpl. pose proof (Z.div_mod x p ltac:(lia)). lia. }
 rewrite A. destruct i;simpl digit.
 - rewrite Z.add_comm,(Z.mul_comm p),Z.mod_add by lia. apply Z.mod_small;lia.
 - rewrite Z.add_comm,(Z.mul_comm p),Z.div_add by lia.
   rewrite (Z.div_small (p-1-x mod p)) by lia. rewrite Z.add_0_l.
   apply IHm;[apply down|];auto;lia.
Qed.
Definition T := (Z*Z*Z)%type.
Definition lin (w:T) x y z := let '(a,b,c):=w in a*x+b*y+c*z.
Definition dot w (x:T) := let '(a,b,c):=x in lin w a b c.
Definition A:T := (1,3,9).
Definition B:T := (9,1,3).
Definition C:T := (3,9,1).
Definition dirs:list T :=
 [(1,0,0);(0,1,0);(0,0,1);(1,1,0);(1,-1,0);(1,0,1);(1,0,-1);
 (0,1,1);(0,1,-1);(1,1,1);(1,1,-1);(1,-1,1);(1,-1,-1)].
Definition good w := In w [A;B;C].
Lemma scales w d : good w -> In d dirs -> ~(p|dot w d).
Proof.
 intros W D. assert (-13<=dot w d<=13 /\ dot w d<>0).
 { destruct W as [<-|[<-|[<-|[]]]];
   repeat (destruct D as [<-|D];[vm_compute;intuition discriminate|]); contradiction. }
 intro H'. apply small in H';lia.
Qed.
Lemma weights x y z : (forall w, good w -> (p|lin w x y z)) ->
 (p|x) /\ (p|y) /\ (p|z).
Proof.
 intro H. destruct (H A ltac:(left;auto)) as [a U].
 destruct (H B ltac:(right;left;auto)) as [b V].
 destruct (H C ltac:(right;right;left;auto)) as [c W].
 unfold A,B,C,lin in U,V,W.
 assert (N:~(p|26)).
 { replace 26 with (2*13) by reflexivity. intro e.
   destruct (prime_mult _ hp _ _ e) as [h|h]; apply small in h;lia. }
 repeat split; apply (cancel _ N).
 - exists (3*b-a). rewrite Z.mul_sub_distr_r,<- Z.mul_assoc,<-V,<-U. ring.
 - exists (3*c-b). rewrite Z.mul_sub_distr_r,<- Z.mul_assoc,<-W,<-V. ring.
 - exists (3*a-c). rewrite Z.mul_sub_distr_r,<- Z.mul_assoc,<-U,<-W. ring.
Qed.

Definition coef (u:T) i := let '(x,y,z):=u in (digit x i,digit y i,digit z i).
Definition rows := (Z*T)%type.
Definition value m u (r:rows) := ev m (fun i=>dot (snd r) (coef u i)) (fst r) mod p.
Definition dif (u v:T) := let '(x,y,z):=u in let '(a,b,c):=v in (x-a,y-b,z-c).
Lemma evsub n f g t :
 ev n (fun i=>f i-g i) t=ev n f t-ev n g t.
Proof.
 revert f g. induction n;intros; [reflexivity|].
 change (f O-g O+t*ev n (fun i=>tail f i-tail g i) t= f O+t*ev n (tail f) t-(g O+t*ev n (tail g) t)).
 rewrite IHn. ring.
Qed.
Lemma evsame n f g t : (forall i,(i<n)%nat -> f i=g i) -> ev n f t=ev n g t.
Proof.
 revert f g; induction n;intros; simpl; auto.
 rewrite H by lia. f_equal. f_equal. apply IHn. intros;apply H;lia.
Qed.
Lemma evmul n c f t : ev n (fun i=>c*f i) t=c*ev n f t.
Proof.
 revert f. induction n;intros;[simpl;ring|].
 change (c*f O+t*ev n (fun i=>c*tail f i) t=c*(f O+t*ev n (tail f) t)).
 rewrite IHn; ring.
Qed.
Definition valid m (x:T) := let '(a,b,c):=x in
  0<=a<power p m /\ 0<=b<power p m /\ 0<=c<power p m.
Definition track m d a s := if d =? 0 then a else if d =? 1 then s else power p m-1-s.
Definition line m (d a:T) s := let '(u,v,w):=d in let '(x,y,z):=a in
 (track m u x s,track m v y s,track m w z s).
Lemma trackdiff m d a s t i :
 (d=0 \/ d=1 \/ d= -1) -> 0<=s<power p m -> 0<=t<power p m -> (i<m)%nat ->
 digit (track m d a s) i-digit (track m d a t) i=d*(digit s i-digit t i).
Proof.
 intros [-> | [-> | ->]] H E I; unfold track; cbn [Z.eqb Pos.eqb];try ring.
 rewrite !revD by auto;ring.
Qed.
Lemma affine m d a s t w :
 In d dirs -> 0<=s<power p m -> 0<=t<power p m ->
 forall i, (i<m)%nat ->
 dot w (coef (line m d a s) i)-dot w (coef (line m d a t) i) =
 dot w d*(digit s i-digit t i).
Proof.
 destruct d as [[u v] z],a as [[x y] b],w as [[j k] h].
 intros D S' T' i I.
 assert ((u=0 \/ u=1 \/ u= -1) /\ (v=0 \/ v=1 \/ v= -1) /\ (z=0 \/ z=1 \/ z= -1)).
 { repeat (destruct D as [E|D];[inversion E;auto 8|]);contradiction. }
 unfold dot,coef,line,lin.
 pose proof (@trackdiff m u x s t i ltac:(tauto) S' T' I) as U.
 pose proof (@trackdiff m v y s t i ltac:(tauto) S' T' I) as V.
 pose proof (@trackdiff m z b s t i ltac:(tauto) S' T' I) as Z'.
 replace (digit (track m u x s) i) with (digit (track m u x t) i+u*(digit s i-digit t i)) by lia.
 replace (digit (track m v y s) i) with (digit (track m v y t) i+v*(digit s i-digit t i)) by lia.
 replace (digit (track m z b s) i) with (digit (track m z b t) i+z*(digit s i-digit t i)) by lia. ring.
Qed.

Definition proper (l:list rows) :=
 NoDup (map fst l) /\ Forall (fun x=>0<=x<p) (map fst l) /\ Forall (fun r=>good (snd r)) l.
Lemma uniform m d a s t l : proper l -> length l=m -> In d dirs ->
 0<=s<power p m -> 0<=t<power p m ->
 (forall r, In r l -> value m (line m d a s) r=value m (line m d a t) r) -> s=t.
Proof.
 intros [N [B' W]] L D S' T' E. apply (@identical m s t S' T').
 replace m with (length (map fst l)) by (rewrite map_length;auto).
 apply vandermonde;auto. intros z I. apply in_map_iff in I as [r [<- R]].
 replace (length (map fst l)) with m by (rewrite map_length;auto). rewrite Forall_forall in W.
 apply (cancel _ (scales (W r R) D)).
 rewrite <- evmul. specialize (E r R). unfold value in E.
 apply md in E. rewrite <- evsub in E.
 erewrite <- evsame; [exact E|]. apply affine;auto.
Qed.

Fixpoint pack (l:list rows) (f:rows->Z) :=
 match l with []=>0 | r::rs=>f r+p*pack rs f end.
Lemma packRange l f : (forall r, In r l -> 0<=f r<p) -> 0<=pack l f<power p (length l).
Proof.
 induction l; simpl;intros;[lia|].
 specialize (IHl ltac:(intros; apply H;auto)). specialize (H a ltac:(auto)). nia.
Qed.
Lemma packInj l f g :
 (forall r, In r l -> 0<=f r<p) -> (forall r, In r l -> 0<=g r<p) ->
 pack l f=pack l g -> forall r, In r l -> f r=g r.
Proof.
 induction l; simpl;intros F G E r R;[contradiction|].
 assert (f a=g a).
 { specialize (F a ltac:(auto)). specialize (G a ltac:(auto)).
   assert (p|f a-g a) by (exists (pack l g-pack l f);nia).
   apply small in H;lia. }
 destruct R as [<-|R]; auto. apply IHl; auto;try (intros; auto);nia.
Qed.
Definition cube m l u := pack l (value m u).
Lemma crange m l u : 0<=cube m l u<power p (length l).
Proof. apply packRange;intros;apply Z.mod_pos_bound;lia. Qed.
Definition balanced (m:nat) (l:list rows) :=
 forall w, good w -> exists ts, length ts=m /\ NoDup ts /\
 Forall (fun z=>0<=z<p) ts /\ forall z, In z ts -> In (z,w) l.
Lemma invert m l u v : balanced m l -> valid m u -> valid m v ->
 cube m l u=cube m l v -> u=v.
Proof.
 intros B' U V E.
 assert (H:forall w, good w -> forall i,(i<m)%nat ->
   (p|dot w (coef u i)-dot w (coef v i))).
 { intros w W. destruct (B' w W) as [ts [L [N [R F]]]].
   rewrite <- L. apply vandermonde;auto. rewrite L. intros z Z'.
   rewrite evsub. apply md.
   exact (@packInj l (value m u) (value m v)
     ltac:(intros;apply Z.mod_pos_bound;lia) ltac:(intros;apply Z.mod_pos_bound;lia) E (z,w) (F _ Z')). }
 destruct u as [[x y] z],v as [[a b] c]. unfold valid in U,V.
 assert (Q:forall i,(i<m)%nat -> (p|digit x i-digit a i) /\ (p|digit y i-digit b i) /\ (p|digit z i-digit c i)).
 { intros i I. apply weights. intros [[j k] h] W. specialize (H _ W i I).
   unfold dot,coef,lin in H. unfold lin.
   replace (j*(digit x i-digit a i)+k*(digit y i-digit b i)+h*(digit z i-digit c i))
    with ((j*digit x i+k*digit y i+h*digit z i)-(j*digit a i+k*digit b i+h*digit c i)) by ring. auto. }
 f_equal; [f_equal|]; apply (@identical m);try tauto;intros i I; specialize (Q i I);tauto.
Qed.

Definition eqr (a b:rows) : {a=b}+{a<>b}.
Proof. unfold rows,T. repeat decide equality. Defined.
Fixpoint place (l:list rows) (r:rows) : Z :=
 match l with []=>0 | x::xs=> if eqr x r then 1 else p*place xs r end.
Fixpoint get (l:list rows) (r:rows) (n:Z) : Z :=
 match l with []=>0 | x::xs=> if eqr x r then n mod p else get xs r (n/p) end.
Lemma unpack l f r : In r l -> (forall x, In x l -> 0<=f x<p) ->
 get l r (pack l f)=f r.
Proof.
 induction l; simpl;[tauto|]. intros R F. pose proof (F a (or_introl eq_refl)) as B'.
 destruct (eqr a r) as [-> | N].
 - rewrite Z.mul_comm,Z.mod_add by lia. apply Z.mod_small;auto.
 - rewrite Z.mul_comm,Z.div_add by lia. rewrite Z.div_small by lia.
   rewrite Z.add_0_l. apply IHl; [tauto|intros;apply F;auto].
Qed.
Lemma expand l f : NoDup l ->
 pack l f=total l (fun r=>place l r*f r).
Proof.
 induction 1;simpl;auto. destruct (eqr x x);[|congruence].
 rewrite IHNoDup. rewrite <- mulT.
 f_equal;[ring|]. apply extT. intros r R. destruct (eqr x r);[subst;tauto|ring].
Qed.
Lemma ndinv {X Y} (l:list X) (f:X->Y) : NoDup (map f l) ->
 forall x y, In x l -> In y l -> f x=f y -> x=y.
Proof.
 induction l; simpl;[tauto|].
 intros H x y [<-|X'] [<-|Y'] e; inversion H;subst;auto.
 - exfalso. apply H2. rewrite e. apply in_map;auto.
 - exfalso. apply H2. rewrite <- e. apply in_map;auto.
Qed.
Lemma subproper l u : proper l -> incl u l -> NoDup u -> proper u.
Proof.
 intros [N [B' G]] H U. split.
 - apply ndmap;auto. intros. eapply ndinv; eauto.
 - split;rewrite Forall_forall in *;intros;[apply B';apply incl_map with u|apply G]; auto.
Qed.
Lemma fill (l s:list rows) k : NoDup l -> incl s l -> (length s<=k<=length l)%nat ->
 exists u, incl s u /\ incl u l /\ NoDup u /\ length u=k.
Proof.
 intros N I K.
 assert (H:forall n t, NoDup t -> incl t l -> (length t+n=k)%nat ->
  exists u, incl t u /\ incl u l /\ NoDup u /\ length u=k).
 { induction n;intros t D S' L.
   - exists t;repeat split;auto;try apply incl_refl;lia.
   - assert (E:exists r, In r l /\ ~In r t).
     { assert (Y:~incl l t) by (intro E;pose proof (NoDup_incl_length N E);lia).
       clear -Y. induction l;[exfalso;apply Y;intros x []|].
       destruct (in_dec eqr a t).
       - destruct IHl as [x [X' Y']];[intro J;apply Y;intros z [<-|Z'];auto|].
         exists x;split;[right|];auto.
       - exists a;split;[left|];auto. }
     destruct E as [r [R M]].
     destruct (IHn (r::t) ltac:(constructor;auto)
       ltac:(intros x [<-|X'];auto) ltac:(simpl;lia)) as [u [U V]].
     exists u;split;auto. intros x X'. apply U;right;auto. }
 assert (J:incl (nodup eqr s) l) by (intros x X';apply I;apply nodup_In in X';auto).
 pose proof (@NoDup_incl_length _ _ s (NoDup_nodup eqr s)
   (ltac:(intros x X';apply nodup_In in X';exact X'))).
 destruct (H (k-length (nodup eqr s))%nat _ (NoDup_nodup eqr s) J ltac:(lia))
   as [u [U V]]. exists u;split;auto. intros x X'. apply U;apply nodup_In;auto.
Qed.

Definition cells m := let e:=enum (power p m) in list_prod (list_prod e e) e.
Lemma ndapp {X} (l r:list X) : NoDup l -> NoDup r ->
 (forall a,In a l->In a r->False) -> NoDup (l++r).
Proof.
 induction 1; simpl; auto. intros D I. constructor.
 - rewrite in_app_iff;intro H';destruct H';[tauto|eapply I;eauto].
 - apply IHNoDup;auto. intros a A1 A2. apply (I a);auto.
Qed.
Lemma ndprod {X Y} (l:list X) (r:list Y) : NoDup l -> NoDup r -> NoDup (list_prod l r).
Proof.
 induction 1;simpl;intros;[constructor|]. apply ndapp;auto.
 - apply ndmap;auto;intros;congruence.
 - intros [a b] E F. apply in_map_iff in E as [t [e h]].
   apply in_prod_iff in F; inversion e;subst;tauto.
Qed.
Lemma inCells m x : In x (cells m) <-> valid m x.
Proof.
 destruct x as [[a b] c]. unfold cells,valid. rewrite !in_prod_iff,!inside. tauto.
Qed.
Lemma plusP a b : power p (a+b)=power p a*power p b.
Proof. induction a;[change (power p b=1*power p b);ring|change (p*power p (a+b)=p*power p a*power p b);rewrite IHa;ring]. Qed.
Lemma onto m l : balanced m l -> length l=(3*m)%nat ->
 Permutation (map (cube m l) (cells m)) (enum (power p (3*m))).
Proof.
 intros B' L. apply NoDup_Permutation_bis.
 - apply ndmap;[repeat first [apply ndprod|apply ndE]|].
   intros u v U V. apply invert;auto;apply inCells;auto.
 - unfold cells. cbv zeta. rewrite (map_length (cube m l)). unfold T. rewrite !prod_length,!lenE.
   replace (3*m)%nat with (m+m+m)%nat by lia.
   rewrite !plusP,!Z2Nat.inj_mul; pose proof (pp m);nia.
 - intros x H. apply in_map_iff in H as [u [<- U]]. apply inside. rewrite <- L. apply crange.
Qed.

Definition term m l d a s r := place l r * value m (line m d a s) r.
Lemma distribution m l d a s u : proper u -> length u=m -> In d dirs -> incl s u ->
 forall F:list Z -> Z,
 total (enum (power p m)) (fun x => F (map (term m l d a x) s)) =
 total (enum (power p m)) (fun y => F (map (fun r=>place l r*get u r y) s)).
Proof.
 intros U L D I F.
 let z:= constr:(fun x=>cube m u (line m d a x)) in
 assert (Q:Permutation (map z (enum (power p m))) (enum (power p m))).
 { apply NoDup_Permutation_bis.
   - apply ndmap;[apply ndE|].
     intros x y X Y E. apply inside in X,Y.
     apply (@uniform m d a x y u);auto.
     exact (@packInj u (value m (line m d a x)) (value m (line m d a y))
       ltac:(intros;apply Z.mod_pos_bound;lia) ltac:(intros;apply Z.mod_pos_bound;lia) E).
   - rewrite map_length;lia.
   - intros y Y. apply in_map_iff in Y as [x [<- H]]. apply inside.
     pose proof (crange m u (line m d a x)). rewrite L in H0. auto. }
 symmetry. erewrite <- (permT _ Q). rewrite mapT.
 apply extT. intros x _. f_equal. apply map_ext_in. intros r R. unfold term,cube.
 rewrite unpack;auto. intros;apply Z.mod_pos_bound;lia.
Qed.
Definition Perfect m l P :=
 forall k,(1<=k<=P)%nat -> exists S, forall d a, In d dirs -> valid m a ->
 total (enum (power p m)) (fun x=>power (1+cube m l (line m d a x)) k)=S.

Theorem perfectCube m l P :
 (1<=m)%nat -> Z.of_nat (3*m)<=p -> (P<=m)%nat ->
 length l=(3*m)%nat -> proper l -> balanced m l ->
 Permutation (map (cube m l) (cells m)) (enum (power p (3*m))) /\ Perfect m l P.
Proof.
 intros M Size PM L H B'. split;[apply onto;auto|].
 assert (N:NoDup l) by (apply (NoDup_map_inv fst);apply H).
 intros k K.
 set (d0':=(1,0,0)). set (a0:=(0,0,0)).
 exists (total (enum (power p m)) (fun x=>power (1+cube m l (line m d0' a0 x)) k)).
 intros d a D Va.
 assert (U:forall s, incl s l -> (length s<=m)%nat -> forall F:list Z->Z,
  total (enum (power p m)) (fun x=>F (map (term m l d a x) s)) =
  total (enum (power p m)) (fun x=>F (map (term m l d0' a0 x) s))).
 { intros s I B'' F. destruct (@fill l s m N I ltac:(lia)) as [u [J [R [Nu Lu]]]].
   pose proof (subproper H R Nu) as U.
   rewrite (@distribution m l d a s u U Lu D J F).
   symmetry;apply distribution;auto. left;auto. }
 pose proof (@uniformPowers _ _ (enum (power p m)) l m _ _ U k []
    ltac:(intros x []) ltac:(simpl;lia) (fun _=>1)) as Q.
 assert (E:forall b c x, 1+cube m l (line m b c x)=score l (term m l b c) x).
 { intros. unfold score,term,cube. rewrite expand by auto. auto. }
 rewrite (extT _ _ (fun x=>1*power (score l (term m l d a) x) k))
   by (intros;rewrite E;ring).
 rewrite Q. apply extT. intros;rewrite E;ring.
Qed.
End Field.
Print Assumptions uniformPowers.
Print Assumptions perfectCube.

Definition block (s m:nat) (w:T) := map (fun i=>(Z.of_nat i,w)) (seq s m).
Definition standard m := block 0 m A ++ block m m B ++ block (m+m) m C.
Lemma points s m w : map fst (block s m w)=map Z.of_nat (seq s m).
Proof. unfold block. rewrite map_map;auto. Qed.
Lemma blockGood s m w : good w -> Forall (fun r:rows=>good (snd r)) (block s m w).
Proof. intro W. apply Forall_forall. intros x X. apply in_map_iff in X as [a [<- _]]. auto. Qed.

Definition HasCube p m P := exists l,
 Permutation (map (cube p m l) (cells p m)) (enum (power p (3*m))) /\ Perfect p m l P.
Theorem primeOrder p m P : prime p -> 17<=p -> (1<=m)%nat ->
 Z.of_nat (3*m)<=p -> (P<=m)%nat -> HasCube p m P.
Proof.
 intros hp big hm size hP.
 assert (F: map fst (standard m) = map Z.of_nat (seq 0 (3*m))).
 { unfold standard. rewrite !map_app,!points,<- !map_app.
   replace (3*m)%nat with (m+(m+m))%nat by lia.
   rewrite (seq_app m (m+m) 0), (seq_app m m (0+m)). reflexivity. }
 assert (G:forall s:nat,(s+m<=3*m)%nat ->
   NoDup (map Z.of_nat (seq s m)) /\ Forall (fun z=>0<=z<p) (map Z.of_nat (seq s m))).
 { intros s H. split;[apply ndmap;[apply seq_NoDup|intros;lia]|].
   apply Forall_forall;intros x X. apply in_map_iff in X as [a [<- E]].
   apply in_seq in E;lia. }
 exists (standard m). apply perfectCube;auto.
 - apply (f_equal (@length Z)) in F. rewrite !map_length,seq_length in F;auto.
 - unfold proper. rewrite F. split;[apply ndmap;[apply seq_NoDup|intros;lia]|]. split.
   + apply Forall_forall;intros x X. apply in_map_iff in X as [a [<- E]].
     apply in_seq in E;lia.
   + unfold standard. rewrite !Forall_app. repeat split;apply blockGood;unfold good;simpl;auto.
 - intros w W.
   assert (J:exists s,(s+m<=3*m)%nat /\ incl (block s m w) (standard m)).
   { unfold standard. destruct W as [<-|[<-|[<-|[]]]].
     - exists O;split;[lia|apply incl_appl;apply incl_refl].
     - exists m;split;[lia|apply incl_appr;apply incl_appl;apply incl_refl].
     - exists (m+m)%nat;split;[lia|apply incl_appr;apply incl_appr;apply incl_refl]. }
   destruct J as [s [S' I]]. destruct (G s S') as [N R].
   exists (map Z.of_nat (seq s m)). split;[rewrite map_length,seq_length;auto|].
   split;auto. split;auto. intros z Z'. apply I. apply in_map_iff in Z' as [a [<- H]].
   apply in_map_iff. exists a;auto.
Qed.

Lemma factor n : 1<n -> exists p, prime p /\ (p|n).
Proof.
 assert (H:forall b:nat, forall x,1<x<=Z.of_nat b -> exists p,prime p /\ (p|x)).
 { induction b; intros x X; [lia|]. destruct (prime_dec x) as [P|P].
   - exists x;split;auto;apply Z.divide_refl.
   - destruct (not_prime_divide x ltac:(lia) P) as [a [A' E]].
     destruct (IHb a ltac:(lia)) as [q [Q R]]. exists q;split;auto.
     eapply Z.divide_trans;eauto. }
 intro h; apply (H (Z.to_nat n));lia.
Qed.
Fixpoint fac (n:nat) := match n with O=>1 | S k=>Z.of_nat (S k)*fac k end.
Lemma large n : exists p, prime p /\ Z.of_nat n < p.
Proof.
 assert (F:1<=fac n /\ forall z,1<=z<=Z.of_nat n -> (z|fac n)).
 { induction n;[simpl;split;[lia|intros;lia]|].
   change (1<=Z.of_nat (S n)*fac n /\ forall z,1<=z<=Z.of_nat (S n)->(z|Z.of_nat (S n)*fac n)).
   destruct IHn as [L R]. split;[nia|]. intros z Z'.
   destruct (Z.eq_dec z (Z.of_nat (S n))) as [->|N].
   - apply Z.divide_factor_l.
   - apply Z.divide_mul_r. apply R;lia. }
 destruct F as [L R]. destruct (@factor (fac n+1) ltac:(lia)) as [p [P E]].
 exists p;split;auto. pose proof (@prime_ge_2 _ P).
 destruct (Z_lt_ge_dec (Z.of_nat n) p);auto.
 pose proof (Z.divide_sub_r _ _ _ E (R p ltac:(lia))) as D.
 replace (fac n+1-fac n) with 1 in D by ring. destruct D as [k K].
 destruct (Z.lt_trichotomy k 0) as [h|[h|h]];nia.
Qed.

Theorem infiniteOrders (P:nat) (N:Z) :
 exists p m, prime p /\ N<power p m /\ HasCube p m P.
Proof.
 destruct (large (Z.to_nat N + 17 + 3*S P)) as [q [Q L]].
 exists q,(S P). split;auto. split.
 - change (N<q*power q P). pose proof (@pp q ltac:(lia) P). nia.
 - apply primeOrder;auto;lia.
Qed.
Print Assumptions primeOrder.
Print Assumptions infiniteOrders.

Lemma monotone a b n : 0<=a<=b -> 0<=power a n<=power b n.
Proof.
 intro H. induction n;[simpl;lia|].
 change (0<=a*power a n<=b*power b n). nia.
Qed.
Lemma prodPower a b n : power (a*b) n=power a n*power b n.
Proof.
 induction n;[reflexivity|].
 change (a*b*power (a*b) n=a*power a n*(b*power b n)).
 rewrite IHn. ring.
Qed.
(* The prime interval is an explicit premise here. *)
Theorem sizeBound P m N b :
 (1<=m)%nat -> (P<=m)%nat -> 16<=b -> Z.of_nat (3*m)<=b+1 ->
 N<power (b+1) m -> (exists q, prime q /\ b<q<=2*b) ->
 exists q,prime q /\ N<power q m /\ power q m<=power 2 m*power b m /\ HasCube q m P.
Proof.
 intros M H B' L R [q [Q I]].
 exists q. rewrite <- prodPower. split;auto.
 split;[pose proof (@monotone (b+1) q m ltac:(lia));lia|].
 split;[apply monotone;lia|apply primeOrder;auto;lia].
Qed.
Print Assumptions sizeBound.
