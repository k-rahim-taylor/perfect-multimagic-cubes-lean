(*
The proof, as a joke (Alice in Wonderland metaphorologicalaughter; Contrary Rigor, rule 6)

The Queen wanted a perfect P-multimagic cube of EVERY large size p^d, for every prime p, and she wanted it before tea.
"A cube that is too small has too few digits to share," said the Hatter, "but a big one has more digits than it has bad lines."
"Count them," said Alice. On every Boyer line a digit map can only fail in a few ways, about 27 (3d)^P p^P of them, and once
27 (3d)^P p^P + 1 < p^d there are more good choices than bad ones, so some choice avoids every bad line. That was `sufficient`.
"Then two neighbours are enough," said the Dormouse, waking. "Seeds of orders p^a and p^(a+1) multiply to every p^d with d at
least a(a+1), because two neighbouring numbers make every large total, as coins of 4 and 5 pay any bill from 12 up." Multiplying
cubes keeps them magic (`compose`), so `fromSeeds` gave every large power, and that was `allLargePowers`.
"And bases that are not prime?" asked the Caterpillar. "Split the base into primes, take a magic cube for each prime power, and
multiply," said Alice. That was `anyBase`. "And a cube close to any size I like?" said the Queen. "Powers of the base come as close
to any ratio as you wish," said Alice, and that was `ratioToOne`. The small primes 3, 5, 7 and 11 the Hatter simply wrote down and
checked line by line (`cert3_5`, `cert5_4`, `cert7_4`, `cert5_6`, `cert7_6`, `cert3_8`, `curveSeeds`).
"Every large power, of every prime, in every base," said the Queen. "Precisely," said Alice. PUNCH LINE: allLargePowers.

Plainly: for every prime p and every P, all sufficiently large d give a Boyer-perfect P-multimagic cube of order p^d (all
3n^2 + 6n + 4 lines; equal sums of k-th powers for k = 1..P); the same holds for every integer base b > 1 (anyBase); orders exist
within any ratio above a target (ratioToOne); explicit certificates cover orders 3^5, 5^4, 7^4, 5^6, 7^6, 3^8 and 11^3.
What is NOT claimed: an optimal threshold d; the borderline cases (p, m, P) = (3, 7, 4) and (7, 5, 4), which remain open;
pandiagonal (Nasik) lines; novelty against all literature. Standard axioms only, with no sorry, admit, native_decide or new axiom.
*)
From Coq Require Import List Arith Lia Permutation.
From Coq Require Import ZArith Znumtheory.
Open Scope nat_scope.
Set Warnings "-deprecated-syntactic-definition".
Import ListNotations.
Set Implicit Arguments.

Fixpoint total {A : Type} (l : list A) (f : A -> nat) :=
  match l with [] => 0 | x::t => f x + total t f end.

Lemma total_ext {A} (l : list A) f g :
  (forall x, In x l -> f x = g x) -> total l f = total l g.
Proof.
  induction l; simpl; intros H; auto.
Qed.
#[local] Instance total_morph {A} (l : list A) : Morphisms.Proper (Morphisms.respectful (Morphisms.pointwise_relation A eq) eq) (total l).
Proof. intros f g H. apply total_ext. auto. Qed.

Lemma total_add {A} (l : list A) (f g : A -> nat) :
  total l (fun x => f x + g x) = total l f + total l g.
Proof. induction l; simpl; lia. Qed.

Lemma total_swap {A B} (l : list A) (r : list B) (f : A -> B -> nat) :
  total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)).
Proof.
  induction l; simpl.
  - induction r; simpl; auto.
  - rewrite total_add, IHl. reflexivity.
Qed.

Lemma total_perm {A} (l r : list A) (f : A -> nat) :
  Permutation l r -> total l f = total r f.
Proof. induction 1; simpl; lia. Qed.

Theorem oneBased {A} (l : list A) (f g : A -> nat) P
  (E : forall k, k <= P -> total l (fun x => f x ^ k) = total l (fun x => g x ^ k)) :
  forall k, k <= P ->
    total l (fun x => (f x + 1)^k) = total l (fun x => (g x + 1)^k).
Proof.
  assert (H : forall k j, k+j <= P ->
    total l (fun x => f x ^ j * (f x + 1)^k) =
    total l (fun x => g x ^ j * (g x + 1)^k)).
  { induction k; intros j Hj.
    - simpl. setoid_rewrite Nat.mul_1_r. apply E; lia.
    - assert (R : forall a, a^j * (a+1)^S k =
                      a^(S j) * (a+1)^k + a^j * (a+1)^k) by (intro; simpl; ring).
      setoid_rewrite R. rewrite !total_add, !IHk by lia. reflexivity. }
  intros k Hk. specialize (H k 0 ltac:(lia)).
  simpl in H. setoid_rewrite Nat.add_0_r in H. exact H.
Qed.

Definition point := (nat*nat*nat)%type.
Inductive axis (n : nat) : (nat -> nat) -> Prop :=
| fixed i : i < n -> axis n (fun _ => i)
| forward : axis n (fun i => i)
| backward : axis n (fun i => n-1-i).
Definition line n (l : nat -> point) :=
  exists a b c, axis n a /\ axis n b /\ axis n c /\
    (a 0 <> a (n-1) \/ b 0 <> b (n-1) \/ c 0 <> c (n-1)) /\
    forall i, l i = (a i,b i,c i).
Definition points n :=
  flat_map (fun i => flat_map (fun j => map (fun k => (i,j,k)) (seq 0 n))
     (seq 0 n)) (seq 0 n).
Definition normal n (f : point -> nat) :=
  Permutation (map f (points n)) (seq 0 (n^3)).
Definition Magic P n :=
  exists f, normal n f /\ forall k, k <= P -> forall l r, line n l -> line n r ->
    total (seq 0 n) (fun i => (f (l i)+1)^k) =
    total (seq 0 n) (fun i => (f (r i)+1)^k).
Definition product {A} (s : list A) (d : A -> point -> nat) x :=
  fold_right (fun j z => d j x * z) 1 s.
Definition uniform {A} n P (d : A -> point -> nat) :=
  forall l r, line n l -> line n r -> forall s : list A, length s <= P ->
    Permutation (map (fun i => map (fun j => d j (l i)) s) (seq 0 n))
                (map (fun i => map (fun j => d j (r i)) s) (seq 0 n)).

Lemma total_map {A B} (l : list A) (f : A -> B) (g : B -> nat) :
  total (map f l) g = total l (fun x => g (f x)).
Proof. induction l; simpl; lia. Qed.

Lemma product_map {A} (d : A -> point -> nat) s x :
  fold_right Nat.mul 1 (map (fun j => d j x) s) = product s d x.
Proof. unfold product. induction s; simpl; congruence. Qed.

Lemma total_factor {A} (l : list A) (f : A -> nat) c :
  total l f * c = total l (fun i => f i * c).
Proof. induction l; simpl; nia. Qed.

Print Assumptions oneBased.
Definition prime p := 1 < p /\ forall a b, p = a*b -> a=1 \/ b=1.
Definition sizeTest P p d := 27*((3*d)^P*p^P)+1 < p^d.

Lemma dominates p (B : 1 < p) P : forall C, exists D, forall d,
    D <= d -> C*d^P < p^d.
Proof.
  induction P; intro C.
  - exists C. intros d H. simpl. pose proof (Nat.pow_gt_lin_r p d B). lia.
  - destruct (IHP (C*3^(S P))) as [D H].
    exists (2*(D+1)). intros d Hd.
    pose proof (Nat.div_mod d 2 ltac:(lia)) as T.
    pose proof (Nat.mod_upper_bound d 2 ltac:(lia)) as R.
    set (u:=d/2) in *. specialize (H u ltac:(lia)).
    assert (L : d <= 3*u) by lia.
    pose proof (Nat.pow_le_mono_l _ _ (S P) L) as F.
    rewrite Nat.pow_mul_l, (Nat.pow_succ_r' u) in F.
    eapply Nat.le_lt_trans; [exact (Nat.mul_le_mono_l _ _ C F)|].
    apply Nat.lt_le_trans with (p^(u+u)).
    + rewrite Nat.pow_add_r. pose proof (Nat.pow_gt_lin_r p u B).
      replace (C * (3 ^ S P * (u * u ^ P))) with ((C * 3 ^ S P * u ^ P)*u) by ring.
      apply Nat.mul_lt_mono; auto.
    + apply Nat.pow_le_mono_r; lia.
Qed.

Theorem eventualTest P p (B : 1 < p) : exists D, forall d, D <= d -> sizeTest P p d.
Proof.
  destruct (dominates B P (27*3^P*p^P+1)) as [D H].
  exists (S D). intros d Hd. specialize (H d ltac:(lia)).
  unfold sizeTest. rewrite Nat.pow_mul_l.
  pose proof (Nat.pow_nonzero d P ltac:(lia)).
  apply Nat.le_lt_trans with ((27*3^P*p^P+1)*d^P); [|exact H].
  replace ((27*3^P*p^P+1)*d^P) with (27*(3^P*d^P*p^P)+d^P) by ring.
  lia.
Qed.

Definition PrimeStep P := forall p d, prime p -> sizeTest P p d -> Magic P (p^d).
Definition ClosedProduct P := forall x y, Magic P x -> Magic P y -> Magic P (x*y).
Definition eventual P b := exists D, forall d, D <= d -> Magic P (b^d).

(* Mixed radix products and reversal. *)
Definition R := seq 0.
Lemma memR i n : In i (R n) <-> i<n.
Proof. unfold R. rewrite in_seq. lia. Qed.
Lemma lenR n : length (R n) = n.
Proof. apply seq_length. Qed.
Lemma onto_perm {A} (l:list A) (f:A->nat) n :
  length l = n -> (forall i, i<n -> exists x, In x l /\ f x=i) ->
  Permutation (map f l) (R n).
Proof.
  intros L H. symmetry. apply NoDup_Permutation_bis.
  - apply seq_NoDup.
  - rewrite map_length,lenR. lia.
  - intros i I. apply memR in I. apply in_map_iff. firstorder.
Qed.
Lemma inside n x y z : In (x,y,z) (points n) <-> x<n /\ y<n /\ z<n.
Proof.
  unfold points. rewrite in_flat_map. split.
  - intros (i&I&H). apply in_flat_map in H. destruct H as (j&J&H).
    apply in_map_iff in H. destruct H as (k&E&K). inversion E; subst.
    rewrite in_seq in *. lia.
  - intros (X&Y&Z). exists x. split; [apply memR;auto|].
    apply in_flat_map. exists y. split; [apply memR;auto|]. apply in_map,memR;auto.
Qed.
Lemma flat_len {A B} (l:list A) (f:A->list B) n :
  (forall x, length (f x)=n) -> length (flat_map f l)=length l*n.
Proof. intro H. induction l; [reflexivity|]. cbn [flat_map length]. rewrite app_length,H,IHl. reflexivity. Qed.
Lemma npoints n : length (points n)=n^3.
Proof.
  unfold points. rewrite flat_len with (n:=n*n), seq_length; [simpl;ring|].
  intro. rewrite flat_len with (n:=n),seq_length;auto. intro. rewrite map_length,seq_length. auto.
Qed.
Lemma onto_normal n f : normal n f -> forall i, i<n^3 ->
  exists x y z, x<n /\ y<n /\ z<n /\ f (x,y,z)=i.
Proof.
  intros H i L. apply memR in L. apply (Permutation_in _ (Permutation_sym H)) in L.
  apply in_map_iff in L. destruct L as ([[x y] z]&E&I). apply inside in I. firstorder.
Qed.
Lemma splitnum n m i : i<n*m -> i/m<n /\ i mod m<m /\ m*(i/m)+i mod m=i.
Proof.
  intro H. assert(m<>0) by nia. split; [apply Nat.div_lt_upper_bound;nia|].
  split;[apply Nat.mod_upper_bound;auto|symmetry;apply Nat.div_mod;auto].
Qed.
Definition coord (f:nat->nat) (x:point) := (f (fst(fst x)),f (snd(fst x)),f (snd x)).
Definition joined m (f g:point->nat) x :=
  m^3*f (coord (fun u=>u/m) x)+g (coord (fun u=>u mod m) x).
Lemma decomp m x y : y<m -> (m*x+y)/m=x /\ (m*x+y) mod m=y.
Proof. intro Y. split;symmetry;[eapply Nat.div_unique|eapply Nat.mod_unique];eauto. Qed.
Lemma joined_normal n m f g : normal n f -> normal m g -> normal (n*m) (joined m f g).
Proof.
  intros F G. apply onto_perm; [apply npoints|]. intros i H. rewrite Nat.pow_mul_l in H.
  destruct (splitnum _ _ H) as (U&V&W).
  destruct (onto_normal F U) as (x&y&z&X&Y&Z&E).
  destruct (onto_normal G V) as (a&b&c&A&B&C&D).
  exists (m*x+a,m*y+b,m*z+c). split; [apply inside;nia|].
  unfold joined,coord. cbn [fst snd].
  destruct (decomp x A), (decomp y B), (decomp z C). congruence.
Qed.
Definition moments P n (f g:nat->nat) :=
  forall k,k<=P -> total (R n) (fun i=>f i^k)=total (R n) (fun i=>g i^k).
Lemma affine P n f g (H:moments P n f g) a b :
  moments P n (fun i=>a*f i+b) (fun i=>a*g i+b).
Proof.
  assert (T:forall k j,k+j<=P ->
   total (R n) (fun i=>f i^j*(a*f i+b)^k)=total (R n) (fun i=>g i^j*(a*g i+b)^k)).
  { induction k; intros j L.
    - simpl. setoid_rewrite Nat.mul_1_r. apply H;lia.
    - assert (E:forall x,x^j*(a*x+b)^S k=x^S j*(a*x+b)^k*a+x^j*(a*x+b)^k*b)
        by (intro;simpl;ring).
      setoid_rewrite E. rewrite !total_add, <- !total_factor, !IHk by lia. reflexivity. }
  intro k. intro L. specialize (T k 0 ltac:(lia)). simpl in T. setoid_rewrite Nat.add_0_r in T. exact T.
Qed.
Lemma unshift P n (f g:nat->nat) a (H:moments P n (fun i=>f i+a) (fun i=>g i+a)) :
  moments P n f g.
Proof.
  assert (T:forall k j,k+j<=P ->
   total (R n) (fun i=>f i^k*(f i+a)^j)=total (R n) (fun i=>g i^k*(g i+a)^j)).
  { induction k; intros j L.
    - simpl. setoid_rewrite Nat.add_0_r. apply H;lia.
    - assert (E:forall x,x^k*(x+a)^S j=x^S k*(x+a)^j+x^k*(x+a)^j*a)
        by (intro;simpl;ring).
      pose proof (IHk (S j) ltac:(lia)) as J.
      setoid_rewrite E in J. rewrite !total_add, <- !total_factor, (IHk j) in J by lia. lia. }
  intros k L. specialize (T k 0 ltac:(lia)). simpl in T. setoid_rewrite Nat.mul_1_r in T. exact T.
Qed.
Definition moving n (a:nat->nat) := a 0 <> a (n-1).
Lemma split_axis n m a (N:1<n) (M:1<m) : axis (n*m) a ->
  exists b c, axis n b /\ axis m c /\
  (moving (n*m) a -> moving n b /\ moving m c) /\ forall x y,x<n -> y<m ->
    a (m*x+y)/m=b x /\ a (m*x+y) mod m=c y.
Proof.
  intro H. destruct H.
  - exists (fun _=>i/m),(fun _=>i mod m). destruct (splitnum _ _ H) as (L&U&_).
    split; [constructor;auto|]. split; [constructor;auto|]. unfold moving;auto.
  - exists (fun i=>i),(fun i=>i). split;[constructor|]. split;[constructor|].
    split; [unfold moving;lia|]. intros. apply decomp;auto.
  - exists (fun i=>n-1-i),(fun i=>m-1-i). split;[constructor|]. split;[constructor|].
    split;[unfold moving;lia|]. intros x y X Y.
    replace (n*m-1-(m*x+y)) with (m*(n-1-x)+(m-1-y)) by nia. apply decomp;lia.
Qed.
Lemma split_line n m l (N:1<n) (M:1<m) : line (n*m) l ->
  exists u v, line n u /\ line m v /\ forall x y,x<n -> y<m ->
    coord (fun t=>t/m) (l (m*x+y))=u x /\ coord (fun t=>t mod m) (l (m*x+y))=v y.
Proof.
  intros (a&b&c&A&B&C&D&E).
  destruct (split_axis N M A) as (i&i'&I&I'&U&U').
  destruct (split_axis N M B) as (j&j'&J&J'&V&V').
  destruct (split_axis N M C) as (k&k'&K&K'&W&W').
  unfold moving in *. exists (fun x=>(i x,j x,k x)),(fun y=>(i' y,j' y,k' y)).
  split; [exists i,j,k;repeat split;auto;destruct D as [D|[D|D]];[left;apply U;auto|right;left;apply V;auto|right;right;apply W;auto]|]. split; [exists i',j',k';repeat split;auto;destruct D as [D|[D|D]];[left;apply U;auto|right;left;apply V;auto|right;right;apply W;auto]|].
  intros x y X Y. rewrite E. unfold coord. cbn [snd fst].
  destruct (U' x y X Y),(V' x y X Y),(W' x y X Y). split;congruence.
Qed.
Lemma split_total n m f :
  total (R (n*m)) f=total (R n) (fun x=>total (R m) (fun y=>f (m*x+y))).
Proof.
  assert (E:forall b, total (seq b m) f=total (R m) (fun i=>f (b+i))).
  { intro b. assert (G:forall t a,total (seq (b+a) t) f=total (seq a t) (fun i=>f (b+i))).
    { induction t;intro a;[auto|]. simpl. rewrite <- Nat.add_succ_r,IHt. auto. }
    unfold R. rewrite <-G,Nat.add_0_r. auto. }
  assert (J:forall (l r:list nat) g,total (l++r) g=total l g+total r g)
    by (induction l;simpl;intros;[auto|rewrite IHl;lia]).
  induction n; [auto|]. rewrite Nat.mul_succ_l. unfold R in *.
  replace (S n) with (n+1) by lia. rewrite (seq_app (n*m) m 0), (seq_app n 1 0),!J,IHn. cbn [Nat.add seq total].
  rewrite Nat.add_0_r, (Nat.mul_comm n m). f_equal. apply E.
Qed.
Theorem compose P : ClosedProduct P.
Proof.
  intros n m F G.
  destruct n as [|[|n]];[exact F|rewrite Nat.mul_1_l;exact G|].
  destruct m as [|[|m]];[rewrite Nat.mul_0_r;exact G|rewrite Nat.mul_1_r;exact F|].
  set (a:=S(S n)). set (b:=S(S m)).
  assert (A:1<a) by (unfold a;lia). assert (B:1<b) by (unfold b;lia).
  destruct F as (f&F&H), G as (g&G&K).
  exists (joined b f g). split; [apply joined_normal;auto|].
  intros k L l r Hl Hr.
  destruct (split_line A B Hl) as (u&v&U&V&D).
  destruct (split_line A B Hr) as (u'&v'&U'&V'&D').
  apply (@unshift P (a*b) (fun i=>joined b f g (l i)+1)
    (fun i=>joined b f g (r i)+1) (b^3));auto.
  intros t T. rewrite !split_total.
  set (h:=fun x y=>(b^3*(f (u x)+1)+(g (v y)+1))^t).
  set (j:=fun x y=>(b^3*(f (u' x)+1)+(g (v' y)+1))^t).
  transitivity (total (R a) (fun x=>total (R b) (h x))).
  { apply total_ext. intros x X. apply total_ext. intros y Y. apply memR in X,Y.
    destruct (D x y X Y) as [Q W]. unfold joined,h. rewrite Q,W. f_equal;ring. }
  symmetry. transitivity (total (R a) (fun x=>total (R b) (j x))).
  { apply total_ext. intros x X. apply total_ext. intros y Y. apply memR in X,Y.
    destruct (D' x y X Y) as [Q W]. unfold joined,j. rewrite Q,W. f_equal;ring. }
  transitivity (total (R a) (fun x=>total (R b) (fun y=>(b^3*(f (u x)+1)+(g (v' y)+1))^t))).
  - unfold j. rewrite !total_swap with (l:=R a) (r:=R b). apply total_ext. intros y _.
    apply (affine (f:=fun x=>f (u' x)+1) (g:=fun x=>f (u x)+1) (P:=P));auto. intros i I;apply H;auto.
  - unfold h. apply total_ext. intros x _.
    assert (E:moments P b (fun y=>g (v' y)+1) (fun y=>g (v y)+1)) by (intros i I;apply K;auto).
    pose proof (affine E 1 (b^3*(f (u x)+1)) T) as J.
    assert (Q:forall z,1*z+b^3*(f (u x)+1)=b^3*(f (u x)+1)+z) by (intro;ring).
    setoid_rewrite Q in J. exact J.
Qed.
Print Assumptions compose.

(* Consecutive exponents also suffice via products, independently of the
   row construction. *)
Lemma positive_powers P n (M:Magic P n) i : 0<i -> Magic P (n^i).
Proof.
  destruct i; [lia|]. intro. clear H. induction i.
  - rewrite Nat.pow_1_r;auto.
  - rewrite Nat.pow_succ_r'. apply compose;auto.
Qed.
Theorem fromSeeds P p a d : 0<a -> Magic P (p^a) -> Magic P (p^(a+1)) ->
  a*(a+1)<=d -> Magic P (p^d).
Proof.
  intros A H G D.
  pose proof (Nat.div_mod d a ltac:(lia)) as E.
  pose proof (Nat.mod_upper_bound d a ltac:(lia)) as L.
  assert (K:a+1<=d/a) by (apply Nat.div_le_lower_bound;nia).
  set (u:=d/a-d mod a).
  assert (U:0<u) by (unfold u;lia).
  assert (J:d=a*u+(a+1)*(d mod a)) by (unfold u;nia).
  rewrite J,Nat.pow_add_r,!Nat.pow_mul_r.
  destruct (d mod a) eqn:R.
  - rewrite Nat.pow_0_r,Nat.mul_1_r. apply positive_powers;auto.
  - apply compose;apply positive_powers;auto;lia.
Qed.
Print Assumptions fromSeeds.

(* Abstract seed interface. Rows are encoded by natural numbers.
   proj t is the t-th direction. A fiber enumerator may include duplicates. *)
Record SeedSpace (p d : nat) := {
  addRow : nat -> nat -> nat;
  scaleRow : nat -> nat -> nat;
  proj : nat -> nat -> nat;
  fiber : nat -> nat -> list nat;
  coverFiber : forall t x, t < 13 -> x < p^(3*d) -> In x (fiber t (proj t x));
  sizeFiber : forall t y, length (fiber t y) <= p^(2*d)
}.

Lemma flat_bound {A B} (l : list A) (f : A -> list B) n :
  (forall x, length (f x) <= n) -> length (flat_map f l) <= length l*n.
Proof.
  intro H. induction l; [simpl;lia|].
  cbn [length flat_map]. rewrite app_length, Nat.mul_succ_l.
  rewrite Nat.add_comm. apply Nat.add_le_mono; auto.
Qed.

Section Seeds.
Variables p d P : nat.
Variable W : SeedSpace p d.
Definition extend (x : nat) (s : list nat) :=
  flat_map (fun c => map (addRow W (scaleRow W c x)) s) (seq 0 p).
Fixpoint span (l : list nat) : list nat :=
  match l with [] => [0] | x::r => extend x (span r) end.
Fixpoint sparse (l : list nat) (q : nat) : list nat :=
  match q with 0 => [0] | S k => flat_map (fun x => extend x (sparse l k)) l end.
Lemma extBound x s : length (extend x s) <= p*length s.
Proof.
  unfold extend.
  apply Nat.le_trans with (length (seq 0 p)*length s).
  - apply flat_bound. intros. rewrite map_length. auto.
  - rewrite seq_length. auto.
Qed.
Lemma spanBound l : length (span l) <= p^length l.
Proof.
  induction l; [simpl;auto|]. cbn [length span]. rewrite Nat.pow_succ_r'.
  eapply Nat.le_trans; [apply extBound|]. apply Nat.mul_le_mono_l;auto.
Qed.
Lemma sparseBound l q : length (sparse l q) <= (length l * p)^q.
Proof.
  induction q; [simpl;auto|]. cbn [sparse]. rewrite Nat.pow_succ_r', <- Nat.mul_assoc.
  apply flat_bound. intro. eapply Nat.le_trans; [apply extBound|]. apply Nat.mul_le_mono_l;auto.
Qed.

Definition forbidden (l : list nat) :=
  span l ++ flat_map (fun t => flat_map (fiber W t)
    (map (proj W t) (sparse (0::l) P))) (seq 0 13).
Inductive seeds : list nat -> Prop :=
| seed0 : seeds []
| seedS x l : seeds l -> x < p^(3*d) -> ~In x (span l) ->
    (forall t, t < 13 -> ~ In (proj W t x) (map (proj W t) (sparse (0::l) P))) ->
    seeds (x::l).

Lemma avoid (B : 1 < p) (T : sizeTest P p d) l (L : length l < 3*d) :
  length (forbidden l) < p^(3*d).
Proof.
  unfold forbidden. rewrite app_length.
  set (C := (3*d)^P*p^P).
  assert (H : length (sparse (0::l) P) <= C).
  { apply Nat.le_trans with ((length (0::l) * p)^P); [apply sparseBound|].
    unfold C. rewrite <- Nat.pow_mul_l. apply Nat.pow_le_mono_l. cbn [length]. nia. }
  assert (G : forall t, length (flat_map (fiber W t)
        (map (proj W t) (sparse (0::l) P))) <= C*p^(2*d)).
  { intro. eapply Nat.le_trans; [apply flat_bound, sizeFiber|].
    rewrite map_length. apply Nat.mul_le_mono_r;auto. }
  pose proof (flat_bound (seq 0 13) _ G) as F. rewrite seq_length in F.
  assert (U : 2*length (span l) <= p^(3*d)).
  { apply Nat.le_trans with (p^(S (length l))).
    - rewrite Nat.pow_succ_r'. apply Nat.mul_le_mono; [lia|apply spanBound].
    - apply Nat.pow_le_mono_r; lia. }
  assert (R : 26*C*p^(2*d) < p^(3*d)).
  { replace (3*d) with (d+2*d) by lia. rewrite Nat.pow_add_r.
    apply Nat.mul_lt_mono_pos_r; [pose proof (Nat.pow_nonzero p (2*d) ltac:(lia));lia|].
    unfold sizeTest in T. unfold C. lia. }
  rewrite <- Nat.mul_assoc in R. lia.
Qed.

Lemma buildSeeds (B : 1 < p) (T : sizeTest P p d) n : n <= 3*d ->
  exists l, length l = n /\ seeds l.
Proof.
  intro L. induction n; [exists []; split;constructor|].
  destruct (IHn ltac:(lia)) as (l&E&Sd).
  pose proof (avoid B T l ltac:(lia)) as H.
  assert (I : exists x, x < p^(3*d) /\ ~ In x (forbidden l)).
  { assert (C : ~ incl (seq 0 (p^(3*d))) (forbidden l)).
    { intro C. pose proof (NoDup_incl_length (seq_NoDup _ _) C). rewrite seq_length in *. lia. }
    clear H. assert (J : forall a : list nat, ~ incl a (forbidden l) ->
          exists x, In x a /\ ~ In x (forbidden l)).
      { induction a; intro N; [exfalso; apply N; intros x X; inversion X|].
        destruct (in_dec Nat.eq_dec a (forbidden l)).
        - destruct IHa as (y&Y&Z); [intro Q; apply N; apply incl_cons;auto|].
          exists y. simpl;auto.
        - exists a. simpl;auto. }
      destruct (J _ C) as (x&X&Y). apply in_seq in X. exists x; split; [lia|auto]. }
  destruct I as (x&X&Y). exists (x::l). split; [simpl;lia|].
  unfold forbidden in Y. constructor; auto.
  - intro Z. apply Y, in_or_app. auto.
  - intros t A Z. apply Y, in_or_app. right. apply in_flat_map. exists t.
    split; [apply in_seq; lia|]. apply in_flat_map. exists (proj W t x).
    split;auto. apply coverFiber;auto.
Qed.

End Seeds.
Print Assumptions avoid.
Print Assumptions buildSeeds.
Definition SeedBridge P :=
  forall p d, prime p -> 0 < d ->
  exists W : SeedSpace p d,
  forall l, length l = 3*d -> seeds P W l -> Magic P (p^d).


Open Scope nat_scope.
#[local] Existing Instances eqm_setoid Zplus_eqm Zminus_eqm Zmult_eqm Zopp_eqm.

(* Vectors are functions. Only the first m coordinates are used. *)
Definition vec := nat -> Z.
Definition zz := Z.of_nat.
Definition zero : vec := fun _=>0%Z.
Definition lin (c:Z) (x y:vec) : vec := fun i=>(c*x i+y i)%Z.
Fixpoint dot (m:nat) (a b:vec) : Z :=
  match m with O=>0%Z | S k=>(dot k a b+a k*b k)%Z end.
Lemma dl m c a b x : dot m (lin c a b) x=(c*dot m a x+dot m b x)%Z.
Proof. induction m;cbn [dot lin];[ring|rewrite IHm;unfold lin,zero;ring]. Qed.
Lemma dr m c a b x : dot m x (lin c a b)=(c*dot m x a+dot m x b)%Z.
Proof. induction m;cbn [dot lin];[ring|rewrite IHm;unfold lin,zero;ring]. Qed.
Lemma dz m x : dot m x zero=0%Z.
Proof. induction m;cbn [dot zero];[ring|rewrite IHm;unfold lin,zero;ring]. Qed.
Definition unit j : vec := fun i=>if Nat.eqb i j then 1%Z else 0%Z.
Lemma du m x j : j<m -> dot m x (unit j)=x j.
Proof.
  assert (G:forall n,n<=j -> dot n x (unit j)=0%Z).
  { induction n; [auto|]. intro. cbn [dot unit]. rewrite IHn by lia;unfold unit;rewrite (proj2 (Nat.eqb_neq n j) ltac:(lia)). ring. }
  induction m; [lia|]. intro L. cbn [dot unit].
  unfold unit at 2;destruct (Nat.eqb_spec m j);[subst;rewrite G by lia|rewrite IHm by lia];ring.
Qed.

(* The checker takes ordinary lists of natural residues. In square mode
   it needs only the branch keeping every row. *)
Open Scope bool_scope.
Definition row:=list nat.
Definition asvec (a:row) : vec := fun i=>zz (nth i a 0).
Definition tab n (f:nat->nat) := map f (R n).
Definition remrow p m (a:row) j (b:row) :=
  tab m (fun i=>(nth j a 0*nth i b 0+(p-nth j b 0 mod p)*nth i a 0) mod p).
Fixpoint test p m (square:bool) fuel t (l:list row) :=
  match fuel with O=>true|S f=>
  match l,t with
  |[],_ |_,0=>true
  |a::r,S k=>match find (fun j=>negb (nth j a 0 mod p =? 0)) (R m) with
    |None=>false |Some j=>test p m square f k (map (remrow p m a j) r) &&
       (square || test p m square f t r) end
  end end.
Definition dirs (p:nat) : list point :=
  let n:=p-1 in
  [(1,0,0);(0,1,0);(0,0,1);(1,1,0);(1,n,0);(1,0,1);(1,0,n);
   (0,1,1);(0,1,n);(1,1,1);(1,1,n);(1,n,1);(1,n,n)].
Definition along p m (s:point) (a:row) :=
  tab m (fun i=>(fst(fst s)*nth i a 0+snd(fst s)*nth (m+i) a 0+snd s*nth (m+m+i) a 0) mod p).
Definition check p m t (l:list row) :=
  (length l =? 3*m) && test p (3*m) true (3*m) (3*m) l &&
  forallb (fun s=>test p m false (3*m) t (map (along p m s) l)) (dirs p).

(* Arithmetic in the prime field uses congruence of integers. *)
Section Field.

Variable p:nat.
Let q:=zz p.
Hypothesis B:prime p.
Local Infix "==" := (eqm q) (at level 70).
Local Ltac ze := apply eqm_refl || (unfold eqm;f_equal;ring).
Lemma pos : 1<p.
Proof. exact (proj1 B). Qed.
Lemma qp : (1<q)%Z.
Proof. unfold q,zz. pose proof pos. lia. Qed.
Lemma inv a : ~ a==0%Z -> exists b,(b*a)%Z==1%Z.
Proof.
  assert (Q:Znumtheory.prime q).
  { apply prime_alt. split;[exact qp|]. intros n N [k E].
    assert (0<k)%Z by nia.
    assert (p=Z.to_nat n*Z.to_nat k).
    { unfold q,zz in E. rewrite <- Z2Nat.inj_mul by lia. rewrite Z.mul_comm,<-E,Nat2Z.id;auto. }
    destruct (proj2 B _ _ H0);nia. }
  intro H. assert (D:~ (q|a)%Z).
  { intro J. apply H. unfold eqm. rewrite Zmod_0_l. apply Z.mod_divide;[pose proof qp;lia|auto]. }
  destruct (rel_prime_bezout _ _ (rel_prime_sym _ _ (prime_rel_prime _ Q _ D))) as [u v E].
  exists u. unfold eqm. rewrite <-E,Z.mod_add by (pose proof qp;lia). auto.
Qed.
Definition same m (x y:vec) := forall i,i<m -> x i==y i.
Lemma dot_eq m x y a : same m x y -> dot m x a==dot m y a.
Proof.
  induction m;intro H;[reflexivity|]. cbn [dot].
  rewrite IHm by (intros i L;apply H;lia). rewrite (H m ltac:(lia)). reflexivity.
Qed.
Lemma dot_eqr m x y a : same m x y -> dot m a x==dot m a y.
Proof.
  induction m;intro H;[reflexivity|]. cbn [dot].
  rewrite IHm by (intros i L;apply H;lia). rewrite (H m ltac:(lia)). reflexivity.
Qed.
Definition red (a:Z) := Z.to_nat (a mod q).
Lemma red_lt a : red a<p.
Proof. unfold red. pose proof qp. pose proof (Z.mod_pos_bound a q ltac:(lia)). unfold q,zz in *;lia. Qed.
Lemma red_ok a : zz (red a)==a.
Proof. unfold zz,red. rewrite Z2Nat.id;[apply Zmod_eqm|apply Z.mod_pos_bound;pose proof qp;lia]. Qed.
Lemma red_eq a b : a==b -> red a=red b.
Proof. unfold red,eqm. congruence. Qed.
Lemma red_small n : n<p -> red (zz n)=n.
Proof. unfold red,q,zz. intros. rewrite Z.mod_small;lia. Qed.
Fixpoint pack m (x:vec) :=
  match m with O=>0 | S k=>pack k x+p^k*red (x k) end.
Definition dig n : vec := fun i=>zz (n/p^i mod p).
Lemma powpos m : 0<p^m.
Proof. pose proof pos. apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia. Qed.
Lemma pack_lt m x : pack m x<p^m.
Proof.
  induction m;[simpl;lia|]. cbn [pack]. rewrite Nat.pow_succ_r'. pose proof (red_lt (x m)). nia.
Qed.
Lemma pack_eq m x y : same m x y -> pack m x=pack m y.
Proof.
  induction m;[auto|]. intro H. cbn [pack]. rewrite IHm by (intros i L;apply H;lia).
  rewrite (red_eq (H m ltac:(lia)));auto.
Qed.
Lemma dig_pack m x : same m (dig (pack m x)) x.
Proof.
  induction m;intros i L;[lia|]. cbn [pack]. unfold dig.
  destruct (Nat.eq_dec m i).
  - subst. rewrite Nat.add_comm,Nat.mul_comm,Nat.div_add_l by (pose proof (powpos i);lia).
    rewrite Nat.div_small by apply pack_lt. rewrite Nat.add_0_r,Nat.mod_small by apply red_lt. apply red_ok.
  - assert (E:p^m=p^i*(p*p^(m-S i))).
    { rewrite <-Nat.pow_succ_r', <- Nat.pow_add_r. f_equal;lia. }
    rewrite E, Nat.add_comm,<-Nat.mul_assoc, Nat.mul_comm, Nat.div_add_l by (pose proof (powpos i);lia).
    rewrite <-Nat.mul_assoc, Nat.add_comm,(Nat.mul_comm p),Nat.mod_add by (pose proof pos;lia).
    apply IHm;lia.
Qed.
Lemma pack_sur m n : n<p^m -> exists x,pack m x=n.
Proof.
  revert n. induction m; intros n H;[exists zero;cbn [pack];simpl in H;lia|].
  rewrite Nat.pow_succ_r' in H. destruct (splitnum _ _ H) as (A&C&D).
  destruct (IHm _ C) as [x X].
  exists (fun i=>if i=?m then zz (n/p^m) else x i). cbn [pack].
  rewrite Nat.eqb_refl,red_small by auto. erewrite pack_eq with (y:=x).
  - rewrite X. lia.
  - intros i I. destruct (Nat.eqb_spec i m);[lia|reflexivity].
Qed.
Lemma pack_dig m n : n<p^m -> pack m (dig n)=n.
Proof. intro H. destruct (pack_sur _ H) as [x <-]. apply pack_eq,dig_pack. Qed.
Lemma dig0 i : dig 0 i=0%Z.
Proof. unfold dig. rewrite Nat.div_0_l,Nat.mod_0_l by (pose proof pos;pose proof (powpos i);lia). auto. Qed.
Lemma reverse m n : n<p^m -> same m (dig (p^m-1-n)) (fun i=>(-1-dig n i)%Z).
Proof.
  intro L. set (x:=dig n).
  set (y:=fun i=>(-1-x i)%Z).
  assert (H:forall r,pack r y+pack r x+1=p^r).
  { induction r;[auto|]. cbn [pack].
    assert (E:red (y r)+red (x r)+1=p).
    { assert (G:red (y r)=p-1-red (x r)).
      { rewrite <-red_small with (n:=p-1-red (x r)) by (pose proof pos;lia).
        apply red_eq. unfold y. pose proof (red_lt (x r)).
        replace (zz (p-1-red (x r))) with (-1-zz (red (x r))+1*q)%Z by (unfold zz,q;unfold zz;lia).
        rewrite (red_ok (x r)). unfold eqm. rewrite Z.mod_add by (pose proof qp;lia). auto. }
      pose proof (red_lt (x r));lia. }
    rewrite Nat.pow_succ_r'. nia. }
  specialize (H m). unfold x in H at 1. rewrite pack_dig in H by auto.
  replace (p^m-1-n) with (pack m y) by lia. apply dig_pack.
Qed.
Lemma shift m v : Permutation (map (fun i=>pack m (lin 1 v (dig i))) (R (p^m))) (R (p^m)).
Proof.
  apply onto_perm;[apply lenR|]. intros i I.
  exists (pack m (lin (-1) v (dig i))). split;[apply memR,pack_lt|].
  rewrite <- (pack_dig m I) at 2. apply pack_eq. intros j J. unfold lin at 1.
  rewrite (@dig_pack m _ j J). unfold lin. ze.
Qed.
Definition fit m x (a:vec) (y:Z) := dot m a x==y.
Definition Full m (l:list vec) := forall ys:list Z,length ys=length l ->
  exists x,Forall2 (fit m x) l ys.
Fixpoint comb m (l:list vec) (a:vec) : Prop :=
  match l with [] => forall t,dot m a t==0%Z
  |r::rs => exists (c:Z) b,comb m rs b /\
    forall t,dot m a t==(c*dot m r t+dot m b t)%Z end.
Lemma zeros m l x : Forall2 (fit m x) l (repeat 0%Z (length l)) ->
  forall a,In a l -> dot m a x==0%Z.
Proof.
  induction l as [|b l IH];intros H a I; [contradiction|]. inversion H;subst. destruct I as [<-|I];auto.
Qed.

(* Constructive separation using a unit target on the first row. *)
Lemma separate m l (F:Full m l) a :
  comb m l a \/ exists x, (forall b,In b l -> dot m b x==0%Z) /\ ~dot m a x==0%Z.
Proof.
  revert a. induction l as [|r l IH];intro a.
  - destruct (Forall_dec (fun i=>a i==0%Z) (fun i=>Z.eq_dec _ _) (R m)) as [E|E].
    + left. cbn [comb]. intro t. transitivity (dot m zero t).
      * apply dot_eq. intros i I. apply (proj1 (Forall_forall _ _) E),memR;auto.
      * clear E F. induction m;[reflexivity|]. cbn [dot]. rewrite IHm. unfold zero. ze.
    + right. assert (H:forall s,~Forall (fun i=>a i==0%Z) s -> exists i,In i s /\ ~a i==0%Z).
      { induction s;intro N;[exfalso;apply N;constructor|].
        destruct (Z.eq_dec (a a0 mod q) (0 mod q)) as [D|D].
        - destruct IHs as (i&I&U);[intro;apply N;constructor;auto|exists i;simpl;auto].
        - exists a0;simpl;auto. }
      destruct (H _ E) as (i&I&U). apply memR in I. exists (unit i). rewrite du by auto. simpl;tauto.
  - assert (G:Full m l).
    { intros ys E. destruct (F (0%Z::ys) ltac:(simpl;auto)) as [x X].
      inversion X;subst. exists x;auto. }
    destruct (F (1%Z::repeat 0%Z (length l)) ltac:(simpl;rewrite repeat_length;auto)) as [u U].
    inversion U as [|? ? ? ? R1 R2];subst. unfold fit in R1.
    pose proof (zeros R2) as Zs.
    specialize (IH G (lin (-dot m a u) r a)).
    destruct IH as [C|(x&X&D)].
    + left. exists (dot m a u),(lin (-dot m a u) r a). split;auto. intro t. rewrite dl. ze.
    + right. exists (lin (-dot m r x) u x). split.
      * intros b [<-|I];rewrite dr;[rewrite R1|rewrite (Zs b I),(X b I)];ze.
      * rewrite dr. rewrite dl in D.
        replace (-dot m r x * dot m a u + dot m a x)%Z with (-dot m a u *dot m r x+dot m a x)%Z by ring. auto.
Qed.
Lemma full_nil m : Full m [].
Proof. intros [|y ys] E;[exists zero;constructor|discriminate]. Qed.
Lemma extend_full m r l : Full m l -> ~comb m l r -> Full m (r::l).
Proof.
  intros F C [|y ys] E;[discriminate|]. injection E as E.
  destruct (F ys E) as [x X]. destruct (separate F r) as [D|(u&U&D)];[contradiction|].
  destruct (inv D) as [c H]. exists (lin (c*(y-dot m r x)) u x). constructor.
  - unfold fit. rewrite dr. replace (c*(y-dot m r x)*dot m r u)%Z with ((c*dot m r u)*(y-dot m r x))%Z by ring.
    rewrite H. ze.
  - clear F C E. induction X;[constructor|]. constructor.
    + unfold fit in *. rewrite dr,(U x0 (or_introl eq_refl)). transitivity (dot m x0 x);[ze|auto].
    + apply IHX. intros;apply U;simpl;auto.
Qed.
Inductive sub {A:Type} : list A -> list A -> Prop :=
| empty : sub [] []
| keep a l r : sub l r -> sub (a::l) (a::r)
| skip a l r : sub l r -> sub l (a::r).
Lemma sub_map {A D} (f:A->D) l r : sub l r -> sub (map f l) (map f r).
Proof. induction 1; simpl; constructor;auto. Qed.
Lemma sub_inv {A D} (f:A->D) r v : sub v (map f r) ->
  exists l,sub l r /\ v=map f l.
Proof.
  revert v. induction r;intros v H;inversion H;subst.
  - exists [];split;constructor.
  - match goal with J:sub _ (map f r) |- _ => destruct (IHr _ J) as [u [L ->]] end.
    exists (a::u);split;[constructor|];auto.
  - match goal with J:sub _ (map f r) |- _ => destruct (IHr _ J) as [l [L ->]] end. exists l;split;[constructor|];auto.
Qed.
Lemma sub_in {A} (l r:list A) : sub l r -> incl l r.
Proof. induction 1;intros i I;simpl in *;firstorder. Qed.
Definition Strong m t l := forall s,sub s l -> length s<=t -> Full m s.
Lemma transfer m (l:list vec) : forall r,Forall2 (same m) l r -> Full m l -> Full m r.
Proof.
  intros r E F ys L. assert (length r=length l) by (clear F L;induction E;simpl;congruence).
  destruct (F ys ltac:(lia)) as [x X]. exists x. clear H L F.
  revert ys X. induction E;intros ys X;inversion X;subst;constructor;auto.
  unfold fit in *. etransitivity;[symmetry;apply dot_eq;exact H|assumption].
Qed.
Lemma strong_transfer m t l r : Forall2 (same m) l r -> Strong m t l -> Strong m t r.
Proof.
  intros E F s S L.
  assert (G:exists u,sub u l /\ Forall2 (same m) u s /\ length u=length s).
  { clear F L. revert s S. induction E;intros s S;inversion S;subst.
    - exists [];repeat split;constructor.
    - match goal with J:sub _ _ |- _=>destruct (IHE _ J) as (u&A&C&D) end.
      exists (x::u). split;[constructor;auto|]. split;[constructor;auto|simpl;auto].
    - match goal with J:sub _ _ |- _=>destruct (IHE _ J) as (u&A&C&D) end.
      exists u. split;[constructor;auto|auto]. }
  destruct G as (u&A&C&D). eapply transfer;[exact C|apply F;auto;lia].
Qed.

(* Lift a solution of the eliminated system by correcting one coordinate. *)
Lemma pivot m a j (J:j<m) (N:~a j==0%Z) l :
  let e:=fun b=>lin (a j) b (lin (-b j) a zero) in
  Full m (map e l) -> Full m (a::l).
Proof.
  cbn zeta. intros F [|y ys] E;[discriminate|]. injection E as E.
  destruct (inv N) as [c C].
  set (z:=fun b=>lin (a j) b (lin (-b j) a zero)).
  assert (G:exists ts,length ts=length l /\ forall x,Forall2 (fit m x) (map z l) ts ->
    Forall2 (fit m (lin (c*(y-dot m a x)) (unit j) x)) l ys).
  { clear F. revert ys E. induction l as [|b l IH];intros [|u us] E;try discriminate.
    - exists [];split;auto.
    - injection E as E. destruct (IH us E) as (ts&T&D).
      exists ((a j*u-b j*y)%Z::ts). split;[simpl;auto|]. intros x X.
      inversion X as [|? ? ? ? H Ht];subst. constructor;[|auto].
      unfold fit,z in *. rewrite !dl in H.
      assert (R:dot m zero x=0%Z) by (clear;induction m;[auto|cbn [dot];rewrite IHm;unfold zero;ring]).
      rewrite R in H. rewrite dr,du by auto.
      transitivity (c*(a j*dot m b x+(-b j*dot m a x+0))+c*b j*y)%Z.
      + replace (c*(a j*dot m b x+(-b j*dot m a x+0))+c*b j*y)%Z
          with (c*(y-dot m a x)*b j+c*a j*dot m b x)%Z by ring. rewrite C. ze.
      + rewrite H. replace (c*(a j*u-b j*y)+c*b j*y)%Z with (c*a j*u)%Z by ring. rewrite C. ze. }
  destruct G as (ts&T&D). destruct (F ts ltac:(rewrite map_length;auto)) as [x X].
  exists (lin (c*(y-dot m a x)) (unit j) x). constructor;[|auto].
  unfold fit. rewrite dr,du by auto.
  replace (c*(y-dot m a x)*a j)%Z with (c*a j*(y-dot m a x))%Z by ring. rewrite C. ze.
Qed.
Lemma lookup n f i : i<n -> nth i (tab n f) 0=f i.
Proof.
  intro L. unfold tab,R. rewrite (nth_indep _ _ (f 0)) by (rewrite map_length,seq_length;auto).
  rewrite map_nth,seq_nth by auto. reflexivity.
Qed.
Lemma compat a : zz (a mod p)==zz a.
Proof. unfold zz. rewrite Nat2Z.inj_mod. apply Zmod_eqm. Qed.
Lemma cm p' : zz (p-p' mod p)==(-zz p')%Z.
Proof.
  unfold zz at 1. rewrite Nat2Z.inj_sub by (pose proof pos;pose proof (Nat.mod_upper_bound p' p ltac:(lia));lia).
  change ((q-zz (p' mod p))%Z==(-zz p')%Z). rewrite compat.
  replace (q-zz p')%Z with (-zz p'+1*q)%Z by ring. unfold eqm. rewrite Z.mod_add by (pose proof qp;lia). auto.
Qed.
Lemma rem_ok m a j b :
  same m (asvec (remrow p m a j b))
    (lin (asvec a j) (asvec b) (lin (-asvec b j) (asvec a) zero)).
Proof.
  intros i I. unfold asvec,remrow,lin,zero. rewrite lookup by auto.
  transitivity (zz (nth j a 0*nth i b 0+(p-nth j b 0 mod p)*nth i a 0));[apply compat|].
  unfold zz at 1. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul. fold zz. rewrite cm. ze.
Qed.

(* The fuel covers the full list. Each sublist selects a path in the tree. *)
Lemma test_ok m square f t l :
  length l<=f -> test p m square f t l=true ->
  forall s,sub s l -> length s<=t -> (square=true -> s=l) -> Full m (map asvec s).
Proof.
  revert t l. induction f;intros t l L H s S' T E.
  - destruct l;[inversion S';apply full_nil|simpl in L;lia].
  - destruct t as [|t]; [destruct s;[apply full_nil|simpl in T;lia]|].
    destruct l as [|a l];[inversion S';apply full_nil|].
    cbn [test] in H.
    destruct (find _ _) as [j|] eqn:D;[|discriminate].
    apply Bool.andb_true_iff in H. destruct H as [H G].
    apply find_some in D. destruct D as [J N]. apply memR in J.
    apply Bool.negb_true_iff,Nat.eqb_neq in N.
    assert (A:~asvec a j==0%Z).
    { intro U. apply N. unfold asvec,eqm,q,zz in U. rewrite Zmod_0_l,<-Nat2Z.inj_mod in U;lia. }
    cbn [length] in L. inversion S';subst.
    + cbn [map]. apply pivot with j;auto.
      match goal with W:sub ?v l |- _ =>
        pose proof (IHf t (map (remrow p m a j) l) ltac:(rewrite map_length;lia) H _ (sub_map (remrow p m a j) W)) as Y end.
      rewrite map_length in Y. cbn [length] in T.
      specialize (Y ltac:(lia) ltac:(intro R;specialize (E R);injection E as E;rewrite E;auto)).
      rewrite !map_map in *. eapply transfer;[|exact Y].
      clear - B. induction l0;constructor;auto using rem_ok.
    + destruct square.
      * specialize (E eq_refl). subst. exfalso.
        match goal with W:sub (a::l) l |- _ =>
          assert (M:forall (u v:list row),sub u v -> length u<=length v)
            by (intros u v Z;induction Z;simpl;lia);
          specialize (M _ _ W);simpl in M;lia end.
      * cbn in G. eapply (IHf (S t) l);[lia|exact G|eassumption|auto|discriminate].
Qed.

(* Conversion between three digit blocks and one vector of length 3m. *)
Definition cat m (x y:vec) : vec := fun i=>if i<?m then x i else y (i-m).
Definition triple m x y z := cat (m+m) (cat m x y) z.
Definition off m (x:vec) : vec := fun i=>x (m+i).
Lemma cat_left m x y i : i<m -> cat m x y i=x i.
Proof. unfold cat;intros;destruct (Nat.ltb_spec i m);lia. Qed.
Lemma cat_right m x y i : cat m x y (m+i)=y i.
Proof. unfold cat;destruct (Nat.ltb_spec (m+i) m);[lia|]. replace (m+i-m) with i by lia;auto. Qed.
Lemma dot_cat m n a x y : dot (m+n) a (cat m x y)=(dot m a x+dot n (off m a) y)%Z.
Proof.
  induction n.
  - rewrite Nat.add_0_r,Z.add_0_r.
    assert (E:forall k,k<=m -> dot k a (cat m x y)=dot k a x).
    { induction k;intro;[auto|]. cbn [dot]. rewrite IHk,cat_left by lia. auto. }
    apply E;lia.
  - rewrite Nat.add_succ_r. cbn [dot]. rewrite IHn,cat_right. unfold off;ring.
Qed.
Lemma dot3 m a x y z : dot (3*m) a (triple m x y z)=
  (dot m a x+dot m (off m a) y+dot m (off (m+m) a) z)%Z.
Proof. unfold triple. replace (3*m) with (m+m+m) by lia. rewrite !dot_cat. auto. Qed.
Definition projV m (s:point) (a:vec) :=
  lin (zz (fst(fst s))) a (lin (zz (snd(fst s))) (off m a)
    (lin (zz (snd s)) (off (m+m) a) zero)).
Lemma dot_zero m x : dot m zero x=0%Z.
Proof. induction m;[auto|cbn [dot];rewrite IHm;unfold zero;ring]. Qed.
Definition inp m (x:point) := triple m (dig (fst(fst x))) (dig (snd(fst x))) (dig (snd x)).
Lemma realize m (x:vec) : exists u,In u (points (p^m)) /\ same (3*m) (inp m u) x.
Proof.
  exists (pack m x,pack m (off m x),pack m (off (m+m) x)).
  split;[apply inside;repeat split;apply pack_lt|].
  intros i I. unfold inp,triple. cbn [fst snd].
  destruct (lt_dec i (m+m)).
  - rewrite cat_left by auto. destruct (lt_dec i m).
    + rewrite cat_left by auto. apply dig_pack;auto.
    + replace i with (m+(i-m)) by lia. rewrite cat_right.
      exact (@dig_pack m (off m x) (i-m) ltac:(lia)).
  - replace i with (m+m+(i-(m+m))) by lia. rewrite cat_right. exact (@dig_pack m (off (m+m) x) (i-(m+m)) ltac:(lia)).
Qed.
Lemma total_app {A} (l r:list A) g : total (l++r) g=total l g+total r g.
Proof. induction l;simpl;[auto|rewrite IHl;lia]. Qed.
Lemma digits m x : pack m x=total (R m) (fun i=>p^i*red (x i)).
Proof.
  induction m;[auto|]. cbn [pack]. rewrite IHm. unfold R.
  replace (S m) with (m+1) by lia. rewrite seq_app,total_app. cbn [seq total Nat.add]. now rewrite Nat.add_0_r.
Qed.
Definition piece m (l:list vec) i x := p^i*red (dot (3*m) (nth i l zero) (inp m x)).
Lemma normal_rows m l : length l=3*m -> Full (3*m) l ->
  normal (p^m) (fun x=>total (R (3*m)) (fun i=>piece m l i x)).
Proof.
  intros L F. apply onto_perm;[apply npoints|]. intros n N.
  rewrite <-Nat.pow_mul_r,Nat.mul_comm in N.
  destruct (F (map (dig n) (R (3*m))) ltac:(rewrite map_length,lenR;auto)) as [x X].
  destruct (realize m x) as (u&U&D). exists u;split;auto.
  unfold piece. rewrite <- (pack_dig _ N) at 1. rewrite digits.
  apply total_ext. intros i I. apply memR in I. f_equal. apply red_eq.
  etransitivity;[apply dot_eqr;exact D|].
  assert (G:forall a b,Forall2 (fit (3*m) x) a b ->
    forall j,j<length a -> fit (3*m) x (nth j a zero) (nth j b 0%Z)).
  { intros a b E. induction E;intros [|j] J;simpl in *;try lia;auto. apply IHE;lia. }
  pose proof (G _ _ X i ltac:(lia)) as H.
  rewrite (nth_indep _ _ (dig n 0)),map_nth in H by (rewrite map_length,lenR;auto).
  unfold R in H. rewrite seq_nth in H by auto. exact H.
Qed.
Lemma along_ok m s a : same m (asvec (along p m s a)) (projV m s (asvec a)).
Proof.
  intros i I. unfold asvec,along,projV,lin,off,zero. rewrite lookup by auto.
  etransitivity;[apply compat|]. unfold zz. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul. ze.
Qed.
Definition quality m t l := length l=3*m /\ Full (3*m) l /\
  forall s,In s (dirs p) -> Strong m t (map (projV m s) l).
Lemma reflected m t l : check p m t l=true -> quality m t (map asvec l).
Proof.
  unfold check. rewrite !Bool.andb_true_iff,Nat.eqb_eq,forallb_forall.
  intros [[L F] H]. split;[rewrite map_length;auto|]. split.
  - eapply (@test_ok _ _ _ _ _ ltac:(rewrite L;auto) F);[ |lia|auto]. clear. induction l;constructor;auto.
  - intros s S. specialize (H s S). rewrite map_map.
    eapply strong_transfer with (l:=map asvec (map (along p m s) l)).
    + clear - B. induction l;constructor;auto using along_ok.
    + intros u U V. destruct (sub_inv _ _ U) as (r&W&->).
      rewrite map_length in V. eapply (@test_ok m false (3*m) t (map (along p m s) l) ltac:(rewrite map_length;lia) H);[auto|auto|discriminate].
Qed.

(* Represent line parameters up to a common sign in the thirteen directions. *)
Definition sign (a:Z) := a=0%Z \/ a=1%Z \/ a=(-1)%Z.
Lemma axisZ m f : axis (p^m) f -> exists a v, sign a /\ (moving (p^m) f -> a<>0%Z) /\
  forall i,i<p^m -> same m (dig (f i)) (lin a (dig i) v).
Proof.
  intro H;destruct H.
  - exists 0%Z,(dig i). split;[unfold sign;auto|]. split;[unfold moving;tauto|].
    intros;intros j J. unfold lin. ze.
  - exists 1%Z,zero. split;[unfold sign;auto|]. split;[lia|].
    intros;intros j J. unfold lin,zero. ze.
  - exists (-1)%Z,(fun _=>(-1)%Z). split;[unfold sign;auto|]. split;[lia|].
    intros i I j J. transitivity ((-1-dig i j)%Z);[apply (@reverse m i I j J)|unfold lin;ze].
Qed.
Lemma choose_dir a b c : sign a -> sign b -> sign c ->
  (a<>0%Z \/ b<>0%Z \/ c<>0%Z) -> exists s h,In s (dirs p) /\ (h*h=1)%Z /\
  a==(h*zz(fst(fst s)))%Z /\ b==(h*zz(snd(fst s)))%Z /\ c==(h*zz(snd s))%Z.
Proof.
  assert (N:zz (p-1)==(-1)%Z).
  { pose proof (cm 1) as T. rewrite Nat.mod_small in T by apply pos. exact T. }
  intros [-> | [-> | -> ]] [-> | [-> | -> ]] [-> | [-> | -> ]] G;try contradiction;try solve [tauto].
  - exists (0,0,1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,0,1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,0),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,p-1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,0),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,p-1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (0,1,1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,0),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,p-1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,0),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,p-1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,0),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,p-1),(1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,0),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,p-1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,0,1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,0),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,p-1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,p-1,1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,0),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,p-1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
  - exists (1,1,1),(-1)%Z.
    split;[unfold dirs;cbn [In];tauto|]. cbn [fst snd]. split;[reflexivity|]. try rewrite N. repeat split.
Qed.
Lemma parametrized m f : line (p^m) f ->
  exists s h v,In s (dirs p) /\ (h*h=1)%Z /\ forall a i,i<p^m ->
  dot (3*m) a (inp m (f i))==(dot (3*m) a v+h*dot m (projV m s a) (dig i))%Z.
Proof.
  intros (u&v&w&U&V&W&D&E).
  destruct (axisZ m U) as (a&x&A&X&L).
  destruct (axisZ m V) as (b&y&C&Y&M).
  destruct (axisZ m W) as (c&z&F&Z&N).
  destruct (choose_dir A C F ltac:(unfold moving in *;tauto)) as (s&h&S&H&I&J&K).
  exists s,h,(triple m x y z). split;auto. split;auto. intros r i R.
  rewrite E. unfold inp. cbn [fst snd]. rewrite !dot3.
  rewrite (dot_eqr r (L i R)),(dot_eqr (off m r) (M i R)),(dot_eqr (off (m+m) r) (N i R)).
  unfold projV. rewrite !dr,!dl,dot_zero. rewrite I,J,K. ze.
Qed.
Lemma select_rows (l:list vec) (u:list nat) :
  exists r,sub r l /\ length r<=length u /\ forall i,In i u -> i<length l -> In (nth i l zero) r.
Proof.
  revert u. induction l as [|a l IH];intro u.
  - exists [];split;[constructor|]. simpl;split;[lia|intros;lia].
  - set (v:=filter (fun i=>negb (i=?0)) u).
    destruct (IH (map Nat.pred v)) as (r&H&L&E). rewrite map_length in L.
    assert (D:forall i,In (S i) u -> i<length l -> In (nth i l zero) r).
    { intros i I K. apply E;auto. change i with (Nat.pred (S i)) at 1. apply in_map,filter_In;auto. }
    destruct (in_dec Nat.eq_dec 0 u).
    + exists (a::r). split;[constructor;auto|]. split.
      * simpl. unfold v in L. assert (Q:length (filter (fun i=>negb (i=?0)) u)<length u).
        { clear - i. induction u;[contradiction|]. simpl in *.
          destruct i as [->|J];[apply le_n_S,filter_length_le|].
          specialize (IHu J). destruct (negb (a=?0));simpl;lia. } lia.
      * intros [|j] I K;simpl in *;[auto|right;apply D;auto;lia].
    + exists r. split;[constructor;auto|]. split;[eapply Nat.le_trans;[exact L|apply filter_length_le]|].
      intros [|j] I K;[contradiction|simpl in *;apply D;auto;lia].
Qed.
Lemma reach m t l s u w :
  Strong m t (map (projV m s) l) -> length u<=t ->
  exists x,forall i,In i u -> i<length l ->
    dot m (projV m s (nth i l zero)) x==dot (3*m) (nth i l zero) w.
Proof.
  intros G L. destruct (select_rows l u) as (r&H&K&D).
  destruct (G _ (sub_map (projV m s) H) ltac:(rewrite map_length;lia)
    (map (fun a=>dot (3*m) a w) r) ltac:(rewrite !map_length;auto)) as [x X].
  exists x. intros i I J. specialize (D i I J). clear - D X.
  induction r;[contradiction|]. inversion X;subst. destruct D as [<-|D];auto.
Qed.
Theorem moments_good {A} n P (rows : list A) d
    (N : normal n (fun x => total rows (fun j => d j x)))
    (U : forall l r,line n l -> line n r -> forall s,length s<=P -> incl s rows -> total (R n) (fun i=>product s d (l i))=total (R n) (fun i=>product s d (r i))) : Magic P n.
Proof.
  eexists. split; [exact N|].
  intros k Hk l r Hl Hr. apply oneBased with P; auto.
  assert (H : forall t s, t + length s <= P -> incl s rows ->
    total (seq 0 n) (fun i => total rows (fun j => d j (l i))^t * product s d (l i)) =
    total (seq 0 n) (fun i => total rows (fun j => d j (r i))^t * product s d (r i))).
  { induction t; intros s Hs I.
    - pose proof (U l r Hl Hr s Hs I) as E.
      simpl. setoid_rewrite Nat.add_0_r. exact E.
    - assert (R : forall x, total rows (fun j => d j x)^S t * product s d x =
        total rows (fun j => total rows (fun u => d u x)^t * product (j::s) d x)).
      { intro x. rewrite Nat.pow_succ_r', <- Nat.mul_assoc, total_factor.
        apply total_ext. intros j _. unfold product. simpl. ring. }
      setoid_rewrite R. rewrite !total_swap with (l:=seq 0 n) (r:=rows).
      apply total_ext. intros j J. apply IHt;[simpl;lia|apply incl_cons;auto]. }
  intros j Hj. specialize (H j [] ltac:(simpl;lia) ltac:(intros x X;inversion X)).
  unfold product in H. simpl in H. setoid_rewrite Nat.mul_1_r in H. exact H.
Qed.

(* Average one monomial at a time, using translation of the line parameter. *)
Definition mixed m l (u:list nat) v w :=
  fold_right (fun i z=> p^i*red (dot (3*m) (nth i l zero) v+dot (3*m) (nth i l zero) w)*z) 1 u.
Lemma invariant m t l (G:quality m t l) f (F:line (p^m) f) u
  (L:length u<=t) (I:incl u (R (3*m))) w :
  total (R (p^m)) (fun i=>mixed m l u (inp m (f i)) w)=
  total (R (p^m)) (fun i=>product u (piece m l) (f i)).
Proof.
  destruct G as (D&_&G). destruct (parametrized m F) as (s&h&v&S&H&E).
  destruct (@reach m t l s u w (G s S) L) as [x X].
  set (y:=lin h x zero).
  pose proof (total_perm (fun i=>product u (piece m l) (f i)) (shift m y)) as T.
  rewrite total_map in T. rewrite <-T. apply total_ext. intros i J. apply memR in J.
  set (k:=pack m (lin 1 y (dig i))).
  assert (A:forall j,In j u ->
    (dot (3*m) (nth j l zero) (inp m (f i))+dot (3*m) (nth j l zero) w)%Z==
    dot (3*m) (nth j l zero) (inp m (f k))).
  { intros j U. assert (K:k<p^m) by apply pack_lt.
    rewrite (E _ i J),(E _ k K).
    set (a:=nth j l zero).
    unfold k. rewrite (dot_eqr (projV m s a) (@dig_pack m (lin 1 y (dig i)))).
    unfold y. rewrite !dr,dz. unfold a. rewrite (X j U ltac:(rewrite D;apply memR,I;auto)). fold a.
    replace (dot (3*m) a v+h*(1*(h*dot (3*m) a w+0)+dot m (projV m s a) (dig i)))%Z
      with (dot (3*m) a v+h*h*dot (3*m) a w+h*dot m (projV m s a) (dig i))%Z by ring.
    rewrite H. ze. }
  clear - A. unfold mixed,product,piece. induction u;[auto|].
  cbn [fold_right]. rewrite (red_eq (A a (or_introl eq_refl))). f_equal. apply IHu. intros;apply A;simpl;auto.
Qed.
Lemma total_c n a : total (R n) (fun _=>a)=n*a.
Proof.
  assert (E:forall l:list nat,total l (fun _=>a)=length l*a) by (induction l;simpl;auto). rewrite E,lenR;auto.
Qed.
Theorem fromGood m t l : quality m t l -> Magic t (p^m).
Proof.
  intro G. eapply moments_good;[apply (@normal_rows m l (proj1 G) (proj1 (proj2 G)))|].
  intros f g F J u L I.
  set (h:=fun i j=>mixed m l u (inp m (f i)) (inp m (g j))).
  set (k:=fun j i=>mixed m l u (inp m (g j)) (inp m (f i))).
  assert (A:forall i j,h i j=k j i).
  { intros. unfold h,k,mixed. clear. induction u;[auto|]. cbn [fold_right]. rewrite Z.add_comm,IHu. auto. }
  apply (proj1 (Nat.mul_cancel_l _ _ (p^m) ltac:(pose proof (powpos m);lia))).
  rewrite <- !total_c. transitivity (total (R (p^m)) (fun j=>total (R (p^m)) (fun i=>h i j))).
  - apply total_ext. intros j _. symmetry;apply (@invariant m t l G);auto.
  - rewrite total_swap. apply total_ext. intros i _. setoid_rewrite A. apply (@invariant m t l G);auto.
Qed.
Theorem sound m t l : check p m t l=true -> Magic t (p^m).
Proof. intro H. eapply fromGood,reflected,H. Qed.

(* Concrete seed space. Solve for one block, freely choosing the other two. *)
Definition direction t:=nth t (dirs p) (0,0,0).
Definition code m s n :=pack m (projV m s (dig n)).
Definition missing (u v:nat) (x y z:vec) :=
  lin (-zz u) y (lin (-zz v) z x).
Definition solve3 (s:point) (x y z:vec) (m:nat) :=
  let '(a,b,c):=s in
  if a=?1 then triple m (missing b c x y z) y z
  else if b=?1 then triple m y (missing a c x y z) z
  else triple m y z (missing a b x y z).
Definition fibers m s n :=
  flat_map (fun i=>map (fun j=>pack (3*m) (solve3 s (dig n) (dig i) (dig j) m))
    (R (p^m))) (R (p^m)).
Lemma dir_cases s : In s (dirs p) ->
  let '(a,b,c):=s in a=1 \/ b=1 \/ c=1.
Proof.
  intro H. unfold dirs in H. cbn [In] in H.
  repeat (destruct H as [<-|H];[auto|]);contradiction.
Qed.
Lemma same3 m a x y z : same m x a -> same m y (off m a) ->
  same m z (off (m+m) a) -> same (3*m) (triple m x y z) a.
Proof.
  intros X Y Z i I. unfold triple. destruct (lt_dec i (m+m)).
  - rewrite cat_left by auto. destruct (lt_dec i m).
    + rewrite cat_left by auto. apply X;auto.
    + replace i with (m+(i-m)) by lia. rewrite cat_right. exact (Y (i-m) ltac:(lia)).
  - replace i with (m+m+(i-(m+m))) by lia. rewrite cat_right. exact (Z (i-(m+m)) ltac:(lia)).
Qed.
Lemma reconstruction m s a : In s (dirs p) ->
  exists y z,same (3*m) (solve3 s (dig (pack m (projV m s a))) (dig (pack m y)) (dig (pack m z)) m) a.
Proof.
  destruct s as [[u v] w]. intros H. apply dir_cases in H.
  unfold solve3. destruct (Nat.eqb_spec u 1).
  - subst u. exists (off m a),(off (m+m) a). apply same3;try apply dig_pack.
    intros i I. unfold missing,lin.
    rewrite (@dig_pack m _ i I),(@dig_pack m _ i I),(@dig_pack m _ i I).
    unfold projV,lin,zero. cbn [fst snd]. replace (zz 1) with 1%Z by auto. ze.
  - destruct (Nat.eqb_spec v 1).
    + subst v. exists a,(off (m+m) a). apply same3;try apply dig_pack.
      intros i I. unfold missing,lin.
      rewrite (@dig_pack m _ i I),(@dig_pack m _ i I),(@dig_pack m _ i I).
      unfold projV,lin,zero. cbn [fst snd]. replace (zz 1) with 1%Z by auto. ze.
    + assert (w=1) by tauto. subst w. exists a,(off m a). apply same3;try apply dig_pack.
      intros i I. unfold missing,lin.
      rewrite (@dig_pack m _ i I),(@dig_pack m _ i I),(@dig_pack m _ i I).
      unfold projV,lin,zero. cbn [fst snd]. replace (zz 1) with 1%Z by auto. ze.
Qed.
Definition space m : SeedSpace p m.
Proof.
  refine {|addRow:=fun x y=>pack (3*m) (lin 1 (dig x) (dig y));
           scaleRow:=fun c x=>pack (3*m) (lin (zz c) (dig x) zero);
           proj:=fun t=>code m (direction t);
           fiber:=fun t=>fibers m (direction t)|}.
  - intros t x T X. assert (I:In (direction t) (dirs p)) by (apply nth_In;auto).
    destruct (reconstruction m (dig x) I) as (y&z&E).
    apply in_flat_map. exists (pack m y). split;[apply memR,pack_lt|].
    apply in_map_iff. exists (pack m z). split;[|apply memR,pack_lt].
    etransitivity;[apply pack_eq;exact E|apply pack_dig;auto].
  - intros t y. unfold fibers. rewrite flat_len with (n:=p^m);[|intro;rewrite map_length,lenR;auto].
    rewrite lenR. replace (2*m) with (m+m) by lia. rewrite Nat.pow_add_r;auto.
Defined.
Definition joinrow m c x y:=addRow (space m) (scaleRow (space m) c x) y.
Lemma join_ok m c x y : same (3*m) (dig (joinrow m c x y)) (lin (zz c) (dig x) (dig y)).
Proof.
  intros i I. unfold joinrow. cbn [space scaleRow addRow].
  rewrite (@dig_pack (3*m) _ i I). unfold lin at 1.
  rewrite (@dig_pack (3*m) _ i I). unfold lin,zero. ze.
Qed.
Lemma project_join m s c x y : same m (projV m s (dig (joinrow m c x y)))
  (lin (zz c) (projV m s (dig x)) (projV m s (dig y))).
Proof.
  intros i I. unfold projV,lin,off,zero.
  rewrite (@join_ok m c x y i ltac:(lia)),(@join_ok m c x y (m+i) ltac:(lia)),
    (@join_ok m c x y (m+m+i) ltac:(lia)). unfold lin. ze.
Qed.
Lemma combine_row n a b r c (H:forall t,dot n a t==(c*dot n r t+dot n b t)%Z) :
  same n a (lin c r b).
Proof.
  intros i I. specialize (H (unit i)). rewrite !du in H by auto. exact H.
Qed.
Lemma comb_span m l a : comb (3*m) (map dig l) a ->
  exists y,In y (span (space m) l) /\ same (3*m) a (dig y).
Proof.
  revert a. induction l as [|x l IH];intros a H.
  - exists 0. split;[simpl;auto|]. intros i I. rewrite dig0.
    specialize (H (unit i)). rewrite du in H by auto. exact H.
  - destruct H as (c&b&C&D). destruct (IH b C) as (y&Y&E).
    exists (joinrow m (red c) x y). split.
    + apply in_flat_map. exists (red c). split;[apply memR,red_lt|]. apply in_map;auto.
    + intros i I. rewrite (@join_ok m _ _ _ i I),(@combine_row (3*m) a b (dig x) c D i I).
      unfold lin. rewrite red_ok,(E i I). reflexivity.
Qed.
Definition pr m s n :=projV m s (dig n).
Lemma comb_sparse m s l t u a : incl u l -> length u<=t ->
  comb m (map (pr m s) u) a ->
  exists y,In y (sparse (space m) (0::l) t) /\ same m a (pr m s y).
Proof.
  revert u a. induction t;intros u a I L C.
  - destruct u;[|simpl in L;lia]. exists 0. split;[simpl;auto|].
    intros i J. specialize (C (unit i)). rewrite du in C by auto.
    unfold pr,projV,lin,off,zero. rewrite !dig0. etransitivity;[exact C|ze].
  - assert (D:exists x v c b,In x (0::l) /\ incl v l /\ length v<=t /\
      comb m (map (pr m s) v) b /\ same m a (lin c (pr m s x) b)).
    { destruct u as [|x u].
      - exists 0,[],0%Z,a. split;[simpl;auto|]. split;[intros i H;contradiction|].
        split;[simpl;lia|]. split;auto. intros i J;unfold lin;ze.
      - destruct C as (c&b&H&E). exists x,u,c,b.
        split;[right;apply I;simpl;auto|]. split;[intros j J;apply I;simpl;auto|].
        split;[simpl in L;lia|]. split;[auto|apply combine_row;auto]. }
    destruct D as (x&v&c&b&X&V&K&H&E).
    destruct (IHt v b V K H) as (y&Y&F).
    exists (joinrow m (red c) x y). split.
    + apply in_flat_map. exists x. split;auto. apply in_flat_map.
      exists (red c). split;[apply memR,red_lt|]. apply in_map;auto.
    + intros i J. rewrite (E i J). unfold pr in *.
      rewrite (@project_join m s _ _ _ i J). unfold lin. rewrite red_ok,(F i J). reflexivity.
Qed.

(* Independence of the whole matrix and of the short projected sublists. *)
Lemma seed_full m P l : seeds P (space m) l -> Full (3*m) (map dig l).
Proof.
  induction 1 as [|x l G IH X N A];[apply full_nil|].
  apply extend_full;auto. intro C. destruct (comb_span m l (dig x) C) as (y&Y&E).
  assert (K:forall u,In u (span (space m) l) -> u<p^(3*m)).
  { clear - B. induction l;intros u U.
    - destruct U as [<-|[]]. apply powpos.
    - apply in_flat_map in U. destruct U as (c&_&U).
      apply in_map_iff in U. destruct U as (b&<-&_). apply pack_lt. }
  apply N. pose proof (pack_eq E) as Q. rewrite !pack_dig in Q by auto. congruence.
Qed.
Lemma seed_strong m P l t : t<13 -> seeds P (space m) l ->
  Strong m P (map (pr m (direction t)) l).
Proof.
  intros T G. induction G as [|x l G IH X N A].
  - intros s S L. inversion S. apply full_nil.
  - unfold Strong. intros s S L. cbn [map] in S. inversion S;subst.
    + apply extend_full;[apply IH;auto;simpl in L;lia|].
      match goal with H:sub _ (map _ _) |- _ =>
        destruct (sub_inv _ _ H) as (v&V&Q);subst end.
      intro C. destruct (@comb_sparse m (direction t) l P v _ (sub_in V)
        ltac:(cbn [length] in L;rewrite map_length in L;lia) C) as (y&Y&E).
      apply (A t T),in_map_iff. exists y. split;[symmetry;apply pack_eq;exact E|auto].
    + apply IH;auto.
Qed.
Theorem seedMagic m P l : length l=3*m -> seeds P (space m) l -> Magic P (p^m).
Proof.
  intros L G. apply (@fromGood m P (map dig l)). split;[rewrite map_length;auto|].
  split;[apply (seed_full G)|]. intros s H. rewrite map_map.
  destruct (In_nth _ _ (0,0,0) H) as (t&T&E). subst s. apply seed_strong;auto.
Qed.
End Field.
Print Assumptions fromGood.
Print Assumptions reflected.
Print Assumptions sound.
Print Assumptions seedMagic.
Theorem bridge P : SeedBridge P.
Proof. intros p d B D. exists (space B d). intros l L H. apply (seedMagic L H). Qed.
Theorem sufficient P p d : prime p -> sizeTest P p d -> Magic P (p^d).
Proof.
  intros B T.
  destruct (buildSeeds (space B d) (proj1 B) T (le_n (3*d))) as (l&L&G).
  exact (seedMagic L G).
Qed.
Theorem primeOrders P : PrimeStep P.
Proof. intros p d H T;apply sufficient;auto. Qed.
Print Assumptions bridge.
Print Assumptions sufficient.
Print Assumptions primeOrders.

(* Consequences for powers and multiplicative gaps. *)
Theorem allLargePowers P p (B : prime p) : eventual P p.
Proof.
  destruct (eventualTest P (proj1 B)) as [D H].
  exists D. intros d Hd. apply sufficient; auto.
Qed.

Theorem anyBase P b (B : 1 < b) :
    eventual P b.
Proof.
  induction b using lt_wf_ind.
  destruct (le_lt_dec 2 b) as [L|L]; [|lia].
  destruct (in_dec Nat.eq_dec b
    (flat_map (fun x => map (fun y => x*y) (seq 2 b)) (seq 2 b))) as [F|F].
  - apply in_flat_map in F. destruct F as (x&X&F).
    apply in_map_iff in F. destruct F as (y&E&Y).
    apply in_seq in X. apply in_seq in Y.
    destruct (H x ltac:(nia) ltac:(lia)) as [A U].
    destruct (H y ltac:(nia) ltac:(lia)) as [C V].
    exists (A+C). intros d Hd. rewrite <- E, Nat.pow_mul_l. apply compose; [apply U|apply V]; lia.
  - apply allLargePowers; auto. split; auto.
    intros x y E. destruct (Nat.eq_dec x 1); auto. destruct (Nat.eq_dec y 1); auto.
    exfalso. apply F. apply in_flat_map. exists x. split.
    + apply in_seq. nia.
    + apply in_map_iff. exists y. split; [auto|apply in_seq; nia].
Qed.
Print Assumptions eventualTest.
Print Assumptions allLargePowers.
Print Assumptions anyBase.

Lemma growth b k : (b+k)*b^k <= b*(b+1)^k.
Proof.
  induction k.
  - simpl; lia.
  - rewrite !Nat.pow_succ_r'. replace (b+S k) with (b+k+1) by lia.
    replace ((b+k+1)*(b*b^k)) with (b*((b+k)*b^k)+b*b^k) by ring.
    replace (b*((b+1)*(b+1)^k)) with (b*(b*(b+1)^k)+b*(b+1)^k) by ring.
    apply Nat.add_le_mono; apply Nat.mul_le_mono_l; [exact IHk|apply Nat.pow_le_mono_l;lia].
Qed.

Lemma climb P b x a k (H : x <= a*(b+1)^k)
  (L : a*b^k < x) (U : forall i j, i+j=k -> Magic P (a*b^i*(b+1)^j)) :
  exists y, Magic P y /\ x <= y /\ b*y <= (b+1)*x.
Proof.
  revert a H L U. induction k; intros a H L U.
  - simpl in *; lia.
  - destruct (le_lt_dec x (a*(b+1)*b^k)).
      * exists (a*(b+1)*b^k). split; [|split;[assumption|]].
        -- replace (a*(b+1)*b^k) with (a*b^k*(b+1)^1) by (rewrite Nat.pow_1_r;ring). apply U;lia.
        -- replace (b*(a*(b+1)*b^k)) with ((b+1)*(a*b^(S k))) by (rewrite Nat.pow_succ_r';ring). apply Nat.mul_le_mono_l. lia.
      * apply IHk with (a*(b+1)); auto.
        -- rewrite Nat.pow_succ_r', Nat.mul_assoc in H. exact H.
        -- intros i j E. replace (a*(b+1)*b^i*(b+1)^j) with (a*b^i*(b+1)^S j)
             by (rewrite Nat.pow_succ_r';ring). apply U. lia.
Qed.

Theorem ratioToOne P
    b (B : 1 < b) :
    exists X, forall x, X <= x -> exists y, Magic P y /\ x <= y /\ b*y <= (b+1)*x.
Proof.
  destruct (@anyBase P b B) as [D U]. destruct (@anyBase P (b+1) ltac:(lia)) as [E V].
  set (a:=b^D*(b+1)^E).
  assert (Pos : 0 < a).
  { unfold a. pose proof (Nat.pow_nonzero b D ltac:(lia)).
    pose proof (Nat.pow_nonzero (b+1) E ltac:(lia)). nia. }
  exists (S (a*b^(b*b))). intros x H.
  assert (Hk : forall k, b*b <= k -> x <= a*b^(S k) ->
    exists y, Magic P y /\ x <= y /\ b*y <= (b+1)*x).
  { induction k; intros K R; [nia|].
    destruct (le_lt_dec x (a*b^(S k))) as [L|L].
    - apply IHk; auto. destruct (le_lt_dec (b*b) k); auto.
      replace (S k) with (b*b) in L by lia. lia.
    - apply climb with a (S k); auto.
      + apply Nat.le_trans with (a*b^(S (S k))); auto. apply Nat.mul_le_mono_l.
        rewrite Nat.pow_succ_r'. pose proof (growth b (S k)).
        apply Nat.mul_le_mono_pos_l with b; [lia|].
        rewrite Nat.mul_assoc. apply Nat.le_trans with ((b+S k)*b^(S k)); auto.
        apply Nat.mul_le_mono_r; lia.
      + intros i j T. unfold a.
        replace (b^D*(b+1)^E*b^i*(b+1)^j) with (b^(D+i)*(b+1)^(E+j))
          by (rewrite !Nat.pow_add_r; ring). apply compose; [apply U|apply V]; lia. }
  apply Hk with (b*b+x); [lia|]. pose proof (Nat.pow_gt_lin_r b (S (b*b+x)) B). nia.
Qed.
Print Assumptions ratioToOne.
Theorem largeOrders P :
  (forall p, prime p -> eventual P p) /\
  (forall b, 1 < b -> eventual P b) /\
  (forall b, 1 < b -> exists X, forall x, X <= x ->
     exists y, Magic P y /\ x <= y /\ b*y <= (b+1)*x).
Proof.
  split;[apply allLargePowers|]. split;[apply anyBase|apply ratioToOne].
Qed.
Print Assumptions largeOrders.
Ltac smallprime :=
  split; [lia|intros a b E; assert (a<>0) by nia; assert (b<>0) by nia;
    do 12 (destruct a as [|a];[simpl in E;lia|]);nia].

(* Explicit rows of the supplied matrices, with low digits first. *)
Definition a54 : list row :=
  [[2;3;0;1;3;4;3;4;2;2;1;3];
   [2;2;3;0;3;3;4;3;1;2;2;1];
   [0;2;2;3;1;3;3;4;2;1;2;2];
   [1;0;2;2;3;1;3;3;4;2;1;2];
   [3;1;2;3;2;2;0;1;3;1;0;4];
   [1;3;1;2;2;2;2;0;3;3;1;0];
   [4;1;3;1;0;2;2;2;0;3;3;1];
   [2;4;1;3;4;0;2;2;2;0;3;3];
   [0;3;0;2;2;4;4;3;0;0;3;1];
   [4;0;3;0;1;2;4;4;2;0;0;3];
   [0;4;0;3;3;1;2;4;1;2;0;0];
   [1;0;4;0;3;3;1;2;0;1;2;0]].
Lemma table54 : check 5 4 3 a54=true.
Proof. exact eq_refl. Qed.
Print Assumptions table54.
Definition a35 : list row :=
  [[1;2;0;1;1;2;0;2;2;1;1;2;2;1;1];
   [1;1;2;0;1;1;2;0;2;2;1;1;2;2;1];
   [1;1;1;2;0;2;1;2;0;2;1;1;1;2;2];
   [0;1;1;1;2;2;2;1;2;0;2;1;1;1;2];
   [2;0;1;1;1;0;2;2;1;2;2;2;1;1;1];
   [0;0;2;1;0;2;1;0;0;1;0;2;0;1;2];
   [0;0;0;2;1;1;2;1;0;0;2;0;2;0;1];
   [1;0;0;0;2;0;1;2;1;0;1;2;0;2;0];
   [2;1;0;0;0;0;0;1;2;1;0;1;2;0;2];
   [0;2;1;0;0;1;0;0;1;2;2;0;1;2;0];
   [0;2;2;1;1;2;0;2;0;1;0;1;0;0;1];
   [1;0;2;2;1;1;2;0;2;0;1;0;1;0;0];
   [1;1;0;2;2;0;1;2;0;2;0;1;0;1;0];
   [2;1;1;0;2;2;0;1;2;0;0;0;1;0;1];
   [2;2;1;1;0;0;2;0;1;2;1;0;0;1;0]].
Lemma table35 : check 3 5 3 a35=true.
Proof. exact eq_refl. Qed.
Print Assumptions table35.
Definition a74 : list row :=
  [[2;2;2;5;0;4;1;6;4;3;6;1];
   [1;2;2;2;4;0;4;1;3;4;3;6];
   [6;1;2;2;3;4;0;4;4;3;4;3];
   [6;6;1;2;5;3;4;0;2;4;3;4];
   [5;4;6;3;5;3;2;5;5;2;3;6];
   [2;5;4;6;1;5;3;2;4;5;2;3];
   [4;2;5;4;6;1;5;3;2;4;5;2];
   [5;4;2;5;2;6;1;5;6;2;4;5];
   [3;3;5;2;4;3;5;1;3;5;1;0];
   [6;3;3;5;3;4;3;5;0;3;5;1];
   [1;6;3;3;1;3;4;3;3;0;3;5];
   [2;1;6;3;2;1;3;4;1;3;0;3]].
Lemma table74 : check 7 4 3 a74=true.
Proof. exact eq_refl. Qed.
Print Assumptions table74.
Definition a113 : list row :=
  [[1;0;0;2;0;0;4;0;0];
   [1;1;1;2;2;2;4;4;4];
   [1;2;4;2;4;8;4;8;5];
   [4;1;3;1;3;9;2;6;7];
   [4;5;9;1;4;5;2;8;10];
   [4;9;1;1;5;3;2;10;6];
   [2;1;6;4;2;1;1;6;3];
   [2;3;10;4;6;9;1;7;5];
   [2;5;7;4;10;3;1;8;9]].
Lemma table113 : check 11 3 3 a113=true.
Proof. exact eq_refl. Qed.
Print Assumptions table113.
Definition a56 : list row :=
  [[0;3;1;3;4;3;3;3;4;3;4;3;0;2;0;4;2;0];
   [1;0;3;1;3;4;1;3;3;4;3;4;0;0;2;0;4;2];
   [3;1;0;3;1;3;3;1;3;3;4;3;4;0;0;2;0;4];
   [1;3;1;0;3;1;1;3;1;3;3;4;3;4;0;0;2;0];
   [2;1;3;1;0;3;3;1;3;1;3;3;0;3;4;0;0;2];
   [1;2;1;3;1;0;1;3;1;3;1;3;4;0;3;4;0;0];
   [4;4;4;0;1;2;4;2;3;0;2;4;1;2;3;0;1;1];
   [4;4;4;4;0;1;3;4;2;3;0;2;2;1;2;3;0;1];
   [2;4;4;4;4;0;4;3;4;2;3;0;2;2;1;2;3;0];
   [0;2;4;4;4;4;0;4;3;4;2;3;0;2;2;1;2;3];
   [3;0;2;4;4;4;1;0;4;3;4;2;1;0;2;2;1;2];
   [3;3;0;2;4;4;4;1;0;4;3;4;4;1;0;2;2;1];
   [2;1;2;1;1;0;0;4;0;0;2;1;1;3;4;1;0;2];
   [0;2;1;2;1;1;2;0;4;0;0;2;4;1;3;4;1;0];
   [2;0;2;1;2;1;4;2;0;4;0;0;0;4;1;3;4;1];
   [2;2;0;2;1;2;0;4;2;0;4;0;2;0;4;1;3;4];
   [4;2;2;0;2;1;0;0;4;2;0;4;3;2;0;4;1;3];
   [2;4;2;2;0;2;3;0;0;4;2;0;1;3;2;0;4;1]].
Lemma table56 : check 5 6 4 a56=true.
Proof. exact eq_refl. Qed.
Print Assumptions table56.
Definition a76 : list row :=
  [[1;4;6;6;1;2;3;1;5;2;3;1;4;0;4;1;1;1];
   [6;1;4;6;6;1;3;3;1;5;2;3;3;4;0;4;1;1];
   [3;6;1;4;6;6;2;3;3;1;5;2;3;3;4;0;4;1];
   [4;3;6;1;4;6;6;2;3;3;1;5;3;3;3;4;0;4];
   [4;4;3;6;1;4;1;6;2;3;3;1;5;3;3;3;4;0];
   [5;4;4;3;6;1;3;1;6;2;3;3;0;5;3;3;3;4];
   [1;2;6;5;4;2;5;1;2;3;2;2;0;1;3;0;1;1];
   [6;1;2;6;5;4;6;5;1;2;3;2;3;0;1;3;0;1];
   [5;6;1;2;6;5;6;6;5;1;2;3;3;3;0;1;3;0];
   [1;5;6;1;2;6;2;6;6;5;1;2;0;3;3;0;1;3];
   [4;1;5;6;1;2;6;2;6;6;5;1;2;0;3;3;0;1];
   [6;4;1;5;6;1;3;6;2;6;6;5;3;2;0;3;3;0];
   [4;4;2;4;4;4;2;4;6;5;4;6;4;3;6;6;3;4];
   [5;4;4;2;4;4;4;2;4;6;5;4;5;4;3;6;6;3];
   [5;5;4;4;2;4;5;4;2;4;6;5;2;5;4;3;6;6];
   [5;5;5;4;4;2;1;5;4;2;4;6;4;2;5;4;3;6];
   [6;5;5;5;4;4;4;1;5;4;2;4;4;4;2;5;4;3];
   [5;6;5;5;5;4;5;4;1;5;4;2;2;4;4;2;5;4]].
Lemma table76 : check 7 6 4 a76=true.
Proof. exact eq_refl. Qed.
Print Assumptions table76.
Definition a38 : list row :=
  [[0;0;1;2;1;2;1;2;2;1;0;2;2;2;2;0;2;2;0;1;2;2;1;2];
   [1;0;0;1;2;1;2;1;0;2;1;0;2;2;2;2;1;2;2;0;1;2;2;1];
   [2;1;0;0;1;2;1;2;1;0;2;1;0;2;2;2;2;1;2;2;0;1;2;2];
   [1;2;1;0;0;1;2;1;1;1;0;2;1;0;2;2;1;2;1;2;2;0;1;2];
   [2;1;2;1;0;0;1;2;1;1;1;0;2;1;0;2;1;1;2;1;2;2;0;1];
   [1;2;1;2;1;0;0;1;1;1;1;1;0;2;1;0;2;1;1;2;1;2;2;0];
   [2;1;2;1;2;1;0;0;0;1;1;1;1;0;2;1;0;2;1;1;2;1;2;2];
   [0;2;1;2;1;2;1;0;2;0;1;1;1;1;0;2;1;0;2;1;1;2;1;2];
   [2;2;1;0;1;1;1;2;1;0;0;1;1;1;0;2;2;1;2;1;1;0;0;1];
   [1;2;2;1;0;1;1;1;1;1;0;0;1;1;1;0;2;2;1;2;1;1;0;0];
   [2;1;2;2;1;0;1;1;0;1;1;0;0;1;1;1;0;2;2;1;2;1;1;0];
   [2;2;1;2;2;1;0;1;2;0;1;1;0;0;1;1;0;0;2;2;1;2;1;1];
   [2;2;2;1;2;2;1;0;2;2;0;1;1;0;0;1;2;0;0;2;2;1;2;1];
   [0;2;2;2;1;2;2;1;2;2;2;0;1;1;0;0;2;2;0;0;2;2;1;2];
   [2;0;2;2;2;1;2;2;0;2;2;2;0;1;1;0;1;2;2;0;0;2;2;1];
   [1;2;0;2;2;2;1;2;0;0;2;2;2;0;1;1;2;1;2;2;0;0;2;2];
   [1;2;1;0;0;1;2;0;1;1;0;2;2;2;2;1;2;2;2;1;2;1;0;2];
   [0;1;2;1;0;0;1;2;2;1;1;0;2;2;2;2;1;2;2;2;1;2;1;0];
   [1;0;1;2;1;0;0;1;1;2;1;1;0;2;2;2;0;1;2;2;2;1;2;1];
   [2;1;0;1;2;1;0;0;1;1;2;1;1;0;2;2;2;0;1;2;2;2;1;2];
   [0;2;1;0;1;2;1;0;1;1;1;2;1;1;0;2;1;2;0;1;2;2;2;1];
   [0;0;2;1;0;1;2;1;1;1;1;1;2;1;1;0;2;1;2;0;1;2;2;2];
   [2;0;0;2;1;0;1;2;0;1;1;1;1;2;1;1;1;2;1;2;0;1;2;2];
   [1;2;0;0;2;1;0;1;2;0;1;1;1;1;2;1;1;1;2;1;2;0;1;2]].
Lemma table38 : check 3 8 4 a38=true.
Proof. exact eq_refl. Qed.
Print Assumptions table38.
Theorem cert5_4 : Magic 3 (5^4).
Proof. exact (@sound 5 ltac:(smallprime) 4 3 a54 table54). Qed.
Print Assumptions cert5_4.
Theorem cert3_5 : Magic 3 (3^5).
Proof. exact (@sound 3 ltac:(smallprime) 5 3 a35 table35). Qed.
Print Assumptions cert3_5.
Theorem cert7_4 : Magic 3 (7^4).
Proof. exact (@sound 7 ltac:(smallprime) 4 3 a74 table74). Qed.
Print Assumptions cert7_4.
Theorem curveSeeds : Magic 3 (11^3).
Proof. exact (@sound 11 ltac:(smallprime) 3 3 a113 table113). Qed.
Print Assumptions curveSeeds.
Theorem cert5_6 : Magic 4 (5^6).
Proof. exact (@sound 5 ltac:(smallprime) 6 4 a56 table56). Qed.
Print Assumptions cert5_6.
Theorem cert7_6 : Magic 4 (7^6).
Proof. exact (@sound 7 ltac:(smallprime) 6 4 a76 table76). Qed.
Print Assumptions cert7_6.
Theorem cert3_8 : Magic 4 (3^8).
Proof. exact (@sound 3 ltac:(smallprime) 8 4 a38 table38). Qed.
Print Assumptions cert3_8.
