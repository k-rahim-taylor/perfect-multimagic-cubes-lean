/-
Alice asked for equal helpings on every tea tray. The Queen counted cups.
Alice counted bad digit choices, dodged them, and slid each tray round
until the digits agreed. "Equal helpings per cup!" cried the Dormouse.
PUNCH LINE: allLargePowers
Not claimed: a sharp threshold or equal totals for unequal lengths.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

-- [moonshots_unified wrapper] namespace added so that the seven answers co-exist; nothing else changed.
namespace Moonshots.M1

open Finset Module Filter
open scoped BigOperators Classical
noncomputable section
namespace Tea
set_option maxHeartbeats 0
variable {P n m D p d : ℕ}

def Fair {E X : Type} [Fintype E] [Fintype X] (P : ℕ)
    (C : E → ℕ) (L : X → E) :=
  ∀ k ≤ P, Fintype.card E * ∑ x, C (L x) ^ k =
    Fintype.card X * ∑ z, C z ^ k

theorem unequal {u v b N M : ℕ} (hm : 0 < M) (h : u ≠ v)
    (e : N*b = u*M) (f : N*b = v*M) : False :=
  h (Nat.eq_of_mul_eq_mul_right hm (e.symm.trans f))

theorem compose {E F X Y : Type} [Fintype E] [Fintype F] [Fintype X] [Fintype Y]
    {C : E ≃ Fin n} {B : F ≃ Fin m} {L : X → E} {R : Y → F}
    (h : Fair P (fun z => (C z).val) L) (g : Fair P (fun z => (B z).val) R) :
    Fair P (fun z => ((C.prodCongr B).trans finProdFinEquiv z).val)
      (Prod.map L R) := by
  intro k hk
  change _ * ∑ z : X × Y, ((B (R z.2)).val + m * (C (L z.1)).val)^k =
    _ * ∑ z : E × F, ((B z.2).val + m * (C z.1).val)^k
  simp only [Fintype.card_prod, Fintype.sum_prod_type, add_pow, mul_pow, Nat.cast_id]
  simp_rw [sum_comm (s := univ) (t := range (k+1))]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp_rw [← sum_mul, ← mul_sum]
  have a := h (k-i) (by omega)
  have b := g i (by omega)
  calc
    _ = (Fintype.card E * ∑ x, (C (L x)).val^(k-i)) *
      (Fintype.card F * ∑ y, (B (R y)).val^i) * m^(k-i) * k.choose i := by ring
    _ = _ := by rw [a,b]; ring

section Avoid
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma move (K : Type) [Field K] {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : E ≃ₗ[K] E, g x = y := by
  let a := LinearEquiv.toSpanNonzeroSingleton K E x hx
  let b := LinearEquiv.toSpanNonzeroSingleton K E y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have hm := (hg (a 1)).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hm
  exact ⟨g, by simpa [a,b] using hm⟩

lemma avoid [Fintype V] {I : Type} [Fintype I] (x : I → V) (B : I → Submodule K V)
    (N : ℕ) (hB : ∀ i, Nat.card (B i) ≤ N)
    (h : Fintype.card I * N < Fintype.card V - 1) :
    ∃ g : V ≃ₗ[K] V, ∀ i, g (x i) ∈ B i → x i = 0 := by
  classical
  by_contra! hf
  let G := V ≃ₗ[K] V
  let U := {v : V // v ≠ 0}
  let : Fintype G := Fintype.ofInjective (fun g : G => (g : V → V))
    (fun _ _ e => LinearEquiv.ext (congrFun e))
  choose i hi hn using hf
  have H (j : I) (v : U) : ∃ t : G, x j ≠ 0 → t v = x j := by
    by_cases he : x j = 0
    · exact ⟨1, by simp [he]⟩
    obtain ⟨t,ht⟩ := move K _ _ v.property he
    exact ⟨t, fun _ => ht⟩
  choose t ht using H
  let (j : I) : Fintype (B j) := Fintype.ofFinite _
  have emb (j : I) : Nonempty (B j ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hB j)
  let b (j : I) := (emb j).some
  have decode {j j' : I} (e : j = j') (z : B j) (z' : B j')
      (h : b j z = b j' z') : z.val = z'.val := by
    subst j'
    exact congrArg Subtype.val ((b _).injective h)
  let f : G × U → G × I × Fin N := fun (g,v) =>
    (g * t (i g) v, i g, b (i g) ⟨g (x (i g)), hi g⟩)
  have inj : Function.Injective f := by
    rintro ⟨g,v⟩ ⟨g',v'⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨eq,ei,eb⟩ := he
    have ev : g (x (i g)) = g' (x (i g')) := by
      exact decode ei _ _ eb
    have hv : v = v' := by
      apply Subtype.ext
      apply (g * t (i g) v).injective
      calc
        _ = g (x (i g)) := congrArg g (ht _ _ (hn g))
        _ = g' (x (i g')) := ev
        _ = _ := by rw [eq]; exact congrArg g' (ht _ _ (hn g')).symm
    subst v'
    rw [ei] at eq
    rw [mul_right_cancel eq]
  have hh := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod, Fintype.card_fin] at hh
  have hu : Fintype.card U = Fintype.card V - 1 := by
    simp [U, Fintype.card_subtype_compl]
  rw [hu] at hh
  exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos)
end Avoid

section Field
variable {K I S : Type} [Field K] [Fintype K] [Fintype I] [Fintype S]
  {r : S → ℕ} (R : ∀ s, (Fin (r s) → K) →ₗ[K] (I → K))

def Good (P : ℕ) (W : (I → K) ≃ₗ[K] (I → K)) :=
  ∀ s, ∀ k ≤ P, ∀ t : Fin k → I, ∀ z : I → K,
    ∃ x, ∀ j, W (R s x) (t j) = W z (t j)

def label (b : K ≃ Fin (Fintype.card K)) (W : (I → K) ≃ₗ[K] (I → K)) :=
  (W.toEquiv.trans (Equiv.arrowCongr (Fintype.equivFin I) b)).trans finFunctionFinEquiv

omit [Fintype S] in
theorem fromGood [DecidableEq I] (b : K ≃ Fin (Fintype.card K))
    {W : (I → K) ≃ₗ[K] (I → K)} (hw : Good R P W) (s : S) (a : I → K) :
    Fair P (fun z => (label b W z).val) (fun x => a + R s x) := by
  let q := Fintype.card K
  let e := Fintype.equivFin I
  let w (i : Fin (Fintype.card I)) (v : K) := (b v).val * q^i.val
  intro k hk
  have hc (z : I → K) : (label b W z).val ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => (univ : Finset (Fin (Fintype.card I)))),
        ∏ j, w (f j) (W z (e.symm (f j))) := by
    change (finFunctionFinEquiv (fun i => b (W z (e.symm i)))).val ^ k = _
    rw [finFunctionFinEquiv_apply, sum_pow']
  have same (z : I → K) : ∑ x, (label b W (a + R s x)).val ^ k =
      ∑ x, (label b W (z + R s x)).val ^ k := by
    simp_rw [hc]
    rw [sum_comm, sum_comm (s := univ) (t := Fintype.piFinset _)]
    apply sum_congr rfl
    intro f _
    obtain ⟨y,hy⟩ := hw s k hk (fun j => e.symm (f j)) (a-z)
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_
    refine prod_congr rfl fun j _ => congrArg (w (f j)) ?_
    simp only [Equiv.coe_addLeft, map_add, Pi.add_apply, hy, map_sub, Pi.sub_apply]
    abel
  calc
    _ = ∑ z : I → K, ∑ x, (label b W (z + R s x)).val ^ k := by
      simp_rw [← same, sum_const, card_univ, smul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      have ht (x : Fin (r s) → K) : ∑ z, (label b W (z + R s x)).val ^ k =
          ∑ z, (label b W z).val ^ k :=
        Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl
      simp_rw [ht, sum_const, card_univ, smul_eq_mul]

lemma space_card (K : Type) [Field K] [Fintype K] (E : Type) [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] :
    Nat.card E = Fintype.card K ^ finrank K E := by
  rw [Nat.card_congr (Module.finBasis K E).equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card]

theorem sufficient [Nonempty I] (inj : ∀ s, Function.Injective (R s))
    (low : ∀ s, d ≤ r s) (hd : d ≤ Fintype.card I)
    (bound : Fintype.card S * (Fintype.card I ^ P * Fintype.card K ^ P) + 1 <
      Fintype.card K ^ d) : ∃ W, Good R P W := by
  classical
  let q := Fintype.card K
  let n := Fintype.card I
  let E := I → K
  let U := Dual K E
  let T := Dual K (Fin P → K)
  let : Fintype U := Fintype.ofEquiv _ (Module.finBasis K U).equivFun.symm.toEquiv
  let : Fintype T := Fintype.ofEquiv _ (Module.finBasis K T).equivFun.symm.toEquiv
  let J := S × (Fin P → I) × T
  let sample (t : Fin P → I) : E →ₗ[K] (Fin P → K) :=
    LinearMap.pi fun j => LinearMap.proj (t j)
  let B : J → Submodule K U := fun i => (LinearMap.range (R i.1)).dualAnnihilator
  let x : J → U := fun i => i.2.2.comp (sample i.2.1)
  have fe : finrank K E = n := by simp [E,n]
  have cb (i : J) : Nat.card (B i) ≤ q^(n-d) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (R i.1))
    rw [LinearMap.finrank_range_of_inj (inj _), fe, Module.finrank_pi] at h
    rw [space_card K]
    apply Nat.pow_le_pow_right Fintype.card_pos
    change Fintype.card (Fin (r i.1)) + finrank K (B i) = n at h
    rw [Fintype.card_fin] at h
    have := low i.1
    omega
  have ci : Fintype.card J + 1 < q^d := by
    have ht : Fintype.card T = q^P := by
      rw [← Nat.card_eq_fintype_card, space_card K, Subspace.dual_finrank_eq]
      simp [q]
    simpa only [J, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ht] using
      (show Fintype.card S * (Fintype.card I ^ P * q ^ P) + 1 < q ^ d from bound)
  have cu : Fintype.card U = q^n := by
    rw [← Nat.card_eq_fintype_card, space_card K, Subspace.dual_finrank_eq, fe]
  obtain ⟨g,hg⟩ := avoid x B (q^(n-d)) cb (by
    have hp : 0 < q^(n-d) := pow_pos Fintype.card_pos _
    have hb := Nat.mul_lt_mul_of_pos_right ci hp
    rw [add_mul, one_mul, ← pow_add, Nat.add_sub_of_le hd] at hb
    rw [cu]
    change Fintype.card J * q^(n-d) + q^(n-d) < q^n at hb
    omega)
  let e := Module.evalEquiv K E
  let W := (e.trans g.dualMap).trans e.symm
  have hw (u : U) (z : E) : u (W z) = g u z :=
    Module.apply_evalEquiv_symm_apply K E u _
  refine ⟨W, ?_⟩
  intro s k hk t z
  let f : Fin P → I := fun i =>
    if h : i.val < k then t ⟨i,h⟩ else Classical.arbitrary I
  let L := (sample f).comp (W.toLinearMap.comp (R s))
  have hmem : sample f (W z) ∈ LinearMap.range L := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro u hu
    let j : J := (s, f, u)
    have h0 : g (x j) ∈ B j := by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨v,rfl⟩
      rw [← hw]
      exact (Submodule.mem_dualAnnihilator _).mp hu _ ⟨v,rfl⟩
    change x j (W z) = 0
    rw [hg j h0]; rfl
  obtain ⟨v,hv⟩ := hmem
  refine ⟨v, fun j => ?_⟩
  have H := congrFun hv (Fin.castLE hk j)
  change W (R s v) (f (Fin.castLE hk j)) = W z (f (Fin.castLE hk j)) at H
  simpa [f] using H
end Field

abbrev Dir (D : ℕ) := Fin D → Fin 3
abbrev Slots (w : Fin D → ℕ) := Σ i, Fin (w i)
def Uses (w : Fin D → ℕ) (s : Dir D) (l : ℕ) :=
  (∃ i, s i ≠ 0) ∧ ∀ i, s i ≠ 0 → w i = l
abbrev Paths (w : Fin D → ℕ) := {s : Dir D // ∃ l, Uses w s l}
def width {w : Fin D → ℕ} (s : Paths w) := s.property.choose
def ray (K : Type) [Field K] {w : Fin D → ℕ} (s : Paths w) :
    (Fin (width s) → K) →ₗ[K] (Slots w → K) :=
  { toFun := fun x j => if h : s.val j.1 = 0 then 0 else
      let i := Fin.cast (s.property.choose_spec.2 j.1 h) j.2
      if s.val j.1 = 1 then x i else -x i
    map_add' := by
      intro x y
      funext j
      split_ifs <;> simp_all <;> first | rfl | exact neg_add _ _
    map_smul' := by
      intro c x
      funext j
      split_ifs <;> simp_all <;> rfl }

lemma inject (K : Type) [Field K] {w : Fin D → ℕ} (s : Paths w) :
    Function.Injective (ray K s) := by
  obtain ⟨i,h⟩ := s.property.choose_spec.1
  intro x y e
  funext j
  have a := congrFun e ⟨i, Fin.cast (s.property.choose_spec.2 i h).symm j⟩
  let v (u : Fin (width s) → K) := if _ : s.val i = 0 then (0 : K)
    else if s.val i = 1 then u j else -u j
  change v x = v y at a
  by_cases b : s.val i = 1 <;> simpa [v,h,b] using a

def Box (K : Type) [Field K] [Fintype K] (P : ℕ) (w : Fin D → ℕ) :=
  ∃ C : (Slots w → K) ≃ Fin (Fintype.card K ^ (∑ i, w i)),
    ∀ (s : Paths w) (a : Slots w → K),
      Fair P (fun z => (C z).val) (fun x => a + ray K s x)

theorem orthotopes (K : Type) [Field K] [Fintype K] [NeZero D]
    (w : Fin D → ℕ) (hd : 0 < d) (lo : ∀ i, d ≤ w i)
    (h : 3^D * ((∑ i, w i)^P * Fintype.card K ^ P) + 1 < Fintype.card K ^ d) :
    Box K P w := by
  have hn : Fintype.card (Slots w) = ∑ i, w i := by simp [Slots, Fintype.card_sigma]
  have hs : Fintype.card (Paths w) ≤ 3^D := by
    simpa [Dir,Fintype.card_fun] using
      Fintype.card_le_of_injective (fun s : Paths w => s.val) Subtype.val_injective
  have hle : d ≤ Fintype.card (Slots w) := by
    rw [hn]
    exact (lo 0).trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ 0))
  let : Nonempty (Slots w) := Fintype.card_pos_iff.mp (hd.trans_le hle)
  obtain ⟨W,hW⟩ := sufficient (P := P) (fun s : Paths w => ray K s) (inject K)
    (fun s => by
      obtain ⟨i,hi⟩ := s.property.choose_spec.1
      exact (lo i).trans_eq (s.property.choose_spec.2 i hi)) hle (by
        rw [hn]
        exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _) h)
  refine ⟨(label (Fintype.equivFin K) W).trans (finCongr (by rw [hn])), ?_⟩
  exact fromGood _ (Fintype.equivFin K) hW

theorem allLargePowers (K : Type) [Field K] [Fintype K] (D P c : ℕ) [NeZero D] :
    ∀ᶠ d : ℕ in atTop, ∀ w : Fin D → ℕ, (∀ i, d ≤ w i) →
      (∑ i, w i) ≤ c*d → Box K P w := by
  let q := Fintype.card K
  have hp : 1 < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  let A : ℝ := 3^D * (c:ℝ)^P * (q:ℝ)^P + 1
  have h := (tendsto_pow_const_div_const_pow_of_one_lt P hp).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with d hh hd
  intro w lo hi
  apply orthotopes K w hd lo
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi P))) _)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  have h1 : (1:ℝ) ≤ (d:ℝ)^P := one_le_pow₀ (by exact_mod_cast hd)
  change 3^D * ((c*d)^P * q^P) + 1 < q^d
  rw [mul_pow]
  have : 3^D * ((c:ℝ)^P * (d:ℝ)^P * (q:ℝ)^P) + 1 < (q:ℝ)^d := by
    dsimp [A] at hh
    linarith
  exact_mod_cast this

theorem cubes (K : Type) [Field K] [Fintype K] (D P : ℕ) [NeZero D] :
    ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin D => d) := by
  filter_upwards [allLargePowers K D P D] with d h
  exact h _ (fun _ => le_rfl) (by simp)

variable [Fact p.Prime]
abbrev X (p d : ℕ) := Fin d → ZMod p

def digit (p : ℕ) [Fact p.Prime] := (ZMod.finEquiv p).symm.toEquiv

def pack (p d : ℕ) [Fact p.Prime] : X p d ≃ Fin (p^d) :=
  (Equiv.piCongrRight fun _ => digit p).trans finFunctionFinEquiv

lemma pack_val (x : X p d) : (pack p d x).val =
    ∑ j : Fin d, (digit p (x j)).val * p^j.val := finFunctionFinEquiv_apply _

lemma rev_digit (x : ZMod p) :
    (digit p (-1 - x)).val + (digit p x).val = p-1 := by
  have hp := (Fact.out : p.Prime).pos
  cases p with
  | zero => omega
  | succ n =>
    change (-1 - x).val + x.val = n
    have hx := ZMod.val_lt x
    rw [ZMod.val_sub (by rw [ZMod.val_neg_one]; omega), ZMod.val_neg_one]
    omega

lemma rev_pack (x : X p d) :
    (pack p d).symm (pack p d x).rev = fun j => -1 - x j := by
  apply (pack p d).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h (k : ℕ) : (∑ j : Fin k, (p-1)*p^j.val) + 1 = p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hp := (Fact.out : p.Prime).pos
      nlinarith [show (p-1+1)*p^k = p*p^k by rw [Nat.sub_add_cancel hp]]
  have ha : (pack p d (fun j => -1 - x j)).val + (pack p d x).val + 1 = p^d := by
    rw [pack_val, pack_val, ← sum_add_distrib]
    simp_rw [← add_mul, rev_digit]
    exact h d
  rw [Fin.val_rev]
  omega

theorem numbering (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K] :
    ∃ (e : (Fin d → K) ≃ Fin (Fintype.card K ^ d)) (a : Fin d → K),
      ∀ x, e.symm (e x).rev = a - x := by
  let r := finrank (ZMod p) (Fin d → K)
  let f := (Module.finBasis (ZMod p) (Fin d → K)).equivFun
  have h : p^r = Fintype.card K ^ d := by
    simpa [X, Fintype.card_fun] using
      Fintype.card_congr (f.toEquiv.trans (pack p r)).symm
  let e := (f.toEquiv.trans (pack p r)).trans (finCongr h)
  refine ⟨e, f.symm (fun _ => -1), fun x => ?_⟩
  apply f.injective
  rw [map_sub, f.apply_symm_apply]
  have u : (finCongr h).symm (e x).rev = (pack p r (f x)).rev := by
    apply Fin.ext
    change (e x).rev.val = _
    rw [Fin.val_rev, Fin.val_rev]
    exact congrArg (fun n => n - ((pack p r (f x)).val + 1)) h.symm
  change f (f.symm ((pack p r).symm ((finCongr h).symm (e x).rev))) = _
  rw [u, f.apply_symm_apply, rev_pack]
  rfl

section Curve
variable {K I S : Type} [Field K] {r : S → ℕ}
  (R : ∀ s, (Fin (r s) → K) →ₗ[K] (I → K))
  (W : (I → K) ≃ₗ[K] (I → K))

theorem vandermonde (a b : S → I → K) (ha : ∀ s, Function.Injective (a s))
    (hb : ∀ s i, b s i ≠ 0)
    (span : ∀ s (T : Finset I), T.card < P → ∃ x, ∀ i,
      W (R s x) i = b s i * ∏ j ∈ T, (a s i - a s j)) :
    Good R P W := by
  classical
  intro s k hk t z
  let U := univ.image t
  have hu : U.card ≤ P := card_image_le.trans (by simpa using hk)
  have e (i : I) : ∃ x, ∀ j ∈ U, W (R s x) j = if i = j then W z j else 0 := by
    by_cases h : i ∈ U
    · obtain ⟨x,hx⟩ := span s (U.erase i) ((card_erase_lt_of_mem h).trans_le hu)
      have hn : W (R s x) i ≠ 0 := by
        rw [hx]
        exact mul_ne_zero (hb _ _) (prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr fun eq => (mem_erase.mp hj).1 ((ha s eq).symm))
      refine ⟨(W z i / W (R s x) i) • x, fun j hj => ?_⟩
      rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul]
      split
      · subst j; exact div_mul_cancel₀ _ hn
      · rename_i g
        rw [hx j, prod_eq_zero (mem_erase.mpr ⟨Ne.symm g,hj⟩) (sub_self _), mul_zero,mul_zero]
    · exact ⟨0, fun j hj => by simp [show i ≠ j by rintro rfl; contradiction]⟩
  choose x hx using e
  refine ⟨∑ i ∈ U, x i, fun j => ?_⟩
  have hj : t j ∈ U := mem_image_of_mem t (mem_univ j)
  rw [map_sum,map_sum,Finset.sum_apply]
  simp [hx _ _ hj,hj]
end Curve

theorem crt {E B S : Type} (φ : E ≃ (S → B)) (M T : E → E)
    (A Z : S → B → B) (h : ∀ x s, φ (M x) s = A s (φ x s))
    (t : ∀ x s, φ (T x) s = Z s (φ x s))
    (c : ∀ s, Function.Commute (A s) (Z s)) (u : ∀ s, Function.Bijective (A s)) :
    Function.Bijective M ∧ Function.Commute M T := by
  constructor
  · constructor
    · intro x y e
      apply φ.injective
      funext s
      apply (u s).1
      rw [← h, ← h, e]
    · intro y
      choose x hx using fun s => (u s).2 (φ y s)
      refine ⟨φ.symm x, φ.injective ?_⟩
      funext s
      rw [h, φ.apply_symm_apply, hx]
  · intro x
    apply φ.injective
    funext s
    rw [h,t,t,h,c s]

theorem rectangles (K : Type) [Field K] [Fintype K] (P : ℕ) :
    ∀ᶠ d : ℕ in atTop, Box K P ![d,2*d] := by
  filter_upwards [allLargePowers K 2 P 3] with d h
  apply h
  · intro i; fin_cases i <;> simp; omega
  · simp [Fin.sum_univ_succ]; omega

theorem six (K : Type) [Field K] [Fintype K] (P : ℕ) :
    ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin 6 => d) := cubes K 6 P
theorem seven (K : Type) [Field K] [Fintype K] (P : ℕ) :
    ∀ᶠ d : ℕ in atTop, Box K P (fun _ : Fin 7 => d) := cubes K 7 P

theorem circulant {E : Type} [AddCommGroup E] [Finite E] (A B : E →+ E)
    (odd : Function.Injective (fun x : E => x+x))
    (hp : Function.Injective (fun x => A x + B x))
    (hm : Function.Injective (fun x => A x - B x)) :
    let M : E × E → E × E := fun (x,y) => (A x + B y, B x + A y)
    Function.Bijective M ∧ Function.Commute M Prod.swap := by
  intro M
  constructor
  · apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    change (A x + B y, B x + A y) = (A u + B v, B u + A v) at e
    obtain ⟨h,k⟩ := Prod.mk.inj e
    have l : x+y = u+v := by
      apply hp
      simp only [map_add]
      calc
        _ = (A x+B y)+(B x+A y) := by abel
        _ = _ := by rw [h,k]; abel
    have r : x-y = u-v := by
      apply hm
      simp only [map_sub]
      calc
        _ = (A x+B y)-(B x+A y) := by abel
        _ = _ := by rw [h,k]; abel
    have hx : x = u := by
      apply odd
      calc
        x+x = (x+y)+(x-y) := by abel
        _ = u+u := by rw [l,r]; abel
    subst u
    rw [add_left_cancel l]
  · rintro ⟨x,y⟩
    exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem rawImpossible {A B : Type} [Fintype A] [Fintype B]
    (C : A × B → ℕ) (b : ℕ) (hb : 0 < b)
    (hne : Fintype.card A ≠ Fintype.card B)
    (rows : ∀ x, ∑ y, C (x,y) = b) (cols : ∀ y, ∑ x, C (x,y) = b) : False := by
  apply hne
  apply Nat.eq_of_mul_eq_mul_right hb
  have e := sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))
    (f := fun x y => C (x,y))
  simpa only [rows,cols,sum_const,card_univ,smul_eq_mul] using e

theorem shortSide (a b c d : ℕ) (i : a ≠ c) (j : a ≠ d)
    (h : a+b=c+d) (g : a^2+b^2=c^2+d^2) : False := by
  have w : a*a+c*d=a*(c+d) := by
    nlinarith [congrArg (fun x : ℕ => x*x) h, congrArg (fun x : ℕ => a*x) h]
  rcases lt_or_gt_of_ne i with l|l <;> rcases lt_or_gt_of_ne j with r|r <;>
    nlinarith

#print axioms shortSide
#print axioms fromGood
#print axioms avoid
#print axioms sufficient
#print axioms orthotopes
#print axioms allLargePowers
#print axioms cubes
#print axioms six
#print axioms seven
#print axioms rectangles
#print axioms numbering
#print axioms compose
#print axioms vandermonde
#print axioms crt
#print axioms circulant
#print axioms unequal
#print axioms rawImpossible
end Tea

-- [moonshots_unified wrapper] closing lines
end
end Moonshots.M1
