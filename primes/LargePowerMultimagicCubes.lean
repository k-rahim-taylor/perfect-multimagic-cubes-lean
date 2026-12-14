/-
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

open Finset Module Filter
open scoped BigOperators
noncomputable section
namespace Cubes

-- A coordinate is constant, increasing, or decreasing.
abbrev Dir := Fin 3 → Fin 3
def Active (s : Dir) := ∃ i, s i ≠ 0

variable {n m P p d : ℕ}

def line {X : Type} (e : X ≃ Fin n) (s : Dir) (a : Fin 3 → X) (x : X) (i : Fin 3) :=
  if s i = 0 then a i else if s i = 1 then x else e.symm (e x).rev

def Magic (P n : ℕ) : Prop :=
  ∃ (X : Type) (_inst : Fintype X) (e : X ≃ Fin n)
    (C : (Fin 3 → X) ≃ Fin (n^3)), ∀ k ≤ P, ∃ b : ℕ,
    ∀ s : Dir, Active s → ∀ a, ∑ x : X, (C (line e s a x)).val ^ k = b

theorem oneBased (h : Magic P n) :
  ∃ (X : Type) (_inst : Fintype X) (e : X ≃ Fin n)
    (C : (Fin 3 → X) ≃ Fin (n^3)), ∀ k ≤ P, ∃ b : ℕ,
    ∀ s : Dir, Active s → ∀ a, ∑ x : X, ((C (line e s a x)).val + 1)^k = b := by
  obtain ⟨X, fX, e, C, h⟩ := h
  refine ⟨X, inferInstance, e, C, fun k hk => ?_⟩
  choose! b hb using h
  refine ⟨∑ i ∈ range (k+1), b i * k.choose i, fun s hs a => ?_⟩
  simp_rw [add_pow, one_pow, mul_one, Nat.cast_id]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by
    rw [← sum_mul, hb i (by have := mem_range.mp hi; omega) s hs a]

def pair {X Y : Type} (e : X ≃ Fin n) (f : Y ≃ Fin m) :=
  (e.prodCongr f).trans finProdFinEquiv

lemma pair_rev {X Y : Type} (e : X ≃ Fin n) (f : Y ≃ Fin m) (x : X) (y : Y) :
    (pair e f).symm (pair e f (x,y)).rev = (e.symm (e x).rev, f.symm (f y).rev) := by
  apply (pair e f).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [pair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_symm_apply,
    Fin.val_rev, finProdFinEquiv, Equiv.coe_fn_mk]
  have hx := (e x).isLt
  have hy := (f y).isLt
  have hm := Nat.mul_le_mul_left m (show (e x).val + 1 ≤ n from hx)
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one, Nat.mul_comm m n]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m n] at hm
  omega

lemma compose (hn : Magic P n) (hm : Magic P m) : Magic P (n*m) := by
  obtain ⟨X, fX, e, C, hc⟩ := hn
  obtain ⟨Y, fY, f, D, hd⟩ := hm
  let F : (Fin 3 → X × Y) ≃ (Fin 3 → X) × (Fin 3 → Y) :=
    ⟨fun z => (fun i => (z i).1, fun i => (z i).2),
      fun z i => (z.1 i, z.2 i), fun _ => rfl, fun _ => rfl⟩
  let G := (F.trans (pair C D)).trans (finCongr (mul_pow n m 3).symm)
  refine ⟨X × Y, inferInstance, pair e f, G, fun k hk => ?_⟩
  choose! b hb using hc
  choose! c hcc using hd
  refine ⟨∑ i ∈ range (k+1), c i * ((m^3)^(k-i) * b (k-i)) * k.choose i,
    fun s hs a => ?_⟩
  let l := fun x => (C (line e s (fun i => (a i).1) x)).val
  let r := fun y => (D (line f s (fun i => (a i).2) y)).val
  have he (x : X) (y : Y) :
      (G (line (pair e f) s a (x,y))).val = r y + m^3 * l x := by
    have hl : F (line (pair e f) s a (x,y)) =
        (line e s (fun i => (a i).1) x, line f s (fun i => (a i).2) y) := by
      apply Prod.ext <;> funext i <;> by_cases h : s i = 0 <;>
        by_cases j : s i = 1 <;> simp [F, line, pair_rev, h, j]
    simp only [G, Equiv.trans_apply, hl]
    rfl
  rw [Fintype.sum_prod_type]
  simp_rw [he, add_pow, mul_pow, Nat.cast_id]
  simp_rw [sum_comm (s := univ) (t := range (k+1))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp_rw [← sum_mul]
  simp_rw [← mul_sum]
  rw [show ∑ y, r y ^ i = c i from hcc i (by omega) s hs _,
      show ∑ x, l x ^ (k-i) = b (k-i) from hb _ (by omega) s hs _]

theorem fromSeeds {a : ℕ} (ha : 0 < a)
    (h : Magic P (p^a)) (g : Magic P (p^(a+1))) (hd : a*(a+1) ≤ d) :
    Magic P (p^d) := by
  have many {q : ℕ} (u : Magic P q) (j : ℕ) : Magic P (q^(j+1)) := by
    induction j with
    | zero => simpa using u
    | succ j ih => rw [pow_succ]; exact compose ih u
  have he := Nat.mod_add_div d a
  have hr := Nat.mod_lt d ha
  have hq : a+1 ≤ d/a := (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm])
  have eq : d = a*(d/a-d%a-1+1)+(a+1)*(d%a) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d/a-d%a), Nat.mul_sub,
      Nat.add_mul, one_mul]
    have := Nat.mul_le_mul_left a (show d%a ≤ d/a by omega)
    omega
  rw [eq, pow_add, pow_mul, pow_mul]
  cases d%a with
  | zero => simpa using many h (d/a-0-1)
  | succ j => exact compose (many h _) (many g j)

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

variable [Fact p.Prime]
abbrev X (p d : ℕ) := Fin d → ZMod p
abbrev V (p d : ℕ) := Fin 3 → X p d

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

def ray (p d : ℕ) [Fact p.Prime] (s : Dir) : X p d →ₗ[ZMod p] V p d :=
  LinearMap.pi fun i => if s i = 0 then 0 else
    if s i = 1 then LinearMap.id else -LinearMap.id

lemma ray_inj {s : Dir} (hs : Active s) : Function.Injective (ray p d s) := by
  obtain ⟨i,hi⟩ := hs
  intro x y h
  by_cases e : s i = 1 <;> simpa [ray,hi,e] using congrFun h i

lemma affine (s : Dir) (a : V p d) (x : X p d) :
    line (pack p d) s a x = line (pack p d) s a 0 + ray p d s x := by
  funext i j
  by_cases h : s i = 0 <;> by_cases g : s i = 1 <;>
    simp [line, ray, h, g, rev_pack, sub_eq_add_neg]

abbrev Idx (d : ℕ) := Fin 3 × Fin d

def sample {k : ℕ} (t : Fin k → Idx d) : V p d →ₗ[ZMod p] X p k :=
  { toFun := fun z j => z (t j).1 (t j).2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def flatten (p d : ℕ) [Fact p.Prime] : V p d ≃ X p (3*d) :=
  ⟨fun z i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
    fun z i j => z (finProdFinEquiv (i,j)), by intro z; funext i j; simp,
    by intro z; funext i; exact congrArg z (finProdFinEquiv.apply_symm_apply i)⟩

def Good (P : ℕ) (W : V p d ≃ₗ[ZMod p] V p d) : Prop :=
  ∀ s, Active s → ∀ k ≤ P, ∀ t : Fin k → Idx d, ∀ z : V p d,
    ∃ x, sample t (W (ray p d s x)) = sample t (W z)

theorem fromGood {W : V p d ≃ₗ[ZMod p] V p d} (hw : Good P W) :
    Magic P (p^d) := by
  let C := ((W.toEquiv.trans (flatten p d)).trans (pack p (3*d))).trans
    (finCongr (show p^(3*d) = (p^d)^3 by rw [mul_comm, pow_mul]))
  let w (i : Fin (3*d)) (a : ZMod p) := (digit p a).val * p^i.val
  have hc (z : V p d) (k : ℕ) : (C z).val ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => (univ : Finset (Fin (3*d)))),
        ∏ j, w (f j) (flatten p d (W z) (f j)) := by
    change (pack p (3*d) (flatten p d (W z))).val ^ k = _
    rw [pack_val, sum_pow']
  refine ⟨X p d, inferInstance, pack p d, C, fun k hk => ?_⟩
  let S := fun (s : Dir) (a : V p d) => ∑ x, (C (line (pack p d) s a x)).val ^ k
  let M := ∑ z : V p d, (C z).val ^ k
  have key (s : Dir) (hs : Active s) (a : V p d) :
      Fintype.card (V p d) * S s a = Fintype.card (X p d) * M := by
    have same (z : V p d) : S s a = ∑ x, (C (z + ray p d s x)).val ^ k := by
      unfold S
      simp_rw [hc]
      rw [sum_comm, sum_comm (s := univ) (t := Fintype.piFinset _)]
      apply sum_congr rfl
      intro f _
      let t : Fin k → Idx d := fun j => finProdFinEquiv.symm (f j)
      obtain ⟨y,hy⟩ := hw s hs k hk t (line (pack p d) s a 0 - z)
      rw [map_sub, map_sub, eq_sub_iff_add_eq] at hy
      refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_
      have he : sample t (W (line (pack p d) s a x)) =
          sample t (W (z + ray p d s (y+x))) := by
        rw [affine]
        simp only [map_add, ← hy]
        rw [add_assoc, add_left_comm]
      exact prod_congr rfl fun j _ => congrArg (w (f j)) (congrFun he j)
    calc
      _ = ∑ z : V p d, ∑ x, (C (z + ray p d s x)).val ^ k := by
        simp_rw [← same, sum_const, card_univ, smul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        have ht (x : X p d) : ∑ z, (C (z + ray p d s x)).val ^ k = M :=
          Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl
        simp_rw [ht, sum_const, card_univ, smul_eq_mul]
  refine ⟨S (fun _ => 1) 0, fun s hs a => ?_⟩
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos
    ((key s hs a).trans (key _ ⟨0, by decide⟩ 0).symm)

lemma space_card (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E]
    [Module (ZMod p) E] [FiniteDimensional (ZMod p) E] :
    Nat.card E = p ^ finrank (ZMod p) E := by
  rw [Nat.card_congr (Module.finBasis (ZMod p) E).equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem sufficient (hd : 0 < d) (bound : 27 * ((3*d)^P * p^P) + 1 < p^d) :
    Magic P (p^d) := by
  classical
  let K := ZMod p
  let E := V p d
  let U := Dual K E
  let T := Dual K (X p P)
  let : Fintype U := Fintype.ofEquiv _ (Module.finBasis K U).equivFun.symm.toEquiv
  let : Fintype T := Fintype.ofEquiv _ (Module.finBasis K T).equivFun.symm.toEquiv
  let I := {s : Dir // Active s} × (Fin P → Idx d) × T
  let B : I → Submodule K U := fun i => (LinearMap.range (ray p d i.1.val)).dualAnnihilator
  let x : I → U := fun i => i.2.2.comp (sample i.2.1)
  have fr (r : ℕ) : finrank K (X p r) = r := by
    simp [X, K]
  have fe : finrank K E = 3*d := by
    simp [E, V, Module.finrank_pi_fintype, fr]
  have cb (i : I) : Nat.card (B i) ≤ p^(2*d) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (LinearMap.range (ray p d i.1.val))
    rw [LinearMap.finrank_range_of_inj (ray_inj i.1.property), fr, fe] at h
    rw [space_card p, show finrank K (B i) = 2*d by apply Nat.add_left_cancel (n := d); exact h.trans (by omega)]
  have ci : Fintype.card I ≤ 27 * ((3*d)^P * p^P) := by
    have ht : Fintype.card T = p^P := by
      rw [← Nat.card_eq_fintype_card, space_card p, Subspace.dual_finrank_eq, fr]
    have hs : Fintype.card {s : Dir // Active s} ≤ 27 := by
      simpa [Dir, Fintype.card_fun] using
        (Fintype.card_le_of_injective _ (Subtype.val_injective (p := Active)))
    simp only [I, Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ht]
    exact Nat.mul_le_mul_right _ hs
  have cu : Fintype.card U = p^(3*d) := by
    rw [← Nat.card_eq_fintype_card, space_card p, Subspace.dual_finrank_eq, fe]
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨g,hg⟩ := avoid x B (p^(2*d)) cb (by
    rw [cu, show 3*d = d+2*d by omega, pow_add]
    have hb := Nat.mul_lt_mul_of_pos_right (show Fintype.card I + 1 < p^d by omega)
      (show 0 < p^(2*d) by positivity)
    rw [add_mul, one_mul] at hb
    have : 0 < p^(2*d) := by positivity
    omega)
  let e := Module.evalEquiv K E
  let W := (e.trans g.dualMap).trans e.symm
  have hw (u : U) (z : E) : u (W z) = g u z :=
    Module.apply_evalEquiv_symm_apply K E u _
  apply fromGood (W := W)
  intro s hs k hk t z
  let f : Fin P → Idx d := fun i =>
    if h : i.val < k then t ⟨i,h⟩ else (0,⟨0,hd⟩)
  let L := (sample f).comp (W.toLinearMap.comp (ray p d s))
  have hmem : sample f (W z) ∈ LinearMap.range L := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro u hu
    let j : I := (⟨s,hs⟩, f, u)
    have h0 : g (x j) ∈ B j := by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨v,rfl⟩
      rw [← hw]
      exact (Submodule.mem_dualAnnihilator _).mp hu _ ⟨v,rfl⟩
    change x j (W z) = 0
    rw [hg j h0]; rfl
  obtain ⟨v,hv⟩ := hmem
  refine ⟨v, ?_⟩
  funext i
  have hfi : f (Fin.castLE hk i) = t i := by simp [f]
  have H := congrFun hv (Fin.castLE hk i)
  change W (ray p d s v) (f (Fin.castLE hk i)).1 (f (Fin.castLE hk i)).2 =
    W z (f (Fin.castLE hk i)).1 (f (Fin.castLE hk i)).2 at H
  rw [hfi] at H
  exact H

theorem allLargePowers (p P : ℕ) [Fact p.Prime] :
    ∀ᶠ d : ℕ in atTop, Magic P (p^d) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let c : ℝ := 27 * 3^P * (p:ℝ)^P + 1
  have h := (tendsto_pow_const_div_const_pow_of_one_lt P hp).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with d hh hd
  apply sufficient hd
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  have h1 : (1:ℝ) ≤ (d:ℝ)^P := one_le_pow₀ (by exact_mod_cast hd)
  rw [mul_pow]
  have : 27 * ((3:ℝ)^P * (d:ℝ)^P * (p:ℝ)^P) + 1 < (p:ℝ)^d := by
    dsimp [c] at hh
    linarith
  exact_mod_cast this

lemma anyBase (P a : ℕ) (ha : 1 < a) : ∀ᶠ d : ℕ in atTop, Magic P (a^d) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a.Prime
    · let : Fact a.Prime := ⟨h⟩
      exact allLargePowers a P
    obtain ⟨b, hd, hb, hb'⟩ := Nat.exists_dvd_of_not_prime2 ha h
    obtain ⟨c,rfl⟩ := hd
    have hc : 1 < c := by
      by_contra! he
      nlinarith
    filter_upwards [ih b hb' hb, ih c (by nlinarith) hc] with d u v
    rw [mul_pow]
    exact compose u v

lemma overlap (a r : ℕ) (ha : 1 < a) (hr : a*a ≤ r) :
    a^(r+1) ≤ (a+1)^r := by
  have h (k : ℕ) : (a+k)*a^k ≤ a*(a+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_right (a+1) ih, Nat.zero_le (k*a^k)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  rw [pow_succ]
  exact le_trans (by nlinarith [Nat.mul_le_mul_right (a^r) hr, Nat.zero_le (a*a^r)]) (h r)

theorem ratioToOne (P : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ n, Magic P n ∧ N ≤ n ∧ (n:ℝ) ≤ (1+ε)*N := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max 1 (1/ε))
  obtain ⟨ha,he⟩ := max_lt_iff.mp ha
  have h : 1 < a := by exact_mod_cast ha
  rw [div_lt_iff₀ hε] at he
  obtain ⟨t,ht⟩ := eventually_atTop.1 ((anyBase P a h).and (anyBase P (a+1) (by omega)))
  let C := a^t * (a+1)^t
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (C*(a+1)^(a*a)+1)] with N hN
  have ex : ∃ r, N ≤ C*(a+1)^r := by
    refine ⟨N, ?_⟩
    exact (Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ a+1) N).trans (Nat.le_mul_of_pos_left _ hc))
  let r := Nat.find ex
  have hr : N ≤ C*(a+1)^r := Nat.find_spec ex
  have hr' : a*a < r := by
    by_contra! h'
    have := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega : 0 < a+1) h')
    omega
  have hl : C*a^r < N := by
    have h0 : r-1 < r := by omega
    have hm : C*(a+1)^(r-1) < N := lt_of_not_ge (Nat.find_min ex h0)
    apply lt_of_le_of_lt _ hm
    apply Nat.mul_le_mul_left
    simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using overlap a (r-1) h (by omega)
  let f (i : ℕ) := C*a^(r-i)*(a+1)^i
  have fx : ∃ i, N ≤ f i := ⟨r, by simpa [f] using hr⟩
  let i := Nat.find fx
  have fi : N ≤ f i := Nat.find_spec fx
  have ir : i ≤ r := Nat.find_min' fx (by simpa [f] using hr)
  have ip : 0 < i := Nat.pos_of_ne_zero fun e => by simp [e,f,hl.not_ge] at fi
  refine ⟨f i, ?_, fi, ?_⟩
  · have eq : f i = a^(t+(r-i))*(a+1)^(t+i) := by unfold f C; rw [pow_add,pow_add]; ring
    rw [eq]
    exact compose (ht _ (by omega)).1 (ht _ (by omega)).2
  · have il : i-1 < i := by omega
    have hp : f (i-1) < N := lt_of_not_ge (Nat.find_min fx il)
    have eq : f i*a = f (i-1)*(a+1) := by
      unfold f
      have hs : (a+1)^i = (a+1)^(i-1)*(a+1) := by
        rw [← pow_succ, Nat.sub_add_cancel ip]
      rw [hs, show r-(i-1) = r-i+1 by omega, pow_succ]
      ring
    have er : (f i:ℝ)*a = (f (i-1):ℝ)*(a+1) := by exact_mod_cast eq
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < a)
    rw [er]
    have hs : (f (i-1):ℝ) ≤ N := by exact_mod_cast hp.le
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ a+1),
      mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) N)]


theorem primeOrders (P p d : ℕ) (hp : p.Prime)
    (h : 27 * ((3*d)^P * p^P) + 1 < p^d) : Magic P (p^d) := by
  let : Fact p.Prime := ⟨hp⟩
  exact sufficient (by cases d <;> simp_all) h

theorem ratioToOneNat (P b : ℕ) (hb : 1 < b) :
    ∃ X, ∀ x : ℕ, X ≤ x → ∃ y, Magic P y ∧ x ≤ y ∧ b*y ≤ (b+1)*x := by
  have h : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  apply eventually_atTop.1
  filter_upwards [ratioToOne P (1/(b:ℝ)) (by positivity)] with x hx
  obtain ⟨y,hy,hl,hu⟩ := hx
  refine ⟨y,hy,hl,?_⟩
  have H : (b:ℝ)*y ≤ ((b:ℝ)+1)*x := by
    apply (mul_le_mul_of_nonneg_left hu h.le).trans_eq
    field_simp
  exact_mod_cast H

theorem largeOrders (P : ℕ) :
    (∀ p : ℕ, p.Prime → ∀ᶠ d : ℕ in atTop, Magic P (p^d)) ∧
    (∀ a : ℕ, 1 < a → ∀ᶠ d : ℕ in atTop, Magic P (a^d)) ∧
    (∀ b : ℕ, 1 < b → ∃ X, ∀ x : ℕ, X ≤ x →
      ∃ y, Magic P y ∧ x ≤ y ∧ b*y ≤ (b+1)*x) :=
  ⟨fun p hp => @allLargePowers p P ⟨hp⟩, anyBase P, ratioToOneNat P⟩

#print axioms ratioToOneNat
#print axioms primeOrders
#print axioms largeOrders
#print axioms oneBased
#print axioms compose
#print axioms fromSeeds
#print axioms avoid
#print axioms fromGood
#print axioms sufficient
#print axioms allLargePowers
#print axioms anyBase
#print axioms ratioToOne
set_option maxHeartbeats 0
abbrev Mat := ℕ → ℕ → ℕ

abbrev Triple := Fin 3 × Fin 3 × Fin 3
def dirs : List Triple :=
  [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,2,0),(1,0,1),(1,0,2),
   (0,1,1),(0,1,2),(1,1,1),(1,1,2),(1,2,1),(1,2,2)]
def sg (p : ℕ) (i : Fin 3) := if i = 0 then 0 else if i = 1 then 1 else p-1
def along (p m : ℕ) (a : Mat) (d : Triple) : Mat := fun i j =>
  sg p d.1*a i j + sg p d.2.1*a i (m+j) + sg p d.2.2*a i (2*m+j)
def seek (p : ℕ) (r : ℕ → ℕ) : ℕ → Option ℕ :=
  Nat.rec none (fun j ih => (bif r j % p == 0 then ih else some j))
def piv (p m : ℕ) (a : Mat) (i : ℕ) := seek p (a i) m
def elim (p : ℕ) (a : Mat) (i j : ℕ) : Mat := fun k l =>
  a i j % p * a k l + (p - a k j % p) * a i l
def test (p m : ℕ) (l : List ℕ) : ℕ → Mat → Bool :=
  List.rec (fun _ _ => true) (fun i _ ih q a =>
    (bif q == 0 then true else
      (match piv p m a i with | none => false | some j => ih (q-1) (elim p a i j) && ih q a)
      ) ) l
def block (p m t : ℕ) (l : List ℕ) : Mat := fun i j =>
  let r := i % m
  let h := j / m * m + (j%m + m - r) % m
  (l[i/m]?.getD 0 / 10^h % 10) * (if j%m < r then t else 1) % p
def good (p m q : ℕ) (a : Mat) :=
  dirs.all fun d => test p m (List.range (3*m)) q (along p m a d)
def invert (n p : ℕ) (a b : Mat) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    ((List.range n).map fun k => a i k * b k j).sum % p == if i = j then 1 else 0


theorem splitAll {D : Type} {d : D} {l : List D} {f : D → Bool}
    (h : f d = true) (t : l.all f = true) : (d::l).all f = true := by
  simp [h,t]

def act (a : Mat) (x : X p m) (i : ℕ) : ZMod p := ∑ j : Fin m, (a i j : ZMod p)*x j

lemma act_add (a : Mat) (x y : X p m) (i : ℕ) :
    act a (x+y) i = act a x i + act a y i := by
  simp [act, mul_add, sum_add_distrib]

lemma pivot_step {a : Mat} {i j : ℕ} (hj : j < m) (hn : a i j % p ≠ 0)
    (s : Finset ℕ) (w : ℕ → ZMod p)
    (h : ∀ u : ℕ → ZMod p, ∃ x : X p m, ∀ k ∈ s, act (elim p a i j) x k = u k) :
    ∃ x : X p m, ∀ k ∈ insert i s, act a x k = w k := by
  let c := (a i j : ZMod p)
  have hc : c ≠ 0 := by
    intro e
    exact hn (by simpa [c, ZMod.val_natCast] using congrArg ZMod.val e)
  obtain ⟨x,hx⟩ := h fun k => c*w k - a k j*w i
  let t := (w i - act a x i) / c
  refine ⟨x + fun l => if l = (⟨j,hj⟩ : Fin m) then t else 0, ?_⟩
  intro k hk
  rw [act_add]
  have he : act a (fun l : Fin m => if l = (⟨j,hj⟩ : Fin m) then t else 0) k =
      a k j * t := by simp [act, mul_ite]
  rw [he]
  apply mul_left_cancel₀ hc
  have ht : c*t = w i - act a x i := mul_div_cancel₀ _ hc
  rcases mem_insert.mp hk with rfl|hk
  · change c * (act a x k + c*t) = _
    rw [ht]
    ring
  have hh := hx k hk
  have hh' : c * act a x k - a k j * act a x i = c*w k - a k j*w i := by
    rw [← hh]
    unfold act
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    simp only [elim, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ (Fact.out : p.Prime).pos).le,
      ZMod.natCast_self, ZMod.natCast_mod, c]
    ring
  linear_combination hh' + (a k j : ZMod p) * ht

omit [Fact p.Prime] in
lemma seek_ok {r : ℕ → ℕ} {j : ℕ} (e : seek p r m = some j) :
    j < m ∧ r j % p ≠ 0 := by
  induction m with
  | zero => cases e
  | succ m ih =>
    change (bif r m % p == 0 then seek p r m else some m) = some j at e
    by_cases h : r m % p = 0
    · simp [h] at e
      exact ⟨Nat.lt_succ_of_lt (ih e).1, (ih e).2⟩
    · simp [beq_eq_false_iff_ne.mpr h] at e
      subst j
      exact ⟨Nat.lt_succ_self _, h⟩

lemma reach (a : Mat) (l : List ℕ) (q : ℕ) (h : test p m l q a = true)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i ∈ l) (hq : s.card ≤ q) (w : ℕ → ZMod p) :
    ∃ x : X p m, ∀ i ∈ s, act a x i = w i := by
  induction l generalizing a s q w with
  | nil => exact ⟨0, fun i hi => by simpa using hs i hi⟩
  | cons i l ih =>
    cases q with
    | zero =>
      have : s = ∅ := card_eq_zero.mp (by omega)
      exact ⟨0, by simp [this]⟩
    | succ q =>
      change (match piv p m a i with
          | none => false
          | some j => test p m l q (elim p a i j) && test p m l (q+1) a) = true at h
      cases e : piv p m a i with
      | none => simp [e] at h
      | some j =>
        simp only [e, Bool.and_eq_true] at h
        by_cases hi : i ∈ s
        · obtain ⟨hj,hn⟩ := seek_ok e
          rw [← insert_erase hi]
          apply pivot_step hj hn
          intro u
          apply ih _ _ h.1 _ _ _ u
          · intro k hk
            exact (List.mem_cons.mp (hs k (mem_of_mem_erase hk))).resolve_left (mem_erase.mp hk).1
          · rw [card_erase_of_mem hi]
            omega
        · apply ih _ _ h.2 _ _ hq w
          intro k hk
          exact (List.mem_cons.mp (hs k hk)).resolve_left (by rintro rfl; contradiction)

def applyM (a : Mat) (x : X p m) : X p m := fun i => act a x i
lemma onto {a b : Mat} (h : invert m p a b = true) :
    Function.Surjective (applyM a : X p m → X p m) := by
  simp only [invert, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  intro x
  refine ⟨applyM b x, ?_⟩
  funext i
  simp only [applyM, act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  have hh (j : Fin m) :
      (∑ k : Fin m, (a i k : ZMod p)*b k j) = if i=j then 1 else 0 := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) (h i i.isLt j j.isLt)
    rw [ZMod.natCast_mod] at e
    rw [Fin.sum_univ_eq_sum_range (fun k => (a i k : ZMod p)*b k j)]
    rw [← List.sum_toFinset _ List.nodup_range] at e
    rw [show (List.range m).toFinset = range m by ext; simp] at e
    simpa [← Fin.ext_iff, apply_ite] using e
  simp_rw [← sum_mul, hh]
  simp


lemma projected (a : Mat) (s : Dir) (x : X p m) (i : ℕ) :
    act a (flatten p m (ray p m s x)) i =
      act (along p m a (s 0,s 1,s 2)) x i := by
  have hr (u : Fin 3) (j : Fin m) :
      ray p m s x u j = (sg p (s u) : ZMod p) * x j := by
    have hp := (Fact.out : p.Prime).pos
    by_cases h : s u = 0 <;> by_cases g : s u = 1 <;>
      simp [ray, sg, h, g, Nat.cast_sub hp]
  unfold act
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3*m)),
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [flatten, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hr]
  simp [Fin.sum_univ_succ, along, finProdFinEquiv, Nat.add_comm j.val,
    Nat.mul_comm m 2]
  ring

def flip (i : Fin 3) : Fin 3 := if i = 0 then 0 else if i = 1 then 2 else 1

lemma orient (s : Dir) (hs : Active s) :
    ∃ r : Dir, (r 0,r 1,r 2) ∈ dirs ∧
      ∀ x : X p m, ∃ y, ray p m s y = ray p m r x := by
  have H : ∀ i j l : Fin 3, (i,j,l) ∈ dirs ∨
      (flip i,flip j,flip l) ∈ dirs ∨ i = 0 ∧ j = 0 ∧ l = 0 := by decide
  rcases H (s 0) (s 1) (s 2) with h|h|⟨h,g,r⟩
  · exact ⟨s,h,fun x => ⟨x,rfl⟩⟩
  · refine ⟨flip ∘ s,h,fun x => ⟨-x,?_⟩⟩
    funext i
    by_cases u : s i = 0 <;> by_cases v : s i = 1 <;> simp [ray, flip, u, v]
  · obtain ⟨u,hu⟩ := hs
    exact False.elim (hu (by fin_cases u <;> assumption))

theorem sound {a b : Mat} (ha : invert (3*m) p a b = true)
    (hg : good p m P a = true) : Magic P (p^m) := by
  let e := flatten p m
  let f := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto ha,rfl⟩)
  let W : V p m ≃ₗ[ZMod p] V p m :=
    { e.trans (f.trans e.symm) with
      map_add' := by intros; funext i j; exact act_add a _ _ _
      map_smul' := by
        intro c z
        funext i j
        change act a (c • e z) _ = c * act a (e z) _
        simp [act, mul_sum, mul_left_comm] }
  apply fromGood (W := W)
  intro s hs k hk t z
  obtain ⟨r,hd,hr⟩ := orient (p := p) (m := m) s hs
  let v (j : Fin k) := (finProdFinEquiv (t j)).val
  obtain ⟨x,hx⟩ := reach _ _ _ (List.all_eq_true.mp hg _ hd) (univ.image v)
    (by intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact List.mem_range.mpr (finProdFinEquiv (t j)).isLt)
    (card_image_le.trans (by simpa using hk)) (act a (e z))
  obtain ⟨y,hy⟩ := hr x
  refine ⟨y, ?_⟩
  rw [hy]
  funext j
  exact (projected a r x (v j)).trans (hx _ (mem_image_of_mem _ (mem_univ j)))

#print axioms sound
set_option Elab.async false
macro "checkTable" : tactic => `(tactic| (
  constructor
  · decide +kernel
  unfold good dirs
  iterate 13
    apply splitAll
    · as_aux_lemma => decide +kernel
  rfl))

def a35 := block 3 5 1 [112211220211021, 210201001201200, 100101020211220]
def b35 := block 3 5 1 [21110120010202, 2021201111220, 120221100220220]

theorem table35 : invert 15 3 a35 b35 = true ∧ good 3 5 3 a35 = true := by
  checkTable
#print axioms table35

def a54 := block 5 4 2 [312243431032, 401310223213, 130034422030]
def b54 := block 5 4 2 [202443443001, 432321021040, 320010110312]

theorem table54 : invert 12 5 a54 b54 = true ∧ good 5 4 3 a54 = true := by
  checkTable
#print axioms table54

def a74 := block 7 4 3 [163461405222, 632552353645, 15315342533]
def b74 := block 7 4 3 [144502260264, 116504623065, 532265453055]

theorem table74 : invert 12 7 a74 b74 = true ∧ good 7 4 3 a74 = true := by
  checkTable
#print axioms table74

def a56 := block 5 6 2 [24020343433343130, 110321420324210444, 201431120040011212]
def b56 := block 5 6 2 [101212321410400414, 43001143413321041, 131424134024120213]

theorem table56 : invert 18 5 a56 b56 = true ∧ good 5 6 4 a56 = true := by
  checkTable
#print axioms table56

def a76 := block 7 6 3 [111404132513216641, 110310223215245621, 436634645642444244]
def b76 := block 7 6 3 [230361143464564656, 614312354003444440, 312054604335354355]

theorem table76 : invert 18 7 a76 b76 = true ∧ good 7 6 4 a76 = true := by
  checkTable
#print axioms table76

def a38 := block 3 8 2 [212210220222201221212100, 100112122011100121110122, 201212221222201102100121]
def b38 := block 3 8 2 [1002022210202211002122, 202101102100010210111122, 110102201002111120220122]

theorem table38 : invert 24 3 a38 b38 = true ∧ good 3 8 4 a38 = true := by
  checkTable
#print axioms table38

theorem cert3_5 : Magic 3 (3^5) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact sound table35.1 table35.2
#print axioms cert3_5
theorem cert5_4 : Magic 3 (5^4) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sound table54.1 table54.2
#print axioms cert5_4
theorem cert7_4 : Magic 3 (7^4) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sound table74.1 table74.2
#print axioms cert7_4
theorem cert5_6 : Magic 4 (5^6) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sound table56.1 table56.2
#print axioms cert5_6
theorem cert7_6 : Magic 4 (7^6) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sound table76.1 table76.2
#print axioms cert7_6
theorem cert3_8 : Magic 4 (3^8) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact sound table38.1 table38.2
#print axioms cert3_8
def curve : Mat := fun i j => ([
  [1, 0, 0, 2, 0, 0, 4, 0, 0],
  [1, 1, 1, 2, 2, 2, 4, 4, 4],
  [1, 2, 4, 2, 4, 8, 4, 8, 5],
  [4, 1, 3, 1, 3, 9, 2, 6, 7],
  [4, 5, 9, 1, 4, 5, 2, 8, 10],
  [4, 9, 1, 1, 5, 3, 2, 10, 6],
  [2, 1, 6, 4, 2, 1, 1, 6, 3],
  [2, 3, 10, 4, 6, 9, 1, 7, 5],
  [2, 5, 7, 4, 10, 3, 1, 8, 9]] : List (List ℕ))[i]?.getD [] |>.getD j 0
def back : Mat := fun i j => ([
  [3, 0, 0, 6, 2, 8, 0, 0, 0],
  [1, 6, 4, 5, 7, 10, 0, 0, 0],
  [7, 8, 7, 8, 6, 8, 0, 0, 0],
  [0, 0, 0, 8, 10, 7, 8, 2, 6],
  [0, 0, 0, 3, 2, 6, 1, 4, 6],
  [0, 0, 0, 7, 8, 7, 8, 6, 8],
  [5, 0, 0, 0, 0, 0, 7, 10, 8],
  [9, 10, 3, 0, 0, 0, 5, 9, 8],
  [8, 6, 8, 0, 0, 0, 7, 8, 7]] : List (List ℕ))[i]?.getD [] |>.getD j 0

theorem table113 : invert 9 11 curve back = true ∧ good 11 3 3 curve = true := by
  checkTable
#print axioms table113

theorem curveSeeds : Magic 3 (11^3) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact sound table113.1 table113.2
#print axioms curveSeeds
end Cubes
