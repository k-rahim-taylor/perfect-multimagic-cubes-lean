/- Ultra.Defs: the shared definitions, copied verbatim from the published Challenge.lean
   (perfect-trimagic-cube-128-lean). The open statement at its end is omitted here; it is
   proved in Ultra.T128 under its original name. -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace PerfectTrimagicCube128


/-! ## Section 1: Standard Definitions for Perfect Trimagic Cubes -/

/-- A cube of order `n` populated with natural numbers. -/
abbrev Cube (n : ℕ) := Fin n → Fin n → Fin n → ℕ

/-- The magic constant for power `k` in a normal cube of order `n`. -/
def magicSum (n k : ℕ) : ℕ :=
  (∑ x ∈ Finset.Icc 1 (n ^ 3), x ^ k) / (n ^ 2)

/-- A cube is normal iff its entries are pairwise distinct and lie in `{1, ..., n^3}`. -/
def IsNormal {n : ℕ} (C : Cube n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2) ∧
  ∀ i j k, 1 ≤ C i j k ∧ C i j k ≤ n ^ 3

/-- All 3n^2 orthogonal lines sum to `S` at power `p`. -/
def OrthogonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∀ j k, ∑ i : Fin n, (C i j k) ^ p = S) ∧
  (∀ i k, ∑ j : Fin n, (C i j k) ^ p = S) ∧
  (∀ i j, ∑ k : Fin n, (C i j k) ^ p = S)

/-- All 4 space diagonals sum to `S` at power `p`. -/
def SpaceDiagonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∑ i : Fin n, (C i i i) ^ p = S) ∧
  (∑ i : Fin n, (C i i i.rev) ^ p = S) ∧
  (∑ i : Fin n, (C i i.rev i) ^ p = S) ∧
  (∑ i : Fin n, (C i.rev i i) ^ p = S)

/-- All 6n planar (face-parallel) diagonals sum to `S` at power `p`. -/
def PlanarDiagonalMagic {n : ℕ} (C : Cube n) (p S : ℕ) : Prop :=
  (∀ i, ∑ j : Fin n, (C i j j) ^ p = S) ∧
  (∀ i, ∑ j : Fin n, (C i j j.rev) ^ p = S) ∧
  (∀ j, ∑ i : Fin n, (C i j i) ^ p = S) ∧
  (∀ j, ∑ i : Fin n, (C i j i.rev) ^ p = S) ∧
  (∀ k, ∑ i : Fin n, (C i i k) ^ p = S) ∧
  (∀ k, ∑ i : Fin n, (C i i.rev k) ^ p = S)

/-- A cube is perfect `p`-magic if orthogonal lines, space diagonals,
    and planar diagonals all sum to `magicSum n p`. -/
def IsPerfectPowerMagic {n : ℕ} (C : Cube n) (p : ℕ) : Prop :=
  let S := magicSum n p
  OrthogonalMagic C p S ∧ SpaceDiagonalMagic C p S ∧ PlanarDiagonalMagic C p S

/-- A perfect trimagic (3-multimagic) cube of order `n`. -/
def IsPerfectTrimagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3


end PerfectTrimagicCube128
