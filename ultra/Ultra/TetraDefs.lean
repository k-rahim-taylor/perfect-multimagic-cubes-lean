/- Ultra.TetraDefs (hand-written, 2026-12-09): the perfect tetramagic predicate over the shared
   definitions of Ultra.Defs. Its text is the IsPerfectTetramagicCube block of
   PerfectTetramagicCube2048.lean / PerfectTetramagicCube4096.lean, whose other definitions are
   word for word those of Challenge.lean. Plus the one-line bridge: tetramagic implies trimagic. -/
module

public import Ultra.Defs

@[expose] public section

namespace PerfectTetramagic

open PerfectTrimagicCube128

/-- A perfect tetramagic (4-multimagic) cube of order `n`. -/
def IsPerfectTetramagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3 ∧
  IsPerfectPowerMagic C 4

/-- Forgetting the fourth power: a perfect tetramagic cube is a perfect trimagic cube. -/
theorem isPerfectTrimagicCube_of_tetramagic {n : ℕ} {C : Cube n}
    (h : IsPerfectTetramagicCube C) : IsPerfectTrimagicCube C :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end PerfectTetramagic
