# Moonshots: one master theorem for seven extensions of the multimagic method (Lean 4 + Rocq)

`Moonshots_Ultra_Funny_Unified_Multi_Magic.lean` states ONE theorem, `moonshots_ultra_funny_unified_multimagic`, a conjunction of
102 machine-checked statements (each copied verbatim from the module that proves it, `Moonshots/M1.lean` … `M7.lean`).
`rocq/Moonshots_Ultra_Funny_Unified_Multi_Magic.v` is the Rocq twin (101 statements; one Lean-only statement, `known_code`).
Check outputs: `CHECK_lean437.txt` (0 errors; the master theorem uses only `propext`, `Classical.choice`, `Quot.sound`) and
`CHECK_rocq901.txt` (all 102 Rocq statements closed under the global context; `coqchk`: Axioms: none).

## What is proved

| Part | Proved (theorem names) |
|---|---|
| M1 hypercubes and boxes | Cubes of every dimension with all sides d, over any finite field, are perfectly P-multimagic for every large enough d (`cubes`, `six`, `seven`); boxes whose sides stay within a fixed ratio (`allLargePowers`, `orthotopes`); the d × 2d rectangle along rows and columns (`rectangles`). Two refutations: equal row and column sums force a square grid (`rawImpossible`); `shortSide`. |
| M2 fractals | `fractal_magic` on digit-address line families, with the instances `simplex`, `pentachoron`, `carpet`, `vicsek`, `dust`, `menger`; on a pentachoron edge of power-of-two length the fourth powers never balance (`edge_obstruction`, `pentachoron_edge`). |
| M3 Clifford tori | [2m, m, m+1]_q Cauchy–Clifford codes for every m ≥ 2 (`family`, `distance`, `cauchy`); moment and slice statements on every flat Clifford grid (`clifford`, `slices`, `harmonic`); a 5 × 5 Nasik square (`nasik5`) and the impossibility for 3 × 3 (`nasik3`); `affine_limit`. |
| M4 lattices | The general lattice theorem (`festival`, `lattice`, `wonderland`) and three obstructions (`corners`, `triangle`, `partitions`). |
| M5 hypertime crystals | The slope decision criteria (`slopeCriterion`, `linear_crystal`, `arbitrary_crystal`, `momentCriterion`) and `binary_obstruction`. |
| M6 hexagons and stars | Centred zero-sum magic hexagons of orders 12, 13, 14 and 15 (`magic_hexagon_order_twelve` … `_fifteen`); the halving theorem `opposite_rows`; magic stars of 6, 8 and 10 points; a magic cuboctahedron, rhombic dodecahedron and concentric circles; the classical consecutive-integer hexagon exists only for orders 1 and 3 (`normal_orders`). |
| M7 Latin hypercubes and series | Strength-P maps give Latin hypercubes (`strength_molc`); XOR has strength 1 but is not Latin (`mix_not_latin`); the magic-series correspondence (`series_bijection`). |

## Not claimed

The Euclidean identification of the fractal shapes (the theorems are about digit-address lines); the E8, Leech, FCC, BCC, A_n and D_n
instances; general existence of hypertime crystals; sphere harmonics beyond the finite tests and the CP^(m-1) reading; hexagons of order
16 and up; the existence of semi-magic fillings; diagonals across unequal sides of a box; arbitrary aspect ratios.

## Check it yourself

Lean v4.37.0-rc2 with this repository's Mathlib (`lake exe cache get` first if needed). From the repository root:
```sh
LP=$(lake env printenv LEAN_PATH):$PWD/moonshots/.olean
for m in M1 M2 M3 M4 M5 M6 M7; do mkdir -p moonshots/.olean/Moonshots
  LEAN_PATH=$LP lean -DautoImplicit=false -R moonshots -o moonshots/.olean/Moonshots/$m.olean moonshots/Moonshots/$m.lean; done
LEAN_PATH=$LP lean -DautoImplicit=false -R moonshots moonshots/Moonshots_Ultra_Funny_Unified_Multi_Magic.lean
```
The last command prints the axioms of every conjunct and of the master theorem.

Rocq 9.x:
```sh
cd moonshots/rocq && for m in M1 M2 M3 M4 M5 M6 M7 Moonshots_Ultra_Funny_Unified_Multi_Magic; do coqc -Q . Moonshots $m.v; done
coqchk -o -Q . Moonshots Moonshots.Moonshots_Ultra_Funny_Unified_Multi_Magic
```

Both master files open with the proof retold as an Alice-in-Wonderland joke whose punch line is the master theorem.
