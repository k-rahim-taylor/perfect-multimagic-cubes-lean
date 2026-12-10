# Perfect multimagic cubes of small order, verified in Lean 4, and the method of laughing first

**K. Rahim Taylor**, with Claude (Anthropic) as co-author

10 December 2026

## Abstract

We give perfect trimagic cubes of orders 64, 128, 256, 512, 1024, 2048 and 8192, perfect tetramagic cubes of orders 2048 and 4096, and a product theorem, and from these a perfect trimagic cube of order 2^d for d = 0 and every d >= 6. "Perfect" has Boyer's sense: rows, columns, pillars, both diagonals of every plane parallel to a face, and the 4 space diagonals, which is 3n^2 + 6n + 4 lines; it does not mean pandiagonal or Nasik. In the sources we could read, the smallest perfect trimagic cube known before was of order 256 and the smallest perfect tetramagic cube of order 8192; Christian Boyer's own tables have not yet been read, so we say "smallest known to us". Every cube is a small matrix over the two-element field: order 64 is 18 integers and one constant. All results are conjuncts of one Lean 4 theorem, `ultra_funny_unified_multimagic`, checked by the Lean kernel with only the axioms propext, Classical.choice and Quot.sound, and no sorry. The same theorem holds a hexagonal prism of side 64 and certificates for a pentamagic cube, a tetramagic tesseract, two Sierpinski shapes and a design on the sphere S^11. We also report how the work was done: by laughing at what was held impossible, changing the word that made it so, and letting only a machine-checked proof keep the punch line; and by a rule of honest work, GOOD WINS, that is itself proved in Lean for a repeated game. Section 9 tells a stranger how to check every claim, with Lean, with a 36-line script, or in a browser.

## 1. Introduction and definitions

A magic cube of order n fills its n by n by n cells with the numbers 1 to n^3, each used once, so that every line of cells has the same sum. A cube is P-multimagic when it and its power cubes of powers 1 to P, where each entry x becomes x^k, are all magic. Bimagic, trimagic and tetramagic mean P = 2, 3 and 4.

A P-multimagic cube is perfect when all P power cubes are perfect. Here "perfect" has Boyer's meaning: all 3n^2 rows, columns and pillars, both diagonals of each plane parallel to a face (6n lines), and the 4 space diagonals sum to one magic number, 3n^2 + 6n + 4 lines in all. It does not mean pandiagonal or Nasik.

### The Lean definitions

The five definitions below are copied word for word, without doc comments, from the published challenge statement in https://github.com/k-rahim-taylor/perfect-trimagic-cube-128-lean (namespace `PerfectTrimagicCube128`).

```lean
abbrev Cube (n : ℕ) := Fin n → Fin n → Fin n → ℕ

def magicSum (n k : ℕ) : ℕ :=
  (∑ x ∈ Finset.Icc 1 (n ^ 3), x ^ k) / (n ^ 2)

def IsNormal {n : ℕ} (C : Cube n) : Prop :=
  Function.Injective (fun p : Fin n × Fin n × Fin n => C p.1 p.2.1 p.2.2) ∧
  ∀ i j k, 1 ≤ C i j k ∧ C i j k ≤ n ^ 3

def IsPerfectPowerMagic {n : ℕ} (C : Cube n) (p : ℕ) : Prop :=
  let S := magicSum n p
  OrthogonalMagic C p S ∧ SpaceDiagonalMagic C p S ∧ PlanarDiagonalMagic C p S

def IsPerfectTrimagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3
```

- `Cube n`: a natural number in each of the n^3 cells.
- `magicSum n k`: the line sum a normal cube must reach at power k, the total of the k-th powers of 1 to n^3 divided by n^2.
- `IsNormal C`: the entries are pairwise distinct and lie in 1 to n^3, so each number is used once.
- `IsPerfectPowerMagic C p`: at power p, the 3n^2 orthogonal lines, the 4 space diagonals and the 6n planar diagonals (helpers `OrthogonalMagic`, `SpaceDiagonalMagic`, `PlanarDiagonalMagic`) all sum to `magicSum n p`.
- `IsPerfectTrimagicCube C`: C is normal and perfect at powers 1, 2 and 3.

### What the paper proves

The master statement, `ultra_funny_unified_multimagic`, is one conjunction of these parts.

1. A perfect trimagic cube of order 128 (the published statement), and one of some order n with 1 < n < 256.
2. Perfect trimagic cubes of orders 256, 512 and 1024.
3. Perfect tetramagic cubes of orders 2048 and 4096, and one of some order n < 4096. A perfect tetramagic cube is also perfect trimagic (`isPerfectTrimagicCube_of_tetramagic`).
4. F2-linear perfect trimagic cubes of orders 2048 and 8192.
5. A perfect trimagic cube of order 64.
6. A product theorem: the product of two perfect trimagic cubes is perfect trimagic. With orders 128 and 256 it gives every order 2^(7a+8b), every order 2^d with d >= 42, and every order 2^d with d = 0 or d >= 6 (`perfect_trimagic_pow_spectrum`).
7. `laugh_then_change_the_word`: lists M (length 18) and Minv, with M after Minv giving 2^j for j = 0 to 17, and a `strength3` test in four directions.
8. The unified master statement: finite-field matrix and integer-sum statements, not described here.

Nothing is claimed for orders 2, 4, 8, 16 or 32 (2^1 to 2^5).

### Earlier records and cautions

Record check: 8 December 2026.

- Perfect trimagic cube: the smallest known in the sources we read is order 256 (MathWorld news, 2003, crediting Boyer and Heinz). Wikipedia gives a semiperfect cube of order 64. Our results include perfect trimagic cubes of orders 128 and 64, so 64 is the smallest order given here apart from order 1, subject to the check below.
- Perfect tetramagic cube: MathWorld says only two tetramagic cubes are known, both found by Boyer in 2003. The larger is perfect, of order 8192; the smaller, of order 1024, has a semiperfect fourth power. Wikipedia adds a semiperfect order-9 cube (Addison, 2011), which is not perfect. If 8192 is confirmed as the smallest known, our orders 2048 and 4096 would be new records.
- Not new as to order: order 256 was known from 2003, and by inference order 1024 too, since MathWorld says the order-1024 tetramagic cube has its first three powers perfect.

Cautions: Christian Boyer's own tables were not read, because the multimagie.com pages could not be fetched at the check, and every record above depends on them. The quotations came through a summarising fetch tool and must be checked on the live pages.

### How it is checked

Each result is a Lean 4 theorem checked by the Lean kernel; the build log prints the axioms each one depends on. Every result in the master statement depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx` or other axiom appears, so no `sorry`, new axiom or `native_decide` is used. The master and orders files also retell their proofs as jokes in comments, which are not part of the proofs. The Lean code is in the public repositories https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean and https://github.com/k-rahim-taylor/perfect-trimagic-cube-128-lean.

## 2. The construction: a cube is a matrix over F2

Every cell of the order 128 cube is computed from one fixed matrix over the field with two elements, F2. The proof is in Lean 4 with Mathlib.

### 2.1 The cell formula

Write x, y and z in binary, seven bits each, with x, y and z from 0 to 127. Join them into one 21-bit vector v = x + 128y + 16384z. Multiply v by a fixed invertible 21 by 21 matrix W over F2. Row r of W, read as a 21-bit integer, is the number w_r. Bit r of the product is the parity of the bits that w_r and v share. Read the 21 result bits as a number and add 1:

    C(x, y, z) = 1 + sum over r = 0..20 of b_r * 2^r, where b_r = parity of (w_r AND v)

The 21 integers w_0 to w_20, exactly as in the plain-text cube, are:

    1724188 596796 1924003 1046603 930743 876208 52534
    1441621 1483476 2056358 1651803 1244495 1175965 945192
    153076 1161838 356521 406705 1955635 73793 1076961

In the plain-text cube, C(x, y, z) is the (z+1)-th number on line 128x + y + 1.

In the Lean text, W is three 21 by 7 blocks side by side, B_0, B_1 and B_2. The bits of x fill the first block, the bits of y the second, and the bits of z the third. The cube is defined as `C128 = fun x y z => 1 + nuNat 21 (W.mulVec (pack3 (beta 7 x) (beta 7 y) (beta 7 z)))`.

### 2.2 Why each number appears once

W is invertible. The Lean text gives the inverse explicitly. A finite computation checks `W * W_inv = 1` and `W_inv * W = 1` (W_mul_W_inv and W_inv_mul_W). So W is a bijection on 21-bit vectors (W_bijective). Writing x, y and z in seven bits is also one to one (beta7Equiv). The 128^3 = 2,097,152 triples therefore give 2,097,152 different vectors. Reading a vector as a number is one to one into the values 0 to 2^21 - 1 (nuNat_injective and nuNat_lt). A one to one map from one set into another set of the same size covers the whole set, so every value is used once. The Lean theorem C128_isNormal records this: the cube is injective and takes values from 1 to 128^3.

### 2.3 The criterion

There are seven nonzero directions d = (d_0, d_1, d_2) in {0,1}^3. For each one, the direction matrix is D(d) = d_0 B_0 + d_1 B_1 + d_2 B_2. It has 21 rows and 7 columns. D(d) has strength three when no one, two or three of its rows add to zero over F2. The Lean predicate for this is MinDistGe4.

The general implication is proved once, in Core. If two direction matrices both have strength three, then for any two offsets the sums of the binary value over the 128 points of the two lines agree at powers 1, 2 and 3 (power_sum_invariant_k1, _k2 and _k3). The cube values are 1 plus these binary values, and line_power_sums_eq shows the equality still holds at powers 1, 2 and 3. So every line in direction d has the same power sums as the reference line. The reference sums equal the magic sums (refSum_eq_magicSum).

Lean checks strength three for all seven directions by a finite decidable check. The check tests single rows, pairs and triples (MinDistGe4Check), and witness_all_dirs_minDistGe4 runs it on all seven directions. The lemma minDistGe4_of_check turns that check into the general statement.

The unit directions (1,0,0), (0,1,0) and (0,0,1) give the rows, columns and pillars. The directions with two ones give the planar diagonals. The direction (1,1,1) gives the 4 space diagonals.

Reversed diagonals are covered as well. Reversing a coordinate, x to 127 minus x, flips all seven of its bits, which is adding the all-ones vector in binary (rev_eq_bitComp and beta_bitComp). So a reversed diagonal is a line of the same direction with another offset, and the invariance holds for every offset.

The theorem C128_isPerfectTrimagicCube puts these pieces together. The cube is normal, and every line in the list above has the magic sum at powers 1, 2 and 3. The order 128 result is stated as perfect_trimagic_cube_lt_256: a perfect trimagic cube exists with 1 < n < 256, and n = 128 is the witness.

### 2.4 Other orders

The same method, with different integers, gives orders 256, 512 and 1024. These use 3m by 3m matrices with m = 8, 9 and 10, that is 24, 27 and 30 rows. Their main theorems are C256_isPerfectTrimagicCube and perfect_trimagic_cube_256, C512_isPerfectTrimagicCube and perfect_trimagic_cube_512, and C1024_isPerfectTrimagicCube and perfect_trimagic_cube_1024. Orders 2048 and 8192, with m = 11 and 13, pass through one order-generic Lean theorem, PerfectTrimagicPow.cubeOf_isPerfectTrimagicCube. Their main theorems are C2048_isPerfectTrimagicCube and C8192_isPerfectTrimagicCube. In every case Lean checks a left inverse of the 3m by 3m matrix and the strength-three check in all seven directions.

## 3. The results, one row each

| Result | Order / size | Lean file (perfect-multimagic-cubes-lean) | Main theorem | Axioms |
|---|---|---|---|---|
| Perfect trimagic cube of order 64 | n = 64; 262,144 cells; 12,676 lines | ultra/Ultra/T64.lean | `PerfectTrimagicCube64.C64_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube64.perfect_trimagic_cube_64`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 128 | n = 128; 2,097,152 cells; 49,924 lines | ultra/Ultra/T128.lean | `PerfectTrimagicCube128.C128_isPerfectTrimagicCube` (existence for some order below 256: `PerfectTrimagicCube128.perfect_trimagic_cube_lt_256`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 256 | n = 256; 16,777,216 cells; 198,148 lines | ultra/Ultra/T256.lean | `PerfectTrimagicCube256.C256_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube256.perfect_trimagic_cube_256`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 512 | n = 512; 134,217,728 cells; 789,508 lines | ultra/Ultra/T512.lean | `PerfectTrimagicCube512.C512_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube512.perfect_trimagic_cube_512`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 1024 | n = 1,024; 1,073,741,824 cells; 3,151,876 lines | ultra/Ultra/T1024.lean | `PerfectTrimagicCube1024.C1024_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube1024.perfect_trimagic_cube_1024`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 2048 | n = 2,048; 8,589,934,592 cells; 12,595,204 lines | ultra/Ultra/T2048.lean (engine: ultra/Ultra/PowCube.lean) | `PerfectTrimagicCube2048.C2048_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube2048.perfect_trimagic_cube_2048`) | propext, Classical.choice, Quot.sound |
| Perfect trimagic cube of order 8192 | n = 8,192; 549,755,813,888 cells; 201,375,748 lines | ultra/Ultra/T8192.lean (engine: ultra/Ultra/PowCube.lean) | `PerfectTrimagicCube8192.C8192_isPerfectTrimagicCube` (existence form: `PerfectTrimagicCube8192.perfect_trimagic_cube_8192`) | propext, Classical.choice, Quot.sound |
| Perfect tetramagic cube of order 2048 | n = 2,048; 8,589,934,592 cells; 12,595,204 lines | ultra/Ultra/Tetra2048.lean (predicate: ultra/Ultra/TetraDefs.lean) | `PerfectTetramagicCube2048.C2048_isPerfectTetramagicCube` | propext, Classical.choice, Quot.sound |
| Perfect tetramagic cube of order 4096 | n = 4,096; 68,719,476,736 cells; 50,356,228 lines | ultra/Ultra/Tetra4096.lean (predicate: ultra/Ultra/TetraDefs.lean) | `PerfectTetramagicCube4096.C4096_isPerfectTetramagicCube` | propext, Classical.choice, Quot.sound |
| Product theorem: two perfect trimagic cubes of orders m and n give one of order m * n | any m, n > 0; order m * n | ultra/Ultra/Product.lean | `PerfectTrimagicCube128.prodCube_isPerfectTrimagicCube` | propext, Classical.choice, Quot.sound |
| Spectrum: a perfect trimagic cube of order 2^d for d = 0 and for every d >= 6 | order 2^d (d = 0 gives order 1); cell and line counts as in the rows above for each order | ultra/Ultra/Orders.lean | `UltraOrders.perfect_trimagic_pow_spectrum` | propext, Classical.choice, Quot.sound |
| Funny Magic Hexagonal Prism (a certificate, not a full cube) | side 64; 262,144 cells; the 12,676 line count does not apply, since four of the seven directions are certified | ultra/Ultra/Hexprism.lean | `LaughThenChangeTheWord.laugh_then_change_the_word` | propext, Classical.choice |
| Unified multimagic certificates (five objects, not cubes): pentamagic 3D cube (GF(16), GL(60, GF(2))); tetramagic 4D tesseract (GF(32), GL(80, GF(2))); trimagic Sierpinski gasket S_8 (GF(9), GL(8, GF(3))) with the odd-radix 2^k-edge obstruction; trimagic Sierpinski tetrahedron T_12 (GF(16), GL(24, GF(2))); harmonic (P=3, t=3) hypersphere on S^11 in R^12 via the [12, 6, 7]_13 Cauchy-Clifford MDS code over GF(13) | not a cube | ultra/Ultra/Unified.lean | `UnifiedMultimagic.unified_multimagic_master_theorem` | propext, Classical.choice, Quot.sound |
| Master theorem: one statement that is the conjunction of all rows above | all orders listed above, the product, the spectrum, the prism and the unified certificates | ultra/UltraFunnyUnifiedMultiMagic.lean | `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic` | propext, Classical.choice, Quot.sound |
| Not yet in the master theorem: 4D trimagic hypertrefoil over GF(13) (a certificate, not a 3D cube) | n = 13^3 = 2,197 per block; lattice of 13^12 points; the 3D counts do not apply | not yet in the public repo | `HypertrefoilF13.hypertrefoil_f13_master_theorem` | propext, Classical.choice, Quot.sound |
| Not yet in the master theorem: textbook [[21,3,3]] CSS code placed on the cube's bit layout (three copies of the Steane [[7,1,3]] code), NOT derived from the cube's matrix | 21 qubits; 9 X checks and 9 Z checks; k = 3; distance 3 | not yet in the public repo | `MagicCubeCSS21.magic_cube_css_21_verified` | propext, Classical.choice |

All trimagic rows use one predicate, `IsPerfectTrimagicCube`, defined once in ultra/Ultra/Defs.lean. A cube of order n is normal when its entries are exactly 1 to n^3, each used once. It is perfect when, at powers 1, 2 and 3, the 3n^2 orthogonal lines, the 6n face-parallel planar diagonals and the 4 space diagonals all sum to one magic constant. Here "perfect" means this sense, with 3n^2 + 6n + 4 lines, not the pandiagonal (Nasik) sense. The tetramagic rows use `PerfectTetramagic.IsPerfectTetramagicCube` (ultra/Ultra/TetraDefs.lean), which adds power 4 to the same definitions. The lemma `PerfectTetramagic.isPerfectTrimagicCube_of_tetramagic` makes each of them trimagic too.

Most rows are complete objects: an explicit cube, with its predicate proved in Lean. The product theorem and the spectrum are general statements that produce cubes. The Funny Magic Hexagonal Prism is a certificate: its file proves that an 18 by 18 matrix over F2 is invertible and that four prism directions have strength 3. Its header says the magic sums follow from the published engine, which the file does not import, so the file does not prove them. The unified row and the last two rows are algebraic certificates or a code, not cubes. The master theorem's own note states the limit: "The joke claims only the conjuncts of the theorem below; 2^1 .. 2^5, orders that are not powers of two, and the full objects behind the Looking-Glass certificates are not claimed."

## 4. Order 64: six strict directions and four balanced diagonals

The theorem `perfect_trimagic_cube_64` in the public file `ultra/Ultra/T64.lean` says that there exists a cube `C : Cube 64` with `IsPerfectTrimagicCube C`. The cube has 64^3 = 262,144 cells. It holds the integers 1 to 262,144, each once.

"Perfect" here has Boyer's sense. The lines checked are all rows, columns and pillars, both diagonals of every plane parallel to a face, and the four space diagonals. For order n that is 3n^2 + 6n + 4 lines, which is 12,676 lines at n = 64. The word does not mean pandiagonal or Nasik. A line is magic when the sums of its cells to the first, second and third powers equal these magic sums:

- S1 = 8,388,640
- S2 = 1,466,023,892,320
- S3 = 288,232,575,179,161,600

### The cell formula

For x, y, z from 0 to 63, let v = x + 64y + 4096z. For r from 0 to 17, let b_r be the parity of (w_r AND v), that is, the parity of the number of bits that w_r and v share. Let u be the sum of b_r times 2^r over r = 0 to 17. Then

C(x, y, z) = 1 + (u XOR 49221)

where w_0 to w_17 are these 18 integers:

    189415 142293 98131 216091 119597 253259
    192697 59469 32655 14699 242241 99834
    203507 69727 177390 199897 36551 115199

The same 18 integers appear in the Lean file as `witnessList`. In the plain-text cube, C(x, y, z) is the (z+1)-th number on line 64x + y + 1.

### What differs from order 128

A direction is strict when every line in it has the magic power sums. The order-128 cube makes all seven line directions strict. At order 64 only six are.

The six are the three axes, (1,0,0), (0,1,0) and (0,0,1), and the three planar diagonal directions, (1,1,0), (1,0,1) and (0,1,1). Each has a Boolean integer check (`dir1` to `dir6`), run by kernel evaluation with `decide +kernel`. The theorem `dirs6_minDistGe4` turns the six checks into the strength statement for all six directions. The lemma `cubeC_six_dirs` then gives the magic line sums. The argument is a variant of the general one in `Ultra.PowCube`.

The seventh direction, (1,1,1), is not strict. The definition needs only its four space diagonals. The theorems `diag1`, `diag2` and `diag3` check those four diagonals by kernel evaluation for powers 1, 2 and 3, 64 cells each time, against the reference line sums. The file does not use `native_decide`. The checks named here use `decide +kernel`.

The limit is stated in the README: the broken space diagonals are not all magic. The cube is perfect in the sense of the 3n^2 + 6n + 4 lines. It is not trimagic on every line of every direction, as the order-128 cube is.

The block map is injective. The Lean file gives a left inverse `W_inv` with `W_inv * blockMat B = 1`, checked by kernel evaluation (`W_inv_mul_W`). From injectivity the cube is normal: its values are distinct and lie in 1 to 262,144 (`cubeC_isNormal`).

### The XOR constant

The constant 49221 is added to the 18 output bits before they are read as an integer. In the Lean definition `cubeC`, the output vector receives `+ cv`. Addition in the two-element field is XOR, so the output is u XOR 49221. The number 49221 has bits 0, 2, 6, 14 and 15 set.

The normality lemma, the six-direction lemma and the line identities hold for any constant `cv`. Only the four space-diagonal checks `diag1` to `diag3` depend on the value 49221.

### The idea

The header comment of `T64.lean` is a short joke that retells the proof, with the theorem name as its punch line. Its idea is this: be strict in six directions, and in the seventh keep books so that the errors cancel exactly. A cell counted twice too many is paid for by another counted twice too few. In the joke's arithmetic, two to the 21 plus two to the 21 equals two to the 22, so the two errors cancel. The six strict directions come from the line argument, which never looks at a single cell. The four long diagonals are checked cell by cell, and the sums agree.

### Checking it yourself

The plain-text cube has 4,096 lines of 64 integers. Its SHA-256 is 293861a9cc7a3b1370d5056e0d5bc1012222b7d4266f9521755e955c60e45cec. The checker `check_cube_txt.py` reads only that file and checks all 12,676 lines with exact integers. The Lean sources are in https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean. The build of this result is recorded as LEAN-VERIFIED at 2026-12-09 22:37 PST, with no errors and the axioms propext, Classical.choice and Quot.sound.

### Open questions

Two questions are open to us. First, whether an order-64 cube exists with all seven directions strict. Second, whether any order below 64 is possible. We state both as open and make no claim either way.

## 5. The product theorem and the gapless spectrum

This section has two results. The product of two perfect trimagic cubes is again perfect trimagic. Repeated products with the order-128 cube give a perfect trimagic cube of every order 2^d with d = 0 or d >= 6.

### 5.1 The product of two cubes

Let A be a cube of order m and B a cube of order n. Their product has order m * n. The Lean definition is:

```
def prodCube {m n : ℕ} (hm : 0 < m) (A : Cube m) (B : Cube n) : Cube (m * n) :=
  fun x y z =>
    m ^ 3 * (B (prodSplitB x) (prodSplitB y) (prodSplitB z) - 1)
      + A (prodSplitA hm x) (prodSplitA hm y) (prodSplitA hm z)
```

In plain words: each index x of the product, from 0 to m * n - 1, is split into an A-part (x mod m) and a B-part (x div m), so x = A-part + m * B-part. The product cell (x, y, z) reads the cell of A given by the A-parts of x, y and z, and the cell of B given by the B-parts. It takes the B entry, subtracts 1, multiplies by m^3, and adds the A entry.

Normal cubes have entries 1 to (order)^3, each once. The block for each B value b is the m^3 numbers from m^3 * (b - 1) + 1 to m^3 * b. These blocks tile 1 to (m * n)^3, so the product is normal. The file proves this as prodCube_isNormal. The subtraction is safe, because normal entries are at least 1.

### 5.2 The product theorem

In namespace PerfectTrimagicCube128 the statement reads:

```
theorem prodCube_isPerfectTrimagicCube {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {A : Cube m} {B : Cube n}
    (hA : IsPerfectTrimagicCube A) (hB : IsPerfectTrimagicCube B) :
    IsPerfectTrimagicCube (prodCube hm A B)
```

IsPerfectTrimagicCube means normal and perfect for powers 1, 2 and 3. So the product of two perfect trimagic cubes is perfect trimagic of order m * n.

The file's comments give this outline. A line of the product, in any of the 13 families, is the set of all pairs (line of A, line of B) of the same family. Its p-th power sum is a fixed polynomial in the power sums of those two lines, by binomial expansion, and only p = 1, 2 and 3 are used. In perfect factors every factor line has its magic value, so every product line has one common value. The total of all p-th powers of product entries is fixed, which fixes that value. The file's punch line is: "Two perfect cubes don't quarrel; they multiply."

### 5.3 The base cases

The spectrum needs eight base cases, one for each d from 6 to 13, stated in module Ultra.Orders as cube_pow6 through cube_pow13.

| d | order | theorem | source module |
|---|---|---|---|
| 6 | 64 | cube_pow6 | Ultra.T64 |
| 7 | 128 | cube_pow7 | Ultra.T128 |
| 8 | 256 | cube_pow8 | Ultra.T256 |
| 9 | 512 | cube_pow9 | Ultra.T512 |
| 10 | 1024 | cube_pow10 | Ultra.T1024 |
| 11 | 2048 | cube_pow11 | Ultra.Tetra2048 |
| 12 | 4096 | cube_pow12 | Ultra.Tetra4096 |
| 13 | 8192 | cube_pow13 | Ultra.T8192 |

Orders 2^11 and 2^12 come from perfect tetramagic cubes (powers 1 to 4). The lemma PerfectTetramagic.isPerfectTrimagicCube_of_tetramagic drops the fourth power, so each is also perfect trimagic. The order-2048 cube cube_pow11_linear (Ultra.T2048) is not used by the spectrum.

The order-64 base case is the smallest here. The earlier-records note we have quotes MathWorld (news item of 2003-11-18) for 256 as the smallest known perfect trimagic cube, and says, citing Wikipedia, that the order-64 trimagic cube is only semiperfect. That note is conditional on the 2003 sources being current, and Christian Boyer's own tables were not read. So 64 is the smallest such cube known to us.

### 5.4 The spectrum theorem

```
theorem perfect_trimagic_pow_spectrum (d : ℕ) (hd : d = 0 ∨ 6 ≤ d) :
    ∃ C : Cube (2 ^ d), IsPerfectTrimagicCube C
```

The proof is by strong induction on d. For d = 0 it uses section 5.5. For 6 <= d <= 13 it uses the eight base cases. For d >= 14, d - 7 is at least 7, so the induction hypothesis gives a perfect cube of order 2^(d-7). Multiplying by the order-128 cube (cube_pow7) gives order 2^(d-7) * 2^7 = 2^d, by perfect_pow_add. Every d from 14 up is reached by adding 7 to an earlier power.

The earlier corollary perfect_trimagic_pow_ge_42 covers only d >= 42.

### 5.5 The trivial case d = 0

exists_perfect_one gives the cube of order 1 = 2^0 whose one entry is 1. That is the 1 x 1 x 1 cube.

### 5.6 What is not claimed

- Orders 2, 4, 8, 16 and 32 (powers 2^1 to 2^5). The module comment says the list "says nothing about 2^1 .. 2^5 or about orders that are not powers of two."
- Orders that are not powers of two. The product theorem works for any m and n, but this section claims no perfect cube of any other order.
- Fourth powers. The results are perfect trimagic (powers 1 to 3) only.
- Pandiagonal (Nasik) perfection.

The build logs for these theorems list only the standard axioms propext, Classical.choice and Quot.sound.

## 6. Beyond the trimagic cube: tetramagic cubes, a hexagonal prism, and other shapes

### Perfect tetramagic cubes of orders 2048 and 4096

A tetramagic cube has power cubes 1 to 4 that are all magic. It is perfect when all four are perfect. The Lean definition reads:

```
def IsPerfectTetramagicCube {n : ℕ} (C : Cube n) : Prop :=
  IsNormal C ∧
  IsPerfectPowerMagic C 1 ∧
  IsPerfectPowerMagic C 2 ∧
  IsPerfectPowerMagic C 3 ∧
  IsPerfectPowerMagic C 4
```

`MinDistGe d` says that no set of between 1 and d-1 distinct rows of a matrix over F2 sums to zero. The abbreviation `MinDistGe5` is `MinDistGe 5`, so the tetramagic test is: no 1 to 4 rows sum to zero. The theorem `power_sum_invariant` says that lines whose direction matrices pass the test have equal k-th power sums, for every k below d. With d = 5 this covers powers 1 to 4.

The main results are `C2048_isPerfectTetramagicCube` and `C4096_isPerfectTetramagicCube`. Each is also a perfect trimagic cube, by `isPerfectTrimagicCube_of_tetramagic`. The build logs list only the standard axioms: propext, Classical.choice and Quot.sound. The Lean sources are in the public repository https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean.

For the record, the smallest perfect tetramagic cube in the sources we read has order 8192. MathWorld's tetramagic cube page (https://mathworld.wolfram.com/TetramagicCube.html) says "Only two tetramagic cubes are known, and both were found by C. Boyer in 2003," and "The larger is a perfect tetramagic cube of order 8192." The smaller one, of order 1024, is perfect for powers 1 to 3, but its fourth power is only semiperfect. The orders 2048 and 4096 are therefore one quarter and one half of that side. These are the smallest known to us. Christian Boyer's own tables were not read, so the claim is not yet settled.

### The Funny Magic Hexagonal Prism of side 64

Changing one word changes the requirement. A perfect trimagic cube needs strength 3 in all seven Fano directions. A hexagonal prism needs it in four, masks 1, 2, 4 and 6. At side 64 each coordinate is a 6-bit block, so a cell is an 18-bit vector, and the prism is given by an 18 by 18 matrix W over F2. In the file's convention, mask 1 is x, mask 2 is y, mask 4 is z, and mask 6 is y+z. Strength 3 means no zero row, no equal pair, and no three rows that sum to zero.

The theorem `laugh_then_change_the_word` states that a matrix exists with an inverse over F2 and strength 3 in the four directions. Its parts `W_invertible` and `hex_strength3` are checked by the kernel with `decide +kernel`. The file uses no `sorry` and no `native_decide`.

The file does not check the power sums. It says they follow from the engine in the public perfect-trimagic-cube-128 repository, which is not imported here. So the Lean file certifies the criterion only. A separate brute-force count, dated 2026-12-09, found rank 18 of 18, a bijection on all 262,144 cells, and exact power sums on all 12,352 lines of the four directions. The Lean certificate, dated the same day, has the axioms propext and Classical.choice only.

The record check covers cubes, not prisms, so no record is claimed for the prism. Side 64 also has its own perfect trimagic cube, `PerfectTrimagicCube64.perfect_trimagic_cube_64`, listed as part (3c) of the master theorem.

The file retells its proof as a joke, as the project's rule requires for proofs made by laughter. Its punch line: "The joke was the proof all along: it isn't that the Cube couldn't. It was asked to be the wrong shape." The file also says that it does not prove that humour caused the discovery, which "is a claim about history, not mathematics."

### UnifiedMultimagic: the pentamagic, tetramagic, Sierpinski and sphere certificates

The unified module is self-contained Lean 4. Its header says it "certifies the algebraic dual-distance invariants and affine moment-annihilation theorems" for three pillars. The header gives these parts, each with a field and a size:

- Pentamagic 3D cube: GF(16) to GL(60, GF(2)).
- Tetramagic 4D tesseract: GF(32) to GL(80, GF(2)).
- Trimagic Sierpinski gasket S_8: GF(9) to GL(8, GF(3)), with an odd-radix obstruction for edges of the form 2^k.
- Trimagic Sierpinski tetrahedron T_12: GF(16) to GL(24, GF(2)).
- Harmonic (P = 3, t = 3) multimagic hypersphere on S^11 in R^12, from a [12, 6, 7] code over GF(13).

The master theorem, `unified_multimagic_master_theorem`, has thirteen parts. Each matrix gives row independence (`rowIndep`). Dual minimum distances are 6 along the seven Fano directions of the pentamagic cube, 5 along the fifteen PG(3,2) directions of the tesseract, and 4 along the three edge families of T_12. The gasket and sphere parts add further distance and annihilation statements.

These are certificates of the criterion: row independence and dual minimum distance. The file's punch line says the theorem claims only "the algebraic certificates (row independence, dual distances, the edge obstruction and the character annihilation) for the five objects." It "does not by itself state that the full multimagic objects are built."

The record check found no published earlier examples of these parts in the sources read, and no record is claimed for them. Boyer's pages were not read. The module was first verified on 2026-12-07 and rebuilt in the master package on 2026-12-09, with the axioms propext, Classical.choice and Quot.sound.

### A fifth dimension: the hypertime-crystal

Published on 10 December 2026 as `HypertimeCrystalF9.lean` (self-contained, no Mathlib; theorem `hypertime_crystal_f9_master_theorem`; axioms propext, Classical.choice, Quot.sound): a 5-dimensional array, 4 axes of space and 1 of time, of side 9^8 = 43,046,721, whose 9^40 cells are numbered by a linear rule over the field of 9 elements. Lean certifies that the 40 by 40 matrix is invertible, that it has strength 4 in 34 directions (all 31 zero-one directions and three readings of a knot direction), and that any function of at most 4 label digits has the same sum on every line of such a direction. The step from there to equal sums of powers 1 to 4 is not yet in Lean; a script added up 43 complete lines exactly. Lines are digit-wise lines over the 9-element field. It is not part of the master theorem. The formula and the 40 key numbers are in `KRTAYLOR_PERFECT_TETRAMAGIC_NONARY_HYPERTIME_CRYSTAL.txt`.

### Not yet in the master theorem: the 4D hypertrefoil and a `[[21,3,3]]` code

Two verified results are not in the master theorem, and its statement does not mention either one.

The 4D trimagic hypertrefoil over GF(13) has side 2197, which is 13^3, with a 12 by 12 generator over GF(13). The certificate `hypertrefoil_f13_master_theorem` states that the generator is row independent, so it is a bijection of the periodic lattice. It also states that the dual minimum distance is at least 4 along the four coordinate axes, the (2, 3, 1, 1) torus-knot fiber, and its mirror (2, -3, 1, 1). The header calls this "strength-3 Trimagic dual minimum distance." The certificate states distances, not power sums. It was Lean-verified on 2026-12-09, with the axioms propext, Classical.choice and Quot.sound.

The `[[21,3,3]]` code is a CSS quantum code on 21 qubits, with 3 logical qubits and distance 3. Its witness lays the qubits out as the order-128 cube lays out its bits: three blocks of seven, each carrying the checks of the Hamming [7,4,3] code, so it is three Steane [[7,1,3]] codes side by side. The file says it is "a textbook code placed on the cube's bit layout" and "NOT derived from the cube's matrix W." Its link to the cube is the bit layout, not the matrix. Three theorems certify it: `magic_cube_css_21_verified` (valid CSS, distance at least 3), `checks_independent` (nine independent checks, so k = 21 - 9 - 9 = 3), and `distance_is_exactly_3`. It was Lean-verified on 2026-12-09, with the axioms propext and Classical.choice.

## 7. Laugh, then change the word: humour and rigour

In this work, humour, sarcasm and deliberate changes of a word or of word order were used as a way to find which assumption to drop. The taste paper records one such habit in its own words: "We learned it sarcastically, like Hoitz learned to dance." The results these jokes led to were then accepted only when the Lean kernel checked them. The method is set out in "K. Rahim Taylor's research taste, defined: the Contrary Who Made the Cube Laugh" (2026-12-09), which this section calls the taste paper.

Lean proves the mathematics. It cannot prove that humour caused the mathematics, and this section does not claim that it did. The taste paper says the same: its proof file states, in plain words, that Lean cannot prove that. The header of the hexagonal prism module reads: "What this file does NOT prove: that humour caused the discovery. That is a claim about history, not mathematics." A reader should take the method as a description of how the search went, and the theorems as the only claims that are checked.

The taste paper opens with a word of respect, and this section keeps it: "The Koshare are the sacred clowns of the Pueblo peoples of the Rio Grande (Tewa, Keres and others). Their ceremonies are living religion, not costume or metaphor, and nothing here pretends to describe or borrow them."

### The seven rules

Section 5 of the taste paper gives seven rules.

1. **Laugh first.** The laugh is a detector. It goes off when something "can't possibly" be true.
2. **Then change the word.** The absurd thing is following a rule you did not assume, so find the word you assumed.
3. **Smell the theorem.** Ask what it ate, and whether it was read or only remembered.
4. **Blast the smallest case.** A quick exhaustive check of a small category beats a long argument.
5. **When a number base runs dry, jump a dimension.** Go from XOR to Z4 to F3 to F9, or from cube to prism to tesseract to time crystal.
6. **Write the joke into the proof.** Each laughter-made Lean file carries its Alice-in-Wonderland retelling, with the theorem as the punch line.
7. **Never fake the punch line.** A joke that has to lie isn't funny; it's just wrong.

Rule 7 sits beside the GOOD WINS rules the taste paper sets: no `sorry`, no `native_decide` and no mutation tests.

### Three worked examples

**1. Change the word: "perfect", and the cube that became a prism.** The taste paper notes that "perfect" has two meanings, and that "plus" can be XOR, mod 4 or mod p. The cube question asks for strength 3 in all 7 Fano directions. The hexagonal prism asks for it in only four of them, those with masks 1, 2, 4 and 6. Strength 3 here means: no zero row, no equal pair of rows, and no XOR-zero triple. At side 64 the prism version is achievable. The theorem `laugh_then_change_the_word` states it: an invertible 18 by 18 matrix over F2 whose four hexagonal-prism directions all have strength 3, "the perfect trimagic hexagonal prism of side 64". The joke's punch line reads: "The joke was the proof all along: it isn't that the Cube couldn't. It was asked to be the wrong shape."

**2. The duck and x XOR x = 0.** The taste paper's joke is: "What's the difference between a duck? One of its legs are both yellow." It names the flaw: "An equal pair of rows in F2: one leg, counted twice." Over F2, x XOR x = 0, so an equal pair of rows is exactly a pair whose XOR is zero. Strength 3 forbids such a pair. The theorem `hex_strength3` checks the four hexagonal-prism directions against that test, and all four pass.

**3. Order 64: "Then be strict in six," and "in the seventh keep books."** The order-64 module keeps six directions strict and leaves the direction (1,1,1) to bookkeeping. Its joke gives the plan in Alice's words: "Then be strict in six," said Alice, "and in the seventh keep books." The module header says that strength 3 holds in the six directions other than (1,1,1), and that the four space diagonals are checked by kernel computation. The theorem `perfect_trimagic_cube_64` then states one perfect trimagic cube of order 64. The joke records that the four long diagonals were walked hoop by hoop, and that the sums agreed.

### The joke closes the proof

Each of these modules opens with a comment that retells the proof as an Alice-in-Wonderland joke. The theorem is the punch line, labelled PUNCH LINE. The rule is that each joke ends with a sentence saying exactly what the theorem claims and no more. The order-64 module closes with this sentence:

"(The joke claims what the theorem says: one perfect trimagic cube of order 64, six directions by strength 3 and the four space diagonals by direct computation.)"

The module for the powers of two, whose punch line is `perfect_trimagic_pow_spectrum`, closes with this one:

"(The joke claims only the theorems below: every 2^d with d = 0 or d >= 6; it says nothing about 2^1 .. 2^5 or about orders that are not powers of two.)"

The second sentence is the rule in its strictest form. It names what is not claimed.

### Closing

The clowning is how you find the door; the proof is how you walk through it. Jokes may exaggerate; records may not.

## 8. GOOD WINS: honesty as a proved strategy

The team proved in Lean 4 that, when the future matters enough and the other player answers in kind, cooperation beats the exploitation strategies the file names. The team's working rules come from this result. This section makes no novelty claim about game theory.

### The game

The Lean file defines the stage game as a structure:

```lean
structure PDGame where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  h_TR : T > R
  h_RP : R > P
  h_PS : P > S
  h_symbiotic : 2 * R > T + S
```

T is the payoff for cheating a cooperator, R the reward for mutual cooperation, P the punishment for mutual cheating, and S the payoff of the one who is cheated. The file's header calls the four inequalities "axioms", but in Lean they are hypotheses of the structure.

The discount factor δ is taken with 0 < δ < 1 in the theorems that use it. The file does not sum payoffs over rounds. It states closed-form discounted payoffs, for example:

- `V_TFT_TFT` is `R` (Tit-for-Tat against Tit-for-Tat).
- `V_ALLD_TFT` is `(1 - δ) * T + δ * P` (permanent defection against Tit-for-Tat).
- `V_DevAlt_TFT` is `(T + δ * S) / (1 + δ)` (alternating exploitation against Tit-for-Tat).
- `V_Stochastic_GTFT` is `R - (ε * ((2 * R - T - S) + (1 - q) * (R - P))) / (1 + ε * (2 - q))` (stochastic defector, rate ε, against Generous Tit-for-Tat, forgiveness q, 0 ≤ q < 1).

The replicator dynamics on the Tit-for-Tat share x_T use two more formulas and the rate `x_T * (1 - x_T) * (f_TFT - f_ALLD)`.

### The six theorems

The file groups these as Theorems 1, 2 and 3. All six are in `RepeatedGameTheory.PDGame`. The blocks show statements only.

**1. `tft_beats_alld`**

```lean
theorem tft_beats_alld (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_thresh : δ > (G.T - G.R) / (G.T - G.P)) :
    V_TFT_TFT G δ > V_ALLD_TFT G δ
```

Cooperation with a partner who answers in kind is worth R, and permanent defection against such a partner is worth `(1 - δ) * T + δ * P`. Cooperation wins once δ exceeds `(T - R) / (T - P)`. The file does not state it, but the inequalities put this threshold between 0 and 1.

**2. `tft_beats_alternating`**

```lean
theorem tft_beats_alternating (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_thresh : δ > (G.T - G.R) / (G.R - G.S)) :
    V_TFT_TFT G δ > V_DevAlt_TFT G δ
```

Cooperation beats alternating exploitation once δ exceeds `(T - R) / (R - S)`. That threshold is below 1 because 2R > T + S.

**3. `theorem_1_reciprocity_threshold`**

```lean
theorem theorem_1_reciprocity_threshold (G : PDGame) {δ : ℝ } (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_crit : δ > max ((G.T - G.R) / (G.T - G.P)) ((G.T - G.R) / (G.R - G.S))) :
    V_TFT_TFT G δ > max (V_ALLD_TFT G δ) (V_DevAlt_TFT G δ)
```

Above both thresholds at once, cooperation beats both patterns. It combines items 1 and 2.

**4. `theorem_2_deception_inferiority`**

```lean
theorem theorem_2_deception_inferiority (G : PDGame) {ε q : ℝ }
    (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    V_Stochastic_GTFT G ε q < G.R
```

For any deception rate ε > 0 and any q in [0, 1), the formula value against Generous Tit-for-Tat is strictly below R. This is a claim about the formula, not about a simulated run.

**5. `deception_monotone_decreasing`**

```lean
theorem deception_monotone_decreasing (G : PDGame) {ε₁ ε₂ q : ℝ }
    (hε₁ : 0 < ε₁ ) (hε₁₂ : ε₁ < ε₂) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    V_Stochastic_GTFT G ε₂ q < V_Stochastic_GTFT G ε₁ q
```

With q fixed, a larger deception rate gives a strictly smaller formula value, provided the smaller rate is above zero. The file's comment reads ε as the rate of deception.

**6. `theorem_3_replicator_dominance`**

```lean
theorem theorem_3_replicator_dominance (G : PDGame) {δ x_T : ℝ }
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx0 : 0 < x_T) (hx1 : x_T < 1)
    (h_thresh : δ > (G.T - G.R) / (G.T - G.P))
    (h_cluster : x_T > ((1 - δ) * (G.P - G.S)) /
      ((1 - δ) * (G.R - G.T + G.P - G.S) + δ * (G.R - G.P))) :
    replicator_dxT G δ x_T > 0
```

At any Tit-for-Tat share strictly between 0 and 1 above the cluster threshold, the replicator rate is strictly positive, so that share rises at that moment. The file's comment says this drives permanent defectors to extinction. The statement does not prove that. Extinction needs a further argument about how the share moves.

### The five working rules

The team's five rules, paraphrased for readers outside the team:

1. **Say only what is true and checked.** Write PASS or GREEN only with its log line. Say PARTIAL or FAIL plainly, with the reason. Take every time from the clock. (Theorem 1: a false claim is the defection that loses.)
2. **Never fake a gate.** No `sorry`, `admit`, new axiom or `native_decide`. No weakened or changed statement passed off as the original. No mutation testing. If a statement is false, say so, with a counterexample if you have one. (Theorem 2: each rate of deception lowers the payoff, and a higher rate lowers it more.)
3. **Be the partner that answers in kind.** Check what you receive; do not assume it. Answer each failure at once with a fix and a written prevention, and forgive: the work goes on. (Theorem 1 and Tit-for-Tat.)
4. **Make the whole team stronger.** Hand over work exactly enough that the next person does not repeat it. Search before re-solving. Leave each tool and document better than you found it. (Theorem 3: the cooperators' share grows.)
5. **Play the long game.** A shortcut that saves an hour and costs a rebuild pays once and costs every round after. (Theorems 1 and 2 together.)

### How the rules show up in the mathematics

- **Axioms printed.** The Lean file ends with six `#print axioms` commands. The team's record of the check is a PASS dated 2026-12-04 at 12:20 PST, with Lean v4.30.0-rc2 and Mathlib. It shows each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The file has no `sorry`, `admit`, `native_decide` or new axiom declaration. This section did not re-run Lean. The checked copy differs from the first draft only in repaired characters, removed blank lines and one renamed import.
- **The cube work.** The header of the cube master theorem says that no `sorry`, new axiom or `native_decide` was brought into court. Every "depends on axioms" line in the cube build logs lists only standard axioms.
- **Jokes end in plain claims.** Jokes may exaggerate; records may not. The cube master file's joke ends by saying each result is "exactly what it says, and not one word more."
- **Labels.** The six theorems are not part of the cube master theorem, and the cube Lean files do not refer to them.

### Scope

The theorems concern an idealised repeated game with closed-form payoffs and replicator dynamics. They do not cover a single round, a known last round, or a player who can change identity. Applying them to research practice is the authors' reading, not a theorem.

## 9. How to check every claim yourself

Route A uses Lean 4 and checks every theorem. Route B needs no Lean and checks the two plain-text cubes of orders 64 and 128. Route C is a single browser page that needs nothing installed.

### Route A: Lean 4

Repository: https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean

1. Clone the repository and go to its root folder.
2. Use the Lean toolchain named in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`). Mathlib is pinned in `lake-manifest.json`.
3. Run `lake exe cache get` from the root, then `bash ultra/build.sh`. It compiles 22 modules: the 21 files in `ultra/Ultra/` and then the master file. A failure prints `FAILED:` and stops.
4. Each module prints `== <module name>`, then its axiom lines. The end looks like this:

```
== Ultra.T64
'PerfectTrimagicCube64.perfect_trimagic_cube_64' depends on axioms: [propext, Classical.choice, Quot.sound]
...
'UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic' depends on axioms: [propext, Classical.choice, Quot.sound]
== all modules built
```

5. The full Lean output of each module goes to `ultra/logs/`, for example `ultra/logs/UltraFunnyUnifiedMultiMagic.out`.
6. Check the axioms. Expect exactly two lines, both for `LaughThenChangeTheWord.laugh_then_change_the_word` and listing only `[propext, Classical.choice]`. A subset of the allowed three passes. Any other axiom name fails.

```
grep -hF "depends on axioms" ultra/logs/*.out | grep -vF "[propext, Classical.choice, Quot.sound]"
```

7. Check for proof gaps with `grep -rnwE "sorry|admit|native_decide|bv_decide" ultra/Ultra ultra/UltraFunnyUnifiedMultiMagic.lean`. Any hit must sit inside a comment (the headers name these words to say they are absent). A hit in code is a failure.
8. Check the file hashes. From the `ultra/` folder run `sha256sum -c SHA256SUMS`. Expect 22 lines, each ending in `OK`.
9. One-file alternative: `ultra/UltraFunnyUnifiedMultiMagic_single.lean` (about 264 KB) proves the same master theorem in a single file that needs only Lean and Mathlib: `lake env lean ultra/UltraFunnyUnifiedMultiMagic_single.lean` prints the same axioms line.
10. Read what is proved.
- `ultra/Ultra/Defs.lean` is short. It holds the whole definition of a perfect trimagic cube.
- `ultra/UltraFunnyUnifiedMultiMagic.lean` states `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic`, one conjunction of all the results. Its top comment is a joke retelling of the proof. The statement below it is what counts.

### Route B: no Lean

The files are `KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_128.txt` (16,384 lines of 128 integers) and `KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_64.txt` (4,096 lines of 64 integers). They are in the folder `cubes/` of the repository, with the checker `check_cube_txt.py`. With x, y and z from 0 to n-1, the cell C(x, y, z) is the (z+1)-th number on line n*x + y + 1.

1. Check the hash. `sha256sum KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_128.txt` should print `33b1b6d6cf3cbb8ee8b40ff7e02dfd7592cd0f2f387dfbae6158bdb275037d02`. For order 64 it is `293861a9cc7a3b1370d5056e0d5bc1012222b7d4266f9521755e955c60e45cec`.
2. Run the checker with Python 3. The order is read from the first line.

```
python3 check_cube_txt.py KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_128.txt
python3 check_cube_txt.py KRTAYLOR_PERFECT_TRIMAGIC_CUBE_ORDER_64.txt
```

Expected output, order 128 (its log):

```
lines 16384 numbers per line 128 | numbers are exactly 1..2097152 each once: True
power 1 magic sum 134217792 | lines 49924 bad 0
power 2 magic sum 187650118691520 | lines 49924 bad 0
power 3 magic sum 295148186654396645376 | lines 49924 bad 0
RESULT PASS
```

Expected output, order 64 (its log):

```
lines 4096 numbers per line 64 | numbers are exactly 1..262144 each once: True
power 1 magic sum 8388640 | lines 12676 bad 0
power 2 magic sum 1466023892320 | lines 12676 bad 0
power 3 magic sum 288232575179161600 | lines 12676 bad 0
RESULT PASS
```

The script reads only the text file and checks that it has n*n lines of n integers, exactly 1 to n^3 each used once. It builds all 3n^2 + 6n + 4 lines of the definition above and checks, with exact integers, that each has the same sum of powers 1, 2 and 3. It prints RESULT PASS only if every count is zero.

3. Rebuild the numbers from the formulas. For order 128 the README gives:

```
C(x, y, z) = 1 + sum over r = 0..20 of b_r * 2^r, where b_r = parity of (w_r AND v),
v = x + 128*y + 16384*z, and w_0 .. w_20 are
1724188 596796 1924003 1046603 930743 876208 52534
1441621 1483476 2056358 1651803 1244495 1175965 945192
153076 1161838 356521 406705 1955635 73793 1076961
```

For order 64 the README gives:

```
C(x, y, z) = 1 + (u XOR 49221), where u = sum over r = 0..17 of b_r * 2^r,
b_r = parity of (w_r AND v), v = x + 64*y + 4096*z, and w_0 .. w_17 are
189415 142293 98131 216091 119597 253259
192697 59469 32655 14699 242241 99834
203507 69727 177390 199897 36551 115199
```

A program in any language that evaluates these cells reproduces both files, reading parity as the count of 1 bits, mod 2. We checked this: no cell differs, across 2,097,152 cells of order 128 and 262,144 cells of order 64.

### Route C: browser

The file `ultra_proof_page.html` (about 26 KB, one self-contained page, no network access, no outside code) holds no cube. It holds the same witness integers as the Lean files and rebuilds every number in the browser. For each shape it shows the integers, recomputes the rank of the matrix and the strength of each direction, and adds up lines with exact integer arithmetic.

- Orders 64, 128, 256 and 512 and the hexagonal prism: it can add up every line (12,676; 49,924; 198,148; 789,508; and 16,384 for the prism).
- Orders 1024, 2048, 4096 and 8192, including the tetramagic cubes at powers 1 to 4: it recomputes the certificate and adds up a random sample of lines of every kind, with the 4 space diagonals always included.
- "Every 2^d": for d from 6 to 20 it builds the product cube of section 5 and adds up sample lines.
- The 4D hypertrefoil: it recomputes rank and strength over GF(13) and adds up sample lines.
- The hypertime-crystal: it rebuilds the 40 x 40 matrix over GF(9) from its formula and rechecks rank and strength 4 in the 34 directions.
- "Save cube as .txt" writes orders 64 and 128 in the layout of Route B. The page prints the SHA-256 of what it wrote; it equals the two hashes in Route B.

The page re-does finite checks. It is not a proof of the general theorems.

### What these checks do not prove

- A text check covers one cube per order, not the general theorems.
- For order 64 only the 3n^2 + 6n + 4 lines are checked. Nothing more is claimed for the seventh direction.
- The product theorem, the spectrum, the orders 256 to 8192, the tetramagic cubes and the hexagonal prism need Lean (Route A).
- The text files were generated from the cell formulas above, which restate the Lean definitions `C64` and `C128` in plain arithmetic. That restatement was made by reading the definitions; it is not itself a Lean theorem.

## References and sources

- Lean sources and build script: https://github.com/k-rahim-taylor/perfect-multimagic-cubes-lean (folder `ultra/`); order-128 challenge statement: https://github.com/k-rahim-taylor/perfect-trimagic-cube-128-lean
- "K. Rahim Taylor's research taste, defined: the Contrary Who Made the Cube Laugh", field note, 9 December 2026.
- MathWorld, "Trimagic Cube", "Tetramagic Cube", and the news item of 18 November 2003 on perfect magic cubes (as read on 8 December 2026 through a summarising tool; quotations to be re-checked on the live pages).
- Wikipedia, "Multimagic cube" (same caution).
- C. Boyer, multimagie.com: not yet read by us; every record statement in this paper is conditional on it.
