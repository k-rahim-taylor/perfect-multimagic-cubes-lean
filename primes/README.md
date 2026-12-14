# Perfect multimagic cubes for infinitely many primes (Lean 4 + Rocq)

`OddPrimeMultimagicCubes.lean` and `OddPrimeMultimagicCubes.v` prove the same theorems, with the same names.

## What is proved
Let p ≥ 17 be a prime, and let m ≥ 1 with 3m ≤ p. The cube of order n = p^m defined in the files is a bijection onto 1..n³.
For every P ≤ m, all **3n² + 6n + 4 Boyer lines** have equal sums of k-th powers for k = 1..P. These lines are the rows, columns
and pillars, the main diagonals of every orthogonal slice, and the 4 space diagonals.

| Theorem | Statement |
|---|---|
| `perfectCube`, `primeOrder` | A perfect P-multimagic cube of order p^m exists for every prime p ≥ 17, every m with 3m ≤ p, and every P ≤ m. |
| `infiniteOrders` | For every P and every N, there is a prime power q^m > N with a perfect P-multimagic cube. This uses Euclid: there are infinitely many primes. |
| `sizeBound` | Bertrand's postulate places such an order within a factor 2^m above any target size. |
| `uniformPowers` | The key lemma: if every set of at most m output digits is uniform on a line, then the power sums 1..m agree on it. |

Examples:
- p = 17, m = 3: order 4,913, perfectly trimagic.
- p = 19, m = 6: order 47,045,881, perfectly 6-multimagic.

## The construction, in one paragraph
1. Write each cell's coordinates in base p.
2. Mix the 3m digits over GF(p) with a matrix whose rows are moment-curve points (1, t, t², …) times one of three weights:
   (1,3,9), (9,1,3) or (3,9,1).
3. Walking a line changes each output digit by (d₁ + 3d₂ + 9d₃) times a curve value. This number is a balanced-ternary numeral
   with a nonzero digit, so it is never 0. It is at most 13 < 17, so it survives modulo p. Walking backwards is the digit
   complement, so there are no borrows.
4. Any m moment-curve points are independent (Vandermonde), so on every line the output digits are uniformly spread, and the
   power sums agree.
5. The weight matrix has determinant 676 = 2²·13², so every number appears exactly once.

## What is NOT claimed
- That p ≥ 17 or 3m ≤ p is necessary. Smaller primes need other weights: computer searches found them for 3, 5, 7, 11 and 13,
  and their Lean proofs are to come.
- Anything about broken (pandiagonal, Nasik) diagonals.
- Novelty against all literature. Finite-field linear maps were used for multimagic **squares** by Derksen, Eggermont and
  van den Essen (2007). Our literature check for cubes is not finished.

## Check it yourself
Lean, with the toolchain and Mathlib of this repository:
```
lake env lean primes/OddPrimeMultimagicCubes.lean
```
It prints the axioms of each main theorem: `propext`, `Classical.choice` and `Quot.sound` only.

Rocq (9.x):
```
cd primes && coqc -Q . P OddPrimeMultimagicCubes.v
```
It prints "Closed under the global context" for each main theorem.

Both files open with the proof retold as an Alice-in-Wonderland joke whose punch line is the main theorem, `perfectCube`.

# Every large power of every prime, in every base (Lean 4 + Rocq)

`LargePowerMultimagicCubes.lean` and `LargePowerMultimagicCubes.v` prove the same theorems, with the same names. The check outputs are
`LargePower_CHECK_lean437.txt` and `LargePower_CHECK_rocq901.txt`.

## What is proved
Let `Magic P n` mean: a Boyer-perfect P-multimagic cube of order n exists (a bijection onto 1..n³ with equal sums of k-th powers, k = 1..P, on
all 3n² + 6n + 4 lines).

| Theorem | Statement |
|---|---|
| `sufficient` | For a prime p, if 27·(3d)^P·p^P + 1 < p^d, a linear digit map gives `Magic P (p^d)`: there are more good choices than bad lines. |
| `compose` | `Magic P n` and `Magic P m` give `Magic P (n·m)` (product construction). |
| `fromSeeds` | Orders p^a and p^(a+1) give `Magic P (p^d)` for every d ≥ a(a+1): two neighbouring exponents reach every large total. |
| `allLargePowers` | For every prime p and every P, all sufficiently large powers p^d carry a perfect P-multimagic cube. |
| `anyBase` | The same for every integer base b > 1. |
| `ratioToOne` | Orders exist within any ratio above a target size. |
| `largeOrders` | The prime, base and ratio results together. |
| Certificates | `cert3_5`, `cert5_4`, `cert7_4`, `cert5_6`, `cert7_6`, `cert3_8`, `curveSeeds`: explicit cubes of orders 3^5, 5^4, 7^4, 5^6, 7^6, 3^8 and 11^3, each checked along all 13 line directions by a checker proved sound once. |

## Checks
- **Lean** v4.37.0-rc2 with this repository's Mathlib: exit 0, no errors. The axioms are only `propext`, `Classical.choice` and
  `Quot.sound`.
- **Rocq** 9.0.1: 31 of 31 main results closed under the global context.

## What is NOT claimed
- An optimal threshold.
- The borderline cases (p, m, P) = (3, 7, 4) and (7, 5, 4). They remain open: 2·10^8 candidates each were searched with none found, which is
  not a proof either way.
- Pandiagonal (Nasik) lines.
- Novelty against all literature.

Both files open with the proof retold as an Alice-in-Wonderland joke whose punch line is `allLargePowers`.
