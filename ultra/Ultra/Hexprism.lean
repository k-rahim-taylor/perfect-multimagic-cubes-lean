/-!
# Laugh, then change the word (K. Rahim Taylor and Claude, 2026-12-09)

What this file proves, exactly. Change the word "cube" (strength 3 required in all 7 Fano directions)
to "hexagonal prism" (strength 3 required in 4 of them: masks 1, 2, 4, 6), and side 64 (m = 6, an
18 x 18 matrix over F2) becomes achievable. Side 64 is where the cube question is still open.

The witness W (found by the shapes team with z3; every line brute-force checked by an independent
verifier, shapes/verify/VERDICTS.md row 6) is invertible over F2, and its 4 hexagonal-prism direction
matrices each have strength 3: no zero row, no equal pair, no XOR-zero triple. By the published
engine (perfect-trimagic-cube-128-lean, Solution.lean: fiber_invariant_of_minDistGe4 and
power_sum_invariant_k1..k3, generic in m and N), strength 3 is what makes the sums of powers 1, 2, 3
equal along those directions' lines. That engine is not imported here: this file is the
kernel-checked certificate.

What this file does NOT prove: that humour caused the discovery. That is a claim about history,
not mathematics. It records the method, in which the laugh pointed at the word to change.
No Mathlib, no sorry, no native_decide; the kernel checks every bit.
-/

/-!
## The proof, as a joke (Alice in Wonderland metaphorologicalaughter; owner's rule, 2026-12-09)

Alice met the Cube at the bottom of the rabbit hole, sitting very square and very cross.
"I am sixty-four on every side," said the Cube, "and I want to be perfectly trimagic,
but the Seven Directions will not all agree. Three of them always want to cancel."
"How very rude of them," said Alice.
"It is not rude," said the Cube. "It is a hyperplane."

The Cheshire Cat appeared, a grin first and then the rest of it. "You are asking the wrong question,"
it said, "because you are using the wrong word. Why must you be a Cube?"
"Because I was born square," said the Cube.
"Nonsense," said the Cat. "When I use a word, it means just what I choose. Call yourself a
Hexagonal Prism, and you need only FOUR of the seven directions to behave."
The Cube laughed so hard that it changed shape.

The four directions (x, y, z and y+z) sat down to tea. No cup was empty, no two cups were
alike, and no three cups ever cancelled, however hard the March Hare tried to stir them.
"That's strength three," said the Hatter, "and strength three is all the balance you need."
The Queen of Hearts shouted "Off with its proof!", but the kernel checked every bit,
and there was nothing left to take off.

PUNCH LINE: W_invertible and hex_strength3, so laugh_then_change_the_word holds.
The joke was the proof all along: it isn't that the Cube couldn't. It was asked to be the wrong shape.
-/

namespace LaughThenChangeTheWord

/-- the 18 rows of W; bit j of row i is entry (i, j); bits 0-5 act on x, 6-11 on y, 12-17 on z -/
def W : List Nat := [102471, 90634, 229835, 30031, 219217, 225497, 17948, 238813, 140383, 233831, 179753, 45994, 68971, 34287, 149169, 129529, 44732, 24063]
/-- W⁻¹, computed outside Lean and checked below -/
def Winv : List Nat := [14309, 130600, 240536, 51011, 26195, 172328, 152075, 166799, 103152, 66457, 231771, 156720, 214136, 10444, 98314, 189969, 102966, 209369]

/-- parity of the lowest `k` bits of `n` -/
def par : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, n => xor (n % 2 == 1) (par k (n / 2))

/-- apply a row list to a vector: bit i of the result is the parity of (row i AND v) -/
def apply (M : List Nat) (v : Nat) : Nat :=
  (M.zipIdx).foldl (fun acc (r, i) => if par 18 (r &&& v) then acc + 2 ^ i else acc) 0

/-- the direction matrix of mask d: per row, the XOR of the selected 6-bit blocks -/
def dirRow (d w : Nat) : Nat :=
  (if d % 2 == 1 then w % 64 else 0) ^^^ (if (d / 2) % 2 == 1 then (w / 64) % 64 else 0) ^^^
    (if (d / 4) % 2 == 1 then (w / 4096) % 64 else 0)

/-- strength 3: no zero row, no equal pair, no XOR-zero triple -/
def strength3 (v : List Nat) : Bool :=
  v.all (· != 0) &&
  (List.range v.length).all fun i => (List.range v.length).all fun j =>
    i == j || (v.getD i 0 != v.getD j 0 &&
      (List.range v.length).all fun k => k == i || k == j || (v.getD i 0 ^^^ v.getD j 0 ^^^ v.getD k 0 != 0))

/-- W is invertible: W (W⁻¹ eⱼ) = eⱼ for every basis vector -/
theorem W_invertible : (List.range 18).all (fun j => apply W (apply Winv (2 ^ j)) == 2 ^ j) = true := by
  decide +kernel

/-- the 4 hexagonal-prism directions of W each have strength 3 -/
theorem hex_strength3 : [1, 2, 4, 6].all (fun d => strength3 (W.map (dirRow d))) = true := by
  decide +kernel

/-- **Laugh, then change the word.** At side 64 there is an invertible 18 x 18 matrix over F2 whose
four hexagonal-prism directions all have strength 3: the perfect trimagic hexagonal prism of side 64. -/
theorem laugh_then_change_the_word :
    ∃ M Minv : List Nat, M.length = 18 ∧
      (List.range 18).all (fun j => apply M (apply Minv (2 ^ j)) == 2 ^ j) = true ∧
      [1, 2, 4, 6].all (fun d => strength3 (M.map (dirRow d))) = true :=
  ⟨W, Winv, by decide +kernel, W_invertible, hex_strength3⟩

end LaughThenChangeTheWord

#print axioms LaughThenChangeTheWord.laugh_then_change_the_word
