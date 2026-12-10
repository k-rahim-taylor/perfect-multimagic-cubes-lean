# UltraFunnyUnifiedMultiMagic: every result in one Lean 4 theorem

One master theorem, `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic`, whose axioms are only
`propext`, `Classical.choice` and `Quot.sound`. It contains no sorry, admit, native_decide or bv_decide.

It holds, using one shared definition of a perfect trimagic cube: every row, column and pillar, both diagonals
of every axial plane and the 4 space diagonals, with equal sums of powers 1, 2 and 3 (Boyer's sense):

- the perfect trimagic cube of order 128 (K. Rahim Taylor), and those of orders 256, 512, 1,024, 2,048 and 8,192;
- **the perfect trimagic cube of order 64** (`Ultra/T64.lean`, `perfect_trimagic_cube_64`, 2026-12-09): six of the
  seven line directions hold by strength 3, and the four space diagonals by exact computation in the kernel;
- the perfect tetramagic cubes (powers 1 to 4) of orders 2,048 and 4,096;
- the product theorem: the product of two perfect trimagic cubes is perfect trimagic;
- **the gapless spectrum** `perfect_trimagic_pow_spectrum`: a perfect trimagic cube of order 2^d exists for d = 0
  and for every d >= 6;
- the Funny Magic Hexagonal Prism of side 64 (`laugh_then_change_the_word`);
- the UnifiedMultimagic certificates.

Every module that came from the laughter method carries its proof retold as an Alice-in-Wonderland joke, with
the theorem as the punch line.

Build: from the repository root, `lake exe cache get`, then `bash ultra/build.sh` (Lean v4.37.0-rc2 with Mathlib,
as pinned in lean-toolchain and lake-manifest.json). It is checked with the toolchain and Mathlib this repository
pins.
