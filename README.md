<!-- UNIFIED_EXPLAINER_HERO_START -->
<p align="center">
  <a href="https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/KRTAYLOR_MULTIMAGIC_UNIFIED.html">
    <img src="krtaylor_magic_unified_for_github.gif" alt="K. Rahim Taylor — Unified Multimagic Verification Interactive Proof Explainer (Lean 4)" width="100%">
  </a>
</p>
<p align="center">
  <a href="https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/KRTAYLOR_MULTIMAGIC_UNIFIED.html"><strong>▶ Launch Interactive Proof Explainer</strong></a> &nbsp;·&nbsp; <a href="https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/KRTAYLOR_MULTIMAGIC_UNIFIED.html#mode=m1">3B1B Mode</a> &nbsp;·&nbsp; <a href="https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/KRTAYLOR_MULTIMAGIC_UNIFIED.html#mode=m2">ThingyExplainr Mode</a>
</p>
<!-- UNIFIED_EXPLAINER_HERO_END -->

# Perfect multimagic cubes, verified in Lean 4 (K. Rahim Taylor) <meta name="msvalidate.01" content="B888DBA38DFFFF1359DA1521841F1BFE" />

**Explainer (3B1B and ThingyExplainr styles, narrated):** https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/

## Theorems (all kernel-checked; axioms: propext, Classical.choice, Quot.sound; no sorry, admit or native_decide)

| File | Main theorem | What it proves |
|---|---|---|
| PerfectTetramagicCube4096.lean | `PerfectTetramagicCube4096.perfect_tetramagic_cube_lt_8192` | a perfect tetramagic cube (powers 1-4 magic on every row, column, pillar, planar diagonal and space diagonal; normal) of order 4,096 |
| PerfectTetramagicCube2048.lean | `PerfectTetramagicCube2048.perfect_tetramagic_cube_lt_4096` | the same for order 2,048 |
| ultra/Ultra/T64.lean | `PerfectTrimagicCube64.perfect_trimagic_cube_64` | a perfect trimagic cube of order 64 (12,676 lines: rows, columns, pillars, planar diagonals, space diagonals; powers 1-3; normal) |
| ultra/UltraFunnyUnifiedMultiMagic.lean | `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic` | every result in one theorem, including perfect trimagic cubes of order 2^d for d = 0 and every d >= 6 (see ultra/README.md) |
| ultra/UltraFunnyUnifiedMultiMagic_single.lean | `UltraFunnyUnifiedMultiMagic.ultra_funny_unified_multimagic` | the same master theorem in ONE file (about 264 KB; needs only Lean + Mathlib): `lake env lean ultra/UltraFunnyUnifiedMultiMagic_single.lean` |
| HypertimeCrystalAll.lean | `HypertimeCrystalAll.hypertime_crystal_all_master_theorem` | perfect tetramagic nonary hypertime-crystal, 5D, side 9^20, F9-linear: the four magic sums of powers 1-4 on every line of EVERY direction of GF(9)^5 and on every ordinary unbroken diagonal (no Mathlib; `lean HypertimeCrystalAll.lean`). Announcement: KRTAYLOR_HYPERTIME_CRYSTAL_EVERY_DIRECTION.txt |
| HypertimeCrystalF9.lean | `HypertimeCrystalF9.hypertime_crystal_f9_power_sum_theorem` | the smaller crystal, side 9^8: the four magic sums on every line of 34 directions (no Mathlib). 40 key numbers: KRTAYLOR_PERFECT_TETRAMAGIC_NONARY_HYPERTIME_CRYSTAL.txt |
| UnifiedMultimagic.lean | `UnifiedMultimagic.unified_multimagic_master_theorem` | dual-distance multimagic invariants: pentamagic 3D cube, tetramagic tesseract, Sierpinski S_8 and T_12, harmonic design on S^11 (zero dependencies) |
| hexagon/MagicHexagonOrder11.lean | `magic_hexagon_order_eleven` | a magic hexagon of order 11: the 331 cells of the centred hexagon of side 11 hold -165..165, each once, and all 63 rows sum to 0 (no Mathlib; also in Rocq: hexagon/MagicHexagonOrder11.v). Beyond the largest order in the published list (order 10). See hexagon/README.md |

The order-128 perfect trimagic cube: https://github.com/k-rahim-taylor/perfect-trimagic-cube-128-lean

## Check it without installing anything
- **[ultra_proof_page.html](https://k-rahim-taylor.github.io/perfect-multimagic-cubes-lean/ultra_proof_page.html)**: one 28 KB page, no network, no outside code. It rebuilds every cube from its witness integers in your browser and adds up the lines in front of you.
- `cubes/`: the perfect trimagic cubes of orders 64 and 128 as plain numbers, with a 36-line checker (`python3 check_cube_txt.py FILE`).
- `series/`: magic series and magic squares: #semi-magic = (n!)^2 x #orthogonal pairs of partitions into magic series, counted for n = 3 and 4, and two sets with the same number of series but different numbers of squares (`python3 series/series.py`, `python3 series/cex.py`).
- `paper/PAPER.md`: the paper (results, method, how to check); `paper/THE_CONTRARY_WHO_MADE_THE_CUBE_LAUGH.md`: the note on humour as method; `good_wins/GoodWins.lean`: the repeated-game theorems (needs Mathlib).

## Build
- `lake build` (Lean leanprover/lean4:v4.37.0-rc2, Mathlib per lake-manifest.json): builds the tetramagic files (6,660 jobs).
- `lean UnifiedMultimagic.lean` (no dependencies; about 20 s).

## sha256
- PerfectTetramagic2048Witness.lean: `cd56a0447b345f3256a488dcce7bc4b72417dee02fc7ab2936d6afa4f93eb6dc`
- PerfectTetramagic4096.lean: `43bc0d9fcec59ec507b6ea453508424a77c65185a0d0b7794e80fb1e9f4e3ba1`
- PerfectTetramagic4096Witness.lean: `2d1e4dfcc91cd821646abd92405f47e039423df2521ef74a5a3920766b7bb09e`
- PerfectTetramagicCube2048.lean: `5fa206615edd0daeefc1e571f758dd1c7be600e0efeb2a9e2885e8673385c4fd`
- PerfectTetramagicCube4096.lean: `56f030792a2061f2f682dbd1f5b6cad2fe22c57832cfd4c837bb540830f6d588`
- UnifiedMultimagic.lean: `e28de9499011194055a2bf69038daa637402e056e6b9a4dd04fe8cda35dd5608`
- index.html: `ee8cb310c938b9c4a38317be26e31f04128fa2c640aef46d01aba20a351f86e5`
