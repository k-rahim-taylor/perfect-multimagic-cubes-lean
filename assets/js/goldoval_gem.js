// GOLDOVAL gem world (2026-12-09): faceted emerald glass shapes with the equal-sum lines inside them.
// One module, used by emerald-hypertrefoil.html and by the GOLDOVAL mode of the explainer.
// createGemWorld(THREE, renderer) -> { scene, camera, P (parameters), shapes, orbit, update(dt), render(), resize(w,h,shiftPx), snap(), setShape(i), counts(), toOBJ(), floorY }
//
// What the coloured lines mean: the registry GEM_SHAPES below says it for every shape (dirs: up to three colour families,
// each with a plain label); the picture of every entry comes from one template (a builder per solid, see "the shapes").
//
// How the glass is drawn (2026-12-09, second version): a screen-space ray tracer, five passes per frame.
//   1. reflection: the shapes mirrored in the floor, drawn simply, into a half-size target (blurred by its mipmaps);
//   2. back faces: for every pixel, the normal and depth of the nearest far wall of the glass;
//   3. lines: the coloured lines alone, anti-aliased, into their own target (its mipmaps give the glow);
//   4. stage: backdrop, wet stone floor (with 1.), and the second layer of glass (the part of the knot seen
//      through the first layer: front faces behind the first far wall);
//   5. final: the stage, then the near glass with a shader that refracts the eye ray in at the facet, finds the
//      far wall (2.), refracts out or reflects totally inside, absorbs green by path length (Beer-Lambert),
//      splits colour a little (dispersion), adds the studio reflection (Fresnel), the fractures, and samples the
//      lines along the bent ray (so they break at facet edges) plus a faint straight copy (so each stays readable).
//   Quality: P.quality scales passes 1-4; P.autoQ steps it down when the frame rate stays under 28.

// The shape registry. Each entry is everything the template needs; a new proven shape is one more entry at the end.
//   id, name, sub (one plain line), solid (cube | prism6 | hexplate | tetrix | gasket | sphere | torus | knot), dim, field, order or
//   orders [{label, sub, lean}] (a picker: the picture is the same, the text changes), power (highest power), dirs: up to three
//   colour families [{label, vecs (integer vectors) | sub (sub-gasket level) | circle}], lean {file, text, status}, opt {...}.
//   Derived for older readers: fam (the three labels), ndirs (number of directions), powers ("1–3").
// The Lean text is copied from the source files (generated, then checked character for character, by the registry tools).
const MASK3 = { axes: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  face: [[0, 1, 1], [0, 1, -1], [1, 0, 1], [1, 0, -1], [1, 1, 0], [1, -1, 0]],
  space: [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]] };
const CUBE3_DIRS = [
  { label: "Masks 1, 2, 4: rows, columns, pillars", vecs: MASK3.axes },
  { label: "Masks 3, 5, 6: diagonals of the layers", vecs: MASK3.face },
  { label: "Mask 7: the 4 space diagonals", vecs: MASK3.space }];
const bits4 = m => [0, 1, 2, 3].map(i => (m >> i) & 1), W4 = v => v.reduce((s, x) => s + x, 0);
const MASK4 = Array.from({ length: 15 }, (_, i) => bits4(i + 1));
const GEM_LEAN = {
 "tri64": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube64.C64",
 "tri128": "(∃ n : ℕ, 1 < n ∧ n < 256 ∧ ∃ C : PerfectTrimagicCube128.Cube n,\n  PerfectTrimagicCube128.IsPerfectTrimagicCube C) ∧\nPerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube128.C128",
 "tri256": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube256.C256",
 "tri512": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube512.C512",
 "tri1024": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube1024.C1024",
 "tri2048": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube2048.C2048",
 "tri8192": "PerfectTrimagicCube128.IsPerfectTrimagicCube PerfectTrimagicCube8192.C8192",
 "tetra2048": "PerfectTetramagic.IsPerfectTetramagicCube PerfectTetramagicCube2048.C2048 ∧\n(∃ n : ℕ, 1 < n ∧ n < 4096 ∧ ∃ C : PerfectTrimagicCube128.Cube n,\n  PerfectTetramagic.IsPerfectTetramagicCube C)",
 "tetra4096": "PerfectTetramagic.IsPerfectTetramagicCube PerfectTetramagicCube4096.C4096",
 "spectrum": "(∀ d : ℕ, (d = 0 ∨ 6 ≤ d) → ∃ C : PerfectTrimagicCube128.Cube (2 ^ d),\n  PerfectTrimagicCube128.IsPerfectTrimagicCube C)",
 "hexprism": "(∃ M Minv : List Nat, M.length = 18 ∧\n  (List.range 18).all (fun j =>\n    LaughThenChangeTheWord.apply M (LaughThenChangeTheWord.apply Minv (2 ^ j)) == 2 ^ j) = true ∧\n  [1, 2, 4, 6].all (fun d =>\n    LaughThenChangeTheWord.strength3 (M.map (LaughThenChangeTheWord.dirRow d))) = true)",
 "p5c3": "FField.rowIndep A_p5c3 ∧\n(∀ m : Fin 7, FField.hasDualMinDist (H_p5c3 (mask3 m)) 6)",
 "t4d": "FField.rowIndep A_t4d ∧\n(∀ m : Fin 15, FField.hasDualMinDist (H_t4d (mask4 m)) 5)",
 "s8": "FField.rowIndep A_s8 ∧\n(∀ {k : Nat} (cols : Fin k → Fin 4), (∀ a b, cols a = cols b → a = b) →\n  FField.hasDualMinDist (flatLift redF9 (fun u j => A_s8_tilde u (cols j))) (k + 1)) ∧\n(∀ L k : Nat, 1 ≤ L → ¬ (6 ∣ (2 ^ k) * (3 ^ L + 1) * (2 * 3 ^ L + 1)))",
 "tet12": "FField.rowIndep A_tet12 ∧\n(∀ m : Fin 3, FField.hasDualMinDist (H_tet12 (mask2 m)) 4)",
 "s11": "FField.rowIndep A_s11 ∧\n(∀ {k : Nat} (cols : Fin k → Fin 6), (∀ a b, cols a = cols b → a = b) →\n  FField.hasDualMinDist (fun u j => A_s11 u (cols j)) (k + 1)) ∧\n(∀ (c m : Fin 6 → F13),\n  FField.hammingWeight c ≤ 3 →\n  FField.hammingWeight m ≤ 3 →\n  (∃ i0 : Fin 6, m i0 ≠ FField.zero) →\n  ∀ (off : F13) (χ : F13 → Int),\n    sumListInt (finList 13) χ = 0 →\n    sumListInt (FField.allVecs (finList 13) 6) (fun k =>\n      χ (FField.add (FField.sumFin (fun j => FField.mul (s11CombinedFreq c m j) (k j))) off)) = 0) ∧\n(∀ (c : Fin 6 → Int) (ρ2 : Int),\n  sumListInt (finList 6) c = 0 → sumListInt (finList 6) (fun a => c a * ρ2) = 0)",
 "timecrystal": "theorem hypertime_crystal_all_master_theorem :\n    FField.rowIndep A_all ∧\n    (∀ v : Fin 5 → F9, (v ≠ fun _ => FField.zero) → FField.hasDualMinDist (H_all v) 5) ∧\n    (∀ v : Fin 5 → F9, (v ≠ fun _ => FField.zero) → tetramagicAll v) ∧\n    tetramagicAll knotMod3 ∧ tetramagicAll knotZ ∧ tetramagicAll knotZMirror ∧\n    (∀ (pat : Fin 5 → Step), (∃ i, pat i ≠ Step.fixed) → ∀ x : Fin 5 → Nat,\n      diagSum pat x 1 = magic1 ∧ diagSum pat x 2 = magic2 ∧\n      diagSum pat x 3 = magic3 ∧ diagSum pat x 4 = magic4)\n    -- (one clause shortened; full text in HypertimeCrystalAll.lean)",
 "hexagon11": "theorem magic_hexagon_order_eleven :\n    hex11.map (fun c => (c.1, c.2.1)) = grid11 ∧ hex11.length = 331 ∧\n    ((List.range 331).map (fun (i : Nat) => (i : Int) - 165)).all (fun v => (hex11.map (fun c => c.2.2)).count v == 1) = true ∧\n    ∀ d : Nat, d < 3 → ∀ i : Nat, i < 21 → rowSum d ((i : Int) - 10) = 0",
 "trefoil": "theorem hypertrefoil_f13_master_theorem :\n    FField.rowIndep A_trefoil ∧\n    (∀ j : Fin 4, FField.hasDualMinDist (H_trefoil (axisDir j)) 4) ∧\n    FField.hasDualMinDist (H_trefoil trefoilDir) 4 ∧\n    FField.hasDualMinDist (H_trefoil mirrorTrefoilDir) 4"
};
const MASTER = "ultra/UltraFunnyUnifiedMultiMagic.lean · ultra_funny_unified_multimagic", OK = "Checked by Lean: a conjunct of ultra_funny_unified_multimagic (build of 2026-12-09 03:58: rc 0, errors 0; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide).", CERT = " What it certifies is the algebra (row independence and dual distance); the file says this does not by itself state that the full object is built.";
const pow2 = d => (1n << BigInt(d)).toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
const SPECTRUM_D = [0, ...Array.from({ length: 59 }, (_, i) => i + 6)];
export const GEM_SHAPES = [
  { id: "hypertrefoil", name: "Hypertrefoil", sub: "4D trimagic hypertrefoil over GF(13), side 2,197", solid: "knot", dim: 4, field: "GF(13)", order: 2197, power: 3,
    dirs: [{ label: "Knot fibres (2,3,1,1)", vecs: [[2, 3, 1, 1]] }, { label: "Mirror fibres (2,−3,1,1)", vecs: [[2, -3, 1, 1]] },
      { label: "Axis lines, 4 through each cell", vecs: [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]] }],
    lean: { file: "TRIMAGIC128/HypertrefoilF13.lean", text: GEM_LEAN.trefoil,
      status: "Checked by Lean on 2026-12-09: exit 0; axioms propext, Classical.choice, Quot.sound. No sorry, no native_decide." } },
  { id: "tesseract4", name: "Tesseract", sub: "Tetramagic 4D tesseract, 15 line directions (PG(3,2)); certificate GF(32) → GL(80, GF(2))", solid: "cube", dim: 4, field: "GF(32)", power: 4,
    dirs: [{ label: "Axes (4 directions)", vecs: MASK4.filter(v => W4(v) === 1) }, { label: "Plane diagonals (6)", vecs: MASK4.filter(v => W4(v) === 2) },
      { label: "Space and 4D diagonals (5)", vecs: MASK4.filter(v => W4(v) >= 3) }],
    lean: { file: MASTER, text: GEM_LEAN.t4d, status: OK + CERT } },
  { id: "tetrix12", name: "Tetrix", sub: "Trimagic Sierpiński tetrahedron T₁₂, 3 edge families (PG(1,2)); certificate GF(16) → GL(24, GF(2))", solid: "tetrix", dim: 3, field: "GF(16)", power: 3,
    dirs: [{ label: "Edges {v0,v1} and {v2,v3}", vecs: [[1, 0]] }, { label: "Edges {v0,v2} and {v1,v3}", vecs: [[0, 1]] }, { label: "Edges {v0,v3} and {v1,v2}", vecs: [[1, 1]] }],
    lean: { file: MASTER, text: GEM_LEAN.tet12, status: OK + CERT } },
  { id: "torus49", name: "Torus", sub: "Bimagic torus 49 × 49 over F₇", solid: "torus", dim: 2, field: "F7", order: 49, power: 2,
    dirs: [{ label: "Meridians", vecs: [[1, 0]] }, { label: "Longitudes", vecs: [[0, 1]] }, { label: "Trefoil-knot lines", vecs: [[2, 3]] }],
    lean: { file: "", text: "-- not Lean: lines are meridians, longitudes, and every shift of the trefoil knot (2s, 3s)\n-- sums of the numbers and of their squares agree on every line",
      status: "Checked by a script only, not by Lean." } },
  { id: "trimagic3", name: "Perfect trimagic cube", sub: "Perfect trimagic cube of order {order}, the published Challenge.lean definition", solid: "cube", dim: 3, field: "F2-linear", power: 3,
    dirs: CUBE3_DIRS, orders: [
      { label: "128", lean: GEM_LEAN.tri128 }, { label: "256", lean: GEM_LEAN.tri256 }, { label: "512", lean: GEM_LEAN.tri512 },
      { label: "1024", lean: GEM_LEAN.tri1024 }, { label: "2048", lean: GEM_LEAN.tri2048 }, { label: "8192", lean: GEM_LEAN.tri8192 }, { label: "64 (new)", lean: GEM_LEAN.tri64 }],
    lean: { file: MASTER, text: GEM_LEAN.tri128, status: OK } },
  { id: "tetramagic3", name: "Perfect tetramagic cube", sub: "Perfect tetramagic cube of order {order}: powers 1 to 4 on every line of the definition", solid: "cube", dim: 3, field: "F2-linear", power: 4,
    dirs: CUBE3_DIRS, orders: [{ label: "2048", lean: GEM_LEAN.tetra2048 }, { label: "4096", lean: GEM_LEAN.tetra4096 }],
    lean: { file: MASTER, text: GEM_LEAN.tetra2048, status: OK } },
  { id: "spectrum", name: "Every 2^d", sub: "Perfect trimagic cubes of order 2^d for d = 0 and every d ≥ 6; shown: {order}", solid: "cube", dim: 3, field: "F2-linear", power: 3,
    dirs: CUBE3_DIRS, orders: SPECTRUM_D.map(d => ({ label: String(d), sub: `d = ${d}, order 2^${d} = ${pow2(d)}`, lean: GEM_LEAN.spectrum })),
    lean: { file: MASTER, text: GEM_LEAN.spectrum, status: OK + " The picker shows d = 0 and 6 to 64; the theorem covers every d ≥ 6." } },
  { id: "hexprism64", name: "Hexagonal prism", sub: "The Funny Magic Hexagonal Prism, side 64: perfect trimagic in its 4 directions (masks 1, 2, 4, 6)", solid: "prism6", dim: 3, field: "F2", order: 64, power: 3,
    dirs: [{ label: "Mask 1 (x): along the prism", vecs: [[1, 0, 0]] }, { label: "Masks 2, 4 (y, z): across", vecs: [[0, 1, 0], [0, 0, 1]] },
      { label: "Mask 6 (y + z): across", vecs: [[0, 1, 1]] }],
    lean: { file: MASTER + " (conjunct from Ultra/Hexprism.lean)", text: GEM_LEAN.hexprism,
      status: OK + " It certifies the matrix: invertible, and strength 3 in the 4 hexagonal-prism directions; the file notes that the step from strength 3 to equal sums of powers 1–3 is the published engine, not imported there." } },
  { id: "pentamagic3", name: "Pentamagic cube", sub: "Pentamagic 3D cube of order 2²⁰ = 1,048,576, 7 Fano directions; certificate GF(16) → GL(60, GF(2))", solid: "cube", dim: 3, field: "GF(16)", order: 1048576, power: 5,
    dirs: CUBE3_DIRS, lean: { file: MASTER, text: GEM_LEAN.p5c3, status: OK + CERT } },
  { id: "gasket8", name: "Sierpiński gasket", sub: "Trimagic Sierpiński gasket S₈ over GF(9): 6,561 cells; certificate GF(9) → GL(8, GF(3))", solid: "gasket", dim: 2, field: "GF(9)", order: 6561, power: 3,
    dirs: [{ label: "729-cell sub-gaskets: powers 1–3", sub: 2 }, { label: "81-cell sub-gaskets: powers 1–2", sub: 4 }, { label: "9-cell sub-gaskets: power 1", sub: 6 }],
    lean: { file: MASTER, text: GEM_LEAN.s8, status: OK + CERT + " The last line is the odd-radix edge obstruction." } },
  { id: "timecrystal9", name: "Hypertime-crystal", sub: "Perfect tetramagic nonary hypertime-crystal: 5D (4 of space, 1 of time), F9-linear, tetramagic in EVERY direction (side 9²⁰); a smaller one of side 9⁸ holds in 34 directions. Shown: one instant, a 4D slice, with its 15 zero-one directions", solid: "cube", dim: 4, field: "GF(9), built over GF(9⁵)", order: "9^20", power: 4, ndirs: 7381,
    dirs: [{ label: "Space axes (4; the 5th axis is time)", vecs: MASK4.filter(v => W4(v) === 1) }, { label: "Plane diagonals (6)", vecs: MASK4.filter(v => W4(v) === 2) },
      { label: "Space and 4D diagonals (5)", vecs: MASK4.filter(v => W4(v) >= 3) }],
    lean: { file: "HypertimeCrystalAll.lean", text: GEM_LEAN.timecrystal,
      status: "Checked by Lean on 2026-12-10: exit 0; axioms propext, Classical.choice, Quot.sound; no Mathlib. Every line of every one of the 7,381 directions, and every ordinary unbroken diagonal, has the four magic sums of powers 1 to 4. Lines are digit-wise lines over GF(9); broken (wrap-around) integer-step diagonals are not magic and not claimed." } },
  { id: "sphere11", name: "Hypersphere", sub: "Harmonic multimagic hypersphere on S¹¹ ⊂ ℝ¹² over GF(13): 13⁶ = 4,826,809 points of the Clifford torus T⁶", solid: "sphere", dim: 12, field: "GF(13)", order: 4826809, power: 3,
    dirs: [{ label: "Torus circles 1 and 2 (picture only)", circle: [0, 1] }, { label: "Torus circles 3 and 4 (picture only)", circle: [2, 3] },
      { label: "Torus circles 5 and 6 (picture only)", circle: [4, 5] }],
    lean: { file: MASTER, text: GEM_LEAN.s11, status: OK + CERT + " The six circles drawn stand for the six circle coordinates of T⁶; they are a picture, not part of the statement." } },
  { id: "magichex11", name: "Magic hexagon", sub: "Magic hexagon of order 11: the 331 cells of the centred hexagon of side 11 hold −165 … 165, each once; all 63 rows (21 in each of 3 directions) sum to 0. Point antisymmetric: v(−q, −r) = −v(q, r)", solid: "hexplate", dim: 2, field: "ℤ (consecutive integers −165 … 165)", order: 11, power: 1,
    dirs: [{ label: "Rows r = const (21)", vecs: [[1, 0]] }, { label: "Rows q = const (21)", vecs: [[0, 1]] }, { label: "Rows q + r = const (21)", vecs: [[1, -1]] }],
    lean: { file: "hexagon/MagicHexagonOrder11.lean (and hexagon/MagicHexagonOrder11.v, Rocq)", text: GEM_LEAN.hexagon11,
      status: "Checked by Lean on 2026-12-13 (v4.37.0-rc2, no Mathlib): axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide. The Rocq file closes under the global context. Order 11 is beyond the largest order in the published list (order 10, 2026-09-28); nothing more is claimed." } }
];
for (const e of GEM_SHAPES) { e.fam = e.dirs.map(f => f.label); e.ndirs = e.ndirs || (e.dirs === CUBE3_DIRS ? 7 : e.solid === "sphere" ? 6 : e.dirs.reduce((s, f) => s + (f.vecs ? f.vecs.length : 1), 0)); e.powers = "1–" + e.power; }

export function createGemWorld(THREE, renderer, opts = {}) {
  const V3 = THREE.Vector3, TAU = Math.PI * 2;
  const P = Object.assign({
    shape: 0, showShape: true, morphSpeed: 1.8,
    tube: 0.56, facR: 12, facU: 48, flow: 0.30,
    clarity: 0.94, depth: 1.5, body: 0.22, ior: 1.57, dispersion: 1.0, inclusions: 0.8,
    showRuby: true, showBlue: true, showGold: true, rutR: 0.006, glow: 1.5, back: 0.03, star: 1.0,
    dust: 0.04, swirl: 0.4, exposure: 0.64, spin: 0.25, reflect: 0.75,
    // added 2026-12-09 with the ray-traced glass
    aspect: 1.0, cut: 0.0, stagger: 1, lineTrue: 0.35, edges: 0.6, wet: 0.7, dof: 0.6, quality: 1, autoQ: 1,
     linesShown: 0.35  // fraction of each line family drawn (1 = all 13 + 12 + 12 on the hypertrefoil); see sampleLines()
  }, opts.params || {});
  const FLOOR_Y = -2.3;
  const L_STAGE = 1, L_GLASS = 2, L_LINES = 3, L_MIRROR = 4, L_DUST = 5;
  let seed = 7; const rnd = () => { seed = (seed * 16807) % 2147483647; return (seed - 1) / 2147483646; };
  const onLayer = (o, l) => { o.layers.set(l); return o; };

  /* ---------------- scene, camera ---------------- */
  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(33, 1, 0.1, 100);
  function canvasTex(w, h, draw, srgb) { const c = document.createElement("canvas"); c.width = w; c.height = h; draw(c.getContext("2d"), w, h);
    const t = new THREE.CanvasTexture(c); if (srgb) t.colorSpace = THREE.SRGBColorSpace; return t; }

  /* ---------------- studio environment (a cube map, rendered once): dark room, soft boxes, green bounce ---------------- */
  const env = new THREE.Scene();
  const box = (w, h, d, x, y, z, col, k) => { const m = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), new THREE.MeshBasicMaterial({ color: new THREE.Color(col).multiplyScalar(k), side: THREE.DoubleSide })); m.position.set(x, y, z); env.add(m); };
  box(40, 40, 40, 0, 0, 0, 0x080e10, 1);
  box(5, .2, 3.5, -2, 10, 5, 0xffffff, 9); box(.2, 10, 5, -11, 3, 3, 0xeaf6ff, 4); box(.2, 8, 4, 11, 2, -1, 0xfff2de, 3.5);
  box(6, 3.5, .2, 1, 3, 12, 0xffffff, 2.5); box(16, .2, 16, 0, -6, 0, 0x0d3a28, 1.2); box(5, 4, .2, -6, 5, -12, 0xbfffe6, 3);
  box(1.2, .2, 1.2, 4, 10, 2, 0xffffff, 14); box(.2, 1.5, 6, 11, 7, 6, 0xffffff, 6);
  const cubeRT = new THREE.WebGLCubeRenderTarget(256, { type: THREE.HalfFloatType, generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter });
  const cubeCam = new THREE.CubeCamera(.1, 100, cubeRT); env.add(cubeCam);
  let envReady = false;

  /* ---------------- textures: stone, wet patches, fractures ---------------- */
  // rough granite: near-black base, dense salt-and-pepper grains in greys and rust, a few larger mottles, white mineral specks
  const stone = canvasTex(1024, 1024, (g, w, h) => { g.fillStyle = "#1d1e1e"; g.fillRect(0, 0, w, h);
    const wrap = (x, y, f) => { for (const ox of [-w, 0, w]) for (const oy of [-h, 0, h]) f(x + ox, y + oy); };
    // blobs drawn sharp on a scratch canvas (wrapping at the edges), then laid on blurred in one go (a blur filter per shape is very slow)
    const blobs = (n, rMin, rMax, blur, cols) => { const c2 = document.createElement("canvas"); c2.width = w; c2.height = h; const q = c2.getContext("2d");
      for (let i = 0; i < n; i++) { const x = rnd() * w, y = rnd() * h, r = rMin + rnd() * (rMax - rMin), c = cols[Math.floor(rnd() * cols.length)], e = .4 + rnd() * .6, an = rnd() * 3;
        wrap(x, y, (px, py) => { if (px < -r || py < -r || px > w + r || py > h + r) return; q.fillStyle = c; q.beginPath(); q.ellipse(px, py, r, r * e, an, 0, TAU); q.fill(); }); }
      g.filter = `blur(${blur}px)`; for (const ox of [-w, 0, w]) for (const oy of [-h, 0, h]) g.drawImage(c2, ox, oy); g.filter = "none"; };  // tiled, so the blur leaves no seam
    blobs(70, 40, 150, 26, ["rgba(70,70,68,.35)", "rgba(10,10,10,.4)", "rgba(80,66,52,.18)"]);
    blobs(5000, 1.5, 5, .8, ["rgba(82,80,76,.55)", "rgba(62,60,57,.6)", "rgba(96,93,88,.35)", "rgba(95,80,62,.4)", "rgba(15,15,15,.8)", "rgba(15,15,15,.8)"]);
    for (let i = 0; i < 30000; i++) { const v = Math.floor(rnd() < .5 ? 10 + rnd() * 30 : 60 + rnd() * 60); g.fillStyle = `rgba(${v + 5},${v + 3},${v},${.4 + rnd() * .5})`; g.fillRect(rnd() * w, rnd() * h, 1 + rnd() * 1.5, 1 + rnd() * 1.5); }
 }, true);
  stone.wrapS = stone.wrapT = THREE.RepeatWrapping; stone.anisotropy = 8;
  const wetTex = canvasTex(256, 256, (g, w, h) => { g.fillStyle = "#000"; g.fillRect(0, 0, w, h); g.filter = "blur(10px)";
    for (let i = 0; i < 70; i++) { const x = rnd() * w, y = rnd() * h, r = 8 + rnd() * 40; for (const ox of [-w, 0, w]) for (const oy of [-h, 0, h]) { g.fillStyle = `rgba(255,255,255,${.25 + rnd() * .5})`; g.beginPath(); g.ellipse(x + ox, y + oy, r, r * (.5 + rnd()), rnd() * 3, 0, TAU); g.fill(); } } });
  wetTex.wrapS = wetTex.wrapT = THREE.RepeatWrapping;
  // fractures and scratches: thin bright cracks, some feathered, on black
  const fracTex = canvasTex(512, 512, (g, w, h) => { g.fillStyle = "#000"; g.fillRect(0, 0, w, h); g.lineCap = "round";
    for (let i = 0; i < 70; i++) { let x = rnd() * w, y = rnd() * h, a = rnd() * TAU; const n = 4 + Math.floor(rnd() * 10), wv = .35 + rnd() * .5;
      g.strokeStyle = `rgba(255,255,255,${.25 + rnd() * .55})`; g.lineWidth = .5 + rnd() * 1.1; g.beginPath(); g.moveTo(x, y);
      for (let k = 0; k < n; k++) { a += (rnd() - .5) * wv; x += Math.cos(a) * 9; y += Math.sin(a) * 9; g.lineTo(x, y);
        if (rnd() < .3) { g.moveTo(x, y); const b = a + (rnd() < .5 ? 1 : -1) * (.5 + rnd()); g.lineTo(x + Math.cos(b) * 12 * rnd(), y + Math.sin(b) * 12 * rnd()); g.moveTo(x, y); } }
      g.stroke(); }
    for (let i = 0; i < 260; i++) { const x = rnd() * w, y = rnd() * h, a = rnd() * TAU, l = 6 + rnd() * 50; g.strokeStyle = `rgba(255,255,255,${.08 + rnd() * .25})`; g.lineWidth = .4 + rnd() * .6;
      g.beginPath(); g.moveTo(x, y); g.lineTo(x + Math.cos(a) * l, y + Math.sin(a) * l); g.stroke(); }
    g.filter = "blur(7px)"; for (let i = 0; i < 60; i++) { g.fillStyle = `rgba(200,255,220,${.05 + rnd() * .1})`; g.beginPath(); g.ellipse(rnd() * w, rnd() * h, 20 + rnd() * 60, 3 + rnd() * 8, rnd() * 3, 0, TAU); g.fill(); } });
  fracTex.wrapS = fracTex.wrapT = THREE.RepeatWrapping; fracTex.anisotropy = 4;

  /* ---------------- render targets (sized in render()) ---------------- */
  const HF = THREE.HalfFloatType;
  const mkRT = (o) => new THREE.WebGLRenderTarget(4, 4, Object.assign({ type: HF, depthBuffer: true, generateMipmaps: false, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter }, o));
  const backRT = mkRT({ minFilter: THREE.NearestFilter, magFilter: THREE.NearestFilter });
  const linesRT = mkRT({ samples: 4, generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter });
  const stageRT = mkRT({ generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter });  // mipmaps: refracted views of it are slightly soft
  const reflRT = mkRT({ generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter });

  /* ---------------- shared shader pieces ---------------- */
  const U = {
    uProj: { value: camera.projectionMatrix }, tEnv: { value: cubeRT.texture }, tBack: { value: backRT.texture }, tStage: { value: stageRT.texture },
    tLines: { value: linesRT.texture }, tFrac: { value: fracTex }, tRefl: { value: reflRT.texture }, uDOff: { value: 0 },
    uIor: { value: P.ior }, uDisp: { value: 1 }, uAbs: { value: new V3() }, uBody: { value: .6 }, uBodyCol: { value: new V3(.26, .95, .62) },
    uRough: { value: .5 }, uFrac: { value: .5 }, uLineRef: { value: 1 }, uLineTrue: { value: .3 }, uGlowL: { value: .5 }, uEdge: { value: .5 },
    uTube: { value: .5 }, uBack: { value: .3 }, uThickN: { value: 1 }, uV2O: { value: new THREE.Matrix4() }, uInner: { value: .75 }
  };
  const GL_COMMON = `
    uniform mat4 uProj; uniform samplerCube tEnv; uniform float uDOff;
    vec2 proj(vec3 p) { vec4 c = uProj * vec4(p, 1.); return c.xy / c.w * .5 + .5; }
    vec3 toW(vec3 d) { return (vec4(d, 0.) * viewMatrix).xyz; }
    vec3 envV(vec3 dv, float lod) { return textureLod(tEnv, toW(dv), lod).rgb; }
  `;
  const GL_FACE = `varying vec3 vN;
    vec3 faceN(vec3 p) { vec3 n = normalize(vN); return dot(n, p) > 0. ? -n : n; } // facet normal (per cut face), turned toward the eye
  `;
  const GLASS_VS = `attribute vec3 bary; attribute vec3 fn; varying vec3 vV; varying vec3 vO; varying vec3 vB; varying vec3 vN;
    void main() { vO = position; vB = bary; vN = normalMatrix * fn; vec4 mv = modelViewMatrix * vec4(position, 1.); vV = mv.xyz; gl_Position = projectionMatrix * mv; }`;
  const GLASS_PARS = `uniform sampler2D tBack; uniform sampler2D tStage; uniform sampler2D tLines; uniform sampler2D tFrac;
    uniform float uBack, uIor, uDisp, uBody, uRough, uFrac, uLineRef, uLineTrue, uGlowL, uEdge, uTube, uThickN, uInner; uniform vec3 uAbs, uBodyCol; uniform mat4 uV2O;
    varying vec3 vV; varying vec3 vO; varying vec3 vB;
    float fracAt(vec3 p, vec3 w) { return texture(tFrac, p.yz).r * w.x + texture(tFrac, p.zx + .37).r * w.y + texture(tFrac, p.xy + .71).r * w.z; }
    float edgeLine() { float e = min(min(vB.x, vB.y), vB.z), fw = fwidth(e); return 1. - smoothstep(fw * .6, fw * 1.8, e); }
    vec3 bodyLight(vec3 N) { return .18 + textureLod(tEnv, vec3(0., 1., 0.), 7.).rgb * .4 + envV(N, 3.5) * .75; }
  `;
  const mkMat = (o) => new THREE.ShaderMaterial(Object.assign({ uniforms: U, extensions: {} }, o));

  // pass 2: nearest far wall: outward normal (view space) and depth
  const backMat = mkMat({ side: THREE.BackSide, vertexShader: GLASS_VS,
    fragmentShader: GL_COMMON + GL_FACE + `varying vec3 vV; void main() { gl_FragColor = vec4(-faceN(vV), max(-vV.z - uDOff, .001)); }` });

  // pass 4: second glass layer (front faces behind the first far wall), shaded simply against the studio
  const peelMat = mkMat({ vertexShader: GLASS_VS, fragmentShader: GL_COMMON + GL_FACE + GLASS_PARS + `
    void main() { vec3 I = normalize(vV), N = faceN(vV); vec2 uv0 = proj(vV); vec4 bk = texture(tBack, uv0);
      if (bk.a <= 0. || -vV.z < bk.a + uDOff + .015) discard;
      float cosi = clamp(-dot(I, N), 0., 1.); vec3 r1 = refract(I, N, 1. / uIor);
      float path = uTube * 1.7 * uThickN; vec3 T = exp(-uAbs * path);
      vec3 col = envV(r1, 5.) * T * .3 + uBodyCol * uBody * (1. - exp(-path * 1.4)) * bodyLight(N) * .5;
      // seen only through the near glass: keep its reflections soft and green, or they show up as pale chips
      float F = .05 + .95 * pow(1. - cosi, 5.); col = col * (1. - F * .5) + envV(reflect(I, N), uRough + 3.) * F * .35 * (uBodyCol * .7 + .3);
      gl_FragColor = vec4(col, 1.); }` });

  // pass 5: the near glass, traced
  const glass = mkMat({ vertexShader: GLASS_VS, fragmentShader: GL_COMMON + GL_FACE + GLASS_PARS + `
    vec4 backAt(vec2 uv, float d) { vec4 b = texture(tBack, uv); return (b.a > 0. && b.a + uDOff > d) ? b : vec4(0.); }
    void main() {
      vec3 I = normalize(vV), N = faceN(vV); float cosi = clamp(-dot(I, N), 0., 1.);
      vec2 uv0 = proj(vV); float d = -vV.z; vec4 bk = backAt(uv0, d);
      if (bk.a <= 0.) {                    // at the outline the far-wall pass may have missed this pixel: borrow the nearest neighbour that has one
        vec2 px = 1.5 / vec2(textureSize(tBack, 0));
        for (int k = 0; k < 8; k++) { if (bk.a > 0.) break; float an = float(k) * .785398; vec2 o = vec2(cos(an), sin(an)) * px * (k < 4 ? 1. : 2.);
          bk = backAt(uv0 + o, d); } }
      // the path inside: never thinner than a quarter of the tube, so the rims stay glass and do not go dark
      float thick = bk.a > 0. ? clamp(bk.a + uDOff - d, uTube * .25, uTube * 6.) : uTube * .8;
      vec3 r1 = refract(I, N, 1. / uIor);
      vec3 Pe = vV + r1 * thick; vec4 bk2 = texture(tBack, proj(Pe));
      // accept the far wall found along the bent ray only if it lies about where the ray ends (else it belongs to another lobe)
      bool ok2 = bk2.a > 0. && abs(bk2.a + uDOff + Pe.z) < uTube * 1.1;
      vec3 Nb = normalize(ok2 ? bk2.xyz : (bk.a > 0. ? bk.xyz : -N));
      vec3 r2 = refract(r1, -Nb, uIor);
      float path = thick * uThickN; bool tir = dot(r2, r2) < 1e-3;
      vec3 T = exp(-uAbs * path), Th = sqrt(T);
      vec3 bl = bodyLight(N), tint = uBodyCol * .9 + .1;
      // first exit: through the far wall, into the stage (with the second glass layer in it), a little colour split
      vec3 behind = vec3(0.);
      { vec3 r2b = tir ? reflect(r1, -Nb) : r2; vec2 uvB = proj(Pe + r2b * uTube * 2.5), dd = (uvB - uv0) * uDisp * .04;
        behind = vec3(textureLod(tStage, uvB + dd, 1.4).r, textureLod(tStage, uvB, 1.4).g, textureLod(tStage, uvB - dd, 1.4).b) + envV(r2b, 4.5) * .06 * uBodyCol; }   // (a sharp studio term here drew grey chips along the far facets)
      // second bounce: the part reflected inside at the far wall crosses the glass again; it shows a bent, mirrored piece of the
      // inside (stage, other glass, lines) seen from that facet, plus the studio it finally leaves toward: each facet its own content
      vec3 r3 = reflect(r1, -Nb), r4 = refract(r3, -N, uIor); if (dot(r4, r4) < 1e-3) r4 = reflect(r3, -N);
      // inner reflectance rises smoothly to 1 at the critical angle (a hard switch draws jagged chips along the far facets)
      float ci = clamp(dot(r1, Nb), 0., 1.), cc = sqrt(max(0., 1. - 1. / (uIor * uIor))), Fi = mix(.04, 1., smoothstep(cc + .4, cc, ci));
      vec2 uv3 = proj(Pe + r3 * thick * .85);
      vec3 inner = (textureLod(tStage, uv3, 1.6).rgb * .9 + textureLod(tLines, uv3, .7).rgb * .45 + envV(r4, 1.2) * .35 * uInner) * tint + bl * uBodyCol * .25;
      behind += bl * uBodyCol * .2;   // the far wall is glass lit by the studio, never a black hole
      vec3 col = (behind * (1. - Fi) + inner * Fi * exp(-uAbs * path * .8)) * T;
      col += uBodyCol * uBody * (1. - exp(-path * 1.4)) * exp(-path * .25) * bl * (1. + 1.8 * pow(1. - cosi, 2.));   // light scattered in the body; rims glow
      // in-scattering: thick glass glows a pale milky mint from inside; only the thickest parts keep the deep green
      vec3 fog = vec3(.36, 1., .7) * (.08 + .36 * bl) * mix(vec3(1.), T, .7);
      col = mix(col, fog, clamp(1. - exp(-path * 1.1), 0., 1.) * clamp(uBody * 2.2, 0., .7));
      vec3 dO = normalize(mat3(uV2O) * r1), w = dO * dO;                 // veils and fractures, at two depths along the bent ray
      vec3 o = (uV2O * vec4(vV, 1.)).xyz;
      float fr = fracAt((o + dO * thick * .25) * .5, w) + fracAt((o + dO * thick * .55) * .37 + 3.1, w) + fracAt((o + dO * thick * .8) * .29 + 5.3, w) * .8;
      col += (vec3(.8, 1., .88) * 1.2 * bl + uBodyCol * .3) * fr * uFrac * sqrt(Th);
      // the lines, seen along the bent ray; P.lineTrue pulls the sample back toward the straight view (1 = not bent at all)
      vec2 uvL = mix(proj(vV + r1 * thick * .3), uv0, uLineTrue);
      vec3 Lr = texture(tLines, uvL).rgb;
      vec3 Lg = textureLod(tLines, uvL, 1.).rgb * 1.1 + textureLod(tLines, uvL, 2.).rgb * .45 + textureLod(tLines, uvL, 3.2).rgb * .12;   // tight bloom
      vec3 Ln = Lr * uLineRef * mix(vec3(1.), Th, .15); float cov = clamp(max(Ln.r, max(Ln.g, Ln.b)) * .6, 0., .8);
      col = col * (1. - cov) + Ln + Lg * uGlowL;                         // a line covers the glass behind it, so it keeps its colour
      vec3 nO = normalize(mat3(uV2O) * N); float sc = fracAt(o * 1.3 + 7., nO * nO);  // surface scratches catch the light
      float F0 = pow((uIor - 1.) / (uIor + 1.), 2.), F = F0 + (1. - F0) * pow(1. - cosi, 5.);
      vec3 R = reflect(I, N), spec = envV(R, uRough + sc * 2.5);
      // whole facets mirror the studio only weakly (a few white top bevels); edges and scratches keep the small sharp glints
      col = col * (1. - F * .5) + spec * F * .45 + (envV(R, 3.) * .5 + bl * .15) * sc * .25;
      vec3 eR = envV(R, 1.5); col += uEdge * edgeLine() * (eR * .6 + vec3(.5, 1., .7) * .05 * dot(eR, vec3(.3)));   // facet edges flash white-green where they catch a light
      gl_FragColor = vec4(col, 1.);
      #include <tonemapping_fragment>
      #include <colorspace_fragment>
    }` });

  // pass 1: the shapes mirrored in the floor, drawn simply
  const mirrorGlass = mkMat({ vertexShader: GLASS_VS, fragmentShader: GL_COMMON + GL_FACE + GLASS_PARS + `
    void main() { vec3 I = normalize(vV), N = faceN(vV); float cosi = clamp(-dot(I, N), 0., 1.);
      vec3 col = uBodyCol * (uBody * bodyLight(N) * 1.6 + .2) + envV(refract(I, N, 1. / uIor), 2.) * vec3(.1, .6, .3);
      float F = .05 + .95 * pow(1. - cosi, 5.); col = col * (1. - F) + envV(reflect(I, N), 1.5) * F;
      gl_FragColor = vec4(col, 1.); }` });

  /* ---------------- backdrop and floor: dark slate, wet stone with a blurred reflection ---------------- */
  const BACKDROP = `vec3 backdrop(vec3 d) { float y = d.y; vec3 c = mix(vec3(.030, .042, .046), vec3(.005, .008, .009), smoothstep(.02, .45, y));
      c += vec3(.012, .019, .021) * exp(-y * y * 18.); return c; }`;
  const backdropMat = new THREE.ShaderMaterial({ side: THREE.BackSide, depthWrite: false,
    vertexShader: `varying vec3 vD; void main() { vD = normalize((modelMatrix * vec4(position, 0.)).xyz); gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.); }`,
    fragmentShader: BACKDROP + `varying vec3 vD; void main() { gl_FragColor = vec4(backdrop(normalize(vD)), 1.); }` });
  const backdrop = onLayer(new THREE.Mesh(new THREE.SphereGeometry(48, 32, 16), backdropMat), L_STAGE); backdrop.renderOrder = -1; backdrop.frustumCulled = false; scene.add(backdrop);
  const FU = { tStone: { value: stone }, tWet: { value: wetTex }, uReflect: { value: .5 }, uWet: { value: .7 }, uDof: { value: 1 }, uFocus: { value: 12 },
    uShape: { value: 1 }, uObj: { value: new V3() }, uFoot: { value: new THREE.Vector2(2.8, 1.1) } };
  const floorMat = new THREE.ShaderMaterial({ uniforms: Object.assign({}, U, FU),
    vertexShader: `varying vec3 vV; varying vec3 vW; void main() { vec4 w = modelMatrix * vec4(position, 1.); vW = w.xyz; vec4 mv = viewMatrix * w; vV = mv.xyz; gl_Position = projectionMatrix * mv; }`,
    fragmentShader: GL_COMMON + BACKDROP + `uniform sampler2D tStone, tWet, tRefl; uniform float uReflect, uWet, uDof, uFocus, uShape; uniform vec3 uObj, uBodyCol; uniform vec2 uFoot;
      varying vec3 vV; varying vec3 vW;
      void main() { float dist = length(vV), blur = uDof * clamp(abs(dist - uFocus) * .32 - .5, 0., 4.5);
        vec2 st = vW.xz * .09; vec3 alb = texture(tStone, st, blur).rgb * vec3(1.75, 1.8, 1.85);
        float e = .003, h0 = dot(texture(tStone, st, blur + .5).rgb, vec3(.33)), hx = dot(texture(tStone, st + vec2(e, 0.), blur + .5).rgb, vec3(.33)), hz = dot(texture(tStone, st + vec2(0., e), blur + .5).rgb, vec3(.33));
        float E = .012, H0 = dot(texture(tStone, st * .7, blur + 2.5).rgb, vec3(.33)), Hx = dot(texture(tStone, st * .7 + vec2(E, 0.), blur + 2.5).rgb, vec3(.33)), Hz = dot(texture(tStone, st * .7 + vec2(0., E), blur + 2.5).rgb, vec3(.33));
        // relief: fine grain plus coarser bumps of the slab
        vec3 n = normalize(vec3(((h0 - hx) * 3. + (H0 - Hx) * 7.) / (1. + blur), 1., ((h0 - hz) * 3. + (H0 - Hz) * 7.) / (1. + blur)));
        // wet only in broken, irregular patches (the patch map, torn up by the stone's own pattern)
        float wet = uWet * smoothstep(.3, .6, texture(tWet, vW.xz * .07).r * .8 + (H0 - .12) * 2.) + uWet * .15;
        // large, gentle undulations of the slab (from the wet-patch map) so the wet sheen breaks up like on real stone
        float m0 = texture(tWet, vW.xz * .11).r, mx = texture(tWet, vW.xz * .11 + vec2(.01, 0.)).r, mz = texture(tWet, vW.xz * .11 + vec2(0., .01)).r;
        vec3 nM = normalize(vec3((m0 - mx) * 2., 1., (m0 - mz) * 2.));
        vec3 nW = normalize(mix(n, nM, clamp(wet, 0., 1.) * .7));
        vec3 Vw = normalize(cameraPosition - vW); float cv = max(dot(nW, Vw), 0.), F = .03 + .97 * pow(1. - cv, 5.);
        vec2 suv = proj(vV) + n.xz * .05;
        float rl = .1 + (1. - wet) * 1.3 + blur * .35;
        // wet stone: the reflection is streaked vertically (toward the viewer) and broken up by the grain
        vec3 refl = vec3(0.); for (int k = -3; k <= 4; k++) { float t = float(k) * .007; refl += textureLod(tRefl, suv + vec2((h0 - .3) * .01, t), rl + abs(float(k)) * .25).rgb; } refl *= .125 * (.6 + 1.6 * smoothstep(.15, .45, h0));
        vec2 q = (vW.xz - uObj.xz) / uFoot; float r2 = dot(q, q), far = smoothstep(6., 16., length(vW.xz));
        vec3 amb = textureLod(tEnv, vec3(0., 1., 0.), 7.).rgb;
        float pool = exp(-dot(vW.xz - vec2(0., 1.5), vW.xz - vec2(0., 1.5)) / 40.);   // the studio light pool on the stone
        vec3 col = alb * (amb * .4 + .06 + pool * 1.8) * (1. - .7 * uShape * exp(-r2 * 1.1)) + alb * uBodyCol * uShape * .35 * exp(-r2 * .6);
        col += refl * uReflect * (F * .8 + .4 * wet) * (.08 + 3.2 * exp(-r2 * 1.1)) + textureLod(tEnv, reflect(-Vw, nW), mix(5., 2., wet)).rgb * (F * .08 + .015) * wet * (1. - smoothstep(4., 9., length(vW.xz)));   // wet sheen, not out at the horizon
        col = mix(col, backdrop(normalize(vW - cameraPosition)), far);
        gl_FragColor = vec4(col, 1.); }` });
  const floor = onLayer(new THREE.Mesh(new THREE.PlaneGeometry(44, 44), floorMat), L_STAGE); floor.rotation.x = -Math.PI / 2; floor.position.y = FLOOR_Y; scene.add(floor);

  /* ---------------- lines: unlit, bright; they are seen only through the glass ---------------- */
  const GEM = [0xff2a55, 0x4d8bff, 0xffcf2a];
  const lineU = { uBack: { value: .3 } };
  const lineMat = GEM.map(c => { const m = new THREE.MeshBasicMaterial({ color: c });
    m.onBeforeCompile = sh => { Object.assign(sh.uniforms, lineU);
      // a line on the far side of its own tube (seen through the whole tube) is drawn dimmer: P.back
      sh.vertexShader = sh.vertexShader.replace('void main() {', 'attribute vec3 ctr; varying float vFar;\nvoid main() {').replace('#include <project_vertex>', '#include <project_vertex>\n vec3 cV = (modelViewMatrix * vec4(ctr, 1.)).xyz, oV = mvPosition.xyz - cV; vFar = dot(oV, -normalize(cV)) / max(length(oV), 1e-4);');
      sh.fragmentShader = sh.fragmentShader.replace('void main() {', 'varying float vFar; uniform float uBack;\nvoid main() {')
        .replace('#include <dithering_fragment>', '#include <dithering_fragment>\n gl_FragColor.rgb *= mix(uBack, 1.0, smoothstep(-.35, .25, vFar));'); }; return m; });
  const reflLine = GEM.map(c => new THREE.MeshBasicMaterial({ color: c, blending: THREE.AdditiveBlending, depthTest: false, depthWrite: false, transparent: true }));
  const flakeMat = new THREE.MeshBasicMaterial({ color: 0x9fd8bb, side: THREE.DoubleSide });
  const coreMat = mkMat({ vertexShader: GLASS_VS, fragmentShader: GL_COMMON + GL_FACE + GLASS_PARS + `
    void main() { vec3 I = normalize(vV), N = faceN(vV); float F = .05 + .95 * pow(1. - clamp(-dot(I, N), 0., 1.), 5.);
      gl_FragColor = vec4(uBodyCol * .10 + envV(reflect(I, N), 2.) * F * .5 + uEdge * edgeLine() * uBodyCol * .4, 1.); }` });

  /* ---------------- strands: many thin four-sided rods, rewritten in place each frame ---------------- */
  class Strands {
    constructor(n, m, closed, fam) { this.n = n; this.m = m; this.closed = closed; this.fam = fam; this.c = new Float32Array(n * m * 3); this.cc = new Float32Array(n * m * 3); this.ctr = new Float32Array(n * m * 12); this.rs = new Float32Array(n).fill(1); this.vis = new Uint8Array(n).fill(1);
      this.pos = new Float32Array(n * m * 12); const idx = []; const seg = closed ? m : m - 1;
      for (let s = 0; s < n; s++) for (let p = 0; p < seg; p++) { const a = (s * m + p) * 4, b = (s * m + (p + 1) % m) * 4;
        for (let j = 0; j < 4; j++) { const j2 = (j + 1) % 4; idx.push(a + j, b + j, a + j2, a + j2, b + j, b + j2); } }
      this.geo = new THREE.BufferGeometry(); this.attr = new THREE.BufferAttribute(this.pos, 3); this.attr.setUsage(THREE.DynamicDrawUsage);
      this.geo.setAttribute("position", this.attr); this.cattr = new THREE.BufferAttribute(this.ctr, 3); this.cattr.setUsage(THREE.DynamicDrawUsage); this.geo.setAttribute("ctr", this.cattr); this.geo.setIndex(idx);
      this.mesh = onLayer(new THREE.Mesh(this.geo, lineMat[fam]), L_LINES); this.mesh.frustumCulled = false;
      this.mirror = onLayer(new THREE.Mesh(this.geo, reflLine[fam]), L_MIRROR); this.mirror.frustumCulled = false; this.mirror.renderOrder = 3; }
    set(s, p, x, y, z) { const o = (s * this.m + p) * 3; this.c[o] = x; this.c[o + 1] = y; this.c[o + 2] = z; }
    setC(s, p, x, y, z) { const o = (s * this.m + p) * 3; this.cc[o] = x; this.cc[o + 1] = y; this.cc[o + 2] = z; } // centre of the tube this point lies in
    rebuild(r) { const { n, m, c, pos, closed, cc, ctr } = this; let o = 0;
      for (let s = 0; s < n; s++) { const rr = this.vis[s] ? r * this.rs[s] : 0; for (let p = 0; p < m; p++) { const i = (s * m + p) * 3;
        const ia = (s * m + (closed ? (p + m - 1) % m : Math.max(p - 1, 0))) * 3, ib = (s * m + (closed ? (p + 1) % m : Math.min(p + 1, m - 1))) * 3;
        let tx = c[ib] - c[ia], ty = c[ib + 1] - c[ia + 1], tz = c[ib + 2] - c[ia + 2]; const tl = Math.hypot(tx, ty, tz) || 1; tx /= tl; ty /= tl; tz /= tl;
        let ax = .31, ay = .93, az = .2; if (Math.abs(tx * ax + ty * ay + tz * az) > .92) { ax = .9; ay = .1; az = .42; }
        let sx = ty * az - tz * ay, sy = tz * ax - tx * az, sz = tx * ay - ty * ax; const sl = Math.hypot(sx, sy, sz) || 1; sx *= rr / sl; sy *= rr / sl; sz *= rr / sl;
        const ux = ty * sz - tz * sy, uy = tz * sx - tx * sz, uz = tx * sy - ty * sx;
        pos[o++] = c[i] + sx; pos[o++] = c[i + 1] + sy; pos[o++] = c[i + 2] + sz; pos[o++] = c[i] + ux; pos[o++] = c[i + 1] + uy; pos[o++] = c[i + 2] + uz;
        pos[o++] = c[i] - sx; pos[o++] = c[i + 1] - sy; pos[o++] = c[i + 2] - sz; pos[o++] = c[i] - ux; pos[o++] = c[i + 1] - uy; pos[o++] = c[i + 2] - uz;
        for (let q = 0; q < 4; q++) { const t = o - 12 + q * 3; ctr[t] = cc[i]; ctr[t + 1] = cc[i + 1]; ctr[t + 2] = cc[i + 2]; } } }
      this.attr.needsUpdate = true; this.cattr.needsUpdate = true; }
  }

  /* ---------------- starbursts: one cell with all its lines through it, as fine golden needles ---------------- */
  const NFINE = 44, NSTAR = 3;
  const fineDir = []; for (let i = 0; i < NSTAR * NFINE; i++) { const z = (rnd() * 2 - 1) * .6, a = rnd() * TAU, r = Math.sqrt(1 - z * z); fineDir.push([r * Math.cos(a), r * Math.sin(a), z, .55 + rnd() * .7]); }
  function makeStars(nMain) { const st = new Strands(NSTAR * (nMain + NFINE), 2, false, 2); for (let k = 0; k < NSTAR; k++) for (let j = 0; j < NFINE; j++) st.rs[k * (nMain + NFINE) + nMain + j] = .55; st.nMain = nMain; return st; }
  // centre c, main needle directions dirs (each [x,y,z,halfLength]), reach = radius the fine needles may use
  function putStar(st, k, cx, cy, cz, dirs, reach) { const per = st.nMain + NFINE, s0 = k * per, sc = P.star;
    for (let j = 0; j < per; j++) { st.setC(s0 + j, 0, cx, cy, cz); st.setC(s0 + j, 1, cx, cy, cz); }
    for (let j = 0; j < st.nMain; j++) { const d = dirs[j], L = d[3]; st.set(s0 + j, 0, cx - d[0] * L, cy - d[1] * L, cz - d[2] * L); st.set(s0 + j, 1, cx + d[0] * L, cy + d[1] * L, cz + d[2] * L); }
    for (let j = 0; j < NFINE; j++) { const d = fineDir[k * NFINE + j], L = d[3] * reach * sc; st.set(s0 + st.nMain + j, 0, cx - d[0] * L * .15, cy - d[1] * L * .15, cz - d[2] * L * .15); st.set(s0 + st.nMain + j, 1, cx + d[0] * L, cy + d[1] * L, cz + d[2] * L); } }
  const glowTex = canvasTex(128, 128, (g, w) => { const gr = g.createRadialGradient(w / 2, w / 2, 0, w / 2, w / 2, w / 2); gr.addColorStop(0, "rgba(255,250,215,1)"); gr.addColorStop(.07, "rgba(255,225,120,.85)"); gr.addColorStop(.22, "rgba(255,190,50,.18)"); gr.addColorStop(1, "rgba(255,180,0,0)"); g.fillStyle = gr; g.fillRect(0, 0, w, w); }, true);
  const glowMat = new THREE.SpriteMaterial({ map: glowTex, blending: THREE.AdditiveBlending, depthTest: false, depthWrite: false, transparent: true, opacity: .5 });

  /* ---------------- edges: barycentric coordinates that mark the real facet edges (not the diagonals of flat quads) ---------------- */
  function withEdges(geo) { const g = geo.index ? geo.toNonIndexed() : geo, pa = g.attributes.position, n = pa.count / 3, a = new V3(), b = new V3(), c = new V3(), nr = [];
    for (let t = 0; t < n; t++) { a.fromBufferAttribute(pa, 3 * t); b.fromBufferAttribute(pa, 3 * t + 1); c.fromBufferAttribute(pa, 3 * t + 2); nr.push(new V3().subVectors(b, a).cross(c.clone().sub(a)).normalize()); }
    const key = i => pa.getX(i).toFixed(3) + "," + pa.getY(i).toFixed(3) + "," + pa.getZ(i).toFixed(3), em = new Map(), ek = (i, j) => { const p = key(i), q = key(j); return p < q ? p + "|" + q : q + "|" + p; };
    for (let t = 0; t < n; t++) for (let k = 0; k < 3; k++) { const e = ek(3 * t + (k + 1) % 3, 3 * t + (k + 2) % 3); if (!em.has(e)) em.set(e, []); em.get(e).push(t); }
    const by = new Float32Array(pa.count * 3);
    for (let t = 0; t < n; t++) { for (let k = 0; k < 3; k++) by[(3 * t + k) * 3 + k] = 1;
      for (let k = 0; k < 3; k++) { const ts = em.get(ek(3 * t + (k + 1) % 3, 3 * t + (k + 2) % 3)); if (ts.some(u => u !== t && nr[u].dot(nr[t]) > .995)) for (let v = 0; v < 3; v++) by[(3 * t + v) * 3 + k] = 1; } }
    const fn = new Float32Array(pa.count * 3); for (let t = 0; t < n; t++) for (let v = 0; v < 3; v++) fn.set([nr[t].x, nr[t].y, nr[t].z], (3 * t + v) * 3);
    g.setAttribute("bary", new THREE.BufferAttribute(by, 3)); g.setAttribute("fn", new THREE.BufferAttribute(fn, 3)); return g; }

  /* ---------------- the shapes: one template (addShape + the line families) and a builder per solid ---------------- */
  const spinG = new THREE.Group(); scene.add(spinG);
  const mirrorRoot = new THREE.Group(); mirrorRoot.scale.y = -1; mirrorRoot.position.y = 2 * FLOOR_Y; scene.add(mirrorRoot);
  const mirrorSpin = new THREE.Group(); mirrorRoot.add(mirrorSpin);
  const shapes = [];
  function glassHook(mesh, def) { mesh.onBeforeRender = (r, s, cam, g, mat) => { const u = mat.uniforms; if (!u || !u.uV2O) return;
    u.uV2O.value.copy(mesh.matrixWorld).invert().multiply(cam.matrixWorld); u.uThickN.value = def.thickN || 1; mat.uniformsNeedUpdate = true; }; }
  function addShape(def) { const g = new THREE.Group(), mg = new THREE.Group(); def.g = g; def.mg = mg; def.w = 0; def.glows = [];
    for (const m of def.meshes) { g.add(m); const isGlass = m.material === glass; onLayer(m, isGlass ? L_GLASS : L_LINES); if (isGlass) glassHook(m, def);
      const mm = onLayer(new THREE.Mesh(m.geometry, isGlass ? mirrorGlass : coreMat), L_MIRROR); mm.frustumCulled = false; mm.userData.src = m; mg.add(mm); if (isGlass) { glassHook(mm, def); def.mirrorMesh = mm; } }
    for (const s of def.strands) { g.add(s.mesh); mg.add(s.mirror); }
    for (const m of def.extra || []) g.add(m);
    for (let k = 0; k < NSTAR; k++) { const sp = onLayer(new THREE.Sprite(glowMat), L_LINES); sp.renderOrder = 9; g.add(sp); def.glows.push(sp); }
    spinG.add(g); mirrorSpin.add(mg); shapes.push(def); return def; }

  // --- 0. hypertrefoil: a thick band with a flattened, bevelled cross-section, cut in large facets ---
  const KS = 0.78, KZ = 1.6; // scale of the knot; depth of its over/under crossings
  const knot = (t, o) => o.set((Math.sin(t) + 2 * Math.sin(2 * t)) * KS, (2 * Math.cos(2 * t) - Math.cos(t)) * KS, -Math.sin(3 * t) * KS * KZ);
  // frame: FNn lies in the plane of the knot (across the band), FB points out of that plane (toward the viewer); no twist
  const FN = 720, FP = [], FNn = [], FB = [];
  (function frames() { const a = new V3(), b = new V3(), e = 1e-4, Z = new V3(0, 0, 1);
    for (let i = 0; i < FN; i++) { const t = i / FN * TAU; FP.push(knot(t, new V3())); knot(t - e, a); knot(t + e, b); const T = b.clone().sub(a).normalize();
      const B = Z.clone().addScaledVector(T, -Z.dot(T)).normalize(); FB.push(B); FNn.push(new V3().crossVectors(B, T).normalize()); } })();
  const _o = [0, 0, 0];
  // point at knot parameter u, offset x across the band and y out of its plane
  function onKnotXY(u, x, y, out) { u -= Math.floor(u); const f = u * FN, i = Math.floor(f) % FN, j = (i + 1) % FN, w = f - Math.floor(f);
    const p = FP[i], p2 = FP[j], n = FNn[i], n2 = FNn[j], b = FB[i], b2 = FB[j];
    out[0] = p.x + (p2.x - p.x) * w + (n.x + (n2.x - n.x) * w) * x + (b.x + (b2.x - b.x) * w) * y;
    out[1] = p.y + (p2.y - p.y) * w + (n.y + (n2.y - n.y) * w) * x + (b.y + (b2.y - b.y) * w) * y;
    out[2] = p.z + (p2.z - p.z) * w + (n.z + (n2.z - n.z) * w) * x + (b.z + (b2.z - b.z) * w) * y; return out; }
  const onKnot = (u, rho, th, out) => onKnotXY(u, Math.cos(th) * rho * P.aspect, Math.sin(th) * rho, out);
  let tubeGeo = null, tubeU = 0, tubeR = 0, tubeStag = -1, tubeTris = null, grid = null;
  const trefoilMesh = new THREE.Mesh(new THREE.BufferGeometry(), glass); trefoilMesh.frustumCulled = false;
  function buildTube() { tubeU = Math.max(12, Math.round(P.facU / 2) * 2); tubeR = Math.max(3, Math.round(P.facR)); tubeStag = P.stagger > .3 ? 1 : 0;
    const tris = [], by = [];
    // a quad a b / c d; its diagonal is a real crease only when the rows are staggered (diamond cut)
    const T = (p, q, r, k) => { tris.push(p, q, r); for (let v = 0; v < 3; v++) for (let c = 0; c < 3; c++) by.push(c === v || (c === k && !tubeStag) ? 1 : 0); };
    for (let i = 0; i < tubeU; i++) { const i2 = (i + 1) % tubeU; for (let j = 0; j < tubeR; j++) { const j2 = (j + 1) % tubeR, a = i * tubeR + j, b = i * tubeR + j2, c = i2 * tubeR + j, d = i2 * tubeR + j2;
      if (i % 2 === 0) { T(a, b, c, 0); T(b, d, c, 1); } else { T(a, d, c, 2); T(a, b, d, 1); } } }
    tubeTris = tris; grid = new Float32Array(tubeU * tubeR * 3);
    const g = new THREE.BufferGeometry(); const pa = new THREE.BufferAttribute(new Float32Array(tris.length * 3), 3); pa.setUsage(THREE.DynamicDrawUsage);
    const fa = new THREE.BufferAttribute(new Float32Array(tris.length * 3), 3); fa.setUsage(THREE.DynamicDrawUsage);
    g.setAttribute("position", pa); g.setAttribute("fn", fa); g.setAttribute("bary", new THREE.BufferAttribute(new Float32Array(by), 3));
    if (tubeGeo) tubeGeo.dispose(); tubeGeo = g; trefoilMesh.geometry = g; if (knotDef && knotDef.mirrorMesh) knotDef.mirrorMesh.geometry = g; }
  function fillTube(phase) { const slide = (phase * tubeU * .08) % 2, n = 2 + P.cut * 6, a = P.tube * P.aspect, b = P.tube, sp = (x, e) => Math.sign(x) * Math.pow(Math.abs(x), e); let o = 0, minY = 1e9;
    for (let i = 0; i < tubeU; i++) { const u = (i + slide) / tubeU, off = (i % 2) * Math.PI / tubeR * (tubeStag ? 1 : 0) + Math.PI / tubeR, crown = tubeStag && i % 2 ? 1.035 : 1;
      for (let j = 0; j < tubeR; j++) { const th = off + j / tubeR * TAU; onKnotXY(u, sp(Math.cos(th), 2 / n) * a * crown, sp(Math.sin(th), 2 / n) * b * crown, _o);
        grid[o++] = _o[0]; grid[o++] = _o[1]; grid[o++] = _o[2]; if (_o[1] < minY) minY = _o[1]; } }
    const arr = tubeGeo.attributes.position.array; for (let k = 0; k < tubeTris.length; k++) { const s = tubeTris[k] * 3; arr[k * 3] = grid[s]; arr[k * 3 + 1] = grid[s + 1]; arr[k * 3 + 2] = grid[s + 2]; }
    // facet normals: one per quad (a flat cut face) for the step cut, one per triangle for the diamond cut; both point outward
    const fa = tubeGeo.attributes.fn.array, G = (q, c) => grid[q * 3 + c];
    for (let t = 0; t < tubeTris.length; t += 6) for (let h = 0; h < 2; h++) { let nx, ny, nz;
      if (tubeStag) { const o = t + 3 * h, A = tubeTris[o], B = tubeTris[o + 1], C = tubeTris[o + 2], ux = G(B, 0) - G(A, 0), uy = G(B, 1) - G(A, 1), uz = G(B, 2) - G(A, 2), vx = G(C, 0) - G(A, 0), vy = G(C, 1) - G(A, 1), vz = G(C, 2) - G(A, 2);
        nx = uy * vz - uz * vy; ny = uz * vx - ux * vz; nz = ux * vy - uy * vx; }
      else { const qi = t / 6, i = Math.floor(qi / tubeR), j = qi % tubeR, i2 = (i + 1) % tubeU, j2 = (j + 1) % tubeR, a = i * tubeR + j, b = i * tubeR + j2, c = i2 * tubeR + j, d = i2 * tubeR + j2;
        const ux = G(d, 0) - G(a, 0), uy = G(d, 1) - G(a, 1), uz = G(d, 2) - G(a, 2), vx = G(c, 0) - G(b, 0), vy = G(c, 1) - G(b, 1), vz = G(c, 2) - G(b, 2);
        nx = uy * vz - uz * vy; ny = uz * vx - ux * vz; nz = ux * vy - uy * vx; }
      const l = Math.hypot(nx, ny, nz) || 1; for (let v = 0; v < 3; v++) { const o = (t + 3 * h + v) * 3; fa[o] = nx / l; fa[o + 1] = ny / l; fa[o + 2] = nz / l; } }
    tubeGeo.attributes.position.needsUpdate = true; tubeGeo.attributes.fn.needsUpdate = true; return minY; }
  const NR = 13, NB = 12, KM = 260;
  const tRuby = new Strands(NR, KM, true, 0), tBlue = new Strands(NB, KM, true, 1), tGold = makeStars(4);
  const flakeGeo = new THREE.BufferGeometry(); const flakeMesh = onLayer(new THREE.Mesh(flakeGeo, flakeMat), L_LINES); flakeMesh.frustumCulled = false;
  const flakes = []; for (let i = 0; i < 110; i++) flakes.push([rnd(), rnd() * .8, rnd() * TAU, rnd() * TAU, .05 + rnd() * .12, rnd()]);
  function fillFlakes(phase) { const n = Math.round(flakes.length * Math.min(1, P.inclusions) * .5), arr = new Float32Array(n * 9), a = [0, 0, 0], b = [0, 0, 0], c = [0, 0, 0];
    for (let i = 0; i < n; i++) { const f = flakes[i], u = f[0] + phase * .04, s = f[4] * P.tube * 1.6; onKnot(u, f[1] * P.tube, f[2], a); onKnot(u + s * .03, f[1] * P.tube + s * Math.cos(f[3]) * .5, f[2] + .5, b); onKnot(u - s * .02, Math.max(0, f[1] * P.tube - s * .3), f[2] + Math.sin(f[3]), c);
      arr.set(a, i * 9); arr.set(b, i * 9 + 3); arr.set(c, i * 9 + 6); }
    flakeGeo.setAttribute("position", new THREE.BufferAttribute(arr, 3)); }
  // --- knot (the hypertrefoil): its own frames, flowing tube and fibres (the one bespoke builder, with the torus and the tetrix)
  const knotDef = ({ meshes: [trefoilMesh], strands: [tRuby, tBlue, tGold], extra: [flakeMesh], thickN: 1,
    fill(phase) { const R = P.tube;
      if (!tubeGeo || tubeU !== Math.max(12, Math.round(P.facU / 2) * 2) || tubeR !== Math.max(3, Math.round(P.facR)) || tubeStag !== (P.stagger > .3 ? 1 : 0)) buildTube();
      this.minY = fillTube(phase);
      // ruby: 13 knot fibres, running the length of the knot as one bundle (one in the middle, six near it, six further out), slowly turning together
      for (let k = 0; k < NR; k++) { const rho = k === 0 ? 0 : k <= 6 ? .2 * R : .4 * R, th0 = k / 6 * TAU + (k > 6 ? .5 : 0);
        for (let p = 0; p < KM; p++) { const u = p / KM; onKnot(u, rho, th0 + TAU * u + phase * .9, _o); tRuby.set(k, p, _o[0], _o[1], _o[2]); onKnotXY(u, 0, 0, _o); tRuby.setC(k, p, _o[0], _o[1], _o[2]); } }
      // blue: 12 mirror fibres, winding round the tube, six each way, so they cross
      for (let k = 0; k < NB; k++) { const dir = k < 6 ? 1 : -1, th0 = (k % 6) / 6 * TAU;
        for (let p = 0; p < KM; p++) { const u = p / KM; onKnot(u, .82 * R, th0 + dir * (TAU * u * 8 + phase * 2.2), _o); tBlue.set(k, p, _o[0], _o[1], _o[2]); onKnotXY(u, 0, 0, _o); tBlue.setC(k, p, _o[0], _o[1], _o[2]); } }
      // gold: three cells travelling round the knot; each shows its 4 axis lines as long needles
      const c0 = [0, 0, 0], c1 = [0, 0, 0], L = .92 * R;
      for (let k = 0; k < NSTAR; k++) { const u = k / 3 + .085 + phase * .05; onKnot(u, 0, 0, c0); const fi = Math.floor((u - Math.floor(u)) * FN) % FN, n = FNn[fi], b = FB[fi];
        onKnot(u + .004, 0, 0, c1); let tx = c1[0] - c0[0], ty = c1[1] - c0[1], tz = c1[2] - c0[2]; const tl = Math.hypot(tx, ty, tz); tx /= tl; ty /= tl; tz /= tl;
        const d = (x, y, z, l) => { const q = Math.hypot(x, y, z); return [x / q, y / q, z / q, l]; };
        putStar(tGold, k, c0[0], c0[1], c0[2], [d(n.x, n.y, n.z, L * P.aspect), d(b.x, b.y, b.z, L), d(n.x + b.x + tx * .8, n.y + b.y + ty * .8, n.z + b.z + tz * .8, L), d(n.x - b.x - tx * .8, n.y - b.y - ty * .8, n.z - b.z - tz * .8, L)], R * 1.25);
        this.glows[k].position.set(c0[0], c0[1], c0[2]); }
      fillFlakes(phase); } });

  // --- 1. hypercube (a cube inside a cube: the usual picture of a 4D cube) ---
  function chamferBox(a, c) { const b = a - c, v = [], P3 = (x, y, z) => [x, y, z], tri = (p, q, r) => v.push(...p, ...q, ...r), quad = (p, q, r, s) => { tri(p, q, r); tri(p, r, s); };
    for (let ax = 0; ax < 3; ax++) for (const s of [-1, 1]) { const f = (u, w) => { const p = [0, 0, 0]; p[ax] = s * a; p[(ax + 1) % 3] = u * b; p[(ax + 2) % 3] = w * b; return p; }; quad(f(-1, -1), f(1, -1), f(1, 1), f(-1, 1)); }
    for (let ax = 0; ax < 3; ax++) for (const s1 of [-1, 1]) for (const s2 of [-1, 1]) { const i = (ax + 1) % 3, j = (ax + 2) % 3, f = (ai, aj, k) => { const p = [0, 0, 0]; p[i] = s1 * ai; p[j] = s2 * aj; p[ax] = k * b; return p; };
      quad(f(a, b, -1), f(a, b, 1), f(b, a, 1), f(b, a, -1)); }
    for (const sx of [-1, 1]) for (const sy of [-1, 1]) for (const sz of [-1, 1]) tri(P3(sx * a, sy * b, sz * b), P3(sx * b, sy * a, sz * b), P3(sx * b, sy * b, sz * a));
    faceOut(v, v.length / 9); const g = new THREE.BufferGeometry(); g.setAttribute("position", new THREE.Float32BufferAttribute(v, 3)); return withEdges(g); }
  function faceOut(arr, trisPerPiece) { const n = arr.length / 9; for (let p = 0; p < n; p += trisPerPiece) { let cx = 0, cy = 0, cz = 0; const m = Math.min(trisPerPiece, n - p) * 3;
      for (let i = 0; i < m; i++) { cx += arr[(p * 3 + i) * 3]; cy += arr[(p * 3 + i) * 3 + 1]; cz += arr[(p * 3 + i) * 3 + 2]; } cx /= m; cy /= m; cz /= m;
      for (let t = p; t < p + m / 3; t++) { const o = t * 9, ax = arr[o], ay = arr[o + 1], az = arr[o + 2], ux = arr[o + 3] - ax, uy = arr[o + 4] - ay, uz = arr[o + 5] - az, vx = arr[o + 6] - ax, vy = arr[o + 7] - ay, vz = arr[o + 8] - az;
        const nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx; if (nx * (ax - cx) + ny * (ay - cy) + nz * (az - cz) < 0) for (let k = 0; k < 3; k++) { const q = arr[o + 3 + k]; arr[o + 3 + k] = arr[o + 6 + k]; arr[o + 6 + k] = q; } } } return arr; }
  // --- 2. tetrix (Sierpinski tetrahedron, two levels: 16 small tetrahedra) ---
  const TS = 2.0, tv = [[1, 1, 1], [-1, -1, 1], [-1, 1, -1], [1, -1, -1]].map(p => new V3(p[0], p[1], p[2]).multiplyScalar(TS));
  // stand it on a face: turn the vertex (1,1,1) to point straight up
  const tq = new THREE.Quaternion().setFromUnitVectors(new V3(1, 1, 1).normalize(), new V3(0, 1, 0)); tv.forEach(p => p.applyQuaternion(tq));
  const tets = []; (function sub(v, d) { if (!d) { tets.push(v); return; } for (let i = 0; i < 4; i++) sub(v.map(p => new V3().lerpVectors(v[i], p, .5)), d - 1); })(tv, 2);
  const tpos = []; for (const v of tets) for (const [a, b, c] of [[0, 2, 1], [0, 1, 3], [0, 3, 2], [1, 2, 3]]) tpos.push(v[a].x, v[a].y, v[a].z, v[b].x, v[b].y, v[b].z, v[c].x, v[c].y, v[c].z);
  faceOut(tpos, 4); const tetGeo0 = new THREE.BufferGeometry(); tetGeo0.setAttribute("position", new THREE.Float32BufferAttribute(tpos, 3)); const tetGeo = withEdges(tetGeo0);
  const xRuby = new Strands(32, 2, false, 0), xBlue = new Strands(32, 2, false, 1), xGoldL = new Strands(32, 2, false, 2), xGold = makeStars(0);
  const tetrixDef = ({ meshes: [new THREE.Mesh(tetGeo, glass)], strands: [xRuby, xBlue, xGoldL, xGold], minY: Math.min(...tv.map(p => p.y)), thickN: .7,
    fill(phase) { const pairs = [[[0, 1], [2, 3]], [[0, 2], [1, 3]], [[0, 3], [1, 2]]], sets = [xRuby, xBlue, xGoldL], cen = new V3(), a = new V3(), b = new V3();
      tets.forEach((v, t) => { cen.set(0, 0, 0); v.forEach(p => cen.add(p)); cen.multiplyScalar(.25);
        pairs.forEach((pr, f) => pr.forEach((e, h) => { a.lerpVectors(cen, v[e[0]], .78); b.lerpVectors(cen, v[e[1]], .78); sets[f].set(t * 2 + h, 0, a.x, a.y, a.z); sets[f].set(t * 2 + h, 1, b.x, b.y, b.z); })); });
      for (let s = 0; s < NSTAR; s++) { const v = tets[(s * 5 + 1 + Math.floor(phase * .12)) % 16]; cen.set(0, 0, 0); v.forEach(p => cen.add(p)); cen.multiplyScalar(.25); putStar(xGold, s, cen.x, cen.y, cen.z, [], TS * .2); this.glows[s].position.copy(cen); } } });

  // --- 3. torus ---
  const TR = 1.65, Tr = .66, torGeo = withEdges(new THREE.TorusGeometry(TR, Tr, 10, 32));
  const torMesh = new THREE.Mesh(torGeo, glass); torMesh.rotation.x = 0;
  const oRuby = new Strands(12, 40, true, 0), oBlue = new Strands(7, 200, true, 1), oGoldL = new Strands(3, 400, true, 2), oGold = makeStars(0);
  const onTorus = (u, v, rho, o) => { const c = TR + rho * Math.cos(v); o[0] = c * Math.cos(u); o[1] = c * Math.sin(u); o[2] = rho * Math.sin(v); return o; };
  const torusDef = ({ meshes: [torMesh], strands: [oRuby, oBlue, oGoldL, oGold], minY: -(TR + Tr), thickN: .7,
    fill(phase) { const rho = Tr * .8;
      for (let k = 0; k < 12; k++) for (let p = 0; p < 40; p++) { onTorus(k / 12 * TAU + phase * .35, p / 40 * TAU, rho, _o); oRuby.set(k, p, _o[0], _o[1], _o[2]); onTorus(k / 12 * TAU + phase * .35, 0, 0, _o); oRuby.setC(k, p, _o[0], _o[1], _o[2]); }
      for (let k = 0; k < 7; k++) for (let p = 0; p < 200; p++) { onTorus(p / 200 * TAU, k / 7 * TAU - phase * .5, k === 0 ? 0 : rho, _o); oBlue.set(k, p, _o[0], _o[1], _o[2]); onTorus(p / 200 * TAU, 0, 0, _o); oBlue.setC(k, p, _o[0], _o[1], _o[2]); }
      for (let k = 0; k < 3; k++) for (let p = 0; p < 400; p++) { const s = p / 400 * TAU; onTorus(2 * s + phase * .2, 3 * s + k / 3 * TAU, rho * .62, _o); oGoldL.set(k, p, _o[0], _o[1], _o[2]); onTorus(2 * s + phase * .2, 0, 0, _o); oGoldL.setC(k, p, _o[0], _o[1], _o[2]); }
      for (let s = 0; s < NSTAR; s++) { onTorus(s / 3 * TAU + phase * .35 + .5, 0, 0, _o); putStar(oGold, s, _o[0], _o[1], _o[2], [], Tr * .8); this.glows[s].position.set(_o[0], _o[1], _o[2]); } } });


  // --- the template's line families: straight lines through sample cells, generated from the integer direction vectors ---
  const HA = 1.6, HI = .62;
  // offsets of a line in the coordinates its direction does not move (it passes through 0 in the ones it does: the main
  // diagonals of the layers, the space diagonals, as in the definitions); at most 4 sample lines per direction
  const OFFS = { 0: [[]], 1: [[-.5], [.5]], 2: [[-.5, -.5], [.5, .5], [-.5, .5], [.5, -.5]], 3: [[-.5, -.5, -.5], [.5, .5, .5], [-.5, .5, .5], [.5, -.5, -.5]] };
  function linesND(vecs, dim, M) { const out = [];
    for (const v of vecs) { const rest = [], tmax = Math.min(...v.filter(x => x).map(x => 1 / Math.abs(x)));
      for (let i = 0; i < dim; i++) if (!v[i]) rest.push(i);
      for (const off of OFFS[Math.min(3, rest.length)]) { const c = new Array(dim).fill(0); rest.forEach((i, j) => { c[i] = off[j % off.length] || 0; });
        const pl = []; for (let k = 0; k < M; k++) { const t = -tmax + 2 * tmax * k / (M - 1); pl.push(c.map((ci, i) => ci + t * v[i])); } out.push(pl); } }
    return out; }
  // polylines (arrays of [x, y, z]) per family -> Strands; ctr(p) = centre of the tube a point lies in (for the far-side dimming)
  function familyStrands(fams) { return fams.map((F, f) => { const n = Math.max(1, F.lines.length), m = F.lines.length ? F.lines[0].length : 2, st = new Strands(n, m, !!F.closed, f);
    F.lines.forEach((pl, s) => pl.forEach((p, k) => { st.set(s, k, p[0], p[1], p[2]); const c = F.ctr ? F.ctr(p) : [0, 0, 0]; st.setC(s, k, c[0], c[1], c[2]); }));
    if (!F.lines.length) st.vis.fill(0); return st; }); }
  // a shape from a solid: its glass, its line families, where its three starbursts are (decoration: a starburst marks one cell)
  function genericDef(meshes, fams, o) { const st = familyStrands(fams), stars = makeStars(0);
    return { meshes, strands: [...st, stars], minY: o.minY, thickN: o.thickN, extra: o.extra,
      fill(phase) { for (let k = 0; k < NSTAR; k++) { const c = o.starAt(k, phase); putStar(stars, k, c[0], c[1], c[2], [], o.reach); this.glows[k].position.set(c[0], c[1], c[2]); } } }; }
  const orbitStar = (pts, speed) => (k, phase) => { const t = phase * speed + k * 2.1, c = pts[k % pts.length]; return [c[0] * Math.cos(t) - c[2] * Math.sin(t), c[1], c[0] * Math.sin(t) + c[2] * Math.cos(t)]; };
  const famOf = (e, f) => e.dirs[f] || { vecs: [] };

  // cube, dimension 3: the chamfered glass block; lines in the 13 directions of the masks (with their sign variants)
  function buildCube3(e) { const a = HA * .93;
    const fams = [0, 1, 2].map(f => ({ lines: linesND(famOf(e, f).vecs || [], 3, 2).map(pl => pl.map(p => p.map(x => x * a))) }));
    return genericDef([new THREE.Mesh(chamferBox(HA, .34), glass)], fams, { minY: -HA, thickN: .35, reach: HA * .26,
      starAt: orbitStar([[0, HA * .7, 0], [-HA * .7, -HA * .3, HA * .45], [HA * .62, -HA * .5, -HA * .5]], .25) }); }
  // cube, dimension 4: a cube inside a cube; a 4D point (x, y, z, w) is drawn at (x, y, z) scaled from the inner cube (w = -1)
  // to the outer one (w = 1), so the fourth axis is the struts from inner to outer corners
  function buildCube4(e) { const a = HA * .93, s4 = p => { const s = HI + (a - HI) * (p[3] + 1) / 2; return [p[0] * s, p[1] * s, p[2] * s]; };
    const fams = [0, 1, 2].map(f => ({ lines: linesND(famOf(e, f).vecs || [], 4, 10).map(pl => pl.map(s4)) }));
    return genericDef([new THREE.Mesh(chamferBox(HA, .34), glass), new THREE.Mesh(chamferBox(HI, .14), coreMat)], fams, { minY: -HA, thickN: .35, reach: HA * .26,
      starAt: orbitStar([[0, HA * .78, 0], [-HA * .78, -HA * .3, HA * .5], [HA * .7, -HA * .5, -HA * .55]], .25) }); }

  // hexagonal prism: hexagon faces front and back (flat bottom edge), axis along z. Lattice directions: x = the axis,
  // y = 0°, z = 120°, y + z = 60° in the hexagon's plane (each parallel to a pair of its edges)
  function hexPrismGeo(R, L, b) { const v = [], hx = (r, z) => Array.from({ length: 6 }, (_, k) => [r * Math.cos(k * Math.PI / 3), r * Math.sin(k * Math.PI / 3), z]);
    const rings = [hx(R - b, -L), hx(R, -L + b), hx(R, L - b), hx(R - b, L)], tri = (p, q, r) => v.push(...p, ...q, ...r);
    for (let k = 1; k < 5; k++) { tri(rings[0][0], rings[0][k], rings[0][k + 1]); tri(rings[3][0], rings[3][k], rings[3][k + 1]); }
    for (let r = 0; r < 3; r++) for (let k = 0; k < 6; k++) { const k2 = (k + 1) % 6, A = rings[r][k], B = rings[r][k2], C = rings[r + 1][k2], D = rings[r + 1][k]; tri(A, B, C); tri(A, C, D); }
    faceOut(v, v.length / 9); const g = new THREE.BufferGeometry(); g.setAttribute("position", new THREE.Float32BufferAttribute(v, 3)); return withEdges(g); }
  function buildPrism6(e) { const R = 1.95, L = 1.25, ap = R * Math.cos(Math.PI / 6), A = ap * .92, LZ = L * .9;
    const inPlane = { 0: [1, 0], 1: [-.5, Math.sqrt(3) / 2], 2: [.5, Math.sqrt(3) / 2] };   // y, z, y + z
    const dir2 = v => v[1] && v[2] ? inPlane[2] : v[1] ? inPlane[0] : inPlane[1];
    const clip = (c, d) => { let t0 = -1e9, t1 = 1e9; for (let k = 0; k < 6; k++) { const an = Math.PI / 6 + k * Math.PI / 3, nx = Math.cos(an), ny = Math.sin(an), nc = nx * c[0] + ny * c[1], nd = nx * d[0] + ny * d[1];
        if (Math.abs(nd) < 1e-9) continue; const t = (A - nc) / nd; if (nd > 0) t1 = Math.min(t1, t); else t0 = Math.max(t0, t); } return [t0, t1]; };
    const fams = [0, 1, 2].map(f => { const lines = [];
      for (const v of famOf(e, f).vecs || []) {
        if (v[0]) for (const [x, y] of [[-.4, -.35], [.4, .35], [-.4, .35], [.4, -.35]]) lines.push([[x * A, y * A, -LZ], [x * A, y * A, LZ]]);   // along the prism
        else { const d = dir2(v), n = [-d[1], d[0]];
          for (const [s, z] of [[-.45, -.5], [.45, .5], [-.45, .5], [.45, -.5]]) { const c = [n[0] * s * A, n[1] * s * A], [t0, t1] = clip(c, d);
            lines.push([[c[0] + d[0] * t0, c[1] + d[1] * t0, z * LZ], [c[0] + d[0] * t1, c[1] + d[1] * t1, z * LZ]]); } } }
      return { lines }; });
    return genericDef([new THREE.Mesh(hexPrismGeo(R, L, .22), glass)], fams, { minY: -ap, thickN: .45, reach: R * .2,
      starAt: (k, phase) => { const t = phase * .2 + k * TAU / 3; return [Math.cos(t) * R * .45, Math.sin(t) * R * .45, (k - 1) * L * .4]; } }); }

  // magic hexagon: a thin glass plate shaped like the centred hexagon (corners at 0°, 60°, ...), facing the viewer; its line
  // families are its rows: r = const (0°), q = const (60°), q + r = const (120°); 7 sample rows each, clipped to the plate
  function buildHexPlate(e) { const R = 2.05, L = .2, ap = R * Math.cos(Math.PI / 6), A = ap * .9;
    const D = [[1, 0], [.5, Math.sqrt(3) / 2], [-.5, Math.sqrt(3) / 2]];
    const clip = (c, d) => { let t0 = -1e9, t1 = 1e9; for (let k = 0; k < 6; k++) { const an = Math.PI / 6 + k * Math.PI / 3, nx = Math.cos(an), ny = Math.sin(an), nc = nx * c[0] + ny * c[1], nd = nx * d[0] + ny * d[1];
        if (Math.abs(nd) < 1e-9) continue; const t = (A - nc) / nd; if (nd > 0) t1 = Math.min(t1, t); else t0 = Math.max(t0, t); } return [t0, t1]; };
    const fams = [0, 1, 2].map(f => { const d = D[f], n = [-d[1], d[0]], lines = [];
      if ((famOf(e, f).vecs || []).length) for (const s of [-.75, -.5, -.25, 0, .25, .5, .75]) { const c = [n[0] * s * A, n[1] * s * A], [t0, t1] = clip(c, d);
        lines.push([[c[0] + d[0] * t0, c[1] + d[1] * t0, (f - 1) * L * .3], [c[0] + d[0] * t1, c[1] + d[1] * t1, (f - 1) * L * .3]]); }
      return { lines, ctr: p => [p[0], p[1], -.3] }; });
    return genericDef([new THREE.Mesh(hexPrismGeo(R, L, .12), glass)], fams, { minY: -ap, thickN: .8, reach: R * .14,
      starAt: (k, phase) => { const t = phase * .2 + k * TAU / 3; return [Math.cos(t) * R * .5, Math.sin(t) * R * .5, 0]; } }); }

  // Sierpinski gasket S_8 as a thick glass plate (drawn to level 3: 27 solid triangles); its line families are sub-gaskets:
  // the outlines of the sub-triangles of a level (2: the 9 sub-gaskets of 729 cells, 4: the 81 of 81 cells, 6: the 729 of 9 cells)
  function gasketTris(A, B, C, lv, out) { if (!lv) { out.push([A, B, C]); return out; } const m = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
    const ab = m(A, B), bc = m(B, C), ca = m(C, A); gasketTris(A, ab, ca, lv - 1, out); gasketTris(ab, B, bc, lv - 1, out); gasketTris(ca, bc, C, lv - 1, out); return out; }
  function buildGasket(e) { const S = 4.5, h = S * Math.sqrt(3) / 2, T = .24, A = [-S / 2, -h / 3], B = [S / 2, -h / 3], C = [0, 2 * h / 3];
    const v = []; for (const t of gasketTris(A, B, C, 3, [])) { const p = (q, z) => [q[0], q[1], z], [a, b, c] = t, tri = (x, y, z) => v.push(...x, ...y, ...z);
      tri(p(a, T), p(b, T), p(c, T)); tri(p(a, -T), p(c, -T), p(b, -T));
      for (const [q, r] of [[a, b], [b, c], [c, a]]) { tri(p(q, -T), p(r, -T), p(r, T)); tri(p(q, -T), p(r, T), p(q, T)); } }
    faceOut(v, 8); const g = new THREE.BufferGeometry(); g.setAttribute("position", new THREE.Float32BufferAttribute(v, 3));
    const fams = [0, 1, 2].map(f => { const lv = famOf(e, f).sub; if (!lv) return { lines: [] };
      const lines = gasketTris(A, B, C, lv, []).map(t => { const cx = (t[0][0] + t[1][0] + t[2][0]) / 3, cy = (t[0][1] + t[1][1] + t[2][1]) / 3, q = k => [cx + (t[k][0] - cx) * .86, cy + (t[k][1] - cy) * .86, 0]; return [q(0), q(1), q(2), q(0)]; });
      return { lines, ctr: p => [p[0], p[1], -.3] }; });
    const cen = gasketTris(A, B, C, 2, []).map(t => [(t[0][0] + t[1][0] + t[2][0]) / 3, (t[0][1] + t[1][1] + t[2][1]) / 3, 0]);
    return genericDef([new THREE.Mesh(withEdges(g), glass)], fams, { minY: -h / 3, thickN: .8, reach: S * .1, starAt: (k, phase) => cen[(k * 3 + 1 + Math.floor(phase * .12)) % 9] }); }

  // sphere, cut like a brilliant (a geodesic of 320 facets); six great circles, one per circle coordinate of the Clifford torus
  // T⁶ (a picture: the statement is about a code over GF(13) and a character sum), on the six axes of the icosahedron
  function buildSphere(e) { const R = 1.95, ph = (1 + Math.sqrt(5)) / 2, AX = [[0, 1, ph], [0, -1, ph], [1, ph, 0], [-1, ph, 0], [ph, 0, 1], [ph, 0, -1]].map(a => new V3(...a).normalize());
    const circle = ax => { const u = new V3(1, 0, 0); if (Math.abs(u.dot(ax)) > .9) u.set(0, 1, 0); u.addScaledVector(ax, -u.dot(ax)).normalize(); const w = new V3().crossVectors(ax, u), r = R * .8;
      return Array.from({ length: 64 }, (_, k) => { const t = k / 64 * TAU; return [r * (u.x * Math.cos(t) + w.x * Math.sin(t)), r * (u.y * Math.cos(t) + w.y * Math.sin(t)), r * (u.z * Math.cos(t) + w.z * Math.sin(t))]; }); };
    const fams = [0, 1, 2].map(f => ({ lines: (famOf(e, f).circle || []).map(i => circle(AX[i])), closed: true }));
    return genericDef([new THREE.Mesh(withEdges(new THREE.IcosahedronGeometry(R, 2)), glass)], fams, { minY: -R, thickN: .55, reach: R * .2,
      starAt: orbitStar([[R * .45, R * .35, 0], [-R * .3, -R * .3, R * .3], [R * .1, -R * .4, -R * .4]], .3) }); }

  // --- every registry entry through its builder (knot, torus and tetrix are bespoke and exist once each)
  const used = new Set(), BUILD = { knot: () => knotDef, torus: () => torusDef, tetrix: () => tetrixDef,
    cube: e => e.dim === 4 ? buildCube4(e) : buildCube3(e), prism6: buildPrism6, hexplate: buildHexPlate, gasket: buildGasket, sphere: buildSphere };
  for (const e of GEM_SHAPES) { let def = (BUILD[e.solid] || BUILD.sphere)(e);
    if (used.has(def)) { console.warn("goldoval_gem: the bespoke solid " + e.solid + " exists once; entry " + e.id + " is drawn as a sphere"); def = buildSphere(e); }
    used.add(def); def.entry = e; addShape(def); }
  /* ---------------- dust: light motes that regroup when the shape changes ---------------- */
  // each shape's motes: on the knot, a shell round the tube; on any other solid, points on its glass surface, pushed out a little
  const ND = 6000, dseed = new Float32Array(ND); for (let i = 0; i < ND; i++) dseed[i] = rnd();
  shapes.forEach((sh, si) => { const d = new Float32Array(ND * 3), a = [0, 0, 0];
    if (sh === knotDef) for (let i = 0; i < ND; i++) { onKnot(rnd(), P.tube * (1.1 + rnd() * .5), rnd() * TAU, a); d.set(a, i * 3); }
    else { const pa = sh.meshes[0].geometry.attributes.position, nt = pa.count / 3, A = new V3(), B = new V3(), C = new V3();
      for (let i = 0; i < ND; i++) { const t = Math.floor(rnd() * nt); A.fromBufferAttribute(pa, 3 * t); B.fromBufferAttribute(pa, 3 * t + 1); C.fromBufferAttribute(pa, 3 * t + 2);
        let u = rnd(), v = rnd(); if (u + v > 1) { u = 1 - u; v = 1 - v; } const P0 = A.clone().multiplyScalar(1 - u - v).addScaledVector(B, u).addScaledVector(C, v).multiplyScalar(1.06 + rnd() * .1); d.set([P0.x, P0.y, P0.z], i * 3); } }
    sh.dust = d; });
  const dustArr = new Float32Array(ND * 3), dustGeo = new THREE.BufferGeometry(), dustAttr = new THREE.BufferAttribute(dustArr, 3); dustAttr.setUsage(THREE.DynamicDrawUsage);
  dustGeo.setAttribute("position", dustAttr); dustGeo.setAttribute("sd", new THREE.BufferAttribute(dseed, 1));
  let dustKey = "";
  function blendDust() { const ws = shapes.map(sh => sh.w > .01 ? sh.w : 0), sum = ws.reduce((x, y) => x + y, 0), key = ws.map(w => w.toFixed(3)).join(",");
    if (key === dustKey || !sum) return; dustKey = key; dustArr.fill(0);
    shapes.forEach((sh, i) => { if (!ws[i]) return; const k = ws[i] / sum, d = sh.dust; for (let j = 0; j < dustArr.length; j++) dustArr[j] += d[j] * k; });
    dustAttr.needsUpdate = true; }
  const dustMat = new THREE.ShaderMaterial({ transparent: true, depthWrite: false, blending: THREE.AdditiveBlending,
    uniforms: { uT: { value: 0 }, uA: { value: P.dust }, uSw: { value: P.swirl }, uPx: { value: 1 } },
    vertexShader: `attribute float sd; uniform float uT; uniform float uSw; uniform float uPx; varying float vS;
      void main(){ vec3 p = position; float ph = uT*.6 + sd*40.;
        p += uSw*.09*vec3(sin(p.y*2.1+ph), cos(p.z*2.3-ph), sin(p.x*1.9+ph*.8)); vS = sd;
        vec4 mv = modelViewMatrix*vec4(p,1.); gl_Position = projectionMatrix*mv; gl_PointSize = uPx*(1.5+2.5*sd)/(-mv.z); }`,
    fragmentShader: `uniform float uA; uniform float uT; varying float vS; void main(){ float d = length(gl_PointCoord-.5); float a = smoothstep(.5,.0,d)*uA*(.45+.55*sin(uT*1.7+vS*60.));
        gl_FragColor = vec4(mix(vec3(.45,1.,.75), vec3(1.,.92,.55), vS)*a, a); }` });
  const dust = onLayer(new THREE.Points(dustGeo, dustMat), L_DUST); dust.frustumCulled = false; dust.renderOrder = 8; spinG.add(dust);

  /* ---------------- camera: drag to orbit, wheel to zoom ---------------- */
  // default view = the reference photo's pose: the knot face-on (one lobe up, two down), camera a little above, knot ~80 % of the height
  const orbit = { az: 0, el: 0.1, dist: 11, tAz: 0, tEl: 0.1, tDist: 11, target: new V3(0, 0.2, 0), dragging: false };
  orbit.reset = () => { orbit.tAz = 0; orbit.tEl = .1; orbit.tDist = 11; };
  orbit.attach = (el) => { let px = 0, py = 0;
    el.addEventListener("pointerdown", e => { orbit.dragging = true; px = e.clientX; py = e.clientY; el.setPointerCapture(e.pointerId); });
    el.addEventListener("pointermove", e => { if (!orbit.dragging) return; orbit.tAz -= (e.clientX - px) * .006; orbit.tEl = Math.min(1.35, Math.max(.02, orbit.tEl + (e.clientY - py) * .005)); px = e.clientX; py = e.clientY; });
    el.addEventListener("pointerup", () => { orbit.dragging = false; });
    el.addEventListener("wheel", e => { e.preventDefault(); orbit.tDist = Math.min(24, Math.max(3.5, orbit.tDist * (1 + Math.sign(e.deltaY) * .08))); }, { passive: false }); };
  function placeCamera() { orbit.az += (orbit.tAz - orbit.az) * .12; orbit.el += (orbit.tEl - orbit.el) * .12; orbit.dist += (orbit.tDist - orbit.dist) * .12;
    const c = Math.cos(orbit.el), d = orbit.dist * fit; camera.position.set(orbit.target.x + d * c * Math.sin(orbit.az), orbit.target.y + d * Math.sin(orbit.el), orbit.target.z + d * c * Math.cos(orbit.az)); camera.lookAt(orbit.target); }

  /* ---------------- per frame ---------------- */
  let phase = 0, time = 0, spin = 0, fpsT = 0, fpsN = 0; (shapes[P.shape] || shapes[0]).w = 1;
  function update(dt) { time += dt; phase += dt * P.flow; spin += dt * P.spin * .35;
    // automatic step-down: if the frame rate stays under 28 for two seconds, draw the inner passes smaller
    if (P.autoQ >= .5 && dt > 0) { fpsT += dt; fpsN++; if (fpsT > 2) { const f = fpsN / fpsT; if (f < 28 && P.quality > .45) P.quality = Math.max(.4, +(P.quality - .15).toFixed(2)); fpsT = fpsN = 0; } }
    const show = [P.showRuby, P.showBlue, P.showGold];
    for (let f = 0; f < 3; f++) { lineMat[f].color.setHex(GEM[f]).multiplyScalar((.9 + P.glow * 1.4) * (f === 2 ? 1.9 : f === 1 ? 1.1 : 1.3)); reflLine[f].color.setHex(GEM[f]).multiplyScalar(3.5); }
    U.uIor.value = P.ior; U.uDisp.value = P.dispersion; U.uBody.value = P.body; U.uRough.value = (1 - P.clarity) * 9; U.uFrac.value = P.inclusions;
    U.uAbs.value.set(1.25, .12, .8).multiplyScalar(1 / Math.max(.05, P.depth)); U.uLineRef.value = 1; U.uLineTrue.value = P.lineTrue; U.uGlowL.value = .3 * P.glow;
    U.uEdge.value = P.edges; U.uTube.value = shapes[P.shape] && shapes[P.shape] === knotDef ? P.tube : .6;
    glowMat.opacity = .45 * P.glow * (P.showGold ? 1 : 0);
    const k = 1 - Math.exp(-dt * P.morphSpeed * 2.2); let wsum = 0;
    shapes.forEach((sh, i) => { sh.w += ((i === P.shape && P.showShape ? 1 : 0) - sh.w) * k; const on = sh.w > .06; sh.g.visible = sh.mg.visible = on; if (!on) return;
      wsum += sh.w; sh.fill(phase); const w1 = Math.min(1, (sh.w - .06) / .9), e = w1 * w1 * (3 - 2 * w1);
      sampleLines(sh);
      sh.strands.forEach(s => { s.mesh.visible = s.mirror.visible = show[s.fam]; if (show[s.fam]) s.rebuild(P.rutR * (s.fam === 2 && s.nMain !== undefined ? 1.1 : 1)); });
      sh.glows.forEach(g => g.scale.setScalar(.55 * P.star));
      sh.g.scale.setScalar(e); sh.g.position.y = (FLOOR_Y - sh.minY) * e + .002; sh.g.rotation.y = (1 - e) * 2.4;
      sh.mg.scale.copy(sh.g.scale); sh.mg.position.copy(sh.g.position); sh.mg.rotation.copy(sh.g.rotation);
      sh.mg.children.forEach(m => { if (m.userData.src) { m.rotation.copy(m.userData.src.rotation); m.position.copy(m.userData.src.position); } }); });
    spinG.rotation.y = spin; mirrorSpin.rotation.y = spin;
    if (P.dust > .001) blendDust(); dustMat.uniforms.uT.value = time; dustMat.uniforms.uA.value = P.dust; dustMat.uniforms.uSw.value = P.swirl;
    dust.position.y = shapes.reduce((s, sh) => s + (FLOOR_Y - sh.minY) * sh.w, 0);
    mirrorRoot.visible = P.reflect > .01; placeCamera(); lineU.uBack.value = P.back;
    FU.uReflect.value = P.reflect; FU.uWet.value = P.wet; FU.uDof.value = P.dof; FU.uFocus.value = camera.position.distanceTo(orbit.target); FU.uShape.value = Math.min(1, wsum);
    U.uDOff.value = Math.max(0, camera.position.distanceTo(orbit.target) - 7); }
  let shiftPx = 0, fit = 1;
  function resize(w, h, shift) { if (shift !== undefined) shiftPx = shift; fit = Math.max(1, 1.2 / Math.max(.2, (w - 2 * shiftPx) / h)); camera.aspect = w / h; if (shiftPx) camera.setViewOffset(w, h, shiftPx, 0, w, h); else camera.clearViewOffset(); camera.updateProjectionMatrix(); dustMat.uniforms.uPx.value = h * renderer.getPixelRatio() * .012 * 3; }

  /* ---------------- render: five passes, then the renderer is put back exactly as it was ---------------- */
  const quadScene = new THREE.Scene(), quadCam = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1);
  const quadMat = new THREE.ShaderMaterial({ depthTest: false, depthWrite: false, uniforms: { tMap: { value: stageRT.texture } },
    vertexShader: `varying vec2 vUv; void main() { vUv = uv; gl_Position = vec4(position.xy, 0., 1.); }`,
    fragmentShader: `uniform sampler2D tMap; varying vec2 vUv; void main() { gl_FragColor = vec4(texture(tMap, vUv).rgb, 1.);
      #include <tonemapping_fragment>
      #include <colorspace_fragment>
    }` });
  const quad = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), quadMat); quad.frustumCulled = false; quadScene.add(quad);
  const _sz = new THREE.Vector2(), _cc = new THREE.Color();
  function sizeTargets() { renderer.getDrawingBufferSize(_sz); const q = Math.min(1, Math.max(.25, P.quality)), w = Math.max(2, Math.round(_sz.x * q)), h = Math.max(2, Math.round(_sz.y * q));
    if (backRT.width !== w || backRT.height !== h) { backRT.setSize(w, h); linesRT.setSize(w, h); stageRT.setSize(w, h); reflRT.setSize(Math.max(2, w >> 1), Math.max(2, h >> 1)); }
    const smp = q >= .7 ? 4 : 0; if (linesRT.samples !== smp) { linesRT.samples = smp; linesRT.dispose(); } }
  function pass(target, layer, override, clearA) { renderer.setRenderTarget(target); if (clearA !== undefined) { renderer.setClearColor(0x000000, clearA); renderer.clear(); }
    camera.layers.set(layer); scene.overrideMaterial = override || null; renderer.render(scene, camera); scene.overrideMaterial = null; }
  function render() {
    const rt0 = renderer.getRenderTarget(), ac = renderer.autoClear, ca = renderer.getClearAlpha(), tm = renderer.toneMapping, ex = renderer.toneMappingExposure; renderer.getClearColor(_cc);
    const cf = renderer.getActiveCubeFace(), ml = renderer.getActiveMipmapLevel(), layersMask = camera.layers.mask;
    try {
      renderer.autoClear = false;
      if (!envReady) { cubeCam.update(renderer, env); envReady = true; }
      sizeTargets(); camera.updateMatrixWorld();
      if (P.reflect > .01 && FU.uShape.value > 0) pass(reflRT, L_MIRROR, null, 0); else { renderer.setRenderTarget(reflRT); renderer.setClearColor(0, 0); renderer.clear(); }
      pass(backRT, L_GLASS, backMat, 0);
      pass(linesRT, L_LINES, null, 0);
      pass(stageRT, L_STAGE, null, 1); pass(stageRT, L_GLASS, peelMat);
      renderer.setRenderTarget(rt0, cf, ml); renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = P.exposure;
      renderer.setClearColor(0x000000, 1); renderer.clear();
      renderer.render(quadScene, quadCam); renderer.clearDepth();
      camera.layers.set(L_GLASS); renderer.render(scene, camera);
      if (P.dust > .001) { camera.layers.set(L_DUST); renderer.render(scene, camera); }
    } finally {
      camera.layers.mask = layersMask; scene.overrideMaterial = null;
      renderer.setRenderTarget(rt0, cf, ml); renderer.autoClear = ac; renderer.setClearColor(_cc, ca); renderer.toneMapping = tm; renderer.toneMappingExposure = ex;
    } }
  function snap() { shapes.forEach((sh, i) => { sh.w = i === P.shape && P.showShape ? 1 : 0; }); }
  // Wavefront .obj text of the shape on screen: the glass, then each family of lines, as separate objects
  function toOBJ() { const sh = shapes[P.shape]; sh.g.updateMatrixWorld(true); let out = "# " + GEM_SHAPES[P.shape].name + " (K. Rahim Taylor, emerald observatory)\n", base = 1; const v = new V3();
    const add = (name, mesh) => { const g = mesh.geometry, pa = g.attributes.position; if (!pa || !pa.count) return; out += "o " + name + "\n";
      for (let i = 0; i < pa.count; i++) { v.fromBufferAttribute(pa, i).applyMatrix4(mesh.matrixWorld); out += `v ${v.x.toFixed(5)} ${v.y.toFixed(5)} ${v.z.toFixed(5)}\n`; }
      if (g.index) { const ix = g.index.array; for (let i = 0; i < ix.length; i += 3) out += `f ${ix[i] + base} ${ix[i + 1] + base} ${ix[i + 2] + base}\n`; } else for (let i = 0; i < pa.count; i += 3) out += `f ${i + base} ${i + 1 + base} ${i + 2 + base}\n`;
      base += pa.count; };
    sh.meshes.forEach((m, i) => add(i ? "core" : "glass", m)); sh.strands.forEach((st, i) => add(["ruby", "blue", "gold"][st.fam] + "_lines_" + i, st.mesh)); return out; }
  // "Lines shown": draw an evenly spaced sample of each family, k = max(1, round(n * P.linesShown)) of its n lines; in a starburst,
  // round(4 * f) (at least 1) of the cell's 4 axis lines (the fine needles are decoration and always drawn). sh.drawn = lines drawn per family.
  function sampleLines(sh) { const f = Math.min(1, Math.max(0, P.linesShown)), dr = [0, 0, 0];
    for (const st of sh.strands) {
      if (st.nMain === undefined) { const k = Math.max(1, Math.round(st.n * f)); st.vis.fill(0); for (let j = 0; j < k; j++) st.vis[Math.floor((j + .5) * st.n / k)] = 1; dr[st.fam] += k; }
      else { const per = st.nMain + NFINE, km = st.nMain ? Math.max(1, Math.round(st.nMain * f)) : 0; for (let k = 0; k < NSTAR; k++) for (let j = 0; j < st.nMain; j++) st.vis[k * per + j] = j < km ? 1 : 0; dr[st.fam] += NSTAR * km; } }
    sh.drawn = dr; }
  function counts() { const sh = shapes[P.shape]; const n = [0, 0, 0]; sh.strands.forEach(s => { n[s.fam] += s.nMain !== undefined ? NSTAR * s.nMain : s.n; }); return n; }
  return { scene, camera, P, shapes, orbit, update, render, resize, counts, snap, toOBJ, setShape: i => { P.shape = i; }, floorY: FLOOR_Y };
}
