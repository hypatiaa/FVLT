const PAPER = [
  /* Figure 1 */
  ['1a', 52059, 766, 1, 'F1a · triangular'],
  ['1b', 91205, 2337, 1, 'F1b · double-lobed'],
  ['1c', 70091, 3447, 1, 'F1c · star'],
  ['1d', 91205, 39626, 1, 'F1d · rose'],
  ['1e', 91205, 1322, 1, 'F1e · diamond'],
  ['1f', 95095, 626, 1, 'F1f · cross'],
  ['1g', 82677, 8147, 1, 'F1g · 6-star'],
  ['1h', 70091, 21792, 1, 'F1h · 8-ray'],
  ['1i', 51319, 430, 1, 'F1i · petals'],
  /* Figure 2 — 5-cusp hypocycloid asymptotic */
  ['2a', 2791, 800, 1, 'F2a · 5-hypo (sparse)'],
  ['2b', 27011, 9360, 1, 'F2b · 5-hypo (filling)'],
  ['2c', 202231, 61576, 1, 'F2c · five cusps'],
  /* Figure 3 — Prop 2.2 nesting, n=62160, a=319, r varies */
  ['3a', 62160, 319, 37, 'F3a · r=37'],
  ['3b', 62160, 319, 7,  'F3b · r=7'],
  ['3c', 62160, 319, 5,  'F3c · r=5'],
  ['3d', 62160, 319, 3,  'F3d · r=3'],
  ['3e', 62160, 319, 4,  'F3e · r=4'],
  ['3f', 62160, 319, 1,  'F3f · r=1 (full nest)'],
  /* Figure 4 — dihedral */
  ['4a', 68913, 88, 1, 'F4a'],
  ['4b', 20485, 4609, 1, 'F4b · asymmetric'],
  ['4c', 51319, 138, 1, 'F4c'],
  ['4d', 51319, 27, 1, 'F4d'],
  ['4e', 44161, 608, 1, 'F4e'],
  ['4f', 16383, 2, 1, 'F4f'],
  /* Figure 5 — the Figure 4b shape rotated on six larger moduli */
  ['5a', 40970, 4609, 1, 'F5a · 2 rotated copies'],
  ['5b', 61455, 4609, 1, 'F5b · 3 rotated copies'],
  ['5c', 81940, 4609, 1, 'F5c · 4 rotated copies'],
  ['5d', 122910, 4609, 1, 'F5d · 6 rotated copies'],
  ['5e', 163880, 4609, 1, 'F5e · 8 rotated copies'],
  ['5f', 245820, 4609, 1, 'F5f · 12 rotated copies'],
  /* Figure 6 — real axis */
  ['6a', 855, 164, 1, 'F6a · real'],
  ['6b', 105, 104, 1, 'F6b · ⟨−1⟩'],
  ['6c', 121, 94, 1, 'F6c · real'],
  /* Figure 7 — imaginary axis */
  ['7a', 912, 71, 1, 'F7a · cross'],
  ['7b', 400, 39, 1, 'F7b · cross'],
  ['7c', 552, 275, 1, 'F7c · cross'],
  /* Figure 8 — ellipses */
  ['8a', 1535, 613, 1, 'F8a · ellipse'],
  ['8b', 559, 171, 1, 'F8b · ellipse'],
  ['8c', 770, 153, 1, 'F8c · ellipse'],
  ['8d', 66005, 613, 1, 'F8d · ellipse tiled'],
  ['8e', 19565, 171, 1, 'F8e · ellipse rose'],
  ['8f', 30030, 1693, 1, 'F8f · ellipse flower'],
  /* Figure 9 — hypocycloid boundaries */
  ['9a', 2017, 294, 1, 'F9a · 3-cusp'],
  ['9b', 32587, 10922, 1, 'F9b · 3-cusp'],
  ['9c', 200017, 35098, 1, 'F9c · 3-cusp'],
  ['9d', 4019, 1551, 1, 'F9d · 7-cusp'],
  ['9e', 32173, 3223, 1, 'F9e · 7-cusp'],
  ['9f', 200033, 11073, 1, 'F9f · 7-cusp'],
];

// Figure pages in the authors' v5 PDF; panel 6a follows its caption.
const GAUSSIAN_FIGURES = [
  [1,2,"Gaussian periods"], [2,3,"Filling a five-cusp region"], [3,5,"Nested orbits"],
  [4,6,"Symmetry"], [5,8,"Rotated copies of 4b"], [6,8,"Real-axis sums"],
  [7,9,"Real and imaginary axes"], [8,11,"Ellipses and flowers"], [9,14,"Three and seven cusps"]
];
function gaussianFigureSource(id){
  const group=GAUSSIAN_FIGURES.find(([num])=>String(num)===id[0]);
  return "https://arxiv.org/pdf/1212.6825v5#page="+group[1];
}
