# Universal Slab-Planarity Bounds, Complete Inherited-Coloring Classification, 2-Adic Uniformity, and Fractional and Critical Chromatic Certificates for Contact Graphs of Congruent Cuboids

**Author:** Anders Houlberg (Ainders Math Lab, Copenhagen, Denmark; ORCID `0009-0001-5943-3957`)  
**Release Date:** 2026-12-27  
**License:** MIT (`LICENSE`)

## Overview

Building on Eilers, Johansen, Rasmussen, and Thomassen (*Chromatic numbers for contact graphs of congruent cuboids*, `arXiv:2512.19080`, December 2025) and on the author's prior machine-checked release (*Machine-Checked Resolution of Open Chromatic Bounds for Congruent Axis-Aligned Cuboid Contact Graphs in R^3*, `v1.0.0`, December 25, 2026; Zenodo [`10.5281/zenodo.25623850`](https://doi.org/10.5281/zenodo.25623850), GitHub [`joangorting/ainders-cuboid-chromatic-lean4`](https://github.com/joangorting/ainders-cuboid-chromatic-lean4)), which already settled Question 6.2 (`chi_1([4,2,1]) = 6`, 178 cuboids) and established `chi_1([3,3,1]) >= 6` (112 cuboids), this self-contained release establishes five structural and analytical advances alongside tighter vertex-critical witness certificates:

1. **Theorem 1.1 (Complete Exact Classification of Inherited Chromatic Numbers `chi(CC_1_bar([a, b, 1]))`):**
   - Exact closed-form determination for all `a >= b >= 1`: `2` for `(1,1)`, `3` for `(2,1)`, `4` for `a >= 3, b = 1`, `5` for `(2,2)`, `6` for `a >= 3, b = 2`, `7` for `a >= b, b in {3, 4}`, and `8` for `a >= b >= 5`. Eilers et al.'s Theorem 3.3(a)–(h) and Corollary 3.5 already fixed exact values for `(1,1)`, `(2,1)`, `(a >= 3, 1)`, `(2,2)`, and `(a >= 5, 2)` and Houlberg (`10.5281/zenodo.25623850`) settled `(4,2)`; this work supplies the missing exact inherited lower bounds at `(3,2)`, `b in {3, 4}`, and `b >= 5`, formalizes all **eight** explicit periodic formulas covering the seven color-count regimes (including the `y`-period-12 realization for `b = 2`, noting Theorem 3.3(e) prints period 6 while its diagrams realize period 12) and the rescaling monotonicity embedding in Lean 4, and adds mode-2 obstructions `chi(CC_2_bar([3, 1, 1])) >= 6` and `chi(CC_2_bar([2, 1, 2])) >= 7`.
2. **Theorem 1.2 (Universal Finite-Configuration Slab-Planarity Bounds, 4CT-Conditional, Lean 4 kernel-checked):**
   - Partitioning any finite pairwise interior-disjoint configuration of equal-height cuboids by horizontal slab index `j = floor(z / c)` forces every cuboid in slab `j` to straddle `z_plane = (j + 1)c - 1/2` (reducing each slab to a planar side-contact graph of interior-disjoint integer axis-parallel rectangles) while separating distinct same-parity slabs by a strict vertical gap `>= 1`. Parameterized explicitly on `PlanarRect4Colorable` in `SlabPlanarity.lean` (which bundles planarity of integer rectangle side-contact graphs with the Four Color Theorem; neither step is kernel-checked), this proves for **every** `(a, b, c) in N_{>0}^3`:
     - **`chi_2([a, b, c]) <= 8`** (halving Eilers et al.'s global upper bound of Theorem 4.3(d) `16 -> 8`, extending already-known special cases `c = 1` of Theorem 4.3(b) and odd `a, b` of Theorem 4.3(c)),
     - **`chi_3([a, b, c]) <= 24`** (halving Eilers et al.'s global upper bound of the Abstract & Proposition 5.2(f) `48 -> 24`, extending `c = 1` of Proposition 5.2(d)),
     - **`chi_3([a, b, c]) <= 16`** whenever `|{a, b, c}| <= 2` (improving the global bound of Proposition 5.2(e) `24 -> 16`; note Proposition 5.2(c) already gives `chi_3([a, 1, 1]) <= 12`).
3. **Theorem 1.3 (4CT-Free Inherited 2-Adic Uniformity Bounds, Lean 4 kernel-checked):**
   - In contrast to slab-planarity (which requires interior disjointness and 4CT), elementary `O(1)` local formulas yield **4CT-free inherited colorings** on the full infinite graph `CC_•_bar` (where overlapping cuboids coexist):
     - Non-congruent same-`v_2` cuboids (`v_2 = r >= 0`): properly 8-colorable (extending Corollary 5.4 of `arXiv:2512.19080` from `r = 0` to all `r >= 0`).
     - `v_2(a) = v_2(b) => chi(CC_2_bar([a, b, c])) <= 8` for all `c >= 1` (density `1/3`, new `1/12` for `r >= 1`; cf. Eilers et al. table p. 30 reporting `n_2([6,2,2]) = 13`, while their literal eq. (4) root condition permits >= 18 neighbors; neither our inherited 8-coloring nor Theorem 1.2 depends on `n_2`).
     - `v_2(a) = v_2(b) = v_2(c) => chi_3([a, b, c]) <= chi(CC_3_bar([a, b, c])) <= 8` (density `1/7`, **genuinely new `1/56` for `r >= 1` even on finite configurations**, beating the universal `24`/`16` bounds by `3x`/`2x` for non-cubes, e.g. `[6,2,2]: 20 -> 8`, `[6,6,2]: 24 -> 8`).
     - At least two equal `v_2` `=> chi(CC_3_bar([a, b, c])) <= 24` (density `5/7`, `3/14` beyond Theorem 4.3(c) + Lemma 2.2(c), recovering `[2, 3, 25]` at `r = 0`, providing a 4CT-free explicit inherited 24-coloring on `CC_3_bar` including arbitrarily eccentric cuboids).
4. **Theorem 1.4 (4CT-Free Inherited Bound `chi(CC_2_bar([2, 1, c])) <= 8`, Lean 4 kernel-checked):**
   - For all `c >= 1`, `chi_2([2, 1, c]) <= chi(CC_2_bar([2, 1, c])) <= 8` via the explicit 4CT-free King-graph even-cell coloring (complementing Theorem 1.2 on finite configurations and beating `n_2([2, 1, 2]) + 1 = 9` for every `c >= 2`).
5. **Theorem 1.5 (Fractional Chromatic Number Bound for `2 x 2 x 2` Cubes):**
   - Lean 4 formally kernel-checks an explicit 8-fold 54-coloring of `CC_1_bar([2, 2, 2])` over the FCC-3 lattice `Lambda = <(3,3,0), (3,0,3), (0,3,3)>`, establishing `chi_f(CC_1_bar([2, 2, 2])) <= 54/8 = 27/4 = 6.75 < 7` via the `b`-fold coloring definition of `chi_f`.
6. **Theorem 1.6 (Tighter Vertex-Critical Witness for `chi_1([4, 2, 1]) = 6` and Alternative Critical Witness for `chi_1([3, 3, 1]) >= 6`):**
   - Reduces the published `178`-cuboid witness of [`10.5281/zenodo.25623850`](https://doi.org/10.5281/zenodo.25623850) for `chi_1([4, 2, 1]) = 6` to a **142-cuboid**, `672`-edge vertex-critical mode-1 configuration (`data/witness_4_2_1_m1_142.txt`), with a pure zero-symmetry-breaking LRAT refutation (`710` variables, `3,502` clauses), all `142/142` single-vertex deletions certified 5-colorable by both C++17 exact DSATUR and Python/CaDiCaL, and an explicit 6-coloring kernel-checked in Lean 4.
   - Provides an alternative **119-cuboid**, `541`-edge vertex-critical mode-1 configuration (`data/witness_3_3_1_m1_119.txt`) for `chi_1([3, 3, 1]) >= 6` (transparently noting it is larger than the published `112`-cuboid witness of [`10.5281/zenodo.25623850`](https://doi.org/10.5281/zenodo.25623850), while certifying all `119/119` single-vertex deletions as 5-colorable alongside a pure zero-symmetry-breaking LRAT refutation and Lean-checked 6-coloring).

## Quick Verification

Run the complete read-only clean-room verification pipeline covering all enumerated certified claims in Theorems 1.1–1.6 (manifest integrity, 3-kernel Lean 4.36.0 verification across 4 runs, separate C++17 & Python exact verifiers + automated Lean-vs-data witness verification + independent dual LRAT proof checking of all 10 UNSAT CNFs + dual 261-deletion vertex-criticality certification, 91-control adversarial tamper & hygiene suite, and 2/2 bit-exact deterministic Tectonic PDF build):

```bash
./verify_all.sh
```

To verify against a pinned manifest digest:

```bash
EXPECTED_MANIFEST_SHA256="<64-hex-sha256>" ./verify_all.sh
```

## Directory Structure

- `data/` — Certified vertex-critical mode-1 cuboid configurations with explicit 6-colorings (`witness_4_2_1_m1_142.txt`, `witness_3_3_1_m1_119.txt`).
- `lean/` — Pure zero-Mathlib Lean 4.36.0 library (`CuboidChromaticCert`, 7 standalone modules, 53 audited headline theorems, 2,337 library lines) and 3-kernel `verify_lean.sh`.
- `verifiers/` — Separate zero-float exact verifiers (`verify_cuboids_cpp.cpp`, `verify_cuboids_python.py`), standalone C++17 LRAT proof checker (`lrat_check.cpp`), and strict Lean axiom/NDJSON validators.
- `receipts/verifiers/` — Canonical deterministic JSON receipts (`cpp17_summary.json`, `python_summary.json`).
- `audit/tamper_suite.py` — 91-control adversarial tamper, dual-LRAT (including RAT soundness, empty-hint fresh-var RAT, strict `c NOT VERIFIED` rejection, and C++17 `-O3`/ASan boundary controls), 17-control manifest security, Lean-vs-data witness sync tamper, and manifest-derived non-PDF text (including `lean/lean-toolchain`) + font-resource-aware PDF Unicode hygiene suite.
- `paper/` — Complete manuscript source (`congruent_cuboids_chromatic_cert.tex`) and deterministically built PDF (`congruent_cuboids_chromatic_cert.pdf`).
- `MANIFEST.sha256` — Exact sorted SHA-256 inventory of all release files.
- `AUTHORS.md`, `CITATION.cff`, `LICENSE` — Authorship, AI disclosure, citation metadata (including prior release DOI), and MIT license.
