/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.Model

namespace CuboidChromaticCert

/-! ### Universal Slab-Planarity Bounds for Finite Interior-Disjoint Configurations

Partitioning any finite pairwise interior-disjoint cuboid configuration of fixed height `c > 0`
into horizontal slabs indexed by `j = ⌊z / c⌋`:
  1. Every cuboid in slab `j` strictly contains the horizontal plane `z = (j + 1) * c - 1/2`
     (represented in exact integers as `2 * z < 2 * (j + 1) * c - 1 < 2 * (z + c)`).
  2. Any two interior-disjoint cuboids in the same slab `j` overlap strictly along `Z`,
     hence cannot touch along `Z`, have interior-disjoint 2D `(x, y)`-projections, and touch in 3D
     if and only if their 2D `(x, y)`-projections share a positive-length side.
  3. Any two cuboids in distinct slabs `j1 ≠ j2` of the same parity (`j1 % 2 = j2 % 2`) satisfy
     `|j1 - j2| ≥ 2` and therefore have a strict vertical gap of at least `1`, so they cannot touch.

Parameterized explicitly on the Four Color Theorem for finite interior-disjoint axis-parallel
rectangle side-contact graphs (`PlanarRect4Colorable`), this yields universal finite-configuration
bounds for EVERY positive dimension triple `(a, b, c)`:
  - `χ_2([a, b, c]) ≤ 8` (halving the global bound `16 → 8`),
  - `χ_3([a, b, c]) ≤ 24` (halving the global bound `48 → 24`),
  - `χ_3([a, b, c]) ≤ 16` whenever `|{a, b, c}| ≤ 2` (improving `24 → 16`).

Contrast: unlike our 4CT-free explicit inherited colorings in `TwoAdic.lean`, `InfiniteFamily.lean`,
and `InheritedClassification.lean` (which apply to the infinite inherited graph `CC_•_bar` where
overlapping cuboids coexist), slab-planarity depends critically on pairwise interior disjointness.
-/

/-- A 2D axis-parallel integer rectangle `[x, x + dx] × [y, y + dy]`. -/
structure Rect2D where
  x : Int
  y : Int
  dx : Nat
  dy : Nat
  dx_pos : 0 < dx
  dy_pos : 0 < dy

/-- Orthogonal projection of a 3D cuboid onto the horizontal `(x, y)`-plane. -/
def Cuboid.projXY (B : Cuboid) : Rect2D where
  x := B.x
  y := B.y
  dx := B.dx
  dy := B.dy
  dx_pos := B.dx_pos
  dy_pos := B.dy_pos

/-- Two 2D rectangles have disjoint interiors. -/
def IntDisjoint2D (r1 r2 : Rect2D) : Prop :=
  ¬ (overlap1D r1.x r1.dx r2.x r2.dx ∧ overlap1D r1.y r1.dy r2.y r2.dy)

/-- Two 2D rectangles share a positive-length horizontal or vertical boundary segment. -/
def SideContact2D (r1 r2 : Rect2D) : Prop :=
  (touch1D r1.x r1.dx r2.x r2.dx ∧ overlap1D r1.y r1.dy r2.y r2.dy) ∨
  (overlap1D r1.x r1.dx r2.x r2.dx ∧ touch1D r1.y r1.dy r2.y r2.dy)

/-- A finite pairwise interior-disjoint cuboid configuration belonging to family `P`. -/
def IsFiniteConfig (P : Cuboid → Prop) (L : List Cuboid) : Prop :=
  (∀ B ∈ L, P B) ∧
  (∀ B1 ∈ L, ∀ B2 ∈ L, B1 ≠ B2 → IntDisjoint B1 B2)

/-- A proper `k`-coloring of a finite cuboid configuration `L` under 3D face contact. -/
def IsConfigColoring (L : List Cuboid) (k : Nat) (col : Cuboid → Fin k) : Prop :=
  ∀ B1 ∈ L, ∀ B2 ∈ L, Touch B1 B2 → col B1 ≠ col B2

/-- Explicit external hypothesis bundling BOTH (i) planarity of side-contact graphs of finite
    pairwise interior-disjoint integer axis-parallel rectangles (`SideContact2D` requires a
    shared positive-length open boundary segment, excluding corner-only contacts; each such
    segment has one interior-disjoint rectangle on each side so no third rectangle can use it,
    and joining rectangle centers across shared open segments gives a planar drawing) AND
    (ii) the Four Color Theorem. Neither planarity nor 4CT is kernel-checked; integer
    rectangles (`Rect2D`) suffice because all cuboid coordinates in `Cuboid` are integral. -/
def PlanarRect4Colorable : Prop :=
  ∀ (Rs : List Rect2D),
    (∀ r1 ∈ Rs, ∀ r2 ∈ Rs, r1 ≠ r2 → IntDisjoint2D r1 r2) →
    ∃ col : Rect2D → Fin 4,
      ∀ r1 ∈ Rs, ∀ r2 ∈ Rs, SideContact2D r1 r2 → col r1 ≠ col r2

private theorem slab_bounds (c : Nat) (hc : 0 < c) (z : Int) :
    (c : Int) * (z / (c : Int)) ≤ z ∧ z < (c : Int) * (z / (c : Int)) + (c : Int) := by
  have hcI : (0 : Int) < (c : Int) := by omega
  have hdiv := Int.mul_ediv_add_emod z (c : Int)
  have hr0 : 0 ≤ z % (c : Int) := Int.emod_nonneg z (by omega)
  have hr1 : z % (c : Int) < (c : Int) := Int.emod_lt_of_pos z hcI
  omega

/-- **Lemma 1 (Common Horizontal Midplane):**
    Every cuboid of height `c > 0` in slab `j = ⌊z / c⌋` strictly contains the horizontal plane
    `z_plane = (j + 1) * c - 1/2`, i.e., `2 * z < 2 * (j + 1) * c - 1 < 2 * (z + c)`. -/
theorem slab_contains_midplane (c : Nat) (hc : 0 < c) (B : Cuboid) (hdz : B.dz = c) :
    2 * B.z < 2 * (B.z / (c : Int) + 1) * (c : Int) - 1 ∧
    2 * (B.z / (c : Int) + 1) * (c : Int) - 1 < 2 * (B.z + (B.dz : Int)) := by
  have ⟨hlo, hhi⟩ := slab_bounds c hc B.z
  have hmul : 2 * (B.z / (c : Int) + 1) * (c : Int) = 2 * ((c : Int) * (B.z / (c : Int))) + 2 * (c : Int) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc, Int.mul_comm (B.z / (c : Int)) (c : Int)]
  rw [hdz, hmul]
  omega

private theorem same_slab_overlapZ (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hs : B1.z / (c : Int) = B2.z / (c : Int)) :
    overlap1D B1.z B1.dz B2.z B2.dz := by
  have h1 := slab_contains_midplane c hc B1 hdz1
  have h2 := slab_contains_midplane c hc B2 hdz2
  rw [hs] at h1
  unfold overlap1D
  omega

/-- **Lemma 2a (Same-Slab Disjoint Projections):**
    Two interior-disjoint cuboids of height `c > 0` in the same slab `⌊z / c⌋` have
    interior-disjoint 2D `(x, y)`-projections. -/
theorem same_slab_projXY_intDisjoint (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hs : B1.z / (c : Int) = B2.z / (c : Int))
    (hdisj : IntDisjoint B1 B2) :
    IntDisjoint2D B1.projXY B2.projXY := by
  intro ⟨hox, hoy⟩
  exact hdisj ⟨hox, hoy, same_slab_overlapZ c hc hdz1 hdz2 hs⟩

/-- **Lemma 2b (Same-Slab No Vertical Contact):**
    Two cuboids of height `c > 0` in the same slab `⌊z / c⌋` cannot touch along the `Z`-axis. -/
theorem same_slab_not_touchZ (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hs : B1.z / (c : Int) = B2.z / (c : Int)) :
    ¬ TouchZ B1 B2 := by
  intro ⟨_, _, tz⟩
  have ⟨hoz1, hoz2⟩ := same_slab_overlapZ c hc hdz1 hdz2 hs
  rcases tz with h | h <;> omega

/-- **Lemma 2c (Same-Slab 3D Contact iff 2D Side Contact):**
    Two cuboids of height `c > 0` in the same slab `⌊z / c⌋` touch in 3D if and only if their
    2D `(x, y)`-projections share a positive-length side. -/
theorem same_slab_touch_iff_sideContact2D (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hs : B1.z / (c : Int) = B2.z / (c : Int)) :
    Touch B1 B2 ↔ SideContact2D B1.projXY B2.projXY := by
  have hoz := same_slab_overlapZ c hc hdz1 hdz2 hs
  have hntz := same_slab_not_touchZ c hc hdz1 hdz2 hs
  constructor
  · intro ht
    rcases ht with ⟨tx, oy, _⟩ | ⟨ox, ty, _⟩ | htz
    · exact Or.inl ⟨tx, oy⟩
    · exact Or.inr ⟨ox, ty⟩
    · exact False.elim (hntz htz)
  · intro hsc
    rcases hsc with ⟨tx, oy⟩ | ⟨ox, ty⟩
    · exact Or.inl ⟨tx, oy, hoz⟩
    · exact Or.inr (Or.inl ⟨ox, ty, hoz⟩)

/-- **Lemma 3a (Strict Vertical Gap Between Distinct Same-Parity Slabs):**
    Two cuboids of height `c > 0` in distinct slabs of the same parity (`j1 ≠ j2`, `j1 % 2 = j2 % 2`)
    have a strict vertical separation of at least `1`. -/
theorem same_parity_distinct_slabs_gap (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hne : B1.z / (c : Int) ≠ B2.z / (c : Int))
    (hpar : (B1.z / (c : Int)) % 2 = (B2.z / (c : Int)) % 2) :
    B1.z + (B1.dz : Int) + 1 ≤ B2.z ∨ B2.z + (B2.dz : Int) + 1 ≤ B1.z := by
  have ⟨hlo1, hhi1⟩ := slab_bounds c hc B1.z
  have ⟨hlo2, hhi2⟩ := slab_bounds c hc B2.z
  have hc0 : (0 : Int) ≤ (c : Int) := by omega
  have hsep : B1.z / (c : Int) + 2 ≤ B2.z / (c : Int) ∨ B2.z / (c : Int) + 2 ≤ B1.z / (c : Int) := by
    omega
  rcases hsep with h12 | h21
  · left
    have hm : (c : Int) * (B1.z / (c : Int) + 2) ≤ (c : Int) * (B2.z / (c : Int)) :=
      Int.mul_le_mul_of_nonneg_left h12 hc0
    rw [Int.mul_add] at hm
    rw [hdz1]
    omega
  · right
    have hm : (c : Int) * (B2.z / (c : Int) + 2) ≤ (c : Int) * (B1.z / (c : Int)) :=
      Int.mul_le_mul_of_nonneg_left h21 hc0
    rw [Int.mul_add] at hm
    rw [hdz2]
    omega

/-- **Lemma 3b (No Contact Between Distinct Same-Parity Slabs):**
    Two cuboids of height `c > 0` in distinct slabs of the same parity cannot touch in 3D. -/
theorem same_parity_distinct_slabs_no_touch (c : Nat) (hc : 0 < c) {B1 B2 : Cuboid}
    (hdz1 : B1.dz = c) (hdz2 : B2.dz = c)
    (hne : B1.z / (c : Int) ≠ B2.z / (c : Int))
    (hpar : (B1.z / (c : Int)) % 2 = (B2.z / (c : Int)) % 2) :
    ¬ Touch B1 B2 := by
  intro ht
  have hgap := same_parity_distinct_slabs_gap c hc hdz1 hdz2 hne hpar
  rcases ht with ⟨_, _, ⟨hz1, hz2⟩⟩ | ⟨_, _, ⟨hz1, hz2⟩⟩ | ⟨_, _, tz⟩
  · rcases hgap with g | g <;> omega
  · rcases hgap with g | g <;> omega
  · rcases tz with h | h <;> rcases hgap with g | g <;> omega

private theorem four_color_slabs (h4ct : PlanarRect4Colorable) (c : Nat) (hc : 0 < c) (p : Int)
    (L : List Cuboid)
    (hdz : ∀ B ∈ L, B.dz = c)
    (hdisj : ∀ B1 ∈ L, ∀ B2 ∈ L, B1 ≠ B2 → IntDisjoint B1 B2) :
    ∀ (js : List Int), (∀ j ∈ js, j % 2 = p) →
      ∃ col : Cuboid → Fin 4,
        ∀ B1 ∈ L, ∀ B2 ∈ L,
          B1.z / (c : Int) ∈ js → B2.z / (c : Int) ∈ js →
          Touch B1 B2 → col B1 ≠ col B2 := by
  intro js
  induction js with
  | nil =>
    intro _
    exact ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ _ h1 => False.elim (List.not_mem_nil h1)⟩
  | cons j rest ih =>
    intro hpar
    have hpar_j : j % 2 = p := hpar j (List.mem_cons_self ..)
    have hpar_rest : ∀ j' ∈ rest, j' % 2 = p :=
      fun j' hj' => hpar j' (List.mem_cons_of_mem j hj')
    rcases ih hpar_rest with ⟨col_rest, hcol_rest⟩
    let slab : List Cuboid := L.filter (fun B => decide (B.z / (c : Int) = j))
    let Rs : List Rect2D := slab.map Cuboid.projXY
    have hRs_disj : ∀ r1 ∈ Rs, ∀ r2 ∈ Rs, r1 ≠ r2 → IntDisjoint2D r1 r2 := by
      intro r1 hr1 r2 hr2 hne
      rcases List.mem_map.mp hr1 with ⟨B1, hB1s, rfl⟩
      rcases List.mem_map.mp hr2 with ⟨B2, hB2s, rfl⟩
      have hB1 : B1 ∈ L ∧ B1.z / (c : Int) = j := by
        simpa [slab] using hB1s
      have hB2 : B2 ∈ L ∧ B2.z / (c : Int) = j := by
        simpa [slab] using hB2s
      have hBne : B1 ≠ B2 := fun heq => hne (congrArg Cuboid.projXY heq)
      exact same_slab_projXY_intDisjoint c hc (hdz B1 hB1.1) (hdz B2 hB2.1)
        (hB1.2.trans hB2.2.symm) (hdisj B1 hB1.1 B2 hB2.1 hBne)
    rcases h4ct Rs hRs_disj with ⟨col_j, hcol_j⟩
    refine ⟨fun B => if B.z / (c : Int) = j then col_j B.projXY else col_rest B, ?_⟩
    intro B1 hB1 B2 hB2 hm1 hm2 ht
    by_cases hj1 : B1.z / (c : Int) = j
    · by_cases hj2 : B2.z / (c : Int) = j
      · simp only [hj1, hj2, ↓reduceIte]
        have hB1s : B1 ∈ slab := by simp [slab, hB1, hj1]
        have hB2s : B2 ∈ slab := by simp [slab, hB2, hj2]
        have hsc : SideContact2D B1.projXY B2.projXY :=
          (same_slab_touch_iff_sideContact2D c hc (hdz B1 hB1) (hdz B2 hB2) (hj1.trans hj2.symm)).mp ht
        exact hcol_j B1.projXY (List.mem_map.mpr ⟨B1, hB1s, rfl⟩)
          B2.projXY (List.mem_map.mpr ⟨B2, hB2s, rfl⟩) hsc
      · have h2par : (B2.z / (c : Int)) % 2 = p := hpar (B2.z / (c : Int)) hm2
        have hp_eq : (B1.z / (c : Int)) % 2 = (B2.z / (c : Int)) % 2 := by
          rw [hj1, hpar_j, h2par]
        have hne_s : B1.z / (c : Int) ≠ B2.z / (c : Int) := by rw [hj1]; exact Ne.symm hj2
        exact False.elim (same_parity_distinct_slabs_no_touch c hc (hdz B1 hB1) (hdz B2 hB2) hne_s hp_eq ht)
    · by_cases hj2 : B2.z / (c : Int) = j
      · have h1par : (B1.z / (c : Int)) % 2 = p := hpar (B1.z / (c : Int)) hm1
        have hp_eq : (B1.z / (c : Int)) % 2 = (B2.z / (c : Int)) % 2 := by
          rw [hj2, hpar_j, h1par]
        have hne_s : B1.z / (c : Int) ≠ B2.z / (c : Int) := by rw [hj2]; exact hj1
        exact False.elim (same_parity_distinct_slabs_no_touch c hc (hdz B1 hB1) (hdz B2 hB2) hne_s hp_eq ht)
      · simp only [hj1, hj2, ↓reduceIte]
        have hr1 : B1.z / (c : Int) ∈ rest := by
          rcases List.mem_cons.mp hm1 with heq | hr
          · exact False.elim (hj1 heq)
          · exact hr
        have hr2 : B2.z / (c : Int) ∈ rest := by
          rcases List.mem_cons.mp hm2 with heq | hr
          · exact False.elim (hj2 heq)
          · exact hr
        exact hcol_rest B1 hB1 B2 hB2 hr1 hr2 ht

/-- **Theorem (Fixed-Height Universal 8-Colorability under 4CT):**
    Assuming `PlanarRect4Colorable`, ANY finite pairwise interior-disjoint configuration of
    (not necessarily congruent) cuboids all having the same vertical height `c > 0` admits
    a proper 8-coloring. -/
theorem fixed_height_finite_config_le_8 (h4ct : PlanarRect4Colorable)
    (c : Nat) (hc : 0 < c) (L : List Cuboid)
    (hcfg : IsFiniteConfig (fun B => B.dz = c) L) :
    ∃ col : Cuboid → Fin 8, IsConfigColoring L 8 col := by
  rcases hcfg with ⟨hdz, hdisj⟩
  let js0 : List Int := (L.filter (fun B => decide ((B.z / (c : Int)) % 2 = 0))).map (fun B => B.z / (c : Int))
  let js1 : List Int := (L.filter (fun B => decide ((B.z / (c : Int)) % 2 = 1))).map (fun B => B.z / (c : Int))
  have hpar0 : ∀ j ∈ js0, j % 2 = 0 := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨B, hBf, rfl⟩
    have hB : B ∈ L ∧ (B.z / (c : Int)) % 2 = 0 := by simpa using hBf
    exact hB.2
  have hpar1 : ∀ j ∈ js1, j % 2 = 1 := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨B, hBf, rfl⟩
    have hB : B ∈ L ∧ (B.z / (c : Int)) % 2 = 1 := by simpa using hBf
    exact hB.2
  rcases four_color_slabs h4ct c hc 0 L hdz hdisj js0 hpar0 with ⟨col0, hcol0⟩
  rcases four_color_slabs h4ct c hc 1 L hdz hdisj js1 hpar1 with ⟨col1, hcol1⟩
  refine ⟨fun B => if (B.z / (c : Int)) % 2 = 0 then ⟨(col0 B).val, by omega⟩
                   else ⟨4 + (col1 B).val, by omega⟩, ?_⟩
  intro B1 hB1 B2 hB2 ht
  by_cases hp1 : (B1.z / (c : Int)) % 2 = 0
  · by_cases hp2 : (B2.z / (c : Int)) % 2 = 0
    · simp only [hp1, hp2, ↓reduceIte]
      intro heq
      have hval : (col0 B1).val = (col0 B2).val := by simpa using congrArg Fin.val heq
      have hm1 : B1.z / (c : Int) ∈ js0 :=
        List.mem_map.mpr ⟨B1, by simp [hB1, hp1], rfl⟩
      have hm2 : B2.z / (c : Int) ∈ js0 :=
        List.mem_map.mpr ⟨B2, by simp [hB2, hp2], rfl⟩
      exact hcol0 B1 hB1 B2 hB2 hm1 hm2 ht (Fin.ext hval)
    · simp only [hp1, hp2, ↓reduceIte]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  · by_cases hp2 : (B2.z / (c : Int)) % 2 = 0
    · simp only [hp1, hp2, ↓reduceIte]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · simp only [hp1, hp2, ↓reduceIte]
      have hp1' : (B1.z / (c : Int)) % 2 = 1 := by omega
      have hp2' : (B2.z / (c : Int)) % 2 = 1 := by omega
      intro heq
      have hval : 4 + (col1 B1).val = 4 + (col1 B2).val := by simpa using congrArg Fin.val heq
      have hm1 : B1.z / (c : Int) ∈ js1 :=
        List.mem_map.mpr ⟨B1, by simp [hB1, hp1'], rfl⟩
      have hm2 : B2.z / (c : Int) ∈ js1 :=
        List.mem_map.mpr ⟨B2, by simp [hB2, hp2'], rfl⟩
      exact hcol1 B1 hB1 B2 hB2 hm1 hm2 ht (Fin.ext (Nat.add_left_cancel hval))

/-- **Universal Theorem (`χ_2([a, b, c]) ≤ 8` for ALL `(a, b, c)` under 4CT):**
    Halves Eilers et al.'s global upper bound of Theorem 4.3(d) (`16 → 8`), holding for all `(a, b, c)`. -/
theorem slab_planarity_chi2_le_8 (h4ct : PlanarRect4Colorable)
    (a b c : Nat) (hc : 0 < c) (L : List Cuboid)
    (hcfg : IsFiniteConfig (mode2 a b c) L) :
    ∃ col : Cuboid → Fin 8, IsConfigColoring L 8 col := by
  apply fixed_height_finite_config_le_8 h4ct c hc L
  refine ⟨?_, hcfg.2⟩
  intro B hB
  rcases hcfg.1 B hB with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h

private theorem two_heights_finite_config_le_16 (h4ct : PlanarRect4Colorable)
    (h1 h2 : Nat) (hh1 : 0 < h1) (hh2 : 0 < h2) (L : List Cuboid)
    (hcfg : IsFiniteConfig (fun B => B.dz = h1 ∨ B.dz = h2) L) :
    ∃ col : Cuboid → Fin 16, IsConfigColoring L 16 col := by
  rcases hcfg with ⟨hdz, hdisj⟩
  let L1 := L.filter (fun B => decide (B.dz = h1))
  let L2 := L.filter (fun B => decide (B.dz ≠ h1))
  have hcfg1 : IsFiniteConfig (fun B => B.dz = h1) L1 := by
    refine ⟨?_, ?_⟩
    · intro B hB; have h : B ∈ L ∧ B.dz = h1 := by simpa [L1] using hB
      exact h.2
    · intro B1 hB1 B2 hB2 hne
      have h1' : B1 ∈ L ∧ B1.dz = h1 := by simpa [L1] using hB1
      have h2' : B2 ∈ L ∧ B2.dz = h1 := by simpa [L1] using hB2
      exact hdisj B1 h1'.1 B2 h2'.1 hne
  have hcfg2 : IsFiniteConfig (fun B => B.dz = h2) L2 := by
    refine ⟨?_, ?_⟩
    · intro B hB
      have h : B ∈ L ∧ B.dz ≠ h1 := by simpa [L2] using hB
      rcases hdz B h.1 with heq | heq
      · exact False.elim (h.2 heq)
      · exact heq
    · intro B1 hB1 B2 hB2 hne
      have h1' : B1 ∈ L ∧ B1.dz ≠ h1 := by simpa [L2] using hB1
      have h2' : B2 ∈ L ∧ B2.dz ≠ h1 := by simpa [L2] using hB2
      exact hdisj B1 h1'.1 B2 h2'.1 hne
  rcases fixed_height_finite_config_le_8 h4ct h1 hh1 L1 hcfg1 with ⟨col1, hcol1⟩
  rcases fixed_height_finite_config_le_8 h4ct h2 hh2 L2 hcfg2 with ⟨col2, hcol2⟩
  refine ⟨fun B => if B.dz = h1 then ⟨(col1 B).val, by omega⟩
                   else ⟨8 + (col2 B).val, by omega⟩, ?_⟩
  intro B1 hB1 B2 hB2 ht
  by_cases hz1 : B1.dz = h1
  · by_cases hz2 : B2.dz = h1
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq
      have hval : (col1 B1).val = (col1 B2).val := by simpa using congrArg Fin.val heq
      exact hcol1 B1 (by simp [L1, hB1, hz1]) B2 (by simp [L1, hB2, hz2]) ht (Fin.ext hval)
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · by_cases hz2 : B2.dz = h1
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq
      have hval : 8 + (col2 B1).val = 8 + (col2 B2).val := by simpa using congrArg Fin.val heq
      exact hcol2 B1 (by simp [L2, hB1, hz1]) B2 (by simp [L2, hB2, hz2]) ht (Fin.ext (Nat.add_left_cancel hval))

/-- **Universal Theorem (`χ_3([a, b, c]) ≤ 24` for ALL `(a, b, c)` under 4CT):**
    Halves Eilers et al.'s global upper bound of the Abstract & Proposition 5.2(f) (`48 → 24`),
    holding for all `(a, b, c)` by partitioning into at most three vertical height classes. -/
theorem slab_planarity_chi3_le_24 (h4ct : PlanarRect4Colorable)
    (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (L : List Cuboid)
    (hcfg : IsFiniteConfig (mode3 a b c) L) :
    ∃ col : Cuboid → Fin 24, IsConfigColoring L 24 col := by
  rcases hcfg with ⟨hm3, hdisj⟩
  have hdz3 : ∀ B ∈ L, B.dz = c ∨ B.dz = b ∨ B.dz = a := by
    intro B hB
    rcases hm3 B hB with (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr h)
  let Lc := L.filter (fun B => decide (B.dz = c))
  let Lba := L.filter (fun B => decide (B.dz ≠ c))
  have hcfg_c : IsFiniteConfig (fun B => B.dz = c) Lc := by
    refine ⟨?_, ?_⟩
    · intro B hB; have h : B ∈ L ∧ B.dz = c := by simpa [Lc] using hB
      exact h.2
    · intro B1 hB1 B2 hB2 hne
      have h1' : B1 ∈ L ∧ B1.dz = c := by simpa [Lc] using hB1
      have h2' : B2 ∈ L ∧ B2.dz = c := by simpa [Lc] using hB2
      exact hdisj B1 h1'.1 B2 h2'.1 hne
  have hcfg_ba : IsFiniteConfig (fun B => B.dz = b ∨ B.dz = a) Lba := by
    refine ⟨?_, ?_⟩
    · intro B hB
      have h : B ∈ L ∧ B.dz ≠ c := by simpa [Lba] using hB
      rcases hdz3 B h.1 with hc_eq | hba
      · exact False.elim (h.2 hc_eq)
      · exact hba
    · intro B1 hB1 B2 hB2 hne
      have h1' : B1 ∈ L ∧ B1.dz ≠ c := by simpa [Lba] using hB1
      have h2' : B2 ∈ L ∧ B2.dz ≠ c := by simpa [Lba] using hB2
      exact hdisj B1 h1'.1 B2 h2'.1 hne
  rcases fixed_height_finite_config_le_8 h4ct c hc Lc hcfg_c with ⟨col_c, hcol_c⟩
  rcases two_heights_finite_config_le_16 h4ct b a hb ha Lba hcfg_ba with ⟨col_ba, hcol_ba⟩
  refine ⟨fun B => if B.dz = c then ⟨(col_c B).val, by omega⟩
                   else ⟨8 + (col_ba B).val, by omega⟩, ?_⟩
  intro B1 hB1 B2 hB2 ht
  by_cases hz1 : B1.dz = c
  · by_cases hz2 : B2.dz = c
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq
      have hval : (col_c B1).val = (col_c B2).val := by simpa using congrArg Fin.val heq
      exact hcol_c B1 (by simp [Lc, hB1, hz1]) B2 (by simp [Lc, hB2, hz2]) ht (Fin.ext hval)
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · by_cases hz2 : B2.dz = c
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
    · simp only [hz1, hz2, ↓reduceIte]
      intro heq
      have hval : 8 + (col_ba B1).val = 8 + (col_ba B2).val := by simpa using congrArg Fin.val heq
      exact hcol_ba B1 (by simp [Lba, hB1, hz1]) B2 (by simp [Lba, hB2, hz2]) ht (Fin.ext (Nat.add_left_cancel hval))

/-- **Universal Theorem (`χ_3([a, b, c]) ≤ 16` whenever `|{a, b, c}| ≤ 2` under 4CT):**
    Improves Eilers et al.'s global bound of Proposition 5.2(e) (`24 → 16`) for all triples with
    at most two distinct side lengths (`a = b ∨ a = c ∨ b = c`). -/
theorem slab_planarity_chi3_two_distinct_le_16 (h4ct : PlanarRect4Colorable)
    (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h2 : a = b ∨ a = c ∨ b = c) (L : List Cuboid)
    (hcfg : IsFiniteConfig (mode3 a b c) L) :
    ∃ col : Cuboid → Fin 16, IsConfigColoring L 16 col := by
  rcases hcfg with ⟨hm3, hdisj⟩
  have hdz3 : ∀ B ∈ L, B.dz = c ∨ B.dz = b ∨ B.dz = a := by
    intro B hB
    rcases hm3 B hB with (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr h)
  rcases h2 with hab | hac | hbc
  · apply two_heights_finite_config_le_16 h4ct c a hc ha L
    refine ⟨?_, hdisj⟩
    intro B hB
    rcases hdz3 B hB with h | h | h
    · exact Or.inl h
    · exact Or.inr (hab ▸ h)
    · exact Or.inr h
  · apply two_heights_finite_config_le_16 h4ct c b hc hb L
    refine ⟨?_, hdisj⟩
    intro B hB
    rcases hdz3 B hB with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (hac ▸ h)
  · apply two_heights_finite_config_le_16 h4ct c a hc ha L
    refine ⟨?_, hdisj⟩
    intro B hB
    rcases hdz3 B hB with h | h | h
    · exact Or.inl h
    · exact Or.inl (hbc ▸ h)
    · exact Or.inr h

end CuboidChromaticCert
