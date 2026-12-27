/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.Model

namespace CuboidChromaticCert

/-- Membership in the FCC-3 lattice `Λ = ⟨(3,3,0), (3,0,3), (0,3,3)⟩`:
    all coordinates divisible by 3 and `(x/3 + y/3 + z/3)` even. -/
def InFCC3 (x y z : Int) : Prop :=
  x % 3 = 0 ∧ y % 3 = 0 ∧ z % 3 = 0 ∧ (x / 3 + y / 3 + z / 3) % 2 = 0

/-- Canonical coset index in `ℤ^3 / Λ ≅ Fin 54` via residues mod 3 plus parity
    (equivalently index-54 FCC-3 lattice `Λ = ⟨(3,3,0), (3,0,3), (0,3,3)⟩`). -/
def fcc3Index (x y z : Int) : Fin 54 :=
  let rx := x % 3
  let ry := y % 3
  let rz := z % 3
  let par := (x / 3 + y / 3 + z / 3) % 2
  ⟨Int.toNat (((rx * 3 + ry) * 3 + rz) * 2 + par), by omega⟩

theorem fcc3_index_eq_iff_in_lattice (x1 y1 z1 x2 y2 z2 : Int) :
    fcc3Index x1 y1 z1 = fcc3Index x2 y2 z2 ↔ InFCC3 (x1 - x2) (y1 - y2) (z1 - z2) := by
  unfold fcc3Index InFCC3
  constructor
  · intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    omega
  · intro ⟨hx, hy, hz, hp⟩
    apply Fin.ext
    dsimp
    have hrx : x1 % 3 = x2 % 3 := by omega
    have hry : y1 % 3 = y2 % 3 := by omega
    have hrz : z1 % 3 = z2 % 3 := by omega
    have hdx : (x1 - x2) / 3 = x1 / 3 - x2 / 3 := by omega
    have hdy : (y1 - y2) / 3 = y1 / 3 - y2 / 3 := by omega
    have hdz : (z1 - z2) / 3 = z1 / 3 - z2 / 3 := by omega
    have hpar : (x1 / 3 + y1 / 3 + z1 / 3) % 2 = (x2 / 3 + y2 / 3 + z2 / 3) % 2 := by omega
    rw [hrx, hry, hrz, hpar]

/-- The 8 corners of the unit cube `{0, 1}^3`. -/
def unitCorner (i : Fin 8) : Int × Int × Int :=
  ((i.val / 4 : Nat), ((i.val / 2) % 2 : Nat), (i.val % 2 : Nat))

/-- Explicit 8-fold 54-coloring of `CC_1([2, 2, 2])`:
    each cuboid rooted at `(x, y, z)` receives the 8 lattice cosets
    `{ (x, y, z) - b  (mod Λ) | b ∈ {0, 1}^3 }`. -/
def fcc3ColorSet (B : Cuboid) (i : Fin 8) : Fin 54 :=
  let (bx, by_, bz) := unitCorner i
  fcc3Index (B.x - bx) (B.y - by_) (B.z - bz)

/-- Every vertex receives 8 pairwise distinct colors out of 54. -/
theorem fcc3_block_distinct (B : Cuboid) (i j : Fin 8) (hij : i ≠ j) :
    fcc3ColorSet B i ≠ fcc3ColorSet B j := by
  unfold fcc3ColorSet unitCorner
  intro heq
  rw [fcc3_index_eq_iff_in_lattice] at heq
  unfold InFCC3 at heq
  have hi := i.isLt; have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  omega

/-- **Theorem (Explicit 8-Fold 54-Coloring of `CC_1([2, 2, 2])`):**
    For EVERY pair of touching `2 × 2 × 2` cuboids, their 8-element color subsets of `Fin 54`
    are completely disjoint. Together with `fcc3_block_distinct`, this formally certifies an
    explicit 8-fold 54-coloring of `CC_1([2, 2, 2])`, from which `chi_f(CC_1([2, 2, 2])) ≤ 54/8 = 27/4`
    follows directly by the b-fold coloring definition of the fractional chromatic number. -/
theorem fcc3_block_independent (c1 c2 : Cuboid)
    (h1 : mode1 2 2 2 c1) (h2 : mode1 2 2 2 c2) (ht : Touch c1 c2)
    (i j : Fin 8) :
    fcc3ColorSet c1 i ≠ fcc3ColorSet c2 j := by
  rcases h1 with ⟨dx1, dy1, dz1⟩
  rcases h2 with ⟨dx2, dy2, dz2⟩
  unfold fcc3ColorSet unitCorner
  intro heq
  rw [fcc3_index_eq_iff_in_lattice] at heq
  unfold InFCC3 at heq
  have hi := i.isLt; have hj := j.isLt
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · rcases tx with h | h <;> omega
  · rcases ty with h | h <;> omega
  · rcases tz with h | h <;> omega

end CuboidChromaticCert
