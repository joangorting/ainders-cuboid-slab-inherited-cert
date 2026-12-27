/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

namespace CuboidChromaticCert

/-- An axis-parallel integer cuboid `[x, x + dx] × [y, y + dy] × [z, z + dz]`. -/
structure Cuboid where
  x : Int
  y : Int
  z : Int
  dx : Nat
  dy : Nat
  dz : Nat
  dx_pos : 0 < dx
  dy_pos : 0 < dy
  dz_pos : 0 < dz

/-- Open-interval overlap along one coordinate axis. -/
def overlap1D (a : Int) (da : Nat) (b : Int) (db : Nat) : Prop :=
  a < b + (db : Int) ∧ b < a + (da : Int)

/-- Boundary face contact along one coordinate axis. -/
def touch1D (a : Int) (da : Nat) (b : Int) (db : Nat) : Prop :=
  a + (da : Int) = b ∨ b + (db : Int) = a

/-- Two cuboids have disjoint interiors. -/
def IntDisjoint (c1 c2 : Cuboid) : Prop :=
  ¬ (overlap1D c1.x c1.dx c2.x c2.dx ∧
     overlap1D c1.y c1.dy c2.y c2.dy ∧
     overlap1D c1.z c1.dz c2.z c2.dz)

/-- Face contact perpendicular to the X, Y, or Z axis (non-degenerate rectangle). -/
def TouchX (c1 c2 : Cuboid) : Prop :=
  touch1D c1.x c1.dx c2.x c2.dx ∧
  overlap1D c1.y c1.dy c2.y c2.dy ∧
  overlap1D c1.z c1.dz c2.z c2.dz

def TouchY (c1 c2 : Cuboid) : Prop :=
  overlap1D c1.x c1.dx c2.x c2.dx ∧
  touch1D c1.y c1.dy c2.y c2.dy ∧
  overlap1D c1.z c1.dz c2.z c2.dz

def TouchZ (c1 c2 : Cuboid) : Prop :=
  overlap1D c1.x c1.dx c2.x c2.dx ∧
  overlap1D c1.y c1.dy c2.y c2.dy ∧
  touch1D c1.z c1.dz c2.z c2.dz

/-- Two cuboids touch iff their intersection is a non-degenerate axis-parallel rectangle. -/
def Touch (c1 c2 : Cuboid) : Prop :=
  TouchX c1 c2 ∨ TouchY c1 c2 ∨ TouchZ c1 c2

/-- Rotational freedom modes `CC_1`, `CC_2`, `CC_3` of Eilers--Johansen--Rasmussen--Thomassen. -/
def mode1 (a b c : Nat) (B : Cuboid) : Prop :=
  B.dx = a ∧ B.dy = b ∧ B.dz = c

def mode2 (a b c : Nat) (B : Cuboid) : Prop :=
  (B.dx = a ∧ B.dy = b ∧ B.dz = c) ∨
  (B.dx = b ∧ B.dy = a ∧ B.dz = c)

def mode3 (a b c : Nat) (B : Cuboid) : Prop :=
  mode2 a b c B ∨ mode2 a c b B ∨ mode2 b c a B

/-- A proper `k`-coloring of a family `P` of cuboids under the face-touching relation. -/
def IsProperColoring (P : Cuboid → Prop) (k : Nat) (col : Cuboid → Fin k) : Prop :=
  ∀ c1 c2, P c1 → P c2 → Touch c1 c2 → col c1 ≠ col c2

theorem overlap1D_symm {a : Int} {da : Nat} {b : Int} {db : Nat} :
    overlap1D a da b db → overlap1D b db a da := by
  intro ⟨h1, h2⟩
  exact ⟨h2, h1⟩

theorem touch1D_symm {a : Int} {da : Nat} {b : Int} {db : Nat} :
    touch1D a da b db → touch1D b db a da := by
  intro h
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem touch_symm {c1 c2 : Cuboid} : Touch c1 c2 → Touch c2 c1 := by
  intro h
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact Or.inl ⟨touch1D_symm hx, overlap1D_symm hy, overlap1D_symm hz⟩
  · exact Or.inr (Or.inl ⟨overlap1D_symm hx, touch1D_symm hy, overlap1D_symm hz⟩)
  · exact Or.inr (Or.inr ⟨overlap1D_symm hx, overlap1D_symm hy, touch1D_symm hz⟩)

theorem touch_irrefl (c : Cuboid) : ¬ Touch c c := by
  intro h
  have hdx : 0 < c.dx := c.dx_pos
  have hdy : 0 < c.dy := c.dy_pos
  have hdz : 0 < c.dz := c.dz_pos
  rcases h with ⟨hx, _, _⟩ | ⟨_, hy, _⟩ | ⟨_, _, hz⟩
  · rcases hx with h1 | h1 <;> omega
  · rcases hy with h1 | h1 <;> omega
  · rcases hz with h1 | h1 <;> omega

theorem touch_implies_intDisjoint {c1 c2 : Cuboid} : Touch c1 c2 → IntDisjoint c1 c2 := by
  intro ht ⟨hx, hy, hz⟩
  rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
  · rcases hx with ⟨h1, h2⟩
    rcases tx with h3 | h3 <;> omega
  · rcases hy with ⟨h1, h2⟩
    rcases ty with h3 | h3 <;> omega
  · rcases hz with ⟨h1, h2⟩
    rcases tz with h3 | h3 <;> omega

theorem mode1_implies_mode2 {a b c : Nat} {B : Cuboid} : mode1 a b c B → mode2 a b c B :=
  fun h => Or.inl h

theorem mode2_implies_mode3 {a b c : Nat} {B : Cuboid} : mode2 a b c B → mode3 a b c B :=
  fun h => Or.inl h

theorem proper_coloring_subfamily {P Q : Cuboid → Prop} {k : Nat} {col : Cuboid → Fin k}
    (hsub : ∀ B, P B → Q B) (hcol : IsProperColoring Q k col) :
    IsProperColoring P k col := by
  intro c1 c2 h1 h2 ht
  exact hcol c1 c2 (hsub c1 h1) (hsub c2 h2) ht

end CuboidChromaticCert
