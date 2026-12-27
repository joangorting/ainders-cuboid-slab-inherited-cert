/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.TwoAdic

namespace CuboidChromaticCert

/-- Unique even-sum unit XY-cell `(ex, ey)` covered by a `[2, 1, c]` or `[1, 2, c]` cuboid. -/
def evenCellXY (B : Cuboid) : Int × Int :=
  if (B.x + B.y) % 2 = 0 then (B.x, B.y)
  else if B.dx = 2 then (B.x + 1, B.y)
  else (B.x, B.y + 1)

/-- Explicit King-graph 8-coloring of `CC_2([2, 1, c])`:
    `u = (ex + ey)/2`, `v = (ex - ey)/2`, `w = ⌊z / c⌋`, color `(u mod 2, v mod 2, w mod 2)`. -/
def kingColor21c (c : Nat) (B : Cuboid) : Fin 8 :=
  let (ex, ey) := evenCellXY B
  let u := (ex + ey) / 2
  let v := (ex - ey) / 2
  packBits3 u v (B.z / (c : Int))

private theorem packBits3_ne_of_xy {x1 y1 z1 x2 y2 z2 : Int}
    (h : x1 % 2 ≠ x2 % 2 ∨ y1 % 2 ≠ y2 % 2) :
    packBits3 x1 y1 z1 ≠ packBits3 x2 y2 z2 := by
  rcases h with hx | hy
  · exact packBits3_ne_of_x hx
  · exact packBits3_ne_of_y hy

/-- **Theorem (Infinite Family `chi_2([2, 1, c]) <= 8`):**
    For ALL `c > 0`, `CC_2([2, 1, c])` is properly 8-colorable via the King-graph even-cell
    coloring, strictly improving the published bound `n_2([2, 1, 2]) + 1 = 9` for all `c >= 2`. -/
theorem chi2_2_1_c_le_8 (c : Nat) (hc : 0 < c) :
    IsProperColoring (mode2 2 1 c) 8 (kingColor21c c) := by
  intro c1 c2 h1 h2 ht
  unfold kingColor21c evenCellXY
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, _⟩ | ⟨⟨hx1, hx2⟩, ty, _⟩ | ⟨_, _, tz⟩
  · -- X-face touch: `(u, v) mod 2` must change
    rcases h1 with ⟨dx1, dy1, _⟩ | ⟨dx1, dy1, _⟩ <;>
    rcases h2 with ⟨dx2, dy2, _⟩ | ⟨dx2, dy2, _⟩ <;>
    (simp only [dx1, dx2, show (1 : Nat) ≠ 2 by decide, ↓reduceIte];
     by_cases hp1 : (c1.x + c1.y) % 2 = 0 <;>
     by_cases hp2 : (c2.x + c2.y) % 2 = 0 <;>
     simp only [hp1, hp2, ↓reduceIte] <;>
     (rcases tx with htx | htx <;> (apply packBits3_ne_of_xy; omega)))
  · -- Y-face touch: `(u, v) mod 2` must change
    rcases h1 with ⟨dx1, dy1, _⟩ | ⟨dx1, dy1, _⟩ <;>
    rcases h2 with ⟨dx2, dy2, _⟩ | ⟨dx2, dy2, _⟩ <;>
    (simp only [dx1, dx2, show (1 : Nat) ≠ 2 by decide, ↓reduceIte];
     by_cases hp1 : (c1.x + c1.y) % 2 = 0 <;>
     by_cases hp2 : (c2.x + c2.y) % 2 = 0 <;>
     simp only [hp1, hp2, ↓reduceIte] <;>
     (rcases ty with hty | hty <;> (apply packBits3_ne_of_xy; omega)))
  · -- Z-face touch: `⌊z / c⌋ mod 2` always flips
    have hz1 : c1.dz = c := by rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have hz2 : c2.dz = c := by rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    apply packBits3_ne_of_z
    rcases tz with h | h
    · rw [← h, hz1]; exact (ediv_self_parity_flip c hc c1.z).symm
    · rw [← h, hz2]; exact ediv_self_parity_flip c hc c2.z

end CuboidChromaticCert
