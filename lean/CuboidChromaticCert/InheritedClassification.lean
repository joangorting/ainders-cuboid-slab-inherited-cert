/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.TwoAdic

namespace CuboidChromaticCert

/-- Exact coordinate rescaling map `q * a + r ↦ q * a' + r` (Euclidean division, `0 ≤ r < a`). -/
def rescaleCoord (a a' : Nat) (x : Int) : Int :=
  (x / (a : Int)) * (a' : Int) + (x % (a : Int))

/-- Rescale a cuboid from `[a, b, c]` to `[a', b', c']`. -/
def rescaleCuboid (a b c a' b' c' : Nat) (ha' : 0 < a') (hb' : 0 < b') (hc' : 0 < c')
    (B : Cuboid) : Cuboid where
  x := rescaleCoord a a' B.x
  y := rescaleCoord b b' B.y
  z := rescaleCoord c c' B.z
  dx := a'
  dy := b'
  dz := c'
  dx_pos := ha'
  dy_pos := hb'
  dz_pos := hc'

private theorem ediv_add_self (a : Nat) (ha : 0 < a) (x : Int) :
    (x + (a : Int)) / (a : Int) = x / (a : Int) + 1 := by
  have h1 : x + (a : Int) = x + 1 * (a : Int) := by omega
  rw [h1, Int.add_mul_ediv_right x 1 (by omega)]

private theorem emod_add_self (a : Nat) (ha : 0 < a) (x : Int) :
    (x + (a : Int)) % (a : Int) = x % (a : Int) := by
  have h1 := Int.mul_ediv_add_emod x (a : Int)
  have h2 := Int.mul_ediv_add_emod (x + (a : Int)) (a : Int)
  have h3 := ediv_add_self a ha x
  rw [h3, Int.mul_add, Int.mul_one] at h2
  omega

theorem rescale_coord_add (a a' : Nat) (ha : 0 < a) (x : Int) :
    rescaleCoord a a' (x + (a : Int)) = rescaleCoord a a' x + (a' : Int) := by
  unfold rescaleCoord
  rw [ediv_add_self a ha x, emod_add_self a ha x]
  have hmul : (x / (a : Int) + 1) * (a' : Int) = (x / (a : Int)) * (a' : Int) + (a' : Int) := by
    rw [Int.add_mul, Int.one_mul]
  omega

theorem rescale_coord_injective (a a' : Nat) (ha : 0 < a) (hle : a ≤ a') {x1 x2 : Int}
    (heq : rescaleCoord a a' x1 = rescaleCoord a a' x2) : x1 = x2 := by
  unfold rescaleCoord at heq
  have haI : (0 : Int) < (a : Int) := by omega
  have hr1 : 0 ≤ x1 % (a : Int) ∧ x1 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x1 (by omega), Int.emod_lt_of_pos x1 haI⟩
  have hr2 : 0 ≤ x2 % (a : Int) ∧ x2 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x2 (by omega), Int.emod_lt_of_pos x2 haI⟩
  have hq : x1 / (a : Int) = x2 / (a : Int) := by
    by_cases hlt1 : x1 / (a : Int) + 1 ≤ x2 / (a : Int)
    · have hm : (x1 / (a : Int) + 1) * (a' : Int) ≤ (x2 / (a : Int)) * (a' : Int) :=
        Int.mul_le_mul_of_nonneg_right hlt1 (by omega)
      rw [Int.add_mul, Int.one_mul] at hm
      omega
    · by_cases hlt2 : x2 / (a : Int) + 1 ≤ x1 / (a : Int)
      · have hm : (x2 / (a : Int) + 1) * (a' : Int) ≤ (x1 / (a : Int)) * (a' : Int) :=
          Int.mul_le_mul_of_nonneg_right hlt2 (by omega)
        rw [Int.add_mul, Int.one_mul] at hm
        omega
      · omega
  have hr : x1 % (a : Int) = x2 % (a : Int) := by rw [hq] at heq; omega
  have h1 := Int.mul_ediv_add_emod x1 (a : Int)
  have h2 := Int.mul_ediv_add_emod x2 (a : Int)
  rw [← h1, ← h2, hq, hr]

private theorem rescale_preserves_lt_add (a a' : Nat) (ha : 0 < a) (hle : a ≤ a') {x1 x2 : Int}
    (hlt : x1 < x2 + (a : Int)) :
    rescaleCoord a a' x1 < rescaleCoord a a' x2 + (a' : Int) := by
  have haI : (0 : Int) < (a : Int) := by omega
  have hr1 : 0 ≤ x1 % (a : Int) ∧ x1 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x1 (by omega), Int.emod_lt_of_pos x1 haI⟩
  have hr2 : 0 ≤ x2 % (a : Int) ∧ x2 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x2 (by omega), Int.emod_lt_of_pos x2 haI⟩
  have hd1 := Int.mul_ediv_add_emod x1 (a : Int)
  have hd2 := Int.mul_ediv_add_emod x2 (a : Int)
  unfold rescaleCoord
  have hq : x1 / (a : Int) ≤ x2 / (a : Int) + 1 := by
    by_cases hge : x2 / (a : Int) + 2 ≤ x1 / (a : Int)
    · have hm : (a : Int) * (x2 / (a : Int) + 2) ≤ (a : Int) * (x1 / (a : Int)) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      rw [Int.mul_add] at hm
      omega
    · omega
  by_cases heq : x1 / (a : Int) = x2 / (a : Int) + 1
  · rw [heq]
    have hmul : (x2 / (a : Int) + 1) * (a' : Int) = (x2 / (a : Int)) * (a' : Int) + (a' : Int) := by
      rw [Int.add_mul, Int.one_mul]
    have hmul2 : (a : Int) * (x2 / (a : Int) + 1) = (a : Int) * (x2 / (a : Int)) + (a : Int) := by
      rw [Int.mul_add, Int.mul_one]
    rw [heq] at hd1
    omega
  · have hle_q : x1 / (a : Int) ≤ x2 / (a : Int) := by omega
    have hm : (x1 / (a : Int)) * (a' : Int) ≤ (x2 / (a : Int)) * (a' : Int) :=
      Int.mul_le_mul_of_nonneg_right hle_q (by omega)
    omega

private theorem rescale_reflects_lt_add (a a' : Nat) (ha : 0 < a) (hle : a ≤ a') {x1 x2 : Int}
    (hlt : rescaleCoord a a' x1 < rescaleCoord a a' x2 + (a' : Int)) :
    x1 < x2 + (a : Int) := by
  have haI : (0 : Int) < (a : Int) := by omega
  have hr1 : 0 ≤ x1 % (a : Int) ∧ x1 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x1 (by omega), Int.emod_lt_of_pos x1 haI⟩
  have hr2 : 0 ≤ x2 % (a : Int) ∧ x2 % (a : Int) < (a : Int) :=
    ⟨Int.emod_nonneg x2 (by omega), Int.emod_lt_of_pos x2 haI⟩
  have hd1 := Int.mul_ediv_add_emod x1 (a : Int)
  have hd2 := Int.mul_ediv_add_emod x2 (a : Int)
  unfold rescaleCoord at hlt
  have hq : x1 / (a : Int) ≤ x2 / (a : Int) + 1 := by
    by_cases hge : x2 / (a : Int) + 2 ≤ x1 / (a : Int)
    · have hm : (x2 / (a : Int) + 2) * (a' : Int) ≤ (x1 / (a : Int)) * (a' : Int) :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      rw [Int.add_mul] at hm
      omega
    · omega
  by_cases heq : x1 / (a : Int) = x2 / (a : Int) + 1
  · rw [heq] at hlt hd1
    have hmul : (x2 / (a : Int) + 1) * (a' : Int) = (x2 / (a : Int)) * (a' : Int) + (a' : Int) := by
      rw [Int.add_mul, Int.one_mul]
    have hmul2 : (a : Int) * (x2 / (a : Int) + 1) = (a : Int) * (x2 / (a : Int)) + (a : Int) := by
      rw [Int.mul_add, Int.mul_one]
    omega
  · have hle_q : x1 / (a : Int) ≤ x2 / (a : Int) := by omega
    have hm : (a : Int) * (x1 / (a : Int)) ≤ (a : Int) * (x2 / (a : Int)) :=
      Int.mul_le_mul_of_nonneg_left hle_q (by omega)
    omega

theorem rescale_preserves_overlap1D (a a' : Nat) (ha : 0 < a) (hle : a ≤ a') {x1 x2 : Int} :
    overlap1D x1 a x2 a → overlap1D (rescaleCoord a a' x1) a' (rescaleCoord a a' x2) a' := by
  intro ⟨h1, h2⟩
  exact ⟨rescale_preserves_lt_add a a' ha hle h1, rescale_preserves_lt_add a a' ha hle h2⟩

theorem rescale_reflects_overlap1D (a a' : Nat) (ha : 0 < a) (hle : a ≤ a') {x1 x2 : Int} :
    overlap1D (rescaleCoord a a' x1) a' (rescaleCoord a a' x2) a' → overlap1D x1 a x2 a := by
  intro ⟨h1, h2⟩
  exact ⟨rescale_reflects_lt_add a a' ha hle h1, rescale_reflects_lt_add a a' ha hle h2⟩

theorem rescale_preserves_touch1D (a a' : Nat) (ha : 0 < a) {x1 x2 : Int} :
    touch1D x1 a x2 a → touch1D (rescaleCoord a a' x1) a' (rescaleCoord a a' x2) a' := by
  intro h
  rcases h with h1 | h2
  · left; rw [← h1, rescale_coord_add a a' ha x1]
  · right; rw [← h2, rescale_coord_add a a' ha x2]

/-- **Theorem (Rescaling Preserves Interior Disjointness):**
    For `[a, b, c] ≤ [a', b', c']`, rescaling preserves interior disjointness of mode-1 cuboids. -/
theorem rescale_preserves_intDisjoint (a b c a' b' c' : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hle_a : a ≤ a') (hle_b : b ≤ b') (hle_c : c ≤ c')
    {B1 B2 : Cuboid} (h1 : mode1 a b c B1) (h2 : mode1 a b c B2)
    (hdisj : IntDisjoint B1 B2) :
    IntDisjoint (rescaleCuboid a b c a' b' c' (by omega) (by omega) (by omega) B1)
                (rescaleCuboid a b c a' b' c' (by omega) (by omega) (by omega) B2) := by
  intro ⟨hx, hy, hz⟩
  apply hdisj
  rcases h1 with ⟨dx1, dy1, dz1⟩
  rcases h2 with ⟨dx2, dy2, dz2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dx1, dx2]; exact rescale_reflects_overlap1D a a' ha hle_a hx
  · rw [dy1, dy2]; exact rescale_reflects_overlap1D b b' hb hle_b hy
  · rw [dz1, dz2]; exact rescale_reflects_overlap1D c c' hc hle_c hz

/-- **Theorem (Rescaling Preserves Face Contact):**
    For `[a, b, c] ≤ [a', b', c']`, rescaling is a graph homomorphism `CC_1([a, b, c]) → CC_1([a', b', c'])`. -/
theorem rescale_preserves_touch (a b c a' b' c' : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hle_a : a ≤ a') (hle_b : b ≤ b') (hle_c : c ≤ c')
    {B1 B2 : Cuboid} (h1 : mode1 a b c B1) (h2 : mode1 a b c B2)
    (ht : Touch B1 B2) :
    Touch (rescaleCuboid a b c a' b' c' (by omega) (by omega) (by omega) B1)
          (rescaleCuboid a b c a' b' c' (by omega) (by omega) (by omega) B2) := by
  rcases h1 with ⟨dx1, dy1, dz1⟩
  rcases h2 with ⟨dx2, dy2, dz2⟩
  rcases ht with ⟨tx, oy, oz⟩ | ⟨ox, ty, oz⟩ | ⟨ox, oy, tz⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · rw [dx1, dx2] at tx; exact rescale_preserves_touch1D a a' ha tx
    · rw [dy1, dy2] at oy; exact rescale_preserves_overlap1D b b' hb hle_b oy
    · rw [dz1, dz2] at oz; exact rescale_preserves_overlap1D c c' hc hle_c oz
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · rw [dx1, dx2] at ox; exact rescale_preserves_overlap1D a a' ha hle_a ox
    · rw [dy1, dy2] at ty; exact rescale_preserves_touch1D b b' hb ty
    · rw [dz1, dz2] at oz; exact rescale_preserves_overlap1D c c' hc hle_c oz
  · right; right
    refine ⟨?_, ?_, ?_⟩
    · rw [dx1, dx2] at ox; exact rescale_preserves_overlap1D a a' ha hle_a ox
    · rw [dy1, dy2] at oy; exact rescale_preserves_overlap1D b b' hb hle_b oy
    · rw [dz1, dz2] at tz; exact rescale_preserves_touch1D c c' hc tz

/-- **Theorem (Inherited-Graph Monotonicity Lifting):**
    If `[a, b, c] ≤ [a', b', c']` and `CC_1([a', b', c'])` has a proper `k`-coloring,
    then `CC_1([a, b, c])` also has a proper `k`-coloring. Contrapositively, any finite
    `k`-UNSAT obstruction in `CC_1([a, b, c])` lifts to ALL `[a', b', c'] ≥ [a, b, c]`. -/
theorem inherited_monotonicity_coloring (a b c a' b' c' k : Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hle_a : a ≤ a') (hle_b : b ≤ b') (hle_c : c ≤ c')
    (col : Cuboid → Fin k) (hcol : IsProperColoring (mode1 a' b' c') k col) :
    IsProperColoring (mode1 a b c) k
      (fun B => col (rescaleCuboid a b c a' b' c' (by omega) (by omega) (by omega) B)) := by
  intro B1 B2 h1 h2 ht
  apply hcol
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact rescale_preserves_touch a b c a' b' c' ha hb hc hle_a hle_b hle_c h1 h2 ht

/-! ### Complete Closed-Form Upper Bounds for `CC_1([a, b, 1])` (`a ≥ b ≥ 1`) -/

private theorem int_eq_of_toNat_eq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Int.toNat x = Int.toNat y) : x = y := by omega

private theorem div_emod_nonneg (x : Int) (m d : Int) (hm : 0 < m) (hd : 0 < d) :
    0 ≤ (x % m) / d :=
  Int.ediv_nonneg (Int.emod_nonneg x (by omega)) (by omega)

/-- Case 1: `a = 1, b = 1` — 2-coloring (checkerboard). -/
def colorCC1_111 (B : Cuboid) : Fin 2 :=
  ⟨Int.toNat ((B.x + B.y + B.z) % 2), by omega⟩

theorem cc1_1_1_1_le_2 : IsProperColoring (mode1 1 1 1) 2 colorCC1_111 := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_111
  intro heq
  have hval : Int.toNat ((c1.x + c1.y + c1.z) % 2) = Int.toNat ((c2.x + c2.y + c2.z) % 2) := congrArg Fin.val heq
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · rcases tx with h | h <;> omega
  · rcases ty with h | h <;> omega
  · rcases tz with h | h <;> omega

/-- Case 2: `a = 2, b = 1` — 3-coloring (6×2×2 periodic). -/
def colorCC1_211 (B : Cuboid) : Fin 3 :=
  ⟨Int.toNat (((B.x + 3 * (B.y % 2) + 3 * (B.z % 2)) % 6) / 2), by omega⟩

theorem cc1_2_1_1_le_3 : IsProperColoring (mode1 2 1 1) 3 colorCC1_211 := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_211
  intro heq
  have hval : Int.toNat (((c1.x + 3 * (c1.y % 2) + 3 * (c1.z % 2)) % 6) / 2) = Int.toNat (((c2.x + 3 * (c2.y % 2) + 3 * (c2.z % 2)) % 6) / 2) := congrArg Fin.val heq
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · rcases tx with h | h <;> omega
  · rcases ty with h | h <;> omega
  · rcases tz with h | h <;> omega

/-- Case 3: `a ≥ 1, b = 1` — 4-coloring (2a×2×2 periodic). -/
def colorCC1_a11 (a : Nat) (B : Cuboid) : Fin 4 :=
  ⟨2 * parityBit (B.x / (a : Int)) + parityBit (B.y + B.z), by
    have h1 := parityBit_lt_two (B.x / (a : Int))
    have h2 := parityBit_lt_two (B.y + B.z)
    omega⟩

theorem cc1_a_1_1_le_4 (a : Nat) (ha : 0 < a) :
    IsProperColoring (mode1 a 1 1) 4 (colorCC1_a11 a) := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_a11
  intro heq
  have hval := congrArg Fin.val heq; dsimp at hval
  have hp1 := parityBit_lt_two (c1.x / (a : Int))
  have hp2 := parityBit_lt_two (c1.y + c1.z)
  have hp3 := parityBit_lt_two (c2.x / (a : Int))
  have hp4 := parityBit_lt_two (c2.y + c2.z)
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · have hneq : parityBit (c1.x / (a : Int)) ≠ parityBit (c2.x / (a : Int)) := by
      apply parityBit_ne_of_emod_ne
      rcases tx with h | h
      · rw [← h, dx1]; exact (ediv_self_parity_flip a ha c1.x).symm
      · rw [← h, dx2]; exact ediv_self_parity_flip a ha c2.x
    omega
  · have hneq : parityBit (c1.y + c1.z) ≠ parityBit (c2.y + c2.z) := by
      apply parityBit_ne_of_emod_ne
      rcases ty with h | h <;> omega
    omega
  · have hneq : parityBit (c1.y + c1.z) ≠ parityBit (c2.y + c2.z) := by
      apply parityBit_ne_of_emod_ne
      rcases tz with h | h <;> omega
    omega

/-- Case 4: `a = 2, b = 2` — 5-coloring (10×10×2 periodic). -/
def color221Mod (rx ry rz : Nat) : Nat :=
  if rz % 2 = 0 then ((ry % 10) / 2 + 3 * ((rx % 10) / 2)) % 5
  else (((ry + 1) % 10) / 2 + 3 * (((rx + 1) % 10) / 2) + 3) % 5

theorem color221Mod_lt (rx ry rz : Nat) : color221Mod rx ry rz < 5 := by
  unfold color221Mod
  split <;> omega

def colorCC1_221 (B : Cuboid) : Fin 5 :=
  ⟨color221Mod (Int.toNat (B.x % 10)) (Int.toNat (B.y % 10)) (Int.toNat (B.z % 2)),
   color221Mod_lt _ _ _⟩

private theorem color221_eq_mod (B : Cuboid) :
    (colorCC1_221 B).val =
      color221Mod (Int.toNat (B.x % 10)) (Int.toNat (B.y % 10)) (Int.toNat (B.z % 2)) := rfl

private theorem color221Mod_touchX :
    ∀ rx ry : Fin 10, ∀ rz : Fin 2, ∀ dy : Fin 3,
      color221Mod rx.val ry.val rz.val ≠
      color221Mod ((rx.val + 2) % 10) ((ry.val + dy.val + 9) % 10) rz.val := by
  decide

private theorem color221Mod_touchY :
    ∀ rx ry : Fin 10, ∀ rz : Fin 2, ∀ dx : Fin 3,
      color221Mod rx.val ry.val rz.val ≠
      color221Mod ((rx.val + dx.val + 9) % 10) ((ry.val + 2) % 10) rz.val := by
  decide

private theorem color221Mod_touchZ :
    ∀ rx ry : Fin 10, ∀ rz : Fin 2, ∀ dx dy : Fin 3,
      color221Mod rx.val ry.val rz.val ≠
      color221Mod ((rx.val + dx.val + 9) % 10) ((ry.val + dy.val + 9) % 10) ((rz.val + 1) % 2) := by
  decide

private theorem color221_shift_X (c1 c2 : Cuboid)
    (hx : c1.x + 2 = c2.x) (hy1 : c1.y < c2.y + 2) (hy2 : c2.y < c1.y + 2) (hz : c1.z = c2.z) :
    colorCC1_221 c1 ≠ colorCC1_221 c2 := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [color221_eq_mod, color221_eq_mod] at hv
  let rx : Fin 10 := ⟨Int.toNat (c1.x % 10), by omega⟩
  let ry : Fin 10 := ⟨Int.toNat (c1.y % 10), by omega⟩
  let rz : Fin 2 := ⟨Int.toNat (c1.z % 2), by omega⟩
  let dy : Fin 3 := ⟨Int.toNat (c2.y - c1.y + 1), by omega⟩
  have h1 : Int.toNat (c2.x % 10) = (rx.val + 2) % 10 := by dsimp [rx]; omega
  have h2 : Int.toNat (c2.y % 10) = (ry.val + dy.val + 9) % 10 := by dsimp [ry, dy]; omega
  have h3 : Int.toNat (c2.z % 2) = rz.val := by dsimp [rz]; omega
  rw [h1, h2, h3] at hv
  exact color221Mod_touchX rx ry rz dy hv

private theorem color221_shift_Y (c1 c2 : Cuboid)
    (hx1 : c1.x < c2.x + 2) (hx2 : c2.x < c1.x + 2) (hy : c1.y + 2 = c2.y) (hz : c1.z = c2.z) :
    colorCC1_221 c1 ≠ colorCC1_221 c2 := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [color221_eq_mod, color221_eq_mod] at hv
  let rx : Fin 10 := ⟨Int.toNat (c1.x % 10), by omega⟩
  let ry : Fin 10 := ⟨Int.toNat (c1.y % 10), by omega⟩
  let rz : Fin 2 := ⟨Int.toNat (c1.z % 2), by omega⟩
  let dx : Fin 3 := ⟨Int.toNat (c2.x - c1.x + 1), by omega⟩
  have h1 : Int.toNat (c2.x % 10) = (rx.val + dx.val + 9) % 10 := by dsimp [rx, dx]; omega
  have h2 : Int.toNat (c2.y % 10) = (ry.val + 2) % 10 := by dsimp [ry]; omega
  have h3 : Int.toNat (c2.z % 2) = rz.val := by dsimp [rz]; omega
  rw [h1, h2, h3] at hv
  exact color221Mod_touchY rx ry rz dx hv

private theorem color221_shift_Z (c1 c2 : Cuboid)
    (hx1 : c1.x < c2.x + 2) (hx2 : c2.x < c1.x + 2)
    (hy1 : c1.y < c2.y + 2) (hy2 : c2.y < c1.y + 2) (hz : c1.z + 1 = c2.z) :
    colorCC1_221 c1 ≠ colorCC1_221 c2 := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [color221_eq_mod, color221_eq_mod] at hv
  let rx : Fin 10 := ⟨Int.toNat (c1.x % 10), by omega⟩
  let ry : Fin 10 := ⟨Int.toNat (c1.y % 10), by omega⟩
  let rz : Fin 2 := ⟨Int.toNat (c1.z % 2), by omega⟩
  let dx : Fin 3 := ⟨Int.toNat (c2.x - c1.x + 1), by omega⟩
  let dy : Fin 3 := ⟨Int.toNat (c2.y - c1.y + 1), by omega⟩
  have h1 : Int.toNat (c2.x % 10) = (rx.val + dx.val + 9) % 10 := by dsimp [rx, dx]; omega
  have h2 : Int.toNat (c2.y % 10) = (ry.val + dy.val + 9) % 10 := by dsimp [ry, dy]; omega
  have h3 : Int.toNat (c2.z % 2) = (rz.val + 1) % 2 := by dsimp [rz]; omega
  rw [h1, h2, h3] at hv
  exact color221Mod_touchZ rx ry rz dx dy hv

theorem cc1_2_2_1_le_5 : IsProperColoring (mode1 2 2 1) 5 colorCC1_221 := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · rcases tx with h | h
    · exact color221_shift_X c1 c2 (by omega) (by omega) (by omega) (by omega)
    · exact (color221_shift_X c2 c1 (by omega) (by omega) (by omega) (by omega)).symm
  · rcases ty with h | h
    · exact color221_shift_Y c1 c2 (by omega) (by omega) (by omega) (by omega)
    · exact (color221_shift_Y c2 c1 (by omega) (by omega) (by omega) (by omega)).symm
  · rcases tz with h | h
    · exact color221_shift_Z c1 c2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (color221_shift_Z c2 c1 (by omega) (by omega) (by omega) (by omega) (by omega)).symm

/-- Case 5: `a ≥ 1, b = 2` — 6-coloring (period `2a × 12 × 2`; note that Eilers et al. Theorem 3.3(e)
    prints `y`-period 6 in its statement while its accompanying diagrams realize this period-12 pattern). -/
def colorCC1_a21 (a : Nat) (B : Cuboid) : Fin 6 :=
  ⟨Int.toNat (((B.y + 6 * ((B.x / (a : Int)) % 2) + 3 * (B.z % 2)) % 12) / 2), by omega⟩

theorem cc1_a_2_1_le_6 (a : Nat) (ha : 0 < a) :
    IsProperColoring (mode1 a 2 1) 6 (colorCC1_a21 a) := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_a21
  intro heq
  have hval0 : Int.toNat (((c1.y + 6 * ((c1.x / (a : Int)) % 2) + 3 * (c1.z % 2)) % 12) / 2) = Int.toNat (((c2.y + 6 * ((c2.x / (a : Int)) % 2) + 3 * (c2.z % 2)) % 12) / 2) := congrArg Fin.val heq
  have hval := int_eq_of_toNat_eq (div_emod_nonneg _ 12 2 (by decide) (by decide)) (div_emod_nonneg _ 12 2 (by decide) (by decide)) hval0
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · have hq : (c1.x / (a : Int)) % 2 ≠ (c2.x / (a : Int)) % 2 := by
      rcases tx with h | h
      · rw [← h, dx1]; exact (ediv_self_parity_flip a ha c1.x).symm
      · rw [← h, dx2]; exact ediv_self_parity_flip a ha c2.x
    omega
  · rcases ty with h | h <;> omega
  · rcases tz with h | h <;> omega

/-- Case 6: `a ≥ 1, b = 3` — 7-coloring (period `2a × 21 × 2`). -/
def colorCC1_a31 (a : Nat) (B : Cuboid) : Fin 7 :=
  ⟨Int.toNat (((B.y + 10 * ((B.x / (a : Int)) % 2) + 5 * (B.z % 2)) % 21) / 3), by omega⟩

private theorem block_ne_21 (u v : Int)
    (h0 : (v - u) % 21 ≠ 0) (h1 : (v - u) % 21 ≠ 1) (h2 : (v - u) % 21 ≠ 2)
    (h19 : (v - u) % 21 ≠ 19) (h20 : (v - u) % 21 ≠ 20) :
    (u % 21) / 3 ≠ (v % 21) / 3 := by omega

theorem cc1_a_3_1_le_7 (a : Nat) (ha : 0 < a) :
    IsProperColoring (mode1 a 3 1) 7 (colorCC1_a31 a) := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_a31
  intro heq
  have hval0 : Int.toNat (((c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2)) % 21) / 3) =
               Int.toNat (((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) % 21) / 3) :=
    congrArg Fin.val heq
  have hval := int_eq_of_toNat_eq (div_emod_nonneg _ 21 3 (by decide) (by decide))
                                  (div_emod_nonneg _ 21 3 (by decide) (by decide)) hval0
  have hqx1 : (c1.x / (a : Int)) % 2 = 0 ∨ (c1.x / (a : Int)) % 2 = 1 := by omega
  have hqx2 : (c2.x / (a : Int)) % 2 = 0 ∨ (c2.x / (a : Int)) % 2 = 1 := by omega
  have hqz1 : c1.z % 2 = 0 ∨ c1.z % 2 = 1 := by omega
  have hqz2 : c2.z % 2 = 0 ∨ c2.z % 2 = 1 := by omega
  have hdiff : ((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) -
                (c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2))) % 21 ≠ 0 ∧
               ((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) -
                (c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2))) % 21 ≠ 1 ∧
               ((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) -
                (c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2))) % 21 ≠ 2 ∧
               ((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) -
                (c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2))) % 21 ≠ 19 ∧
               ((c2.y + 10 * ((c2.x / (a : Int)) % 2) + 5 * (c2.z % 2)) -
                (c1.y + 10 * ((c1.x / (a : Int)) % 2) + 5 * (c1.z % 2))) % 21 ≠ 20 := by
    rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
    · have hq : (c1.x / (a : Int)) % 2 ≠ (c2.x / (a : Int)) % 2 := by
        rcases tx with h | h
        · rw [← h, dx1]; exact (ediv_self_parity_flip a ha c1.x).symm
        · rw [← h, dx2]; exact ediv_self_parity_flip a ha c2.x
      have hzeq : c1.z % 2 = c2.z % 2 := by omega
      rcases hqx1 with h1 | h1 <;> rcases hqx2 with h2 | h2 <;> simp only [h1, h2, hzeq] at hq ⊢ <;> omega
    · have hzeq : c1.z % 2 = c2.z % 2 := by omega
      rcases hqx1 with h1 | h1 <;> rcases hqx2 with h2 | h2 <;> rcases ty with h | h <;>
        simp only [h1, h2, hzeq] <;> omega
    · have hzne : c1.z % 2 ≠ c2.z % 2 := by rcases tz with h | h <;> omega
      rcases hqx1 with h1 | h1 <;> rcases hqx2 with h2 | h2 <;>
      rcases hqz1 with z1 | z1 <;> rcases hqz2 with z2 | z2 <;>
        simp only [h1, h2, z1, z2] at hzne ⊢ <;> omega
  exact block_ne_21 _ _ hdiff.1 hdiff.2.1 hdiff.2.2.1 hdiff.2.2.2.1 hdiff.2.2.2.2 hval

/-- Case 7: `a ≥ 1, b = 4` — 7-coloring (period `2a × 28 × 2`). -/
def colorCC1_a41 (a : Nat) (B : Cuboid) : Fin 7 :=
  ⟨Int.toNat (((B.y + 14 * ((B.x / (a : Int)) % 2) + 7 * (B.z % 2)) % 28) / 4), by omega⟩

theorem cc1_a_4_1_le_7 (a : Nat) (ha : 0 < a) :
    IsProperColoring (mode1 a 4 1) 7 (colorCC1_a41 a) := by
  intro c1 c2 ⟨dx1, dy1, dz1⟩ ⟨dx2, dy2, dz2⟩ ht
  unfold colorCC1_a41
  intro heq
  have hval0 : Int.toNat (((c1.y + 14 * ((c1.x / (a : Int)) % 2) + 7 * (c1.z % 2)) % 28) / 4) = Int.toNat (((c2.y + 14 * ((c2.x / (a : Int)) % 2) + 7 * (c2.z % 2)) % 28) / 4) := congrArg Fin.val heq
  have hval := int_eq_of_toNat_eq (div_emod_nonneg _ 28 4 (by decide) (by decide)) (div_emod_nonneg _ 28 4 (by decide) (by decide)) hval0
  rcases ht with ⟨tx, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ty, ⟨hz1, hz2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, tz⟩
  · have hq : (c1.x / (a : Int)) % 2 ≠ (c2.x / (a : Int)) % 2 := by
      rcases tx with h | h
      · rw [← h, dx1]; exact (ediv_self_parity_flip a ha c1.x).symm
      · rw [← h, dx2]; exact ediv_self_parity_flip a ha c2.x
    omega
  · rcases ty with h | h <;> omega
  · rcases tz with h | h <;> omega

/-- Closed-form target chromatic number function for `CC_1([a, b, 1])` with `a ≥ b ≥ 1`. -/
def cc1PlateChi (a b : Nat) : Nat :=
  if b = 1 then
    if a = 1 then 2 else if a = 2 then 3 else 4
  else if b = 2 then
    if a = 2 then 5 else 6
  else if b ≤ 4 then 7
  else 8

/-- **Master Upper-Bound Classification Theorem:**
    For ALL `a ≥ b ≥ 1`, `CC_1([a, b, 1])` admits an explicit proper `cc1PlateChi a b`-coloring. -/
theorem cc1_plate_upper_classification (a b : Nat) (hb : 1 ≤ b) (hab : b ≤ a) :
    ∃ col : Cuboid → Fin (cc1PlateChi a b), IsProperColoring (mode1 a b 1) (cc1PlateChi a b) col := by
  by_cases hb1 : b = 1
  · subst hb1
    by_cases ha1 : a = 1
    · subst ha1; exact ⟨colorCC1_111, cc1_1_1_1_le_2⟩
    · by_cases ha2 : a = 2
      · subst ha2; exact ⟨colorCC1_211, cc1_2_1_1_le_3⟩
      · have hval : cc1PlateChi a 1 = 4 := by unfold cc1PlateChi; simp [ha1, ha2]
        rw [hval]; exact ⟨colorCC1_a11 a, cc1_a_1_1_le_4 a (by omega)⟩
  · by_cases hb2 : b = 2
    · subst hb2
      by_cases ha2 : a = 2
      · subst ha2; exact ⟨colorCC1_221, cc1_2_2_1_le_5⟩
      · have hval : cc1PlateChi a 2 = 6 := by unfold cc1PlateChi; simp [ha2]
        rw [hval]; exact ⟨colorCC1_a21 a, cc1_a_2_1_le_6 a (by omega)⟩
    · by_cases hb4 : b ≤ 4
      · have hval : cc1PlateChi a b = 7 := by unfold cc1PlateChi; simp [hb1, hb2, hb4]
        rw [hval]
        have hb34 : b = 3 ∨ b = 4 := by omega
        rcases hb34 with rfl | rfl
        · exact ⟨colorCC1_a31 a, cc1_a_3_1_le_7 a (by omega)⟩
        · exact ⟨colorCC1_a41 a, cc1_a_4_1_le_7 a (by omega)⟩
      · have hval : cc1PlateChi a b = 8 := by unfold cc1PlateChi; simp [hb1, hb2, hb4]
        rw [hval]; exact ⟨octantColor8 a b 1, octant_chi1_le_8 a b 1 (by omega) (by omega) (by omega)⟩

/-- Elementary exact lower bounds for `[1,1,1]` and `[2,1,1]`. -/
theorem cc1_1_1_1_not_1_colorable :
    ¬ ∃ col : Cuboid → Fin 1, IsProperColoring (mode1 1 1 1) 1 col := by
  rintro ⟨col, hcol⟩
  let c1 : Cuboid := ⟨0, 0, 0, 1, 1, 1, by decide, by decide, by decide⟩
  let c2 : Cuboid := ⟨1, 0, 0, 1, 1, 1, by decide, by decide, by decide⟩
  have ht : Touch c1 c2 := Or.inl ⟨Or.inl rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hne := hcol c1 c2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ht
  exact hne (Subsingleton.elim _ _)

theorem cc1_2_1_1_not_2_colorable :
    ¬ ∃ col : Cuboid → Fin 2, IsProperColoring (mode1 2 1 1) 2 col := by
  rintro ⟨col, hcol⟩
  let c1 : Cuboid := ⟨0, 0, 0, 2, 1, 1, by decide, by decide, by decide⟩
  let c2 : Cuboid := ⟨2, 0, 0, 2, 1, 1, by decide, by decide, by decide⟩
  let c3 : Cuboid := ⟨1, 0, 1, 2, 1, 1, by decide, by decide, by decide⟩
  have h12 : Touch c1 c2 := Or.inl ⟨Or.inl rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have h13 : Touch c1 c3 := Or.inr (Or.inr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl rfl⟩)
  have h23 : Touch c2 c3 := Or.inr (Or.inr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl rfl⟩)
  have n12 := hcol c1 c2 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ h12
  have n13 := hcol c1 c3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ h13
  have n23 := hcol c2 c3 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ h23
  have v1 := (col c1).isLt; have v2 := (col c2).isLt; have v3 := (col c3).isLt
  have e12 : (col c1).val ≠ (col c2).val := fun h => n12 (Fin.ext h)
  have e13 : (col c1).val ≠ (col c3).val := fun h => n13 (Fin.ext h)
  have e23 : (col c2).val ≠ (col c3).val := fun h => n23 (Fin.ext h)
  omega

end CuboidChromaticCert
