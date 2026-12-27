/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.Model

namespace CuboidChromaticCert

/-- Exact 2-adic valuation witness: `n = 2^r * (2*m + 1)` (so `v_2(n) = r`). -/
def HasTwoAdicVal (r n : Nat) : Prop :=
  ∃ m : Nat, n = 2 ^ r * (2 * m + 1)

private theorem pow2_pos (r : Nat) : (0 : Int) < ((2 ^ r : Nat) : Int) := by
  have h : 0 < 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- Adding a number with `v_2(n) = r` flips the parity of `⌊x / 2^r⌋` (Euclidean division). -/
theorem ediv_pow2_parity_flip (r : Nat) (x : Int) (n : Nat) (hv : HasTwoAdicVal r n) :
    ((x + (n : Int)) / ((2 ^ r : Nat) : Int)) % 2 ≠ (x / ((2 ^ r : Nat) : Int)) % 2 := by
  rcases hv with ⟨m, rfl⟩
  have hd : ((2 ^ r : Nat) : Int) > 0 := pow2_pos r
  have hcast : ((2 ^ r * (2 * m + 1) : Nat) : Int) = ((2 * m + 1 : Nat) : Int) * ((2 ^ r : Nat) : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  rw [hcast, Int.add_mul_ediv_right x ((2 * m + 1 : Nat) : Int) (by omega)]
  omega

/-- Adding `d > 0` flips the parity of `⌊x / d⌋` (Euclidean division). -/
theorem ediv_self_parity_flip (d : Nat) (hd : 0 < d) (x : Int) :
    ((x + (d : Int)) / (d : Int)) % 2 ≠ (x / (d : Int)) % 2 := by
  have hdI : (d : Int) ≠ 0 := by omega
  have h1 : x + (d : Int) = x + 1 * (d : Int) := by omega
  rw [h1, Int.add_mul_ediv_right x 1 hdI]
  omega

/-- Bit helper mapping an integer quotient to `0` or `1`. -/
def parityBit (q : Int) : Nat :=
  if q % 2 = 0 then 0 else 1

theorem parityBit_lt_two (q : Int) : parityBit q < 2 := by
  unfold parityBit
  split <;> omega

theorem parityBit_ne_of_emod_ne {q1 q2 : Int} (h : q1 % 2 ≠ q2 % 2) :
    parityBit q1 ≠ parityBit q2 := by
  unfold parityBit
  have h1 : q1 % 2 = 0 ∨ q1 % 2 = 1 := by omega
  have h2 : q2 % 2 = 0 ∨ q2 % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at h ⊢

/-- Pack 3 parity bits into `Fin 8`. -/
def packBits3 (bx by_ bz : Int) : Fin 8 :=
  ⟨4 * parityBit bx + 2 * parityBit by_ + parityBit bz, by
    have h1 := parityBit_lt_two bx
    have h2 := parityBit_lt_two by_
    have h3 := parityBit_lt_two bz
    omega⟩

theorem packBits3_ne_of_x {x1 y1 z1 x2 y2 z2 : Int} (h : x1 % 2 ≠ x2 % 2) :
    packBits3 x1 y1 z1 ≠ packBits3 x2 y2 z2 := by
  have hx := parityBit_ne_of_emod_ne h
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [packBits3] at hval
  have h1 := parityBit_lt_two x1; have h2 := parityBit_lt_two y1; have h3 := parityBit_lt_two z1
  have h4 := parityBit_lt_two x2; have h5 := parityBit_lt_two y2; have h6 := parityBit_lt_two z2
  omega

theorem packBits3_ne_of_y {x1 y1 z1 x2 y2 z2 : Int} (h : y1 % 2 ≠ y2 % 2) :
    packBits3 x1 y1 z1 ≠ packBits3 x2 y2 z2 := by
  have hy := parityBit_ne_of_emod_ne h
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [packBits3] at hval
  have h1 := parityBit_lt_two x1; have h2 := parityBit_lt_two y1; have h3 := parityBit_lt_two z1
  have h4 := parityBit_lt_two x2; have h5 := parityBit_lt_two y2; have h6 := parityBit_lt_two z2
  omega

theorem packBits3_ne_of_z {x1 y1 z1 x2 y2 z2 : Int} (h : z1 % 2 ≠ z2 % 2) :
    packBits3 x1 y1 z1 ≠ packBits3 x2 y2 z2 := by
  have hz := parityBit_ne_of_emod_ne h
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [packBits3] at hval
  have h1 := parityBit_lt_two x1; have h2 := parityBit_lt_two y1; have h3 := parityBit_lt_two z1
  have h4 := parityBit_lt_two x2; have h5 := parityBit_lt_two y2; have h6 := parityBit_lt_two z2
  omega

/-- Family of all (not necessarily congruent) cuboids whose 3 side lengths all have `v_2 = r`. -/
def allSideTwoAdic (r : Nat) (B : Cuboid) : Prop :=
  HasTwoAdicVal r B.dx ∧ HasTwoAdicVal r B.dy ∧ HasTwoAdicVal r B.dz

/-- Explicit 2-adic octant 8-coloring for fixed valuation `r`. -/
def twoAdicColor8 (r : Nat) (B : Cuboid) : Fin 8 :=
  let d : Int := ((2 ^ r : Nat) : Int)
  packBits3 (B.x / d) (B.y / d) (B.z / d)

/-- **Theorem (General Non-Congruent 2-Adic Uniformity, generalizing Eilers, Johansen, Rasmussen, and Thomassen Cor. 5.4):**
    Any collection of integer cuboids (of arbitrary varying sizes!) whose side lengths all share
    the same 2-adic valuation `r` is properly 8-colorable. -/
theorem two_adic_noncongruent_8_coloring (r : Nat) :
    IsProperColoring (allSideTwoAdic r) 8 (twoAdicColor8 r) := by
  intro c1 c2 ⟨hx1, hy1, hz1⟩ ⟨hx2, hy2, hz2⟩ ht
  unfold twoAdicColor8
  rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
  · apply packBits3_ne_of_x
    rcases tx with h | h
    · rw [← h]; exact (ediv_pow2_parity_flip r c1.x c1.dx hx1).symm
    · rw [← h]; exact ediv_pow2_parity_flip r c2.x c2.dx hx2
  · apply packBits3_ne_of_y
    rcases ty with h | h
    · rw [← h]; exact (ediv_pow2_parity_flip r c1.y c1.dy hy1).symm
    · rw [← h]; exact ediv_pow2_parity_flip r c2.y c2.dy hy2
  · apply packBits3_ne_of_z
    rcases tz with h | h
    · rw [← h]; exact (ediv_pow2_parity_flip r c1.z c1.dz hz1).symm
    · rw [← h]; exact ediv_pow2_parity_flip r c2.z c2.dz hz2

/-- Explicit 8-coloring for `CC_2([a, b, c])` when `v_2(a) = v_2(b) = r`. -/
def twoAdicMode2Color8 (r c : Nat) (B : Cuboid) : Fin 8 :=
  let d : Int := ((2 ^ r : Nat) : Int)
  packBits3 (B.x / d) (B.y / d) (B.z / (c : Int))

/-- **Theorem (`chi_2` 2-Adic Uniformity):**
    Whenever `v_2(a) = v_2(b) = r`, `CC_2([a, b, c])` is properly 8-colorable for ALL `c > 0`. -/
theorem two_adic_chi2_le_8 (r a b c : Nat) (hc : 0 < c)
    (ha : HasTwoAdicVal r a) (hb : HasTwoAdicVal r b) :
    IsProperColoring (mode2 a b c) 8 (twoAdicMode2Color8 r c) := by
  intro c1 c2 h1 h2 ht
  have hx1 : HasTwoAdicVal r c1.dx := by rcases h1 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> assumption
  have hy1 : HasTwoAdicVal r c1.dy := by rcases h1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> assumption
  have hz1 : c1.dz = c := by rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
  have hx2 : HasTwoAdicVal r c2.dx := by rcases h2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> assumption
  have hy2 : HasTwoAdicVal r c2.dy := by rcases h2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> assumption
  have hz2 : c2.dz = c := by rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
  unfold twoAdicMode2Color8
  rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
  · apply packBits3_ne_of_x
    rcases tx with h | h
    · rw [← h]; exact (ediv_pow2_parity_flip r c1.x c1.dx hx1).symm
    · rw [← h]; exact ediv_pow2_parity_flip r c2.x c2.dx hx2
  · apply packBits3_ne_of_y
    rcases ty with h | h
    · rw [← h]; exact (ediv_pow2_parity_flip r c1.y c1.dy hy1).symm
    · rw [← h]; exact ediv_pow2_parity_flip r c2.y c2.dy hy2
  · apply packBits3_ne_of_z
    rcases tz with h | h
    · rw [← h, hz1]; exact (ediv_self_parity_flip c hc c1.z).symm
    · rw [← h, hz2]; exact ediv_self_parity_flip c hc c2.z

/-- **Theorem (`chi_3` Full 2-Adic Uniformity):**
    Whenever `v_2(a) = v_2(b) = v_2(c) = r`, `CC_3([a, b, c])` is properly 8-colorable. -/
theorem two_adic_chi3_le_8 (r a b c : Nat)
    (ha : HasTwoAdicVal r a) (hb : HasTwoAdicVal r b) (hc : HasTwoAdicVal r c) :
    IsProperColoring (mode3 a b c) 8 (twoAdicColor8 r) := by
  apply proper_coloring_subfamily _ (two_adic_noncongruent_8_coloring r)
  intro B hB
  rcases hB with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · exact ⟨ha, hb, hc⟩
  · exact ⟨hb, ha, hc⟩
  · exact ⟨ha, hc, hb⟩
  · exact ⟨hc, ha, hb⟩
  · exact ⟨hb, hc, ha⟩
  · exact ⟨hc, hb, ha⟩

/-- Explicit 24-coloring for `CC_3([a, b, c])` when `v_2(a) = v_2(b) = r` and `c > 0` is arbitrary.
    Partition the 6 orientations into 3 disjoint 8-color palettes according to which axis carries
    the third side `c` (when `c` could equal `a` or `b`, priority Z > Y > X is deterministic). -/
def twoAdicMode3Color24 (r c : Nat) (B : Cuboid) : Fin 24 :=
  let d : Int := ((2 ^ r : Nat) : Int)
  if B.dz = c then
    let k := packBits3 (B.x / d) (B.y / d) (B.z / (c : Int))
    ⟨k.val, by omega⟩
  else if B.dy = c then
    let k := packBits3 (B.x / d) (B.y / (c : Int)) (B.z / d)
    ⟨8 + k.val, by omega⟩
  else
    let k := packBits3 (B.x / (c : Int)) (B.y / d) (B.z / d)
    ⟨16 + k.val, by omega⟩

/-- **Theorem (`chi_3` Two-Matching-2-Adic-Valuations Bound = 24 < 48):**
    Whenever at least two dimensions share the same 2-adic valuation (`v_2(a) = v_2(b) = r`),
    `CC_3([a, b, c])` is properly 24-colorable — cutting the global bound of 48 in half! -/
theorem two_adic_chi3_two_match_le_24 (r a b c : Nat) (hc : 0 < c)
    (ha : HasTwoAdicVal r a) (hb : HasTwoAdicVal r b) :
    IsProperColoring (mode3 a b c) 24 (twoAdicMode3Color24 r c) := by
  have hslot : ∀ B, mode3 a b c B →
      (B.dz = c ∧ HasTwoAdicVal r B.dx ∧ HasTwoAdicVal r B.dy) ∨
      (B.dz ≠ c ∧ B.dy = c ∧ HasTwoAdicVal r B.dx ∧ HasTwoAdicVal r B.dz) ∨
      (B.dz ≠ c ∧ B.dy ≠ c ∧ B.dx = c ∧ HasTwoAdicVal r B.dy ∧ HasTwoAdicVal r B.dz) := by
    intro B hB
    rcases hB with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
                   (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
                   (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h3, h1 ▸ ha, h2 ▸ hb⟩
    · exact Or.inl ⟨h3, h1 ▸ hb, h2 ▸ ha⟩
    · by_cases hzc : B.dz = c
      · have hbc : b = c := by omega
        exact Or.inl ⟨hzc, h1 ▸ ha, h2 ▸ (hbc ▸ hb)⟩
      · exact Or.inr (Or.inl ⟨hzc, h2, h1 ▸ ha, h3 ▸ hb⟩)
    · by_cases hzc : B.dz = c
      · have hbc : b = c := by omega
        exact Or.inl ⟨hzc, h1 ▸ (hbc ▸ hb), h2 ▸ ha⟩
      · by_cases hyc : B.dy = c
        · have hac : a = c := by omega
          exact Or.inr (Or.inl ⟨hzc, hyc, h1 ▸ (hac ▸ ha), h3 ▸ hb⟩)
        · exact Or.inr (Or.inr ⟨hzc, hyc, h1, h2 ▸ ha, h3 ▸ hb⟩)
    · by_cases hzc : B.dz = c
      · have hac : a = c := by omega
        exact Or.inl ⟨hzc, h1 ▸ hb, h2 ▸ (hac ▸ ha)⟩
      · exact Or.inr (Or.inl ⟨hzc, h2, h1 ▸ hb, h3 ▸ ha⟩)
    · by_cases hzc : B.dz = c
      · have hac : a = c := by omega
        exact Or.inl ⟨hzc, h1 ▸ (hac ▸ ha), h2 ▸ hb⟩
      · by_cases hyc : B.dy = c
        · have hbc : b = c := by omega
          exact Or.inr (Or.inl ⟨hzc, hyc, h1 ▸ (hbc ▸ hb), h3 ▸ ha⟩)
        · exact Or.inr (Or.inr ⟨hzc, hyc, h1, h2 ▸ hb, h3 ▸ ha⟩)
  intro c1 c2 h1 h2 ht
  rcases hslot c1 h1 with ⟨hz1, hx1, hy1⟩ | ⟨hnz1, hy1, hx1, hz1⟩ | ⟨hnz1, hny1, hx1, hy1, hz1⟩ <;>
  rcases hslot c2 h2 with ⟨hz2, hx2, hy2⟩ | ⟨hnz2, hy2, hx2, hz2⟩ | ⟨hnz2, hny2, hx2, hy2, hz2⟩
  · -- Both in palette 0 (Z-slot = c)
    unfold twoAdicMode3Color24
    simp only [hz1, hz2, ↓reduceIte]
    intro heq
    have hval := congrArg Fin.val heq; dsimp at hval
    have hfin : packBits3 (c1.x / ((2 ^ r : Nat) : Int)) (c1.y / ((2 ^ r : Nat) : Int)) (c1.z / (c : Int)) =
                packBits3 (c2.x / ((2 ^ r : Nat) : Int)) (c2.y / ((2 ^ r : Nat) : Int)) (c2.z / (c : Int)) :=
      Fin.ext hval
    rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
    · apply packBits3_ne_of_x _ hfin
      rcases tx with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.x c1.dx hx1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.x c2.dx hx2
    · apply packBits3_ne_of_y _ hfin
      rcases ty with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.y c1.dy hy1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.y c2.dy hy2
    · apply packBits3_ne_of_z _ hfin
      rcases tz with h | h
      · rw [← h, hz1]; exact (ediv_self_parity_flip c hc c1.z).symm
      · rw [← h, hz2]; exact ediv_self_parity_flip c hc c2.z
  · -- Palette 0 vs Palette 1
    unfold twoAdicMode3Color24; simp only [hz1, hnz2, hy2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Palette 0 vs Palette 2
    unfold twoAdicMode3Color24; simp only [hz1, hnz2, hny2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Palette 1 vs Palette 0
    unfold twoAdicMode3Color24; simp only [hnz1, hy1, hz2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Both in palette 1 (Y-slot = c)
    unfold twoAdicMode3Color24
    simp only [hnz1, hy1, hnz2, hy2, ↓reduceIte]
    intro heq
    have hval : 8 + (packBits3 (c1.x / ((2 ^ r : Nat) : Int)) (c1.y / (c : Int)) (c1.z / ((2 ^ r : Nat) : Int))).val =
                8 + (packBits3 (c2.x / ((2 ^ r : Nat) : Int)) (c2.y / (c : Int)) (c2.z / ((2 ^ r : Nat) : Int))).val :=
      congrArg Fin.val heq
    have hfin : packBits3 (c1.x / ((2 ^ r : Nat) : Int)) (c1.y / (c : Int)) (c1.z / ((2 ^ r : Nat) : Int)) =
                packBits3 (c2.x / ((2 ^ r : Nat) : Int)) (c2.y / (c : Int)) (c2.z / ((2 ^ r : Nat) : Int)) :=
      Fin.ext (Nat.add_left_cancel hval)
    rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
    · apply packBits3_ne_of_x _ hfin
      rcases tx with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.x c1.dx hx1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.x c2.dx hx2
    · apply packBits3_ne_of_y _ hfin
      rcases ty with h | h
      · rw [← h, hy1]; exact (ediv_self_parity_flip c hc c1.y).symm
      · rw [← h, hy2]; exact ediv_self_parity_flip c hc c2.y
    · apply packBits3_ne_of_z _ hfin
      rcases tz with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.z c1.dz hz1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.z c2.dz hz2
  · -- Palette 1 vs Palette 2
    unfold twoAdicMode3Color24; simp only [hnz1, hy1, hnz2, hny2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Palette 2 vs Palette 0
    unfold twoAdicMode3Color24; simp only [hnz1, hny1, hz2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Palette 2 vs Palette 1
    unfold twoAdicMode3Color24; simp only [hnz1, hny1, hnz2, hy2, ↓reduceIte]
    intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · -- Both in palette 2 (X-slot = c)
    unfold twoAdicMode3Color24
    simp only [hnz1, hny1, hnz2, hny2, ↓reduceIte]
    intro heq
    have hval : 16 + (packBits3 (c1.x / (c : Int)) (c1.y / ((2 ^ r : Nat) : Int)) (c1.z / ((2 ^ r : Nat) : Int))).val =
                16 + (packBits3 (c2.x / (c : Int)) (c2.y / ((2 ^ r : Nat) : Int)) (c2.z / ((2 ^ r : Nat) : Int))).val :=
      congrArg Fin.val heq
    have hfin : packBits3 (c1.x / (c : Int)) (c1.y / ((2 ^ r : Nat) : Int)) (c1.z / ((2 ^ r : Nat) : Int)) =
                packBits3 (c2.x / (c : Int)) (c2.y / ((2 ^ r : Nat) : Int)) (c2.z / ((2 ^ r : Nat) : Int)) :=
      Fin.ext (Nat.add_left_cancel hval)
    rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
    · apply packBits3_ne_of_x _ hfin
      rcases tx with h | h
      · rw [← h, hx1]; exact (ediv_self_parity_flip c hc c1.x).symm
      · rw [← h, hx2]; exact ediv_self_parity_flip c hc c2.x
    · apply packBits3_ne_of_y _ hfin
      rcases ty with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.y c1.dy hy1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.y c2.dy hy2
    · apply packBits3_ne_of_z _ hfin
      rcases tz with h | h
      · rw [← h]; exact (ediv_pow2_parity_flip r c1.z c1.dz hz1).symm
      · rw [← h]; exact ediv_pow2_parity_flip r c2.z c2.dz hz2

/-- Concrete `r = 0` specialization for Eilers et al.'s `[2, 3, 25]` example (`v_2(3) = v_2(25) = 0`):
    already follows immediately from Eilers et al.'s Theorem 4.3(c) (`chi_2([25, 3, 2]) <= 8`)
    combined with their Lemma 2.2(c) (`chi_3 <= 3 * chi_2`), formalized here as an instance of the
    unified 2-adic three-palette construction (covering total density `5/7`, of which `3/14` is not
    covered by Theorem 4.3(c) + Lemma 2.2(c); Eilers et al.'s degeneracy bound `n_3 + 1` already
    achieves `<= 24` on part of that `3/14` region, including a positive-density near-cubic cone,
    while this construction gives an explicit closed-form inherited 24-coloring on the entire
    density-`5/7` set, including arbitrarily eccentric cuboids where `n_3` grows without bound). -/
theorem two_adic_chi3_2_3_25_le_24 :
    IsProperColoring (mode3 3 25 2) 24 (twoAdicMode3Color24 0 2) :=
  two_adic_chi3_two_match_le_24 0 3 25 2 (by decide) ⟨1, rfl⟩ ⟨12, rfl⟩

/-- Baseline octant 8-coloring for `CC_1([a, b, c])` (Eilers, Johansen, Rasmussen, and Thomassen Theorem 3.3(h)). -/
def octantColor8 (a b c : Nat) (B : Cuboid) : Fin 8 :=
  packBits3 (B.x / (a : Int)) (B.y / (b : Int)) (B.z / (c : Int))

theorem octant_chi1_le_8 (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProperColoring (mode1 a b c) 8 (octantColor8 a b c) := by
  intro c1 c2 ⟨hx1, hy1, hz1⟩ ⟨hx2, hy2, hz2⟩ ht
  unfold octantColor8
  rcases ht with ⟨tx, _, _⟩ | ⟨_, ty, _⟩ | ⟨_, _, tz⟩
  · apply packBits3_ne_of_x
    rcases tx with h | h
    · rw [← h, hx1]; exact (ediv_self_parity_flip a ha c1.x).symm
    · rw [← h, hx2]; exact ediv_self_parity_flip a ha c2.x
  · apply packBits3_ne_of_y
    rcases ty with h | h
    · rw [← h, hy1]; exact (ediv_self_parity_flip b hb c1.y).symm
    · rw [← h, hy2]; exact ediv_self_parity_flip b hb c2.y
  · apply packBits3_ne_of_z
    rcases tz with h | h
    · rw [← h, hz1]; exact (ediv_self_parity_flip c hc c1.z).symm
    · rw [← h, hz2]; exact ediv_self_parity_flip c hc c2.z

end CuboidChromaticCert
