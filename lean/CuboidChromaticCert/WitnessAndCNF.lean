/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import CuboidChromaticCert.Model

namespace CuboidChromaticCert

/-! ### Part 1: Soundness of Pure `k`-Coloring CNF and Clique Symmetry Breaking -/

/-- A literal in a graph `k`-coloring CNF over variables `(u, c) ∈ Fin n × Fin k`. -/
inductive ColorLit (n k : Nat) where
  | pos : Fin n → Fin k → ColorLit n k
  | neg : Fin n → Fin k → ColorLit n k

/-- Evaluate a literal under a boolean assignment `val : Fin n → Fin k → Prop`. -/
def evalColorLit {n k : Nat} (val : Fin n → Fin k → Prop) : ColorLit n k → Prop
  | .pos u c => val u c
  | .neg u c => ¬ val u c

/-- A clause is satisfied iff at least one literal is true. -/
def evalClause {n k : Nat} (val : Fin n → Fin k → Prop) (cl : List (ColorLit n k)) : Prop :=
  ∃ lit ∈ cl, evalColorLit val lit

/-- Vertex at-least-one clause: `⋁_c x_{u,c}`. -/
def vertexAtLeastOneClause {n : Nat} (k : Nat) (u : Fin n) : List (ColorLit n k) :=
  (List.finRange k).map (fun c => ColorLit.pos u c)

/-- Edge conflict clause for color `c`: `¬x_{u,c} ∨ ¬x_{v,c}`. -/
def edgeConflictClause {n k : Nat} (u v : Fin n) (c : Fin k) : List (ColorLit n k) :=
  [ColorLit.neg u c, ColorLit.neg v c]

/-- **Theorem (Pure `k`-Coloring CNF Soundness):**
    If a finite graph `(Fin n, E)` admits a proper `k`-coloring `col`, then the truth assignment
    `val u c := (col u = c)` satisfies every vertex at-least-one clause and every edge conflict
    clause. Contrapositively, any LRAT refutation of this pure CNF proves `chi(G) > k`. -/
theorem sat_coloring_cnf_sound {n k : Nat} (E : Fin n → Fin n → Prop)
    (col : Fin n → Fin k)
    (hproper : ∀ u v, E u v → col u ≠ col v) :
    let val : Fin n → Fin k → Prop := fun u c => col u = c
    (∀ u : Fin n, evalClause val (vertexAtLeastOneClause k u)) ∧
    (∀ u v : Fin n, E u v → ∀ c : Fin k, evalClause val (edgeConflictClause u v c)) := by
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨ColorLit.pos u (col u), ?_, rfl⟩
    unfold vertexAtLeastOneClause
    exact List.mem_map.mpr ⟨col u, List.mem_finRange (col u), rfl⟩
  · intro u v huv c
    by_cases huc : col u = c
    · refine ⟨ColorLit.neg v c, by simp [edgeConflictClause], ?_⟩
      intro hvc
      exact hproper u v huv (huc.trans hvc.symm)
    · refine ⟨ColorLit.neg u c, by simp [edgeConflictClause], huc⟩

/-- Swap two colors `a, b : Fin k` (involution on `Fin k`). -/
def swapFin {k : Nat} (a b x : Fin k) : Fin k :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {k : Nat} (a b x : Fin k) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa; simp only [↓reduceIte]; split <;> simp_all
  · by_cases hxb : x = b
    · subst hxb; simp only [hxa, ↓reduceIte]
    · simp only [hxa, hxb, ↓reduceIte]

theorem swapFin_injective {k : Nat} (a b : Fin k) :
    ∀ x y : Fin k, swapFin a b x = swapFin a b y → x = y := by
  intro x y h
  have h2 := congrArg (swapFin a b) h
  rw [swapFin_invol, swapFin_invol] at h2
  exact h2

theorem swapFin_left {k : Nat} (a b : Fin k) : swapFin a b a = b := by
  unfold swapFin; simp

theorem swapFin_other {k : Nat} (a b x : Fin k) (hxa : x ≠ a) (hxb : x ≠ b) :
    swapFin a b x = x := by
  unfold swapFin; simp [hxa, hxb]

private theorem clique_pin_prefix {n k : Nat} (E : Fin n → Fin n → Prop)
    (m : Nat) (hm : m ≤ k) (clq : Fin m → Fin n)
    (hclq : ∀ i j : Fin m, i ≠ j → E (clq i) (clq j)) :
    ∀ (t : Nat), t ≤ m →
      (∃ col : Fin n → Fin k, ∀ u v, E u v → col u ≠ col v) →
      ∃ col : Fin n → Fin k,
        (∀ u v, E u v → col u ≠ col v) ∧
        (∀ (i : Fin m), i.val < t → col (clq i) = ⟨i.val, by omega⟩) := by
  intro t
  induction t with
  | zero =>
    intro _ ⟨col, hcol⟩
    exact ⟨col, hcol, fun i hi => by omega⟩
  | succ t ih =>
    intro ht hex
    rcases ih (by omega) hex with ⟨col, hcol, hpre⟩
    let idx : Fin m := ⟨t, by omega⟩
    let target : Fin k := ⟨t, by omega⟩
    let old : Fin k := col (clq idx)
    let col' : Fin n → Fin k := fun u => swapFin old target (col u)
    refine ⟨col', ?_, ?_⟩
    · intro u v huv heq
      exact hcol u v huv (swapFin_injective old target _ _ heq)
    · intro i hi
      by_cases hit : i.val = t
      · have hieq : i = idx := Fin.ext hit
        rw [hieq]
        show swapFin old target (col (clq idx)) = ⟨t, by omega⟩
        exact swapFin_left old target
      · have hilt : i.val < t := by omega
        have hci : col (clq i) = ⟨i.val, by omega⟩ := hpre i hilt
        have hne_idx : i ≠ idx := fun h => hit (congrArg Fin.val h)
        have hne_old : col (clq i) ≠ old := hcol (clq i) (clq idx) (hclq i idx hne_idx)
        have hne_tgt : col (clq i) ≠ target := by
          rw [hci]; intro h; have hv := congrArg Fin.val h; dsimp [target] at hv; omega
        show swapFin old target (col (clq i)) = ⟨i.val, by omega⟩
        rw [swapFin_other old target (col (clq i)) hne_old hne_tgt, hci]

/-- **Theorem (Clique Symmetry-Breaking Soundness):**
    If a finite graph `(Fin n, E)` admits a proper `k`-coloring and `clq : Fin m → Fin n`
    (`m ≤ k`) is a clique, then there exists a proper `k`-coloring assigning color `i` to
    clique vertex `clq i` for every `i : Fin m`. Consequently, adding the unit clauses
    `x_{clq i, i}` preserves satisfiability (and UNSAT of the clique-pinned CNF proves `chi(G) > k`). -/
theorem clique_symmetry_breaking_sound {n k m : Nat} (E : Fin n → Fin n → Prop)
    (hm : m ≤ k) (clq : Fin m → Fin n)
    (hclq : ∀ i j : Fin m, i ≠ j → E (clq i) (clq j))
    (hcol : ∃ col : Fin n → Fin k, ∀ u v, E u v → col u ≠ col v) :
    ∃ col' : Fin n → Fin k,
      (∀ u v, E u v → col' u ≠ col' v) ∧
      (∀ i : Fin m, col' (clq i) = ⟨i.val, by omega⟩) := by
  rcases clique_pin_prefix E m hm clq hclq m (Nat.le_refl m) hcol with ⟨col', hprop, hpin⟩
  exact ⟨col', hprop, fun i => hpin i i.isLt⟩

/-- Unit clause pinning clique vertex `clq i` to color `i`. -/
def cliquePinClause {n k m : Nat} (hm : m ≤ k) (clq : Fin m → Fin n) (i : Fin m) :
    List (ColorLit n k) :=
  [ColorLit.pos (clq i) ⟨i.val, by omega⟩]

/-- **Theorem (Combined Clique-Pinned `k`-Coloring CNF Soundness):**
    Combining `clique_symmetry_breaking_sound` with `sat_coloring_cnf_sound`:
    if `(Fin n, E)` contains an `m`-clique `clq` (`m ≤ k`) and admits any proper `k`-coloring,
    then there exists a truth assignment `val : Fin n → Fin k → Prop` satisfying every vertex
    at-least-one clause, every edge conflict clause, and every clique-pinning unit clause
    `x_{clq i, i}`. Contrapositively, unsatisfiability of the clique-pinned CNF proves that
    no proper `k`-coloring exists. -/
theorem clique_pinned_coloring_cnf_sound {n k m : Nat} (E : Fin n → Fin n → Prop)
    (hm : m ≤ k) (clq : Fin m → Fin n)
    (hclq : ∀ i j : Fin m, i ≠ j → E (clq i) (clq j))
    (hcol : ∃ col : Fin n → Fin k, ∀ u v, E u v → col u ≠ col v) :
    ∃ val : Fin n → Fin k → Prop,
      (∀ u : Fin n, evalClause val (vertexAtLeastOneClause k u)) ∧
      (∀ u v : Fin n, E u v → ∀ c : Fin k, evalClause val (edgeConflictClause u v c)) ∧
      (∀ i : Fin m, evalClause val (cliquePinClause hm clq i)) := by
  rcases clique_symmetry_breaking_sound E hm clq hclq hcol with ⟨col', hprop, hpin⟩
  have hsat := sat_coloring_cnf_sound E col' hprop
  refine ⟨fun u c => col' u = c, hsat.1, hsat.2, ?_⟩
  intro i
  exact ⟨ColorLit.pos (clq i) ⟨i.val, by omega⟩, by simp [cliquePinClause], hpin i⟩

/-! ### Part 2: Kernel-Verified Geometry & Proper 6-Colorings of Our Headline Witnesses -/

/-- Compact non-negative mode-1 cuboid record with assigned color in `0..5`. -/
structure BoxRec where
  x : Nat
  y : Nat
  z : Nat
  c : Nat

def BoxRec.toCuboid (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (r : BoxRec) : Cuboid where
  x := r.x
  y := r.y
  z := r.z
  dx := dx
  dy := dy
  dz := dz
  dx_pos := hdx
  dy_pos := hdy
  dz_pos := hdz

/-- Boolean 1D open-interval overlap for natural-number coordinates. -/
def ov1B (x1 x2 d : Nat) : Bool :=
  decide (x1 < x2 + d) && decide (x2 < x1 + d)

/-- Boolean 1D face contact for natural-number coordinates. -/
def tc1B (x1 x2 d : Nat) : Bool :=
  decide (x1 + d = x2) || decide (x2 + d = x1)

/-- Boolean interior disjointness for congruent `(dx, dy, dz)` cuboids. -/
def disjB (dx dy dz : Nat) (a b : BoxRec) : Bool :=
  !(ov1B a.x b.x dx && ov1B a.y b.y dy && ov1B a.z b.z dz)

/-- Boolean face contact for congruent `(dx, dy, dz)` cuboids. -/
def touchB (dx dy dz : Nat) (a b : BoxRec) : Bool :=
  (tc1B a.x b.x dx && ov1B a.y b.y dy && ov1B a.z b.z dz) ||
  (ov1B a.x b.x dx && tc1B a.y b.y dy && ov1B a.z b.z dz) ||
  (ov1B a.x b.x dx && ov1B a.y b.y dy && tc1B a.z b.z dz)

def checkPairWith (dx dy dz : Nat) (a : BoxRec) : List BoxRec → Bool
  | [] => true
  | b :: bs =>
    disjB dx dy dz a b &&
    (!touchB dx dy dz a b || decide (a.c ≠ b.c)) &&
    checkPairWith dx dy dz a bs

def checkAllPairs (dx dy dz : Nat) : List BoxRec → Bool
  | [] => true
  | a :: rest =>
    decide (a.c < 6) &&
    checkPairWith dx dy dz a rest &&
    checkAllPairs dx dy dz rest

def checkCrossPairs (dx dy dz : Nat) : List BoxRec → List BoxRec → Bool
  | [], _ => true
  | a :: rest, bs => checkPairWith dx dy dz a bs && checkCrossPairs dx dy dz rest bs

def countEdgesWith (dx dy dz : Nat) (a : BoxRec) : List BoxRec → Nat
  | [] => 0
  | b :: bs => (if touchB dx dy dz a b then 1 else 0) + countEdgesWith dx dy dz a bs

def countCrossEdges (dx dy dz : Nat) : List BoxRec → List BoxRec → Nat
  | [], _ => 0
  | a :: rest, bs => countEdgesWith dx dy dz a bs + countCrossEdges dx dy dz rest bs

def countAllEdges (dx dy dz : Nat) : List BoxRec → Nat
  | [] => 0
  | a :: rest => countEdgesWith dx dy dz a rest + countAllEdges dx dy dz rest

theorem countEdgesWith_append (dx dy dz : Nat) (a : BoxRec) (xs ys : List BoxRec) :
    countEdgesWith dx dy dz a (xs ++ ys) = countEdgesWith dx dy dz a xs + countEdgesWith dx dy dz a ys := by
  induction xs with
  | nil => simp [countEdgesWith]
  | cons x rest ih => simp [countEdgesWith, ih, Nat.add_assoc]

theorem countCrossEdges_append_left (dx dy dz : Nat) (xs ys zs : List BoxRec) :
    countCrossEdges dx dy dz (xs ++ ys) zs = countCrossEdges dx dy dz xs zs + countCrossEdges dx dy dz ys zs := by
  induction xs with
  | nil => simp [countCrossEdges]
  | cons x rest ih => simp [countCrossEdges, ih, Nat.add_assoc]

theorem countCrossEdges_append_right (dx dy dz : Nat) (xs ys zs : List BoxRec) :
    countCrossEdges dx dy dz xs (ys ++ zs) = countCrossEdges dx dy dz xs ys + countCrossEdges dx dy dz xs zs := by
  induction xs with
  | nil => simp [countCrossEdges]
  | cons x rest ih =>
    simp only [countCrossEdges, countEdgesWith_append, ih]
    omega

theorem countAllEdges_append (dx dy dz : Nat) (xs ys : List BoxRec) :
    countAllEdges dx dy dz (xs ++ ys) =
      countAllEdges dx dy dz xs + countAllEdges dx dy dz ys + countCrossEdges dx dy dz xs ys := by
  induction xs with
  | nil => simp [countAllEdges, countCrossEdges]
  | cons x rest ih =>
    simp only [List.cons_append, countAllEdges, countCrossEdges, countEdgesWith_append, ih]
    omega

theorem ov1B_iff (x1 x2 d : Nat) :
    ov1B x1 x2 d = true ↔ overlap1D (x1 : Int) d (x2 : Int) d := by
  unfold ov1B overlap1D
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem tc1B_iff (x1 x2 d : Nat) :
    tc1B x1 x2 d = true ↔ touch1D (x1 : Int) d (x2 : Int) d := by
  unfold tc1B touch1D
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem disjB_sound (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (a b : BoxRec) (h : disjB dx dy dz a b = true) :
    IntDisjoint (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) := by
  intro ⟨hx, hy, hz⟩
  unfold disjB at h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h
  have bx : ov1B a.x b.x dx = true := (ov1B_iff a.x b.x dx).mpr hx
  have by_ : ov1B a.y b.y dy = true := (ov1B_iff a.y b.y dy).mpr hy
  have bz : ov1B a.z b.z dz = true := (ov1B_iff a.z b.z dz).mpr hz
  rcases h with (hxy | hz')
  · rcases hxy with hx' | hy'
    · rw [bx] at hx'; exact Bool.noConfusion hx'
    · rw [by_] at hy'; exact Bool.noConfusion hy'
  · rw [bz] at hz'; exact Bool.noConfusion hz'

theorem touchB_complete (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (a b : BoxRec) (ht : Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz)) :
    touchB dx dy dz a b = true := by
  unfold touchB
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rcases ht with ⟨tx, oy, oz⟩ | ⟨ox, ty, oz⟩ | ⟨ox, oy, tz⟩
  · left; left
    exact ⟨⟨(tc1B_iff _ _ _).mpr tx, (ov1B_iff _ _ _).mpr oy⟩, (ov1B_iff _ _ _).mpr oz⟩
  · left; right
    exact ⟨⟨(ov1B_iff _ _ _).mpr ox, (tc1B_iff _ _ _).mpr ty⟩, (ov1B_iff _ _ _).mpr oz⟩
  · right
    exact ⟨⟨(ov1B_iff _ _ _).mpr ox, (ov1B_iff _ _ _).mpr oy⟩, (tc1B_iff _ _ _).mpr tz⟩

theorem touchB_sound (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (a b : BoxRec) (h : touchB dx dy dz a b = true) :
    Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) := by
  unfold touchB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨⟨tx, oy⟩, oz⟩ | ⟨⟨ox, ty⟩, oz⟩) | ⟨⟨ox, oy⟩, tz⟩
  · exact Or.inl ⟨(tc1B_iff _ _ _).mp tx, (ov1B_iff _ _ _).mp oy, (ov1B_iff _ _ _).mp oz⟩
  · exact Or.inr (Or.inl ⟨(ov1B_iff _ _ _).mp ox, (tc1B_iff _ _ _).mp ty, (ov1B_iff _ _ _).mp oz⟩)
  · exact Or.inr (Or.inr ⟨(ov1B_iff _ _ _).mp ox, (ov1B_iff _ _ _).mp oy, (tc1B_iff _ _ _).mp tz⟩)

/-- Exact equivalence between the Boolean contact predicate `touchB` (used by `countAllEdges`)
    and the semantic geometric relation `Touch`. -/
theorem touchB_iff (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (a b : BoxRec) :
    touchB dx dy dz a b = true ↔
      Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) :=
  ⟨touchB_sound dx dy dz hdx hdy hdz a b, touchB_complete dx dy dz hdx hdy hdz a b⟩

/-- Semantic pairwise property on a list of congruent cuboids: all colors in `0..5`,
    all unordered pairs interior-disjoint, and every touching pair has distinct colors. -/
def ValidColoredConfig (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    List BoxRec → Prop
  | [] => True
  | a :: rest =>
    a.c < 6 ∧
    (∀ b ∈ rest,
      IntDisjoint (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) ∧
      (Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) → a.c ≠ b.c)) ∧
    ValidColoredConfig dx dy dz hdx hdy hdz rest

def CrossValid (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (xs ys : List BoxRec) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ ys,
    IntDisjoint (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) ∧
    (Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) → a.c ≠ b.c)

private theorem checkPairWith_sound (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (a : BoxRec) :
    ∀ bs : List BoxRec, checkPairWith dx dy dz a bs = true →
      ∀ b ∈ bs,
        IntDisjoint (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) ∧
        (Touch (a.toCuboid dx dy dz hdx hdy hdz) (b.toCuboid dx dy dz hdx hdy hdz) → a.c ≠ b.c) := by
  intro bs
  induction bs with
  | nil => intro _ b hb; cases hb
  | cons b0 rest ih =>
    intro h b hb
    unfold checkPairWith at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨hd, hcol⟩, hrest⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · refine ⟨disjB_sound dx dy dz hdx hdy hdz a b hd, ?_⟩
      intro ht
      have htb := touchB_complete dx dy dz hdx hdy hdz a b ht
      rcases hcol with hfalse | hne
      · rw [htb] at hfalse; exact Bool.noConfusion hfalse
      · exact hne
    · exact ih hrest b hmem

theorem checkAllPairs_sound (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    ∀ xs : List BoxRec, checkAllPairs dx dy dz xs = true →
      ValidColoredConfig dx dy dz hdx hdy hdz xs := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro h
    unfold checkAllPairs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hc, hp⟩, hr⟩
    exact ⟨hc, checkPairWith_sound dx dy dz hdx hdy hdz a rest hp, ih hr⟩

theorem checkCrossPairs_sound (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    ∀ xs ys : List BoxRec, checkCrossPairs dx dy dz xs ys = true →
      CrossValid dx dy dz hdx hdy hdz xs ys := by
  intro xs ys
  induction xs with
  | nil => intro _ a ha; cases ha
  | cons a rest ih =>
    intro h x hx
    unfold checkCrossPairs at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact checkPairWith_sound dx dy dz hdx hdy hdz x ys h.1
    · exact ih h.2 x hmem

theorem crossValid_append_right (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    {xs ys zs : List BoxRec}
    (h1 : CrossValid dx dy dz hdx hdy hdz xs ys)
    (h2 : CrossValid dx dy dz hdx hdy hdz xs zs) :
    CrossValid dx dy dz hdx hdy hdz xs (ys ++ zs) := by
  intro a ha b hb
  rcases List.mem_append.mp hb with hy | hz
  · exact h1 a ha b hy
  · exact h2 a ha b hz

theorem valid_append (dx dy dz : Nat) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    {xs ys : List BoxRec}
    (hx : ValidColoredConfig dx dy dz hdx hdy hdz xs)
    (hy : ValidColoredConfig dx dy dz hdx hdy hdz ys)
    (hxy : CrossValid dx dy dz hdx hdy hdz xs ys) :
    ValidColoredConfig dx dy dz hdx hdy hdz (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    rcases hx with ⟨hc, hp, hr⟩
    refine ⟨hc, ?_, ih hr (fun x hx' => hxy x (List.mem_cons_of_mem a hx'))⟩
    intro b hb
    rcases List.mem_append.mp hb with hbr | hby
    · exact hp b hbr
    · exact hxy a (List.mem_cons_self ..) b hby

/-! #### Certified 142-Cuboid `[4, 2, 1]` Witness (Chunked for Fast Kernel Reduction) -/

def w421_c0 : List BoxRec := [
  ⟨12, 6, 2, 0⟩, ⟨8, 5, 2, 1⟩, ⟨10, 5, 1, 2⟩, ⟨12, 4, 2, 3⟩, ⟨9, 5, 3, 2⟩,
  ⟨13, 5, 3, 1⟩, ⟨10, 7, 3, 3⟩, ⟨14, 7, 3, 2⟩, ⟨12, 6, 4, 0⟩, ⟨10, 3, 3, 0⟩,
  ⟨10, 4, 4, 3⟩, ⟨8, 6, 4, 1⟩, ⟨11, 8, 4, 4⟩, ⟨11, 5, 5, 2⟩, ⟨14, 4, 4, 4⟩,
  ⟨7, 8, 4, 0⟩, ⟨7, 5, 5, 0⟩, ⟨6, 7, 3, 4⟩, ⟨6, 4, 4, 4⟩, ⟨8, 7, 2, 2⟩
]

def w421_c1 : List BoxRec := [
  ⟨14, 3, 3, 2⟩, ⟨12, 2, 4, 1⟩, ⟨9, 3, 5, 5⟩, ⟨13, 3, 5, 0⟩, ⟨12, 8, 2, 1⟩,
  ⟨9, 9, 3, 2⟩, ⟨13, 9, 3, 0⟩, ⟨5, 5, 3, 0⟩, ⟨4, 6, 4, 2⟩, ⟨6, 3, 3, 1⟩,
  ⟨9, 1, 3, 3⟩, ⟨13, 1, 3, 4⟩, ⟨16, 2, 4, 3⟩, ⟨12, 2, 2, 1⟩, ⟨8, 3, 2, 2⟩,
  ⟨10, 0, 4, 0⟩, ⟨4, 4, 2, 3⟩, ⟨4, 6, 2, 5⟩, ⟨7, 1, 5, 1⟩, ⟨5, 3, 5, 3⟩
]

def w421_c2 : List BoxRec := [
  ⟨4, 2, 4, 0⟩, ⟨6, 0, 4, 4⟩, ⟨10, 10, 4, 1⟩, ⟨2, 4, 4, 1⟩, ⟨2, 3, 3, 2⟩,
  ⟨5, 1, 3, 5⟩, ⟨1, 5, 3, 4⟩, ⟨6, 5, 1, 0⟩, ⟨9, 7, 1, 3⟩, ⟨13, 7, 1, 4⟩,
  ⟨2, 7, 3, 1⟩, ⟨3, 8, 4, 3⟩, ⟨6, 10, 4, 4⟩, ⟨5, 9, 3, 5⟩, ⟨4, 8, 2, 0⟩,
  ⟨5, 7, 1, 1⟩, ⟨8, 9, 2, 3⟩, ⟨7, 11, 3, 0⟩, ⟨7, 6, 0, 4⟩, ⟨11, 11, 3, 3⟩
]

def w421_c3 : List BoxRec := [
  ⟨4, 10, 2, 1⟩, ⟨4, 2, 2, 0⟩, ⟨15, 8, 4, 1⟩, ⟨12, 10, 2, 4⟩, ⟨17, 5, 3, 0⟩,
  ⟨11, 9, 1, 0⟩, ⟨7, 9, 1, 2⟩, ⟨8, 8, 0, 5⟩, ⟨16, 6, 2, 3⟩, ⟨16, 4, 2, 4⟩,
  ⟨14, 5, 1, 1⟩, ⟨11, 6, 0, 0⟩, ⟨12, 8, 0, 1⟩, ⟨14, 10, 4, 2⟩, ⟨15, 9, 1, 2⟩,
  ⟨16, 8, 2, 5⟩, ⟨18, 7, 3, 4⟩, ⟨17, 9, 3, 3⟩, ⟨9, 3, 1, 4⟩, ⟨13, 3, 1, 0⟩
]

def w421_c4 : List BoxRec := [
  ⟨17, 7, 1, 0⟩, ⟨16, 10, 2, 1⟩, ⟨15, 6, 0, 2⟩, ⟨12, 4, 0, 3⟩, ⟨8, 4, 0, 1⟩,
  ⟨16, 8, 0, 3⟩, ⟨8, 11, 2, 2⟩, ⟨5, 3, 1, 5⟩, ⟨16, 2, 2, 3⟩, ⟨18, 3, 3, 1⟩,
  ⟨17, 1, 3, 0⟩, ⟨20, 2, 4, 2⟩, ⟨2, 5, 1, 2⟩, ⟨18, 5, 1, 5⟩, ⟨17, 3, 1, 2⟩,
  ⟨16, 4, 0, 4⟩, ⟨19, 6, 0, 1⟩, ⟨20, 6, 2, 1⟩, ⟨20, 4, 2, 3⟩, ⟨20, 2, 2, 4⟩
]

def w421_c5 : List BoxRec := [
  ⟨21, 5, 3, 2⟩, ⟨4, 4, 0, 3⟩, ⟨1, 7, 1, 3⟩, ⟨3, 6, 0, 5⟩, ⟨4, 8, 0, 0⟩,
  ⟨20, 8, 2, 2⟩, ⟨21, 7, 1, 3⟩, ⟨22, 3, 3, 0⟩, ⟨21, 1, 3, 3⟩, ⟨22, 5, 1, 0⟩,
  ⟨20, 4, 0, 3⟩, ⟨21, 3, 1, 1⟩, ⟨11, 1, 1, 2⟩, ⟨7, 2, 0, 0⟩, ⟨7, 1, 1, 1⟩,
  ⟨15, 1, 1, 4⟩, ⟨18, 2, 0, 0⟩, ⟨19, 1, 1, 5⟩, ⟨22, 7, 3, 0⟩, ⟨21, 9, 3, 1⟩
]

def w421_c6 : List BoxRec := [
  ⟨5, 11, 1, 0⟩, ⟨9, 11, 1, 1⟩, ⟨6, 10, 0, 3⟩, ⟨10, 10, 0, 4⟩, ⟨24, 4, 2, 4⟩,
  ⟨24, 6, 2, 5⟩, ⟨24, 2, 2, 2⟩, ⟨23, 1, 1, 0⟩, ⟨1, 1, 3, 1⟩, ⟨0, 2, 4, 3⟩,
  ⟨3, 1, 5, 5⟩, ⟨1, 3, 5, 2⟩, ⟨14, 2, 0, 1⟩, ⟨8, 2, 4, 2⟩, ⟨3, 9, 1, 4⟩,
  ⟨8, 1, 2, 4⟩, ⟨2, 0, 4, 2⟩, ⟨24, 8, 2, 4⟩, ⟨15, 11, 3, 5⟩, ⟨20, 0, 2, 1⟩
]

def w421_c7 : List BoxRec := [
  ⟨16, 0, 2, 2⟩, ⟨12, 0, 2, 0⟩
]

def witness421 : List BoxRec := w421_c0 ++ (w421_c1 ++ (w421_c2 ++ (w421_c3 ++ (w421_c4 ++ (w421_c5 ++ (w421_c6 ++ (w421_c7)))))))
theorem witness421_length : witness421.length = 142 := by
  unfold witness421
  simp only [List.length_append]
  decide
private theorem w421_e0 : countAllEdges 4 2 1 w421_c0 = 62 := by decide
private theorem w421_e1 : countAllEdges 4 2 1 w421_c1 = 35 := by decide
private theorem w421_e2 : countAllEdges 4 2 1 w421_c2 = 33 := by decide
private theorem w421_e3 : countAllEdges 4 2 1 w421_c3 = 32 := by decide
private theorem w421_e4 : countAllEdges 4 2 1 w421_c4 = 36 := by decide
private theorem w421_e5 : countAllEdges 4 2 1 w421_c5 = 25 := by decide
private theorem w421_e6 : countAllEdges 4 2 1 w421_c6 = 19 := by decide
private theorem w421_e7 : countAllEdges 4 2 1 w421_c7 = 1 := by decide
private theorem w421_ce0_1 : countCrossEdges 4 2 1 w421_c0 w421_c1 = 52 := by decide
private theorem w421_ce0_2 : countCrossEdges 4 2 1 w421_c0 w421_c2 = 22 := by decide
private theorem w421_ce0_3 : countCrossEdges 4 2 1 w421_c0 w421_c3 = 23 := by decide
private theorem w421_ce0_4 : countCrossEdges 4 2 1 w421_c0 w421_c4 = 2 := by decide
private theorem w421_ce0_5 : countCrossEdges 4 2 1 w421_c0 w421_c5 = 0 := by decide
private theorem w421_ce0_6 : countCrossEdges 4 2 1 w421_c0 w421_c6 = 3 := by decide
private theorem w421_ce0_7 : countCrossEdges 4 2 1 w421_c0 w421_c7 = 0 := by decide
private theorem w421_ce1_2 : countCrossEdges 4 2 1 w421_c1 w421_c2 = 37 := by decide
private theorem w421_ce1_3 : countCrossEdges 4 2 1 w421_c1 w421_c3 = 18 := by decide
private theorem w421_ce1_4 : countCrossEdges 4 2 1 w421_c1 w421_c4 = 14 := by decide
private theorem w421_ce1_5 : countCrossEdges 4 2 1 w421_c1 w421_c5 = 3 := by decide
private theorem w421_ce1_6 : countCrossEdges 4 2 1 w421_c1 w421_c6 = 14 := by decide
private theorem w421_ce1_7 : countCrossEdges 4 2 1 w421_c1 w421_c7 = 4 := by decide
private theorem w421_ce2_3 : countCrossEdges 4 2 1 w421_c2 w421_c3 = 30 := by decide
private theorem w421_ce2_4 : countCrossEdges 4 2 1 w421_c2 w421_c4 = 11 := by decide
private theorem w421_ce2_5 : countCrossEdges 4 2 1 w421_c2 w421_c5 = 9 := by decide
private theorem w421_ce2_6 : countCrossEdges 4 2 1 w421_c2 w421_c6 = 20 := by decide
private theorem w421_ce2_7 : countCrossEdges 4 2 1 w421_c2 w421_c7 = 0 := by decide
private theorem w421_ce3_4 : countCrossEdges 4 2 1 w421_c3 w421_c4 = 40 := by decide
private theorem w421_ce3_5 : countCrossEdges 4 2 1 w421_c3 w421_c5 = 16 := by decide
private theorem w421_ce3_6 : countCrossEdges 4 2 1 w421_c3 w421_c6 = 19 := by decide
private theorem w421_ce3_7 : countCrossEdges 4 2 1 w421_c3 w421_c7 = 0 := by decide
private theorem w421_ce4_5 : countCrossEdges 4 2 1 w421_c4 w421_c5 = 45 := by decide
private theorem w421_ce4_6 : countCrossEdges 4 2 1 w421_c4 w421_c6 = 12 := by decide
private theorem w421_ce4_7 : countCrossEdges 4 2 1 w421_c4 w421_c7 = 2 := by decide
private theorem w421_ce5_6 : countCrossEdges 4 2 1 w421_c5 w421_c6 = 27 := by decide
private theorem w421_ce5_7 : countCrossEdges 4 2 1 w421_c5 w421_c7 = 4 := by decide
private theorem w421_ce6_7 : countCrossEdges 4 2 1 w421_c6 w421_c7 = 2 := by decide
theorem witness421_edge_count : countAllEdges 4 2 1 witness421 = 672 := by
  unfold witness421
  simp only [countAllEdges_append, countCrossEdges_append_right, w421_e0, w421_e1, w421_e2, w421_e3, w421_e4, w421_e5, w421_e6, w421_e7, w421_ce0_1, w421_ce0_2, w421_ce0_3, w421_ce0_4, w421_ce0_5, w421_ce0_6, w421_ce0_7, w421_ce1_2, w421_ce1_3, w421_ce1_4, w421_ce1_5, w421_ce1_6, w421_ce1_7, w421_ce2_3, w421_ce2_4, w421_ce2_5, w421_ce2_6, w421_ce2_7, w421_ce3_4, w421_ce3_5, w421_ce3_6, w421_ce3_7, w421_ce4_5, w421_ce4_6, w421_ce4_7, w421_ce5_6, w421_ce5_7, w421_ce6_7]
private theorem w421_v0 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c0 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 (by decide)
private theorem w421_v1 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c1 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 (by decide)
private theorem w421_v2 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c2 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 (by decide)
private theorem w421_v3 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c3 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c3 (by decide)
private theorem w421_v4 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c4 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c4 (by decide)
private theorem w421_v5 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c5 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c5 (by decide)
private theorem w421_v6 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c6 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c6 (by decide)
private theorem w421_v7 : ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) w421_c7 :=
  checkAllPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c7 (by decide)
private theorem w421_cv0_1 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c1 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c1 (by decide)
private theorem w421_cv0_2 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c2 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c2 (by decide)
private theorem w421_cv0_3 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c3 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c3 (by decide)
private theorem w421_cv0_4 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c4 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c4 (by decide)
private theorem w421_cv0_5 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c5 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c5 (by decide)
private theorem w421_cv0_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c6 (by decide)
private theorem w421_cv0_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c0 w421_c7 (by decide)
private theorem w421_cv1_2 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c2 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c2 (by decide)
private theorem w421_cv1_3 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c3 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c3 (by decide)
private theorem w421_cv1_4 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c4 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c4 (by decide)
private theorem w421_cv1_5 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c5 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c5 (by decide)
private theorem w421_cv1_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c6 (by decide)
private theorem w421_cv1_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c1 w421_c7 (by decide)
private theorem w421_cv2_3 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c3 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c3 (by decide)
private theorem w421_cv2_4 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c4 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c4 (by decide)
private theorem w421_cv2_5 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c5 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c5 (by decide)
private theorem w421_cv2_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c6 (by decide)
private theorem w421_cv2_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c2 w421_c7 (by decide)
private theorem w421_cv3_4 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c4 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c4 (by decide)
private theorem w421_cv3_5 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c5 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c5 (by decide)
private theorem w421_cv3_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c6 (by decide)
private theorem w421_cv3_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c3 w421_c7 (by decide)
private theorem w421_cv4_5 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c5 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c5 (by decide)
private theorem w421_cv4_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c6 (by decide)
private theorem w421_cv4_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c4 w421_c7 (by decide)
private theorem w421_cv5_6 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c5 w421_c6 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c5 w421_c6 (by decide)
private theorem w421_cv5_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c5 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c5 w421_c7 (by decide)
private theorem w421_cv6_7 : CrossValid 4 2 1 (by decide) (by decide) (by decide) w421_c6 w421_c7 :=
  checkCrossPairs_sound 4 2 1 (by decide) (by decide) (by decide) w421_c6 w421_c7 (by decide)
theorem witness421_valid_6col :
    ValidColoredConfig 4 2 1 (by decide) (by decide) (by decide) witness421 :=
  (valid_append 4 2 1 _ _ _ w421_v0 (valid_append 4 2 1 _ _ _ w421_v1 (valid_append 4 2 1 _ _ _ w421_v2 (valid_append 4 2 1 _ _ _ w421_v3 (valid_append 4 2 1 _ _ _ w421_v4 (valid_append 4 2 1 _ _ _ w421_v5 (valid_append 4 2 1 _ _ _ w421_v6 w421_v7 w421_cv6_7) (crossValid_append_right 4 2 1 _ _ _ w421_cv5_6 w421_cv5_7)) (crossValid_append_right 4 2 1 _ _ _ w421_cv4_5 (crossValid_append_right 4 2 1 _ _ _ w421_cv4_6 w421_cv4_7))) (crossValid_append_right 4 2 1 _ _ _ w421_cv3_4 (crossValid_append_right 4 2 1 _ _ _ w421_cv3_5 (crossValid_append_right 4 2 1 _ _ _ w421_cv3_6 w421_cv3_7)))) (crossValid_append_right 4 2 1 _ _ _ w421_cv2_3 (crossValid_append_right 4 2 1 _ _ _ w421_cv2_4 (crossValid_append_right 4 2 1 _ _ _ w421_cv2_5 (crossValid_append_right 4 2 1 _ _ _ w421_cv2_6 w421_cv2_7))))) (crossValid_append_right 4 2 1 _ _ _ w421_cv1_2 (crossValid_append_right 4 2 1 _ _ _ w421_cv1_3 (crossValid_append_right 4 2 1 _ _ _ w421_cv1_4 (crossValid_append_right 4 2 1 _ _ _ w421_cv1_5 (crossValid_append_right 4 2 1 _ _ _ w421_cv1_6 w421_cv1_7)))))) (crossValid_append_right 4 2 1 _ _ _ w421_cv0_1 (crossValid_append_right 4 2 1 _ _ _ w421_cv0_2 (crossValid_append_right 4 2 1 _ _ _ w421_cv0_3 (crossValid_append_right 4 2 1 _ _ _ w421_cv0_4 (crossValid_append_right 4 2 1 _ _ _ w421_cv0_5 (crossValid_append_right 4 2 1 _ _ _ w421_cv0_6 w421_cv0_7)))))))

/-! #### Certified 119-Cuboid `[3, 3, 1]` Witness (Chunked for Fast Kernel Reduction) -/

def w331_c0 : List BoxRec := [
  ⟨9, 8, 2, 4⟩, ⟨10, 7, 1, 3⟩, ⟨7, 9, 1, 2⟩, ⟨7, 6, 1, 1⟩, ⟨6, 8, 2, 3⟩,
  ⟨8, 5, 2, 0⟩, ⟨8, 11, 2, 0⟩, ⟨10, 10, 1, 1⟩, ⟨8, 8, 0, 0⟩, ⟨8, 9, 3, 2⟩,
  ⟨11, 5, 2, 2⟩, ⟨12, 8, 2, 0⟩, ⟨11, 11, 2, 3⟩, ⟨11, 7, 3, 1⟩, ⟨11, 10, 3, 5⟩,
  ⟨10, 8, 4, 3⟩, ⟨10, 4, 1, 5⟩, ⟨13, 9, 1, 2⟩, ⟨9, 11, 0, 4⟩, ⟨13, 12, 1, 0⟩
]

def w331_c1 : List BoxRec := [
  ⟨10, 13, 1, 5⟩, ⟨7, 12, 1, 3⟩, ⟨6, 11, 0, 1⟩, ⟨7, 3, 1, 2⟩, ⟨14, 11, 2, 1⟩,
  ⟨8, 14, 0, 2⟩, ⟨11, 14, 0, 1⟩, ⟨6, 5, 0, 3⟩, ⟨14, 9, 3, 3⟩, ⟨5, 5, 2, 5⟩,
  ⟨4, 7, 1, 0⟩, ⟨5, 8, 0, 5⟩, ⟨4, 10, 1, 4⟩, ⟨5, 11, 2, 1⟩, ⟨4, 4, 1, 4⟩,
  ⟨6, 2, 2, 1⟩, ⟨7, 3, 3, 4⟩, ⟨3, 8, 2, 2⟩, ⟨5, 6, 3, 1⟩, ⟨9, 5, 4, 2⟩
]

def w331_c2 : List BoxRec := [
  ⟨5, 9, 3, 0⟩, ⟨7, 8, 4, 4⟩, ⟨6, 5, 4, 0⟩, ⟨4, 3, 3, 3⟩, ⟨8, 7, 5, 1⟩,
  ⟨12, 14, 2, 4⟩, ⟨9, 14, 2, 1⟩, ⟨10, 13, 3, 2⟩, ⟨10, 16, 1, 0⟩, ⟨7, 15, 1, 4⟩,
  ⟨6, 14, 2, 2⟩, ⟨9, 11, 4, 1⟩, ⟨7, 12, 3, 3⟩, ⟨4, 13, 1, 5⟩, ⟨13, 13, 3, 0⟩,
  ⟨12, 11, 4, 4⟩, ⟨2, 5, 2, 1⟩, ⟨3, 2, 2, 2⟩, ⟨5, 14, 0, 0⟩, ⟨3, 11, 0, 3⟩
]

def w331_c3 : List BoxRec := [
  ⟨13, 15, 1, 3⟩, ⟨15, 14, 2, 2⟩, ⟨14, 6, 3, 4⟩, ⟨13, 8, 4, 0⟩, ⟨12, 5, 4, 5⟩,
  ⟨6, 11, 4, 5⟩, ⟨11, 6, 5, 4⟩, ⟨11, 9, 5, 2⟩, ⟨8, 10, 5, 0⟩, ⟨15, 5, 4, 3⟩,
  ⟨16, 8, 4, 2⟩, ⟨14, 7, 5, 1⟩, ⟨4, 8, 4, 2⟩, ⟨15, 11, 4, 1⟩, ⟨16, 13, 3, 5⟩,
  ⟨14, 10, 5, 3⟩, ⟨11, 12, 5, 5⟩, ⟨5, 10, 5, 3⟩, ⟨11, 14, 4, 3⟩, ⟨14, 14, 4, 2⟩
]

def w331_c4 : List BoxRec := [
  ⟨12, 16, 3, 1⟩, ⟨15, 16, 3, 4⟩, ⟨8, 14, 4, 0⟩, ⟨9, 16, 3, 5⟩, ⟨8, 17, 2, 3⟩,
  ⟨6, 15, 3, 1⟩, ⟨8, 13, 5, 2⟩, ⟨2, 8, 0, 2⟩, ⟨1, 6, 1, 3⟩, ⟨3, 5, 0, 1⟩,
  ⟨1, 3, 1, 0⟩, ⟨4, 12, 3, 4⟩, ⟨2, 9, 3, 5⟩, ⟨3, 11, 4, 1⟩, ⟨5, 14, 4, 2⟩,
  ⟨3, 14, 2, 3⟩, ⟨4, 16, 1, 1⟩, ⟨5, 17, 2, 0⟩, ⟨4, 1, 1, 5⟩, ⟨5, 2, 0, 0⟩
]

def w331_c5 : List BoxRec := [
  ⟨7, 18, 1, 2⟩, ⟨9, 17, 0, 3⟩, ⟨6, 17, 0, 5⟩, ⟨10, 11, 6, 1⟩, ⟨7, 12, 6, 5⟩,
  ⟨8, 4, 5, 5⟩, ⟨11, 3, 5, 1⟩, ⟨14, 4, 5, 0⟩, ⟨13, 11, 6, 0⟩, ⟨10, 17, 4, 4⟩,
  ⟨9, 16, 5, 1⟩, ⟨13, 17, 4, 5⟩, ⟨12, 15, 5, 0⟩, ⟨10, 14, 6, 3⟩, ⟨7, 15, 6, 4⟩,
  ⟨12, 18, 5, 2⟩, ⟨10, 17, 6, 5⟩, ⟨15, 13, 5, 4⟩, ⟨17, 14, 4, 0⟩
]

def witness331 : List BoxRec := w331_c0 ++ (w331_c1 ++ (w331_c2 ++ (w331_c3 ++ (w331_c4 ++ (w331_c5)))))
theorem witness331_length : witness331.length = 119 := by
  unfold witness331
  simp only [List.length_append]
  decide
private theorem w331_e0 : countAllEdges 3 3 1 w331_c0 = 64 := by decide
private theorem w331_e1 : countAllEdges 3 3 1 w331_c1 = 38 := by decide
private theorem w331_e2 : countAllEdges 3 3 1 w331_c2 = 35 := by decide
private theorem w331_e3 : countAllEdges 3 3 1 w331_c3 = 42 := by decide
private theorem w331_e4 : countAllEdges 3 3 1 w331_c4 = 30 := by decide
private theorem w331_e5 : countAllEdges 3 3 1 w331_c5 = 31 := by decide
private theorem w331_ce0_1 : countCrossEdges 3 3 1 w331_c0 w331_c1 = 48 := by decide
private theorem w331_ce0_2 : countCrossEdges 3 3 1 w331_c0 w331_c2 = 22 := by decide
private theorem w331_ce0_3 : countCrossEdges 3 3 1 w331_c0 w331_c3 = 13 := by decide
private theorem w331_ce0_4 : countCrossEdges 3 3 1 w331_c0 w331_c4 = 0 := by decide
private theorem w331_ce0_5 : countCrossEdges 3 3 1 w331_c0 w331_c5 = 0 := by decide
private theorem w331_ce1_2 : countCrossEdges 3 3 1 w331_c1 w331_c2 = 45 := by decide
private theorem w331_ce1_3 : countCrossEdges 3 3 1 w331_c1 w331_c3 = 11 := by decide
private theorem w331_ce1_4 : countCrossEdges 3 3 1 w331_c1 w331_c4 = 20 := by decide
private theorem w331_ce1_5 : countCrossEdges 3 3 1 w331_c1 w331_c5 = 5 := by decide
private theorem w331_ce2_3 : countCrossEdges 3 3 1 w331_c2 w331_c3 = 32 := by decide
private theorem w331_ce2_4 : countCrossEdges 3 3 1 w331_c2 w331_c4 = 35 := by decide
private theorem w331_ce2_5 : countCrossEdges 3 3 1 w331_c2 w331_c5 = 8 := by decide
private theorem w331_ce3_4 : countCrossEdges 3 3 1 w331_c3 w331_c4 = 17 := by decide
private theorem w331_ce3_5 : countCrossEdges 3 3 1 w331_c3 w331_c5 = 29 := by decide
private theorem w331_ce4_5 : countCrossEdges 3 3 1 w331_c4 w331_c5 = 16 := by decide
theorem witness331_edge_count : countAllEdges 3 3 1 witness331 = 541 := by
  unfold witness331
  simp only [countAllEdges_append, countCrossEdges_append_right, w331_e0, w331_e1, w331_e2, w331_e3, w331_e4, w331_e5, w331_ce0_1, w331_ce0_2, w331_ce0_3, w331_ce0_4, w331_ce0_5, w331_ce1_2, w331_ce1_3, w331_ce1_4, w331_ce1_5, w331_ce2_3, w331_ce2_4, w331_ce2_5, w331_ce3_4, w331_ce3_5, w331_ce4_5]
private theorem w331_v0 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c0 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 (by decide)
private theorem w331_v1 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c1 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c1 (by decide)
private theorem w331_v2 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c2 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c2 (by decide)
private theorem w331_v3 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c3 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c3 (by decide)
private theorem w331_v4 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c4 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c4 (by decide)
private theorem w331_v5 : ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) w331_c5 :=
  checkAllPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c5 (by decide)
private theorem w331_cv0_1 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c1 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c1 (by decide)
private theorem w331_cv0_2 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c2 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c2 (by decide)
private theorem w331_cv0_3 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c3 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c3 (by decide)
private theorem w331_cv0_4 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c4 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c4 (by decide)
private theorem w331_cv0_5 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c5 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c0 w331_c5 (by decide)
private theorem w331_cv1_2 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c2 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c2 (by decide)
private theorem w331_cv1_3 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c3 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c3 (by decide)
private theorem w331_cv1_4 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c4 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c4 (by decide)
private theorem w331_cv1_5 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c5 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c1 w331_c5 (by decide)
private theorem w331_cv2_3 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c3 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c3 (by decide)
private theorem w331_cv2_4 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c4 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c4 (by decide)
private theorem w331_cv2_5 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c5 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c2 w331_c5 (by decide)
private theorem w331_cv3_4 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c3 w331_c4 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c3 w331_c4 (by decide)
private theorem w331_cv3_5 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c3 w331_c5 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c3 w331_c5 (by decide)
private theorem w331_cv4_5 : CrossValid 3 3 1 (by decide) (by decide) (by decide) w331_c4 w331_c5 :=
  checkCrossPairs_sound 3 3 1 (by decide) (by decide) (by decide) w331_c4 w331_c5 (by decide)
theorem witness331_valid_6col :
    ValidColoredConfig 3 3 1 (by decide) (by decide) (by decide) witness331 :=
  (valid_append 3 3 1 _ _ _ w331_v0 (valid_append 3 3 1 _ _ _ w331_v1 (valid_append 3 3 1 _ _ _ w331_v2 (valid_append 3 3 1 _ _ _ w331_v3 (valid_append 3 3 1 _ _ _ w331_v4 w331_v5 w331_cv4_5) (crossValid_append_right 3 3 1 _ _ _ w331_cv3_4 w331_cv3_5)) (crossValid_append_right 3 3 1 _ _ _ w331_cv2_3 (crossValid_append_right 3 3 1 _ _ _ w331_cv2_4 w331_cv2_5))) (crossValid_append_right 3 3 1 _ _ _ w331_cv1_2 (crossValid_append_right 3 3 1 _ _ _ w331_cv1_3 (crossValid_append_right 3 3 1 _ _ _ w331_cv1_4 w331_cv1_5)))) (crossValid_append_right 3 3 1 _ _ _ w331_cv0_1 (crossValid_append_right 3 3 1 _ _ _ w331_cv0_2 (crossValid_append_right 3 3 1 _ _ _ w331_cv0_3 (crossValid_append_right 3 3 1 _ _ _ w331_cv0_4 w331_cv0_5)))))

end CuboidChromaticCert
