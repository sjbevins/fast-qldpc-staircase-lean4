module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.LocalExp
public import FastQLDPC.Distance.LocalHall
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# Single-Bit Flip Identities, Syndrome Bounds, and Ceiling Lemmas (`Distance.LocalSquares`)

Provides single-bit shift weight identities (`flip_X_matWt`, `flip_Y_matWt`), syndrome shift
invariance (`syndrome_eq_shifted`), unique-neighbor syndrome lower bound
(`unique_neighbor_syndrome_bound`), and the ceiling spillover bounds (`ceil_bound_A`,
`ceil_bound_B`) for Theorem III.3 (`Distance.LocalCleaning`).
-/

@[expose] public section

namespace FastQLDPC
noncomputable section

/-- Cleaning shifts preserve the 2-cell syndrome `MA * X + Y * MB`. -/
lemma syndrome_eq_shifted {G : Type*} [Group G] {a0 a1 b0 b1 : ℕ}
    (MA : RMat G a1 a0) (MB : RMat G b0 b1)
    (X : RMat G a0 b1) (Y : RMat G a1 b0) (Z : RMat G a0 b0) :
    MA * X + Y * MB = MA * (X + Z * MB) + (Y + MA * Z) * MB := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 : (MA * X + MA * (Z * MB)) + (Y * MB + MA * (Z * MB)) =
      (MA * X + Y * MB) + (MA * (Z * MB) + MA * (Z * MB)) := by abel
  rw [h1, rMat_add_self, add_zero]

/-- Support characterization of a single basis matrix entry. -/
lemma single_single_coeff_ne_zero {G : Type*} [DecidableEq G] {m n : ℕ}
    (i0 : Fin m) (j0 : Fin n) (g0 : G) (i : Fin m) (j : Fin n) (g : G) :
    (Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) i j).coeff g ≠ 0 ↔
      i = i0 ∧ j = j0 ∧ g = g0 := by
  by_cases hi : i0 = i <;> by_cases hj : j0 = j
  · subst hi hj
    simp only [Matrix.single_apply, and_self, ↓reduceIte, true_and]
    change Finsupp.single g0 (1 : ZMod 2) g ≠ 0 ↔ g = g0
    simp [Finsupp.single_apply, eq_comm]
  · simp [hj, eq_comm]
  · simp [hi, eq_comm]
  · simp [hi, eq_comm]

/-- Exact Hamming weight change when adding an indicator matrix over `ZMod 2`. -/
lemma matWt_add_ind {G : Type*} [Fintype G] {m n : ℕ} (A B : RMat G m n)
    (p : Fin m × Fin n × G → Prop) [DecidablePred p]
    (hB : ∀ i j g, (B i j).coeff g = if p (i, j, g) then 1 else 0) :
    matWt (A + B) + 2 * (Finset.univ.filter (fun t : Fin m × Fin n × G =>
      p t ∧ (A t.1 t.2.1).coeff t.2.2 ≠ 0)).card =
    matWt A + (Finset.univ.filter p).card := by
  rw [← matWt_eq_card_filter (A + B), ← matWt_eq_card_filter A]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i, j, g⟩ _ => ?_
  have h1 : ((A + B) i j).coeff g = (A i j).coeff g + if p (i, j, g) then 1 else 0 := by
    change (A i j).coeff g + (B i j).coeff g = _; rw [hB i j g]
  rw [h1]
  by_cases hp : p (i, j, g)
  · simp only [hp, ↓reduceIte, true_and]; generalize (A i j).coeff g = b; fin_cases b <;> decide
  · simp [hp]

/-- Exact weight change of `X'` under a single-bit shift `(i0, j0, g0)`. -/
lemma flip_X_matWt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a0 b0 b1 wRight wLeft : ℕ}
    (ZB : FreeGBipartiteGraph G b0 b1) (hBb : ZB.IsBiregular wRight wLeft)
    (X' : RMat G a0 b1) (i0 : Fin a0) (j0 : Fin b0) (g0 : G) :
    let _ := ZB.decAdj
    matWt (X' + Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) * graphRightMat ZB) +
      2 * (Finset.univ.filter (fun x : G × Fin b1 =>
        ZB.adj (g0, j0) x ∧ (X' i0 x.2).coeff x.1 ≠ 0)).card =
    matWt X' + wRight := by
  let _ := ZB.decAdj; dsimp only
  let p : Fin a0 × Fin b1 × G → Prop := fun t => t.1 = i0 ∧ ZB.adj (g0, j0) (t.2.2, t.2.1)
  have hB : ∀ i j' g, ((Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) *
      graphRightMat ZB) i j').coeff g = if p (i, j', g) then 1 else 0 := fun i j' g => by
    rw [mul_graphRightMat_coeff]
    have hF : Finset.univ.filter (fun q : G × Fin b0 =>
        (Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) i q.2).coeff q.1 ≠ 0 ∧
          ZB.adj q (g, j')) = if p (i, j', g) then {(g0, j0)} else ∅ := by
      ext ⟨h, j⟩; simp only [single_single_coeff_ne_zero]; split_ifs with hc
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, hj, hg⟩, _⟩ => ⟨hg, hj⟩, by rintro ⟨rfl, rfl⟩; exact ⟨⟨hc.1, rfl, rfl⟩, hc.2⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨rfl, rfl, rfl⟩, ha⟩; exact hc ⟨rfl, ha⟩
    rw [hF]; split_ifs <;> simp
  have hSlice : ∀ q : G × Fin b1 → Prop, [DecidablePred q] →
      (Finset.univ.filter (fun t : Fin a0 × Fin b1 × G => t.1 = i0 ∧ q (t.2.2, t.2.1))).card =
        (Finset.univ.filter q).card := fun q _ => by
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i0]
    · rw [Fintype.sum_prod_type]; simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDeg : (Finset.univ.filter (fun t : Fin a0 × Fin b1 × G =>
      p t ∧ (X' t.1 t.2.1).coeff t.2.2 ≠ 0)).card =
      (Finset.univ.filter (fun x : G × Fin b1 =>
        ZB.adj (g0, j0) x ∧ (X' i0 x.2).coeff x.1 ≠ 0)).card := by
    rw [← hSlice (fun x => ZB.adj (g0, j0) x ∧ (X' i0 x.2).coeff x.1 ≠ 0)]
    congr 1; ext ⟨i, j', g⟩; simp only [p, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨⟨rfl, ha⟩, hx⟩; exact ⟨rfl, ha, hx⟩,
      by rintro ⟨rfl, ha, hx⟩; exact ⟨⟨rfl, ha⟩, hx⟩⟩
  have hW : (Finset.univ.filter p).card = wRight := by
    rw [← hBb.1 (g0, j0)]; exact hSlice (ZB.adj (g0, j0) ·)
  simpa [hDeg, hW] using matWt_add_ind X' _ p hB

/-- Exact weight change of `Y'` under a single-bit shift `(i0, j0, g0)`. -/
lemma flip_Y_matWt {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a0 a1 b0 wDown wUp : ℕ}
    (ZA : FreeGBipartiteGraph G a0 a1) (hAb : ZA.IsBiregular wDown wUp)
    (Y' : RMat G a1 b0) (i0 : Fin a0) (j0 : Fin b0) (g0 : G) :
    let _ := ZA.decAdj
    matWt (Y' + graphLeftMat ZA * Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2))) +
      2 * (Finset.univ.filter (fun y : G × Fin a1 =>
        ZA.adj (g0⁻¹, i0) y ∧ (Y' y.2 j0).coeff y.1⁻¹ ≠ 0)).card =
    matWt Y' + wDown := by
  let _ := ZA.decAdj; dsimp only
  let p : Fin a1 × Fin b0 × G → Prop := fun t => t.2.1 = j0 ∧ ZA.adj (g0⁻¹, i0) (t.2.2⁻¹, t.1)
  have hB : ∀ i' j g, ((graphLeftMat ZA *
      Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2))) i' j).coeff g =
      if p (i', j, g) then 1 else 0 := fun i' j g => by
    rw [graphLeftMat_mul_coeff]
    have hF : Finset.univ.filter (fun q : G × Fin a0 =>
        (Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) q.2 j).coeff q.1⁻¹ ≠ 0 ∧
          ZA.adj q (g⁻¹, i')) = if p (i', j, g) then {(g0⁻¹, i0)} else ∅ := by
      ext ⟨h, i⟩; simp only [single_single_coeff_ne_zero, inv_eq_iff_eq_inv]; split_ifs with hc
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨hi, _, hg⟩, _⟩ => ⟨hg, hi⟩, by rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hc.1, rfl⟩, hc.2⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨rfl, rfl, rfl⟩, ha⟩; exact hc ⟨rfl, ha⟩
    rw [hF]; split_ifs <;> simp
  have hSlice : ∀ q : G × Fin a1 → Prop, [DecidablePred q] →
      (Finset.univ.filter (fun t : Fin a1 × Fin b0 × G => t.2.1 = j0 ∧ q (t.2.2⁻¹, t.1))).card =
        (Finset.univ.filter q).card := fun q _ => by
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j0]
    · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => by simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDeg : (Finset.univ.filter (fun t : Fin a1 × Fin b0 × G =>
      p t ∧ (Y' t.1 t.2.1).coeff t.2.2 ≠ 0)).card =
      (Finset.univ.filter (fun y : G × Fin a1 =>
        ZA.adj (g0⁻¹, i0) y ∧ (Y' y.2 j0).coeff y.1⁻¹ ≠ 0)).card := by
    rw [← hSlice (fun y => ZA.adj (g0⁻¹, i0) y ∧ (Y' y.2 j0).coeff y.1⁻¹ ≠ 0)]
    congr 1; ext ⟨i', j, g⟩; simp only [p, Finset.mem_filter, Finset.mem_univ, true_and, inv_inv]
    exact ⟨by rintro ⟨⟨rfl, ha⟩, hy⟩; exact ⟨rfl, ha, hy⟩,
      by rintro ⟨rfl, ha, hy⟩; exact ⟨⟨rfl, ha⟩, hy⟩⟩
  have hW : (Finset.univ.filter p).card = wDown := by
    rw [← hAb.1 (g0⁻¹, i0)]; exact hSlice (ZA.adj (g0⁻¹, i0) ·)
  simpa [hDeg, hW] using matWt_add_ind Y' _ p hB

/-- Unique-neighbor syndrome lower bound in terms of colliding 2-cells `NA ∩ NB`. -/
lemma unique_neighbor_syndrome_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b0 b1 wDown wUp wRight wLeft : ℕ} {cDown cRight epsDown epsRight : ℝ}
    (ZA : FreeGBipartiteGraph G a0 a1) (ZB : FreeGBipartiteGraph G b0 b1)
    (heD : epsDown = (96 : ℝ)⁻¹) (heR_le96 : epsRight ≤ (96 : ℝ)⁻¹)
    (hAb : ZA.IsBiregular wDown wUp) (hAl : ZA.IsTwoSidedLossless wDown wUp cDown epsDown)
    (hBb : ZB.IsBiregular wRight wLeft) (hBl : ZB.IsTwoSidedLossless wRight wLeft cRight epsRight)
    (X' : RMat G a0 b1) (Y' : RMat G a1 b0)
    (hX'_small : (matWt X' : ℝ) < cDown * (Fintype.card G * a0 : ℝ))
    (hY'_small : (matWt Y' : ℝ) < cRight * (Fintype.card G * b0 : ℝ)) :
    let _ := ZA.decAdj; let _ := ZB.decAdj
    let NA : Finset (Fin a1 × Fin b1 × G) := Finset.univ.filter fun s =>
      ∃ p : G × Fin a0, (X' p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1)
    let NB : Finset (Fin a1 × Fin b1 × G) := Finset.univ.filter fun s =>
      ∃ q : G × Fin b0, (Y' s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1)
    47 * wDown * matWt X' + 47 * wRight * matWt Y' ≤
      48 * matWt (graphLeftMat ZA * X' + Y' * graphRightMat ZB) + 96 * (NA ∩ NB).card := by
  let _ := ZA.decAdj; let _ := ZB.decAdj; dsimp only
  let S' := graphLeftMat ZA * X' + Y' * graphRightMat ZB
  let cntA (s : Fin a1 × Fin b1 × G) := (Finset.univ.filter (fun p : G × Fin a0 =>
    (X' p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))).card
  let cntB (s : Fin a1 × Fin b1 × G) := (Finset.univ.filter (fun q : G × Fin b0 =>
    (Y' s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))).card
  let U1_A := Finset.univ.filter (fun s => cntA s = 1)
  let U1_B := Finset.univ.filter (fun s => cntB s = 1)
  let NA := Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
    ∃ p : G × Fin a0, (X' p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))
  let NB := Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
    ∃ q : G × Fin b0, (Y' s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))
  have hZeroA : ∀ s, s ∉ NA → cntA s = 0 := fun s hs => Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun p _ hp => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩))
  have hZeroB : ∀ s, s ∉ NB → cntB s = 0 := fun s hs => Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun q _ hq => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq⟩))
  have hU1A_sub : U1_A ⊆ NA := fun s hs => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < cntA s by have := (Finset.mem_filter.mp hs).2; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, (Finset.mem_filter.mp hp).2⟩
  have hU1B_sub : U1_B ⊆ NB := fun s hs => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < cntB s by have := (Finset.mem_filter.mp hs).2; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, (Finset.mem_filter.mp hq).2⟩
  have hDisj : Disjoint (U1_A \ NB) (U1_B \ NA) := Finset.disjoint_left.mpr fun s h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (hU1A_sub (Finset.mem_sdiff.mp h1).1)
  have hSubS : (U1_A \ NB) ∪ (U1_B \ NA) ⊆
      Finset.univ.filter (fun s : Fin a1 × Fin b1 × G => (S' s.1 s.2.1).coeff s.2.2 ≠ 0) := by
    intro s hs; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ((graphLeftMat ZA * X') s.1 s.2.1).coeff s.2.2 +
      ((Y' * graphRightMat ZB) s.1 s.2.1).coeff s.2.2 ≠ 0
    rw [graphLeftMat_mul_coeff, mul_graphRightMat_coeff]
    change (cntA s : ZMod 2) + (cntB s : ZMod 2) ≠ 0
    rcases Finset.mem_union.mp hs with h | h
    · rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2,
        hZeroB s (Finset.mem_sdiff.mp h).2]; decide
    · rw [hZeroA s (Finset.mem_sdiff.mp h).2,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2]; decide
  have hDiffSum : (U1_A \ NB).card + (U1_B \ NA).card ≤ matWt S' := by
    rw [← Finset.card_union_of_disjoint hDisj, ← matWt_eq_card_filter]; exact Finset.card_le_card hSubS
  have hAs : U1_A.card ≤ (U1_A \ NB).card + (NA ∩ NB).card := le_trans (Finset.card_le_card fun s hs =>
    if hB : s ∈ NB then Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hU1A_sub hs, hB⟩)
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hB⟩)) (Finset.card_union_le _ _)
  have hBs : U1_B.card ≤ (U1_B \ NA).card + (NA ∩ NB).card := le_trans (Finset.card_le_card fun s hs =>
    if hA : s ∈ NA then Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hA, hU1B_sub hs⟩)
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hA⟩)) (Finset.card_union_le _ _)
  have hA := card_unique_left_ge ZA (le_of_eq heD) hAb hAl X' hX'_small
  have hB := card_unique_right_ge ZB heR_le96 hBb hBl Y' hY'_small
  dsimp only at hA hB; dsimp only [U1_A, U1_B, cntA, cntB, S', NA, NB] at *; omega

/-- Spillover bound on `ZA`: `48 * ⌈wDown / 96⌉ ≤ wDown` when `96 ≤ wDown`. -/
lemma ceil_bound_A {wDown : ℕ} (hwD : 96 ≤ wDown) :
    48 * Nat.ceil ((96 : ℝ)⁻¹ * (wDown : ℝ)) ≤ wDown := by
  have hlt := Nat.ceil_lt_add_one (a := (96 : ℝ)⁻¹ * (wDown : ℝ)) (by positivity)
  have hwDR : (96 : ℝ) ≤ (wDown : ℝ) := by exact_mod_cast hwD
  have hnat : 48 * Nat.ceil ((96 : ℝ)⁻¹ * (wDown : ℝ)) < wDown := by
    exact_mod_cast (by nlinarith : (48 : ℝ) * (Nat.ceil ((96 : ℝ)⁻¹ * (wDown : ℝ)) : ℝ) < wDown)
  omega

/-- Spillover bound on `ZB`: `24 * wUp * ⌈wRight / (48 wUp)⌉ ≤ wRight` when `48 wUp ≤ wRight`. -/
lemma ceil_bound_B {wUp wRight : ℕ} (hwU : 1 ≤ wUp) (hwR : 48 * wUp ≤ wRight) :
    24 * wUp * Nat.ceil ((48 * (wUp : ℝ))⁻¹ * (wRight : ℝ)) ≤ wRight := by
  have hwU_pos : (0 : ℝ) < (wUp : ℝ) := by exact_mod_cast (by omega : 0 < wUp)
  have hlt := Nat.ceil_lt_add_one (a := (48 * (wUp : ℝ))⁻¹ * (wRight : ℝ)) (by positivity)
  have hwRR : 48 * (wUp : ℝ) ≤ (wRight : ℝ) := by exact_mod_cast hwR
  have hinv : 24 * (wUp : ℝ) * ((48 * (wUp : ℝ))⁻¹ * (wRight : ℝ)) = (wRight : ℝ) / 2 := by
    field_simp [ne_of_gt hwU_pos]; ring
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 24 * (wUp : ℝ))
  have hnat : 24 * wUp * Nat.ceil ((48 * (wUp : ℝ))⁻¹ * (wRight : ℝ)) < wRight := by
    exact_mod_cast (by nlinarith :
      (24 * (wUp : ℝ)) * (Nat.ceil ((48 * (wUp : ℝ))⁻¹ * (wRight : ℝ)) : ℝ) < wRight)
  omega
end
end FastQLDPC
end
