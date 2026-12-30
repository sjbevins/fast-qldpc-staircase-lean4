module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.LocalExp
public import FastQLDPC.Distance.LocalHall
public import FastQLDPC.Distance.LocalSquares
public import FastQLDPC.Distance.LocalBounds

set_option autoImplicit false

/-!
# Lemma III.2 & Theorem III.3: Local Expansion and Quantitative Cleaning

1. Closes the vacuous `wUp = 1` threshold regime (`T0 < 1`).
2. Proves Lemma III.2 local expansion `90 |W| ≤ |M_A W|, |W M_B|` via `Distance.LocalHall`.
3. Runs normalized greedy potential descent `Φ(Z) = wDown |X'| + wRight |Y'|` preserving
   `90 |Z| ≤ |Y| + |Y'|` and local minimality.
4. Combines unique-neighbor expansion with Hall ownership three-set square collision
   counting (`collision_three_set_bound`) to conclude `24 (|X'| + |Y'|) ≤ |S|`.
-/

@[expose] public section

namespace FastQLDPC

/-- Scalar bound ensuring greedy descent preserves `|Z| + 1 < cDown |G| a0`. -/
private lemma shift_small_after_step {a0 wDown wUp wRight umin wmin wmax nG nZ nX nY nX' nY' : ℕ}
    {cDown cmin : ℝ} (hwD : 96 ≤ wDown) (hwR : 48 * wUp ≤ wRight) (hcD : 0 < cDown)
    (hc_le : cmin ≤ cDown) (hu_pos : 1 ≤ umin) (hu_le : umin ≤ a0) (hnG : 1 ≤ nG)
    (hw_le : wmin ≤ wmax) (hwm_U : wmin ≤ wUp) (hwD_max : wDown ≤ wmax) (hwR_max : wRight ≤ wmax)
    (hwR_pos : 0 < wRight)
    (h1T0 : (1 : ℝ) ≤ cmin * (umin : ℝ) * (wmin : ℝ) * (nG : ℝ) / (2 * (wmax : ℝ) ^ 2))
    (hXY : (nX + nY : ℝ) ≤ cmin * (umin : ℝ) * (wmin : ℝ) * (nG : ℝ) / (2 * (wmax : ℝ) ^ 2))
    (hΦ : wDown * nX' + wRight * nY' ≤ wDown * nX + wRight * nY) (h90 : 90 * nZ ≤ nY + nY') :
    ((nZ + 1 : ℕ) : ℝ) < cDown * ((nG : ℝ) * (a0 : ℝ)) := by
  set T0 := cmin * (umin : ℝ) * (wmin : ℝ) * (nG : ℝ) / (2 * (wmax : ℝ) ^ 2)
  set S := cDown * ((nG : ℝ) * (a0 : ℝ))
  have hw96 : (96 : ℝ) ≤ (wmax : ℝ) := by exact_mod_cast le_trans hwD hwD_max
  have ha0 : (0 : ℝ) < a0 := by exact_mod_cast Nat.lt_of_lt_of_le hu_pos hu_le
  have hG : (0 : ℝ) < nG := by exact_mod_cast hnG
  have hS_pos : 0 < S := by positivity
  have hcuG : cmin * (umin : ℝ) * (nG : ℝ) ≤ S := by
    have := mul_le_mul hc_le (by exact_mod_cast hu_le : (umin : ℝ) ≤ a0)
      (Nat.cast_nonneg _) (le_of_lt hcD)
    nlinarith [Nat.cast_nonneg (α := ℝ) nG]
  have hT0_192 : T0 ≤ S / 192 := by
    have hnum := mul_le_mul hcuG (by exact_mod_cast hw_le : (wmin : ℝ) ≤ wmax)
      (Nat.cast_nonneg _) (le_of_lt hS_pos)
    have h2 : T0 * (2 * (wmax : ℝ) ^ 2) = cmin * (umin : ℝ) * (wmin : ℝ) * (nG : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    have hT0_ub : T0 ≤ S / (2 * (wmax : ℝ)) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    exact le_trans hT0_ub (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hnY_le : (nY : ℝ) ≤ S / 192 :=
    le_trans (le_trans (by exact_mod_cast Nat.le_add_left nY nX) hXY) hT0_192
  have hT0_wR : (wmax : ℝ) * T0 ≤ (wRight : ℝ) * (S / 192) := by
    have hw48 : 48 * (wmin : ℝ) ≤ (wRight : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_left 48 hwm_U) hwR
    have hnum2 := mul_le_mul hcuG (by linarith : (wmin : ℝ) ≤ (wRight : ℝ) / 48)
      (Nat.cast_nonneg _) (le_of_lt hS_pos)
    have h2 : (wmax : ℝ) * T0 * (2 * (wmax : ℝ)) = cmin * (umin : ℝ) * (wmin : ℝ) * (nG : ℝ) := by
      dsimp [T0]; field_simp
    have hT0_nn : 0 ≤ (wmax : ℝ) * T0 := mul_nonneg (by positivity) (le_trans zero_le_one h1T0)
    nlinarith
  have hnY'_le : (nY' : ℝ) ≤ S / 192 := by
    have hΦR : (wDown : ℝ) * (nX' : ℝ) + (wRight : ℝ) * (nY' : ℝ) ≤
        (wDown : ℝ) * (nX : ℝ) + (wRight : ℝ) * (nY : ℝ) := by exact_mod_cast hΦ
    have hwR_nY' : (wRight : ℝ) * (nY' : ℝ) ≤ (wmax : ℝ) * T0 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) nX', Nat.cast_nonneg (α := ℝ) nX,
        Nat.cast_nonneg (α := ℝ) nY, Nat.cast_nonneg (α := ℝ) wDown,
        (by exact_mod_cast hwD_max : (wDown : ℝ) ≤ wmax),
        (by exact_mod_cast hwR_max : (wRight : ℝ) ≤ wmax)]
    have : (0 : ℝ) < wRight := by exact_mod_cast hwR_pos
    nlinarith
  have h90R : (90 : ℝ) * (nZ : ℝ) ≤ (nY : ℝ) + (nY' : ℝ) := by exact_mod_cast h90
  push_cast; linarith

/-- **Lemma III.2 & Theorem III.3 (Local Expansion & Quantitative Cleaning)**:
    On any asymmetric lossless cell `(ZA, ZB)` with `wDown ≥ 96`, `wRight ≥ 48 wUp`,
    `epsDown = 1/96`, and `epsRight ≤ 1/(48 wUp)`, below threshold `T₀`:
    (1) `90 |W| ≤ |M_A W|, |W M_B|`;
    (2) every `(X, Y)` with `|X| + |Y| ≤ T₀` admits a cleaning shift `Z` with
    `24(|X'| + |Y'|) ≤ |S|` and `90 |Z| ≤ |Y| + |Y'|`. -/
abbrev LocalCleaningStmt : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b0 b1 wDown wUp wRight wLeft : ℕ}
    {cDown cRight epsDown epsRight : ℝ}
    (ZA : FreeGBipartiteGraph G a0 a1)
    (ZB : FreeGBipartiteGraph G b0 b1),
    1 ≤ a0 → 1 ≤ a1 → 1 ≤ b0 → 1 ≤ b1 →
    96 ≤ wDown → 1 ≤ wUp → 48 * wUp ≤ wRight → 1 ≤ wLeft →
    0 < cDown → 0 < cRight →
    epsDown = (96 : ℝ)⁻¹ →
    epsRight ≤ (48 * (wUp : ℝ))⁻¹ →
    ZA.IsBiregular wDown wUp →
    ZA.IsTwoSidedLossless wDown wUp cDown epsDown →
    ZB.IsBiregular wRight wLeft →
    ZB.IsTwoSidedLossless wRight wLeft cRight epsRight →
    let MA := graphLeftMat ZA
    let MB := graphRightMat ZB
    let cmin := min cDown cRight
    let umin := min (min a0 a1) (min b0 b1)
    let wmin := min (min wDown wUp) (min wRight wLeft)
    let wmax := max (max wDown wUp) (max wRight wLeft)
    let T0 : ℝ :=
      cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ) ^ 2)
    (∀ W : RMat G a0 b0, (matWt W : ℝ) ≤ T0 →
      90 * matWt W ≤ matWt (MA * W) ∧ 90 * matWt W ≤ matWt (W * MB)) ∧
    (∀ (X : RMat G a0 b1) (Y : RMat G a1 b0),
      (matWt X + matWt Y : ℝ) ≤ T0 →
      ∃ Z : RMat G a0 b0,
        let X' := X + Z * MB
        let Y' := Y + MA * Z
        let S := MA * X + Y * MB
        24 * (matWt X' + matWt Y') ≤ matWt S ∧
        90 * matWt Z ≤ matWt Y + matWt Y')

theorem local_quantitative_cleaning : LocalCleaningStmt := by
  intro G _ _ _ a0 a1 b0 b1 wDown wUp wRight wLeft cDown cRight epsDown epsRight
    ZA ZB ha0 ha1 hb0 hb1 hwD hwU hwR hwL hcD hcR heD heR hAb hAl hBb hBl
  dsimp only
  let MA := graphLeftMat ZA; let MB := graphRightMat ZB
  let cmin := min cDown cRight; let umin := min (min a0 a1) (min b0 b1)
  let wmin := min (min wDown wUp) (min wRight wLeft)
  let wmax := max (max wDown wUp) (max wRight wLeft)
  let T0 : ℝ := cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ) ^ 2)
  have hG : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  by_cases hwU1 : wUp = 1
  · subst hwU1
    have hT0_lt1 : T0 < 1 := wUp_one_forces_T0_lt_one ZA ha0 hwD hcD hAb (heD ▸ hAl)
    refine ⟨fun W hW => ?_, fun X Y hXY => ?_⟩
    · have hW0 : matWt W = 0 := by
        have hlt : matWt W < 1 := by exact_mod_cast lt_of_le_of_lt hW hT0_lt1
        omega
      rw [hW0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · have hXY0 : matWt X + matWt Y = 0 := by
        have hltR : ((matWt X + matWt Y : ℕ) : ℝ) < 1 := by
          push_cast; exact lt_of_le_of_lt hXY hT0_lt1
        have hlt : matWt X + matWt Y < 1 := by exact_mod_cast hltR
        omega
      refine ⟨0, ?_, ?_⟩
      · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, show matWt X = 0 by omega,
          show matWt Y = 0 by omega, add_zero, mul_zero, Nat.zero_le]
      · simp only [matWt_zero, mul_zero, Nat.zero_le]
  have hwU_ge2 : 2 ≤ wUp := by omega
  have hwR_ge96 : 96 ≤ wRight := by omega
  have heR_le96 : epsRight ≤ (96 : ℝ)⁻¹ := le_trans heR (inv_anti₀ (by norm_num) (by
    have h2 : (2 : ℝ) ≤ (wUp : ℝ) := by exact_mod_cast hwU_ge2
    linarith))
  have hwD_le : wDown ≤ wmax := le_trans (le_max_left _ _) (le_max_left _ _)
  have hwR_le : wRight ≤ wmax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwmax_pos : (0 : ℝ) < wmax := by exact_mod_cast (by omega : 0 < wmax)
  have hwmin_le_D : wmin ≤ wDown := le_trans (min_le_left _ _) (min_le_left _ _)
  have hwmin_le_R : wmin ≤ wRight := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_le_a0 : umin ≤ a0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hu_le_b0 : umin ≤ b0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hCnn : 0 ≤ cmin * (umin : ℝ) * (Fintype.card G : ℝ) := by have := lt_min hcD hcR; positivity
  have hMaxT0 : (wmax : ℝ) * T0 =
      cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ)) := by
    dsimp only [T0]; field_simp [ne_of_gt hwmax_pos]
  refine ⟨fun W hW => ?_, fun X Y hXY => ?_⟩
  · have hPotW : (wmax : ℝ) * (matWt W : ℝ) ≤
        cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hW (le_of_lt hwmax_pos)]
    have hWA : (matWt W : ℝ) < cDown * (Fintype.card G * a0 : ℝ) := by
      simpa using weight_mul_lt_side (mult := 1) hcD ha0 (by omega) (by omega) hG (min_le_left _ _)
        hu_le_a0 (le_trans hwmin_le_D hwD_le) (by omega) hCnn hPotW
    have hWB : (matWt W : ℝ) < cRight * (Fintype.card G * b0 : ℝ) := by
      simpa using weight_mul_lt_side (mult := 1) hcR hb0 (by omega) (by omega) hG (min_le_right _ _)
        hu_le_b0 (le_trans hwmin_le_R hwR_le) (by omega) hCnn hPotW
    exact ⟨matWt_left_mul_ge ZA hwD (le_of_eq heD) hAb hAl W hWA,
      matWt_right_mul_ge ZB hwR_ge96 heR_le96 hBb hBl W hWB⟩
  rcases Nat.eq_zero_or_pos (matWt X + matWt Y) with hZero | hPosXY
  · refine ⟨0, ?_, ?_⟩
    · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, show matWt X = 0 by omega,
        show matWt Y = 0 by omega, add_zero, mul_zero, Nat.zero_le]
    · simp only [matWt_zero, mul_zero, Nat.zero_le]
  have h1T0 : (1 : ℝ) ≤ T0 := le_trans (by exact_mod_cast Nat.succ_le_of_lt hPosXY) hXY
  let Φ (Z : RMat G a0 b0) : ℕ := wDown * matWt (X + Z * MB) + wRight * matWt (Y + MA * Z)
  have hDesc : ∀ (k : ℕ) (Z : RMat G a0 b0), Φ Z = k → Φ Z ≤ Φ 0 →
      90 * matWt Z ≤ matWt Y + matWt (Y + MA * Z) →
      ∃ Z' : RMat G a0 b0, Φ Z' ≤ Φ 0 ∧ 90 * matWt Z' ≤ matWt Y + matWt (Y + MA * Z') ∧
        ∀ i j g, Φ Z' ≤ Φ (Z' + Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro Z hk hΦ hZ90
      by_cases hOpt : ∀ i j g,
          Φ Z ≤ Φ (Z + Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)))
      · exact ⟨Z, hΦ, hZ90, hOpt⟩
      · push Not at hOpt; rcases hOpt with ⟨i, j, g, hLt⟩
        let E : RMat G a0 b0 := Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))
        let Z1 : RMat G a0 b0 := Z + E
        have hΦ0 : Φ Z1 ≤ Φ 0 := le_trans (le_of_lt hLt) hΦ
        have hΦz : Φ 0 = wDown * matWt X + wRight * matWt Y := by
          simp only [Φ, Matrix.zero_mul, Matrix.mul_zero, add_zero]
        have hΦstep : wDown * matWt (X + Z * MB) + wRight * matWt (Y + MA * Z) ≤
            wDown * matWt X + wRight * matWt Y := hΦz ▸ hΦ
        have hle1 : matWt Z1 ≤ matWt Z + 1 :=
          le_trans (matWt_add_le Z E) (by rw [matWt_single_single])
        have hZ1_small : (matWt Z1 : ℝ) < cDown * (Fintype.card G * a0 : ℝ) := lt_of_le_of_lt
          (by exact_mod_cast hle1)
          (shift_small_after_step hwD hwR hcD (min_le_left _ _) (by omega) hu_le_a0 hG
            (le_trans hwmin_le_D hwD_le) (le_trans (min_le_left _ _) (min_le_right _ _))
            hwD_le hwR_le (by omega) h1T0 hXY hΦstep hZ90)
        have hMA1 : 90 * matWt Z1 ≤ matWt (MA * Z1) :=
          matWt_left_mul_ge ZA hwD (le_of_eq heD) hAb hAl Z1 hZ1_small
        have hZ1_90 : 90 * matWt Z1 ≤ matWt Y + matWt (Y + MA * Z1) := by
          have hTri := matWt_add_le Y (Y + MA * Z1)
          have hEq : Y + (Y + MA * Z1) = MA * Z1 := by rw [← add_assoc, rMat_add_self, zero_add]
          rw [hEq] at hTri; omega
        exact ih (Φ Z1) (hk ▸ hLt) Z1 rfl hΦ0 hZ1_90
  rcases hDesc (Φ 0) 0 rfl le_rfl (by simp only [matWt_zero, mul_zero, Nat.zero_le]) with
    ⟨Z, hΦZ, hZ90, hLoc⟩
  let X' := X + Z * MB; let Y' := Y + MA * Z
  have hΦLe : wDown * matWt X' + wRight * matWt Y' ≤ wDown * matWt X + wRight * matWt Y := by
    simpa only [Φ, X', Y', Matrix.zero_mul, Matrix.mul_zero, add_zero] using hΦZ
  have hΦT0 : (wDown * matWt X' + wRight * matWt Y' : ℝ) ≤
      cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ)) := by
    have h1 : wDown * matWt X' + wRight * matWt Y' ≤ wmax * (matWt X + matWt Y) := by
      linarith [Nat.mul_le_mul_right (matWt X) hwD_le, Nat.mul_le_mul_right (matWt Y) hwR_le]
    have h1R : (wDown * matWt X' + wRight * matWt Y' : ℝ) ≤
        (wmax : ℝ) * (matWt X + matWt Y : ℝ) := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_left hXY (le_of_lt hwmax_pos)]
  have hPotX : (wDown : ℝ) * (matWt X' : ℝ) ≤
      cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ)) := by
    linarith [show (0 : ℝ) ≤ (wRight : ℝ) * (matWt Y' : ℝ) by positivity]
  have hPotY : (wRight : ℝ) * (matWt Y' : ℝ) ≤
      cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ)) := by
    linarith [show (0 : ℝ) ≤ (wDown : ℝ) * (matWt X' : ℝ) by positivity]
  have hX'wL := weight_mul_lt_side hcR hb0 (by omega) (by omega) hG (min_le_right _ _) hu_le_b0
    hwmin_le_D (le_trans (le_max_right _ _) (le_max_right _ _)) hCnn hPotX
  have hY'wU := weight_mul_lt_side hcD ha0 (by omega) (by omega) hG (min_le_left _ _) hu_le_a0
    hwmin_le_R (le_trans (le_max_right _ _) (le_max_left _ _)) hCnn hPotY
  have hX'_s : (matWt X' : ℝ) < cDown * (Fintype.card G * a0 : ℝ) := by
    simpa using weight_mul_lt_side (mult := 1) hcD ha0 (by omega) (by omega) hG (min_le_left _ _)
      hu_le_a0 hwmin_le_D (by omega) hCnn hPotX
  have hY'_s : (matWt Y' : ℝ) < cRight * (Fintype.card G * b0 : ℝ) := by
    simpa using weight_mul_lt_side (mult := 1) hcR hb0 (by omega) (by omega) hG (min_le_right _ _)
      hu_le_b0 hwmin_le_R (by omega) hCnn hPotY
  have hLoc' : ∀ i j g, wDown * matWt X' + wRight * matWt Y' ≤
      wDown * matWt (X' + Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)) * MB) +
      wRight * matWt (Y' + MA * Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))) := by
    intro i j g
    have h := hLoc i j g
    simp only [Φ, Matrix.add_mul, Matrix.mul_add, ← add_assoc] at h
    exact h
  have hSyn := unique_neighbor_syndrome_bound ZA ZB heD heR_le96 hAb hAl hBb hBl X' Y' hX'_s hY'_s
  have hColl := collision_three_set_bound ZA ZB hwD hwU_ge2 hwR hwL heD heR hAb hAl hBb hBl
    X' Y' hX'wL hY'wU hLoc'
  refine ⟨Z, ?_, hZ90⟩
  change 24 * (matWt X' + matWt Y') ≤ matWt (MA * X + Y * MB)
  rw [syndrome_eq_shifted MA MB X Y Z]
  change 24 * (matWt X' + matWt Y') ≤ matWt (graphLeftMat ZA * X' + Y' * graphRightMat ZB)
  dsimp only at hSyn hColl
  have h48 : 21 * wDown * matWt X' + 19 * wRight * matWt Y' ≤
      48 * matWt (graphLeftMat ZA * X' + Y' * graphRightMat ZB) := by linarith
  have hCX := Nat.mul_le_mul_right (matWt X') (by omega : 48 * 24 ≤ 21 * wDown)
  have hCY := Nat.mul_le_mul_right (matWt Y') (by omega : 48 * 24 ≤ 19 * wRight)
  omega

end FastQLDPC
end
