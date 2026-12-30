module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.LocalExp
public import FastQLDPC.Distance.LocalHall
public import FastQLDPC.Distance.LocalSquares
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# AM-GM, Side Thresholds, and 3-Set Square Collision Upper Bound (`Distance.LocalBounds`)

Provides `amgm_local_bound`, `weight_mul_lt_side`, and the Hall-ownership 3-set `(A, B, CD)`
non-Abelian square collision upper bound (`collision_three_set_bound`) for Theorem III.3 (`Distance.LocalCleaning`).
-/

@[expose] public section

namespace FastQLDPC
noncomputable section

/-- Pure-`ℕ` AM-GM consequence of local normalized minimality. -/
lemma amgm_local_bound {wDown wRight nX nY : ℕ} (hwD : 0 < wDown) (hwR : 0 < wRight)
    (hSum : wDown * nX + wRight * nY ≤ wDown * wRight) :
    4 * (nX * nY) ≤ wDown * nX + wRight * nY := by
  have h1 : (wDown * wRight) * (4 * (nX * nY)) ≤ (wDown * nX + wRight * nY) ^ 2 := by
    have hZ : (((wDown * wRight) * (4 * (nX * nY)) : ℕ) : ℤ) ≤
        (((wDown * nX + wRight * nY) ^ 2 : ℕ) : ℤ) := by
      push_cast; nlinarith [sq_nonneg ((wDown : ℤ) * (nX : ℤ) - (wRight : ℤ) * (nY : ℤ))]
    exact_mod_cast hZ
  have h2 : (wDown * nX + wRight * nY) ^ 2 ≤ (wDown * wRight) * (wDown * nX + wRight * nY) := by
    rw [sq]; exact Nat.mul_le_mul_right _ hSum
  exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) (Nat.mul_pos hwD hwR)

/-- Unified size bound converting normalized potential upper bounds to side thresholds. -/
lemma weight_mul_lt_side {cmin cTarget : ℝ} {umin dTarget wSide wmin wmax mult n cardG : ℕ}
    (hcT : 0 < cTarget) (hdT : 1 ≤ dTarget) (hwS : 1 ≤ wSide) (hwMax : 1 ≤ wmax) (hG : 0 < cardG)
    (hcLe : cmin ≤ cTarget) (huLe : umin ≤ dTarget) (hwMinLe : wmin ≤ wSide) (hMultLe : mult ≤ wmax)
    (hCnn : 0 ≤ cmin * (umin : ℝ) * (cardG : ℝ))
    (hPot : (wSide : ℝ) * (n : ℝ) ≤
      cmin * (umin : ℝ) * (wmin : ℝ) * (cardG : ℝ) / (2 * (wmax : ℝ))) :
    (n : ℝ) * (mult : ℝ) < cTarget * (cardG * dTarget : ℝ) := by
  have hwSR : (0 : ℝ) < (wSide : ℝ) := by exact_mod_cast (by omega : 0 < wSide)
  have hwMaxR : (0 : ℝ) < (wmax : ℝ) := by exact_mod_cast (by omega : 0 < wmax)
  have hGR : (0 : ℝ) < (cardG : ℝ) := by exact_mod_cast hG
  have hdTR : (0 : ℝ) < (dTarget : ℝ) := by exact_mod_cast (by omega : 0 < dTarget)
  have hS1 : (wSide : ℝ) * ((n : ℝ) * (mult : ℝ)) ≤
      (cmin * (umin : ℝ) * (wmin : ℝ) * (cardG : ℝ) / (2 * (wmax : ℝ))) * (mult : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hPot (Nat.cast_nonneg mult)]
  have hS2 : (cmin * (umin : ℝ) * (wmin : ℝ) * (cardG : ℝ) / (2 * (wmax : ℝ))) * (mult : ℝ) ≤
      (wSide : ℝ) * (cmin * (umin : ℝ) * (cardG : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul (by exact_mod_cast hwMinLe : (wmin : ℝ) ≤ wSide)
      (by exact_mod_cast hMultLe : (mult : ℝ) ≤ wmax) (Nat.cast_nonneg _) (le_of_lt hwSR)
    linarith [mul_le_mul_of_nonneg_left h1 hCnn]
  have hHalf := le_of_mul_le_mul_left (le_trans hS1 hS2) hwSR
  have hcu := mul_le_mul hcLe (by exact_mod_cast huLe : (umin : ℝ) ≤ dTarget)
    (Nat.cast_nonneg _) (le_of_lt hcT)
  have hCLe := mul_le_mul_of_nonneg_right hcu (le_of_lt hGR)
  have hpos : 0 < cTarget * (cardG * dTarget : ℝ) := by positivity
  linarith

/-- Hall ownership 3-set `(A, B, CD)` non-Abelian square collision upper bound. -/
lemma collision_three_set_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b0 b1 wDown wUp wRight wLeft : ℕ} {cDown cRight epsDown epsRight : ℝ}
    (ZA : FreeGBipartiteGraph G a0 a1) (ZB : FreeGBipartiteGraph G b0 b1)
    (hwD : 96 ≤ wDown) (hwU_ge2 : 2 ≤ wUp) (hwR : 48 * wUp ≤ wRight) (hwL : 1 ≤ wLeft)
    (heD : epsDown = (96 : ℝ)⁻¹) (heR : epsRight ≤ (48 * (wUp : ℝ))⁻¹)
    (hAb : ZA.IsBiregular wDown wUp) (hAl : ZA.IsTwoSidedLossless wDown wUp cDown epsDown)
    (hBb : ZB.IsBiregular wRight wLeft) (hBl : ZB.IsTwoSidedLossless wRight wLeft cRight epsRight)
    (X' : RMat G a0 b1) (Y' : RMat G a1 b0)
    (hX'wL : (matWt X' : ℝ) * (wLeft : ℝ) < cRight * (Fintype.card G * b0 : ℝ))
    (hY'wU : (matWt Y' : ℝ) * (wUp : ℝ) < cDown * (Fintype.card G * a0 : ℝ))
    (hLoc : ∀ (i : Fin a0) (j : Fin b0) (g : G),
      wDown * matWt X' + wRight * matWt Y' ≤
        wDown * matWt (X' + Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)) *
          graphRightMat ZB) +
        wRight * matWt (Y' + graphLeftMat ZA *
          Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)))) :
    let _ := ZA.decAdj; let _ := ZB.decAdj
    let NA : Finset (Fin a1 × Fin b1 × G) := Finset.univ.filter fun s =>
      ∃ p : G × Fin a0, (X' p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1)
    let NB : Finset (Fin a1 × Fin b1 × G) := Finset.univ.filter fun s =>
      ∃ q : G × Fin b0, (Y' s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1)
    48 * (NA ∩ NB).card ≤ 13 * wDown * matWt X' + 14 * wRight * matWt Y' := by
  let _ := ZA.decAdj; let _ := ZB.decAdj; dsimp only
  let NA := Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
    ∃ p : G × Fin a0, (X' p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))
  let NB := Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
    ∃ q : G × Fin b0, (Y' s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))
  let SX (i0 : Fin a0) := Finset.univ.filter (fun x : G × Fin b1 => (X' i0 x.2).coeff x.1 ≠ 0)
  let SY (j0 : Fin b0) := Finset.univ.filter (fun y : G × Fin a1 => (Y' y.2 j0).coeff y.1⁻¹ ≠ 0)
  have hSXSum : ∑ i0 : Fin a0, (SX i0).card = matWt X' := sum_row_card_eq_matWt X'
  have hSYSum : ∑ j0 : Fin b0, (SY j0).card = matWt Y' := sum_col_inv_card_eq_matWt Y'
  let epsB : ℝ := (48 * (wUp : ℝ))⁻¹
  let kA := Nat.ceil ((96 : ℝ)⁻¹ * (wDown : ℝ)); let kB := Nat.ceil (epsB * (wRight : ℝ))
  have hOwnX_ex : ∀ i0, ∃ owner : (G × Fin b1) → (G × Fin b0),
      (∀ x ∈ SX i0, ZB.adj (owner x) x) ∧
      (∀ u, ((SX i0).filter (fun x => ZB.adj u x ∧ owner x ≠ u)).card ≤ kB) := fun i0 => by
    have hle : (SX i0).card ≤ matWt X' := hSXSum ▸ Finset.single_le_sum
      (f := fun i => (SX i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    exact hall_ownership_partition ZB hwL hBb (isTwoSidedLossless_mono hBl heR) (SX i0)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _))
        hX'wL)
  have hOwnY_ex : ∀ j0, ∃ owner : (G × Fin a1) → (G × Fin a0),
      (∀ y ∈ SY j0, ZA.adj (owner y) y) ∧
      (∀ u, ((SY j0).filter (fun y => ZA.adj u y ∧ owner y ≠ u)).card ≤ kA) := fun j0 => by
    have hle : (SY j0).card ≤ matWt Y' := hSYSum ▸ Finset.single_le_sum
      (f := fun j => (SY j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    exact hall_ownership_partition ZA (by omega) hAb (heD ▸ hAl) (SY j0)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _))
        hY'wU)
  let ownX i0 := Classical.choose (hOwnX_ex i0); have hOXS i0 := Classical.choose_spec (hOwnX_ex i0)
  let ownY j0 := Classical.choose (hOwnY_ex j0); have hOYS j0 := Classical.choose_spec (hOwnY_ex j0)
  let OwnX (c0 : Fin a0 × Fin b0 × G) := (SX c0.1).filter (fun x => ownX c0.1 x = (c0.2.2, c0.2.1))
  let OwnY (c0 : Fin a0 × Fin b0 × G) :=
    (SY c0.2.1).filter (fun y => ownY c0.2.1 y = (c0.2.2⁻¹, c0.1))
  let SpillY (c0 : Fin a0 × Fin b0 × G) :=
    (SY c0.2.1).filter (fun y => ZA.adj (c0.2.2⁻¹, c0.1) y ∧ ownY c0.2.1 y ≠ (c0.2.2⁻¹, c0.1))
  let SpillX (c0 : Fin a0 × Fin b0 × G) :=
    (SX c0.1).filter (fun x => ZB.adj (c0.2.2, c0.2.1) x ∧ ownX c0.1 x ≠ (c0.2.2, c0.2.1))
  let ImgA : Finset (Fin a1 × Fin b1 × G) := Finset.univ.biUnion fun c0 =>
    ((OwnX c0) ×ˢ (OwnY c0)).image fun xy => (xy.2.2, xy.1.2, xy.2.1⁻¹ * c0.2.2⁻¹ * xy.1.1)
  let ImgB : Finset (Fin a1 × Fin b1 × G) := Finset.univ.biUnion fun i0 =>
    (SX i0).biUnion fun x => (SpillY (i0, (ownX i0 x).2, (ownX i0 x).1)).image
      fun y => (y.2, x.2, y.1⁻¹ * (ownX i0 x).1⁻¹ * x.1)
  let ImgCD : Finset (Fin a1 × Fin b1 × G) := Finset.univ.biUnion fun j0 =>
    (SY j0).biUnion fun y => (ZA.leftNbrs y).biUnion fun uA =>
      (SpillX (uA.2, j0, uA.1⁻¹)).image fun x => (y.2, x.2, y.1⁻¹ * uA.1 * x.1)
  have hCover : NA ∩ NB ⊆ ImgA ∪ ImgB ∪ ImgCD := by
    intro ⟨i1, j1, g2⟩ hs
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2 with ⟨⟨gXi, i0⟩, hXnz, hZA⟩
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2 with ⟨⟨gY, j0⟩, hYnz, hZB⟩
    let gX := gXi⁻¹; let g0 := gX * g2⁻¹ * gY
    have hXm : (gX, j1) ∈ SX i0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXnz⟩
    have hYm : (gY⁻¹, i1) ∈ SY j0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hYnz⟩
    have hZB0 : ZB.adj (g0, j0) (gX, j1) := by
      simpa [g0, mul_assoc] using (ZB.left_inv (gX * g2⁻¹) gY g2 j0 j1).mpr hZB
    have hZA0 : ZA.adj (g0⁻¹, i0) (gY⁻¹, i1) := by
      have h := (ZA.left_inv (gY⁻¹ * g2) gXi g2⁻¹ i0 i1).mpr hZA
      have hL : gY⁻¹ * g2 * gXi = g0⁻¹ := by simp [g0, gX, mul_inv_rev, mul_assoc]
      have hR : gY⁻¹ * g2 * g2⁻¹ = gY⁻¹ := by simp [mul_assoc]
      rwa [hL, hR] at h
    have hg2 : gY * g0⁻¹ * gX = g2 := by simp [g0, mul_inv_rev, mul_assoc]
    by_cases hOX : ownX i0 (gX, j1) = (g0, j0)
    · by_cases hOY : ownY j0 (gY⁻¹, i1) = (g0⁻¹, i0)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨(i0, j0, g0), Finset.mem_univ _, Finset.mem_image.mpr ⟨((gX, j1), (gY⁻¹, i1)),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hXm, hOX⟩,
              Finset.mem_filter.mpr ⟨hYm, hOY⟩⟩, by simp [hg2]⟩⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i0, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(gX, j1), hXm,
            Finset.mem_image.mpr ⟨(gY⁻¹, i1), ?_, by simp [hOX, hg2]⟩⟩⟩))
        dsimp only [SpillY]; rw [hOX]; exact Finset.mem_filter.mpr ⟨hYm, hZA0, hOY⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨(gY⁻¹, i1), hYm, Finset.mem_biUnion.mpr
          ⟨(g0⁻¹, i0), (mem_leftNbrs ZA _ _).mpr hZA0,
            Finset.mem_image.mpr ⟨(gX, j1), ?_, by simp [hg2]⟩⟩⟩⟩)
      dsimp only [SpillX]; rw [inv_inv]; exact Finset.mem_filter.mpr ⟨hXm, hZB0, hOX⟩
  have hOXSum : ∑ c0 : Fin a0 × Fin b0 × G, (OwnX c0).card = matWt X' := by
    rw [← hSXSum, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i0 _ =>
      (Fintype.sum_equiv (Equiv.prodComm (Fin b0) G) (fun p => (OwnX (i0, p)).card)
        (fun u => ((SX i0).filter (fun x => ownX i0 x = u)).card) fun _ => rfl).trans
        (by simpa using (Finset.card_eq_sum_card_fiberwise (f := ownX i0) (s := SX i0)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm)
  have hOYSum : ∑ c0 : Fin a0 × Fin b0 × G, (OwnY c0).card = matWt Y' := by
    rw [← hSYSum, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j0 _ =>
      (by rw [Fintype.sum_prod_type_right]
          exact Finset.sum_congr rfl fun _ _ => Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl :
        ∑ i0 : Fin a0, ∑ g0 : G, (OwnY (i0, j0, g0)).card =
          ∑ u : G × Fin a0, ((SY j0).filter (fun y => ownY j0 y = u)).card).trans
        (by simpa using (Finset.card_eq_sum_card_fiberwise (f := ownY j0) (s := SY j0)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm)
  have hA_b : 4 * ImgA.card ≤ wDown * matWt X' + wRight * matWt Y' := by
    have hCA : ImgA.card ≤ ∑ c0, (OwnX c0).card * (OwnY c0).card := le_trans Finset.card_biUnion_le
      (Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by rw [Finset.card_product]))
    have hT : ∀ c0 : Fin a0 × Fin b0 × G, 4 * ((OwnX c0).card * (OwnY c0).card) ≤
        wDown * (OwnX c0).card + wRight * (OwnY c0).card := fun ⟨i0, j0, g0⟩ => by
      have hDX : (OwnX (i0, j0, g0)).card ≤ (Finset.univ.filter (fun x : G × Fin b1 =>
          ZB.adj (g0, j0) x ∧ (X' i0 x.2).coeff x.1 ≠ 0)).card := Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸
          (hOXS i0).1 x (Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
      have hDY : (OwnY (i0, j0, g0)).card ≤ (Finset.univ.filter (fun y : G × Fin a1 =>
          ZA.adj (g0⁻¹, i0) y ∧ (Y' y.2 j0).coeff y.1⁻¹ ≠ 0)).card := Finset.card_le_card fun y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2 ▸
          (hOYS j0).1 y (Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩
      have hMX := congrArg (wDown * ·) (flip_X_matWt ZB hBb X' i0 j0 g0)
      have hMY := congrArg (wRight * ·) (flip_Y_matWt ZA hAb Y' i0 j0 g0)
      exact amgm_local_bound (by omega) (by omega) (by
        have := hLoc i0 j0 g0; have := Nat.mul_le_mul_left wDown hDX
        have := Nat.mul_le_mul_left wRight hDY; nlinarith)
    calc 4 * ImgA.card ≤ ∑ c0, 4 * ((OwnX c0).card * (OwnY c0).card) := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 4 hCA
      _ ≤ ∑ c0, (wDown * (OwnX c0).card + wRight * (OwnY c0).card) :=
          Finset.sum_le_sum fun c0 _ => hT c0
      _ = wDown * matWt X' + wRight * matWt Y' := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hOXSum, hOYSum]
  have hB_b : 48 * ImgB.card ≤ wDown * matWt X' := by
    have hCB : ImgB.card ≤ kA * matWt X' := calc
      ImgB.card ≤ ∑ i0, ∑ x ∈ SX i0, ((SpillY (i0, (ownX i0 x).2, (ownX i0 x).1)).image
          fun y => (y.2, x.2, y.1⁻¹ * (ownX i0 x).1⁻¹ * x.1)).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ i0, ∑ _x ∈ SX i0, kA := Finset.sum_le_sum fun i0 _ => Finset.sum_le_sum fun x _ =>
        le_trans Finset.card_image_le ((hOYS (ownX i0 x).2).2 ((ownX i0 x).1⁻¹, i0))
      _ = kA * matWt X' := by
        simp only [Finset.sum_const, smul_eq_mul]; rw [← Finset.sum_mul, hSXSum, mul_comm]
    nlinarith [ceil_bound_A hwD]
  have hCD_b : 48 * ImgCD.card ≤ 2 * wRight * matWt Y' := by
    have hCCD : ImgCD.card ≤ wUp * kB * matWt Y' := calc
      ImgCD.card ≤ ∑ j0, ∑ y ∈ SY j0, ((ZA.leftNbrs y).biUnion fun uA =>
          (SpillX (uA.2, j0, uA.1⁻¹)).image fun x => (y.2, x.2, y.1⁻¹ * uA.1 * x.1)).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ j0, ∑ _y ∈ SY j0, wUp * kB := Finset.sum_le_sum fun j0 _ => Finset.sum_le_sum
        fun y _ => le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum fun uA _ =>
          le_trans Finset.card_image_le ((hOXS uA.2).2 (uA.1⁻¹, j0))) (by simp [hAb.2 y]))
      _ = wUp * kB * matWt Y' := by
        simp only [Finset.sum_const, smul_eq_mul]; rw [← Finset.sum_mul, hSYSum, mul_comm]
    nlinarith [ceil_bound_B (by omega) hwR]
  have hCard : (NA ∩ NB).card ≤ ImgA.card + ImgB.card + ImgCD.card :=
    le_trans (Finset.card_le_card hCover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  dsimp only [NA, NB] at hCard; linarith
end
end FastQLDPC
end
