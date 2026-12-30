module

public import Mathlib.Algebra.CharP.Two
public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.BlockCell
public import FastQLDPC.Distance.LocalCleaning

set_option autoImplicit false

/-!
# Aligned Lossless Cell Instantiation (`Distance.LosslessCells`)

Unpacks an aligned lossless chimney–pyramid staircase code (`IsAlignedLosslessCode`, Prop. III.1)
together with local cleaning (Theorem III.3) into primal `HasBlockCells (α₀ |G|) MA MB` and
adjoint-symmetric dual `HasBlockCells (α₀ |G|) MB MA` cell-cleaning families.
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

private lemma pyramid_counts {u L Rp u1 u2 : ℕ} (a : Fin (L + Rp)) (hu1 : u1 ∣ u) (hu2 : u2 ∣ u) :
    if a.val < L then
      ∃ k, chimneyPyramidWidth u L a.castSucc.val = k * u1 ∧
        chimneyPyramidWidth u L a.succ.val = k * u1
    else
      ∃ k, chimneyPyramidWidth u L a.castSucc.val = k * u2 ∧
        chimneyPyramidWidth u L a.succ.val = k * (2 * u2) := by
  by_cases hlt : a.val < L
  · simp only [hlt, ite_true]; obtain ⟨k, hk⟩ := hu1
    exact ⟨k, by simp [chimneyPyramidWidth, show a.val ≤ L by omega, hk, mul_comm],
      by simp [chimneyPyramidWidth, show a.val + 1 ≤ L by omega, hk, mul_comm]⟩
  · simp only [hlt, ite_false]; obtain ⟨k, hk⟩ := hu2; refine ⟨2 ^ (a.val - L) * k, ?_, ?_⟩
    · by_cases heq : a.val = L
      · simp [chimneyPyramidWidth, heq, hk, mul_comm]
      · simp only [chimneyPyramidWidth, Fin.val_castSucc, show ¬ a.val ≤ L by omega, ite_false, hk]
        ring
    · have hs : a.val + 1 - L = (a.val - L) + 1 := by omega
      simp only [chimneyPyramidWidth, Fin.val_succ, show ¬ a.val + 1 ≤ L by omega, ite_false,
        hs, pow_succ, hk]; ring

/-- Unpack an aligned lossless staircase code (Prop. III.1) into primal and dual `HasBlockCells`. -/
lemma aligned_hasBlockCells {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hT3 : LocalCleaningStmt) {u L Rp r0 c0 : ℕ} {α0 : ℝ}
    {H1 H2 : RMat G (mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))
                    (nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))}
    (hCode : IsAlignedLosslessCode G u L Rp r0 c0 α0 H1 H2) :
    ∃ (MA MB : (a : Fin (L + Rp)) → RMat G (chimneyPyramidWidth u L a.castSucc.val)
        (chimneyPyramidWidth u L a.succ.val)),
      IsStaircaseMatrix MA H1 ∧ IsStaircaseMatrix MB H2 ∧
      HasBlockCells (n := fun a => chimneyPyramidWidth u L a.val)
        (α0 * (Fintype.card G : ℝ)) MA MB ∧
      HasBlockCells (n := fun a => chimneyPyramidWidth u L a.val)
        (α0 * (Fintype.card G : ℝ)) MB MA := by
  obtain ⟨_, MA, MB, u1, u2, v1, v2, dA1, dA2, dB1, dB2, cA1, cA2, cB1, cB2,
    ZA1, ZA2, ZB1, ZB2, hu1, hu2, hv1, hv2, hH1, hH2, hBlocks,
    hu1_d, hu2_d, hv1_d, hv2_d, hdA1, hdA2, hdB1, hdB2, hcA1, hcA2, hcB1, hcB2,
    h48_1, h48_2, hr0, _, hZA1r, hZA1l, hZA2r, hZA2l, hZB1r, hZB1l, hZB2r, hZB2l, hα0⟩ := hCode
  have mkCell : ∀ {a0 a1 b0 b1 wD wU wR wL : ℕ} {cD cR : ℝ}
      (ZA : FreeGBipartiteGraph G a0 a1) (ZB : FreeGBipartiteGraph G b0 b1),
      1 ≤ a0 → 1 ≤ a1 → 1 ≤ b0 → 1 ≤ b1 → 96 ≤ wD → 1 ≤ wU → wU ≤ max dA1 (2 * dA2) →
      48 * max dA1 (2 * dA2) ≤ wR → 1 ≤ wL → 0 < cD → 0 < cR →
      ZA.IsBiregular wD wU → ZA.IsTwoSidedLossless wD wU cD (96 : ℝ)⁻¹ →
      ZB.IsBiregular wR wL →
      ZB.IsTwoSidedLossless wR wL cR (48 * ((max dA1 (2 * dA2) : ℕ) : ℝ))⁻¹ →
      min cA1 cA2 ≤ cD → min cB1 cB2 ≤ cR → min u1 u2 ≤ min a0 a1 → min v1 v2 ≤ min b0 b1 →
      min dA1 dA2 ≤ min wD wU → min dB1 dB2 ≤ min wR wL → max wD wU ≤ r0 → max wR wL ≤ r0 →
      ∃ C : BlockCell G (α0 * (Fintype.card G : ℝ)),
        C.a0 = a0 ∧ C.a1 = a1 ∧ C.b0 = b0 ∧ C.b1 = b1 ∧
        HEq C.A (graphLeftMat ZA) ∧ HEq C.B (graphRightMat ZB) := by
    intro a0 a1 b0 b1 wD wU wR wL cD cR ZA ZB ha0 ha1 hb0 hb1 hwD hwU hwUle hwRge hwL hcD hcR
      hZAr hZAl hZBr hZBl hcDl hcRl hul hvl hdAl hdBl hrA hrB
    have heps : (48 * ((max dA1 (2 * dA2) : ℕ) : ℝ))⁻¹ ≤ (48 * (wU : ℝ))⁻¹ :=
      inv_anti₀ (by have : (0 : ℝ) < wU := Nat.cast_pos.mpr (by omega); linarith)
        (by have : (wU : ℝ) ≤ ((max dA1 (2 * dA2) : ℕ) : ℝ) := Nat.cast_le.mpr hwUle; linarith)
    have hC := hT3 G ZA ZB ha0 ha1 hb0 hb1 hwD hwU
      (le_trans (Nat.mul_le_mul_left 48 hwUle) hwRge) hwL hcD hcR rfl heps hZAr hZAl hZBr hZBl
    have hT0 : α0 * (Fintype.card G : ℝ) ≤
        min cD cR * ((min (min a0 a1) (min b0 b1) : ℕ) : ℝ) *
          ((min (min wD wU) (min wR wL) : ℕ) : ℝ) * (Fintype.card G : ℝ) /
          (2 * ((max (max wD wU) (max wR wL) : ℕ) : ℝ) ^ 2) := by
      let M := max (max wD wU) (max wR wL)
      have hMl : M ≤ r0 := max_le hrA hrB
      have hMp : 0 < M := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hMpR : (0 : ℝ) < M := Nat.cast_pos.mpr hMp
      have hr0p : (0 : ℝ) < r0 := Nat.cast_pos.mpr (lt_of_lt_of_le hMp hMl)
      have hcn : (0 : ℝ) ≤ min cD cR := le_min hcD.le hcR.le
      have hnum := mul_le_mul (mul_le_mul (min_le_min hcDl hcRl)
        (Nat.cast_le.mpr (min_le_min hul hvl)) (Nat.cast_nonneg _) hcn)
        (Nat.cast_le.mpr (min_le_min hdAl hdBl)) (Nat.cast_nonneg _)
        (mul_nonneg hcn (Nat.cast_nonneg _))
      have hden : 2 * (M : ℝ) ^ 2 ≤ 2 * (r0 : ℝ) ^ 2 := by gcongr
      have hfr := le_trans (div_le_div_of_nonneg_right hnum (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      rw [(eq_div_iff (by positivity)).mpr hα0]
      simpa [div_mul_eq_mul_div, M] using mul_le_mul_of_nonneg_right hfr (Nat.cast_nonneg _)
    exact ⟨⟨a0, a1, b0, b1, by omega, by omega, by omega, by omega, graphLeftMat ZA,
      graphRightMat ZB, fun W hW => hC.1 W (le_trans hW hT0), fun U V hUV => by
        obtain ⟨Z, h1, h2⟩ := hC.2 U V (le_trans hUV hT0); exact ⟨Z, h1, by omega⟩⟩,
      rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩
  have hA : ∀ a : Fin (L + Rp),
      ∃ (a0 a1 wD wU k : ℕ) (_ : 1 ≤ a0) (_ : 1 ≤ a1) (cD : ℝ) (ZA : FreeGBipartiteGraph G a0 a1),
        chimneyPyramidWidth u L a.castSucc.val = k * a1 ∧
        chimneyPyramidWidth u L a.succ.val = k * a0 ∧ 96 ≤ wD ∧ 96 ≤ wU ∧
        wD ≤ max dA1 (2 * dA2) ∧ wU ≤ max dA1 (2 * dA2) ∧ min u1 u2 ≤ min a0 a1 ∧
        min dA1 dA2 ≤ min wD wU ∧ max wD wU ≤ r0 ∧ 0 < cD ∧ min cA1 cA2 ≤ cD ∧
        ZA.IsBiregular wD wU ∧ ZA.IsTwoSidedLossless wD wU cD (96 : ℝ)⁻¹ ∧
        IsBlockDiagCopy (by omega) (by omega) (graphLeftMat ZA) (MA a) := fun a => by
    have hBa := hBlocks a; have hKa := pyramid_counts a hu1_d hu2_d
    by_cases ha : a.val < L
    · simp only [ha, ite_true] at hBa hKa; obtain ⟨k, hk1, hk2⟩ := hKa
      exact ⟨u1, u1, dA1, dA1, k, hu1, hu1, cA1, ZA1, hk1, hk2, hdA1, hdA1, le_max_left _ _,
        le_max_left _ _, by simp, by simp, by simp [hr0], hcA1, min_le_left _ _, hZA1r, hZA1l,
        hBa.1⟩
    · simp only [ha, ite_false] at hBa hKa; obtain ⟨k, hk1, hk2⟩ := hKa
      have hd : dA2 ≤ 2 * dA2 := by omega
      exact ⟨2 * u2, u2, dA2, 2 * dA2, k, by omega, hu2, cA2, ZA2, hk1, hk2, hdA2, by omega,
        le_trans hd (le_max_right _ _), le_max_right _ _,
        le_min (le_trans (min_le_right _ _) (by omega)) (min_le_right _ _),
        le_min (min_le_right _ _) (le_trans (min_le_right _ _) hd),
        by simp [hr0, hd], hcA2, min_le_right _ _, hZA2r, hZA2l, hBa.1⟩
  have hB : ∀ b : Fin (L + Rp),
      ∃ (b0 b1 wR wL k : ℕ) (_ : 1 ≤ b0) (_ : 1 ≤ b1) (cR : ℝ) (ZB : FreeGBipartiteGraph G b0 b1),
        chimneyPyramidWidth u L b.castSucc.val = k * b0 ∧
        chimneyPyramidWidth u L b.succ.val = k * b1 ∧ 48 * max dA1 (2 * dA2) ≤ wR ∧
        48 * max dA1 (2 * dA2) ≤ wL ∧ min v1 v2 ≤ min b0 b1 ∧ min dB1 dB2 ≤ min wR wL ∧
        max wR wL ≤ r0 ∧ 0 < cR ∧ min cB1 cB2 ≤ cR ∧ ZB.IsBiregular wR wL ∧
        ZB.IsTwoSidedLossless wR wL cR (48 * ((max dA1 (2 * dA2) : ℕ) : ℝ))⁻¹ ∧
        IsBlockDiagCopy (by omega) (by omega) (graphRightMat ZB) (MB b) := fun b => by
    have hBb := hBlocks b; have hKb := pyramid_counts b hv1_d hv2_d
    by_cases hb : b.val < L
    · simp only [hb, ite_true] at hBb hKb; obtain ⟨k, hk1, hk2⟩ := hKb
      exact ⟨v1, v1, dB1, dB1, k, hv1, hv1, cB1, ZB1, hk1, hk2, h48_1, h48_1, by simp, by simp,
        by simp [hr0], hcB1, min_le_left _ _, hZB1r, hZB1l, hBb.2⟩
    · simp only [hb, ite_false] at hBb hKb; obtain ⟨k, hk1, hk2⟩ := hKb
      have hd : dB2 ≤ 2 * dB2 := by omega
      exact ⟨v2, 2 * v2, 2 * dB2, dB2, k, hv2, by omega, cB2, ZB2, hk1, hk2, le_trans h48_2 hd,
        h48_2, le_min (min_le_right _ _) (le_trans (min_le_right _ _) (by omega)),
        le_min (le_trans (min_le_right _ _) hd) (min_le_right _ _),
        by simp [hr0, hd], hcB2, min_le_right _ _, hZB2r, hZB2l, hBb.2⟩
  have h1m : 1 ≤ 48 * max dA1 (2 * dA2) := by
    have : 96 ≤ max dA1 (2 * dA2) := le_trans hdA1 (le_max_left _ _); omega
  refine ⟨MA, MB, hH1, hH2, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨_, _, _, _, kA, ha0, ha1, _, ZA, hkA1, hkA2, hwD, _, _, hwUle,
      hAmin, hAd, hAr0, hcD, hcDm, hZAr, hZAl, hMA⟩ := hA a
    obtain ⟨_, _, _, _, kB, hb0, hb1, _, ZB, hkB1, hkB2, hwR, hwL,
      hBmin, hBd, hBr0, hcR, hcRm, hZBr, hZBl, hMB⟩ := hB b
    obtain ⟨C, rfl, rfl, rfl, rfl, hCA, hCB⟩ := mkCell ZA ZB ha0 ha1 hb0 hb1 hwD (by omega)
      hwUle hwR (le_trans h1m hwL) hcD hcR hZAr hZAl hZBr hZBl hcDm hcRm hAmin hBmin hAd hBd
      hAr0 hBr0
    exact ⟨C, kA, kB, hkA1, hkA2, hkB1, hkB2, (eq_of_heq hCA).symm ▸ hMA,
      (eq_of_heq hCB).symm ▸ hMB⟩
  · obtain ⟨_, _, _, _, kA, ha0, ha1, _, ZA, hkA1, hkA2, _, hwU, hwDle, _,
      hAmin, hAd, hAr0, hcD, hcDm, hZAr, hZAl, hMA⟩ := hA b
    obtain ⟨_, _, _, _, kB, hb0, hb1, _, ZB, hkB1, hkB2, hwR, hwL,
      hBmin, hBd, hBr0, hcR, hcRm, hZBr, hZBl, hMB⟩ := hB a
    obtain ⟨C0, rfl, rfl, rfl, rfl, hCA, hCB⟩ := mkCell ZA.swap ZB.swap ha1 ha0 hb1 hb0 hwU
      (by omega) hwDle hwL (le_trans h1m hwR) hcD hcR ⟨hZAr.2, hZAr.1⟩ ⟨hZAl.2, hZAl.1⟩
      ⟨hZBr.2, hZBr.1⟩ ⟨hZBl.2, hZBl.1⟩ hcDm hcRm (hAmin.trans_eq (min_comm _ _))
      (hBmin.trans_eq (min_comm _ _)) (hAd.trans_eq (min_comm _ _)) (hBd.trans_eq (min_comm _ _))
      ((max_comm _ _).trans_le hAr0) ((max_comm _ _).trans_le hBr0)
    refine ⟨C0.adj, kB, kA, hkB1, hkB2, hkA1, hkA2, ?_, ?_⟩
    · change IsBlockDiagCopy _ _ C0.Bᴴ (MB a)
      rw [eq_of_heq hCB, ← conjTranspose_graphRightMat ZB, Matrix.conjTranspose_conjTranspose]
      exact hMB
    · change IsBlockDiagCopy _ _ C0.Aᴴ (MA b)
      rw [eq_of_heq hCA, ← conjTranspose_graphLeftMat ZA, Matrix.conjTranspose_conjTranspose]
      exact hMA

end
end FastQLDPC
end
