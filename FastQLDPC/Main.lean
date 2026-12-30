module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Algebra.StaircaseElim
public import FastQLDPC.Encoder.CliffordEncoder
public import FastQLDPC.LightCone.DepthLowerBound
public import FastQLDPC.Expander.AlignedLevels
public import FastQLDPC.Distance.GlobalDistance

set_option autoImplicit false

/-!
# Proof of Theorem 1

Assembles `MainTheorem` (Theorem 1) from `staircase_elimination` (Lemma II.2),
`clifford_encoder` (Theorem II.4), `light_cone_depth_lower_bound` (Proposition II.6),
`aligned_lossless_levels` (Proposition III.1), and `global_distance_bounds` (Theorem III.4),
via `Real.logb` monotonicity and the chimney–pyramid schedule `L = ⌊log₂ ⌈T₀⌉⌋ + 1`,
`R_pyr = ⌊log₂ L⌋ + 1`.
-/

@[expose] public section

namespace FastQLDPC

noncomputable section

private lemma nat_le_two_pow_pred {L : ℕ} (hL : 2 ≤ L) : L ≤ 2 ^ (L - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    omega

private lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

private lemma asymp_bounds {u L Rp r0 c0 ell N dX dZ depth gates : ℕ} {α0 : ℝ}
    (hu : 1 ≤ u) (hα0 : 0 < α0) (hEll4 : 4 ≤ ell)
    (hEll_invα2 : 1 / α0 ^ 2 ≤ (ell : ℝ)) (hEll_2α : 2 * α0 ≤ (ell : ℝ))
    (hEll_poly : 208 * (u : ℝ) ^ 2 * α0 ^ 2 ≤ (ell : ℝ))
    (hL2 : 2 ≤ L) (hRpL : Rp ≤ L)
    (hT0_2L : α0 * (ell : ℝ) ≤ (2 : ℝ) ^ L)
    (h2Lpred : (2 : ℝ) ^ (L - 1) ≤ 2 * (α0 * (ell : ℝ)))
    (hN_ell : ell ≤ N) (hN_lo : u * L * (u * L) * ell ≤ N)
    (hN_hi : N ≤ 13 * (2 * u * L * (2 * u * L) * ell))
    (hdX_lo : α0 * (ell : ℝ) ≤ (dX : ℝ)) (hdX_hi : dX ≤ u * ell + 1)
    (hdZ_lo : α0 * (ell : ℝ) ≤ (dZ : ℝ)) (hdZ_hi : dZ ≤ u * ell + 1)
    (hDepth : depth ≤ 2 * r0 * (L + Rp) + 2) (hGates : gates ≤ (2 * c0 + 1) * N) :
    (α0 / (468 * (u : ℝ) ^ 2)) * (N : ℝ) ≤ (dX : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ∧
    (dX : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤ (128 / (u : ℝ)) * (N : ℝ) ∧
    (α0 / (468 * (u : ℝ) ^ 2)) * (N : ℝ) ≤ (dZ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ∧
    (dZ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤ (128 / (u : ℝ)) * (N : ℝ) ∧
    (depth : ℝ) ≤ ((12 * r0 + 2 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) ∧
    (gates : ℝ) ≤ ((2 * c0 + 1 : ℕ) : ℝ) * (N : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hEll_ge4 : (4 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hEll4
  have hEll_pos : (0 : ℝ) < (ell : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogEll_ge2 : (2 : ℝ) ≤ Real.logb 2 (ell : ℝ) := by
    calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := (logb_two_pow_nat 2).symm
      _ ≤ Real.logb 2 (ell : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlogEll_pos : (0 : ℝ) < Real.logb 2 (ell : ℝ) := by linarith
  have hlogN_ge : Real.logb 2 (ell : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hEll_pos (by exact_mod_cast hN_ell)
  have hlogN_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) := by linarith
  have hL_ge_half : Real.logb 2 (ell : ℝ) ≤ 2 * (L : ℝ) := by
    have h1 : (ell : ℝ) ≤ (α0 * (ell : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hEll_invα2
        (show (0 : ℝ) ≤ α0 ^ 2 * (ell : ℝ) by positivity)
      have hcancel : α0 ^ 2 * (ell : ℝ) * (1 / α0 ^ 2) = (ell : ℝ) := by
        field_simp [ne_of_gt hα0]
      linarith [show α0 ^ 2 * (ell : ℝ) * (ell : ℝ) = (α0 * (ell : ℝ)) ^ 2 by ring]
    have h2 : (ell : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
      calc (ell : ℝ) ≤ (α0 * (ell : ℝ)) ^ 2 := h1
        _ ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (by positivity) hT0_2L 2
        _ = (2 : ℝ) ^ (2 * L) := by rw [← pow_mul, mul_comm]
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hEll_pos h2
    rw [logb_two_pow_nat] at hlog; push_cast at hlog; linarith
  have hL_le_3log : (L : ℝ) ≤ 3 * Real.logb 2 (ell : ℝ) := by
    have h1 : (2 : ℝ) ^ (L - 1) ≤ (ell : ℝ) ^ 2 := by
      calc (2 : ℝ) ^ (L - 1) ≤ 2 * (α0 * (ell : ℝ)) := h2Lpred
        _ = (2 * α0) * (ell : ℝ) := by ring
        _ ≤ (ell : ℝ) * (ell : ℝ) := mul_le_mul_of_nonneg_right hEll_2α (le_of_lt hEll_pos)
        _ = (ell : ℝ) ^ 2 := by ring
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [logb_two_pow_nat, Real.logb_pow] at hlog
    have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L)]; norm_num
    rw [hsub] at hlog; norm_num at hlog; linarith
  have hN_lo_uL : (u : ℝ) ^ 2 * (L : ℝ) ^ 2 * (ell : ℝ) ≤ (N : ℝ) := by
    have hR : ((u * L * (u * L) * ell : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
    push_cast at hR; linarith
  have hN_hi_uL : (N : ℝ) ≤ 52 * (u : ℝ) ^ 2 * (L : ℝ) ^ 2 * (ell : ℝ) := by
    have hR : (N : ℝ) ≤ ((13 * (2 * u * L * (2 * u * L) * ell) : ℕ) : ℝ) := by
      exact_mod_cast hN_hi
    push_cast at hR; linarith
  have hlogN_le_4 : Real.logb 2 (N : ℝ) ≤ 4 * Real.logb 2 (ell : ℝ) := by
    have hL_le : (L : ℝ) ≤ 2 * (α0 * (ell : ℝ)) :=
      le_trans (by exact_mod_cast nat_le_two_pow_pred hL2) h2Lpred
    have hN4 : (N : ℝ) ≤ (ell : ℝ) ^ 4 := by
      have hLsq := pow_le_pow_left₀ (by positivity) hL_le 2
      calc (N : ℝ) ≤ 52 * (u : ℝ) ^ 2 * (L : ℝ) ^ 2 * (ell : ℝ) := hN_hi_uL
        _ ≤ 52 * (u : ℝ) ^ 2 * (2 * (α0 * (ell : ℝ))) ^ 2 * (ell : ℝ) := by gcongr
        _ = (208 * (u : ℝ) ^ 2 * α0 ^ 2) * (ell : ℝ) ^ 3 := by ring
        _ ≤ (ell : ℝ) * (ell : ℝ) ^ 3 := by gcongr
        _ = (ell : ℝ) ^ 4 := by ring
    calc Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((ell : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) hN_pos hN4
      _ = 4 * Real.logb 2 (ell : ℝ) := by rw [Real.logb_pow]; norm_num
  have hN_hi_log :
      (N : ℝ) ≤ 468 * (u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ) := by
    have hLsq := pow_le_pow_left₀ (by positivity) hL_le_3log 2
    calc (N : ℝ) ≤ 52 * (u : ℝ) ^ 2 * (L : ℝ) ^ 2 * (ell : ℝ) := hN_hi_uL
      _ ≤ 52 * (u : ℝ) ^ 2 * (3 * Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ) := by gcongr
      _ = 468 * (u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ) := by ring
  have hN_lo_log :
      (u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ) ≤ 4 * (N : ℝ) := by
    have hLsq := pow_le_pow_left₀ (le_of_lt hlogEll_pos) hL_ge_half 2
    calc (u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ)
        ≤ (u : ℝ) ^ 2 * (2 * (L : ℝ)) ^ 2 * (ell : ℝ) := by gcongr
      _ = 4 * ((u : ℝ) ^ 2 * (L : ℝ) ^ 2 * (ell : ℝ)) := by ring
      _ ≤ 4 * (N : ℝ) := by linarith
  have hc1 : ∀ d : ℕ, α0 * (ell : ℝ) ≤ (d : ℝ) →
      (α0 / (468 * (u : ℝ) ^ 2)) * (N : ℝ) ≤ (d : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 := by
    intro d hd
    have hlog2 := pow_le_pow_left₀ (le_of_lt hlogEll_pos) hlogN_ge 2
    have hden : (0 : ℝ) < 468 * (u : ℝ) ^ 2 := by positivity
    calc (α0 / (468 * (u : ℝ) ^ 2)) * (N : ℝ)
        ≤ (α0 / (468 * (u : ℝ) ^ 2)) *
            (468 * (u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ)) := by gcongr
      _ = (α0 * (ell : ℝ)) * (Real.logb 2 (ell : ℝ)) ^ 2 := by field_simp [ne_of_gt hden]
      _ ≤ (d : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 := by gcongr
  have hc2 : ∀ d : ℕ, d ≤ u * ell + 1 →
      (d : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤ (128 / (u : ℝ)) * (N : ℝ) := by
    intro d hd
    have hdR : (d : ℝ) ≤ 2 * (u : ℝ) * (ell : ℝ) := by
      have h1 : 1 ≤ u * ell := by simpa using Nat.mul_le_mul hu (by omega : 1 ≤ ell)
      have h2R : (d : ℝ) ≤ ((2 * (u * ell) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d ≤ 2 * (u * ell))
      push_cast at h2R; linarith
    have hlog2 : (Real.logb 2 (N : ℝ)) ^ 2 ≤ 16 * (Real.logb 2 (ell : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hlogN_pos) hlogN_le_4 2
      linarith [show (4 * Real.logb 2 (ell : ℝ)) ^ 2 = 16 * (Real.logb 2 (ell : ℝ)) ^ 2 by ring]
    calc (d : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2
        ≤ (2 * (u : ℝ) * (ell : ℝ)) * (16 * (Real.logb 2 (ell : ℝ)) ^ 2) := by gcongr
      _ = (32 / (u : ℝ)) * ((u : ℝ) ^ 2 * (Real.logb 2 (ell : ℝ)) ^ 2 * (ell : ℝ)) := by
          field_simp [ne_of_gt hu_pos]; ring
      _ ≤ (32 / (u : ℝ)) * (4 * (N : ℝ)) := by gcongr
      _ = (128 / (u : ℝ)) * (N : ℝ) := by ring
  have hDep : (depth : ℝ) ≤ ((12 * r0 + 2 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) := by
    have hd1 : depth ≤ 4 * r0 * L + 2 := by
      have h1 : 2 * r0 * (L + Rp) ≤ 2 * r0 * (2 * L) := Nat.mul_le_mul_left (2 * r0) (by omega)
      have h2 : 2 * r0 * (2 * L) = 4 * r0 * L := by ring
      omega
    have hd1R : (depth : ℝ) ≤ 4 * (r0 : ℝ) * (L : ℝ) + 2 := by
      have hcast : (depth : ℝ) ≤ ((4 * r0 * L + 2 : ℕ) : ℝ) := by exact_mod_cast hd1
      push_cast at hcast; exact hcast
    have h4L : 4 * (r0 : ℝ) * (L : ℝ) ≤ 12 * (r0 : ℝ) * Real.logb 2 (N : ℝ) := by
      calc 4 * (r0 : ℝ) * (L : ℝ) ≤ 4 * (r0 : ℝ) * (3 * Real.logb 2 (ell : ℝ)) := by gcongr
        _ = 12 * (r0 : ℝ) * Real.logb 2 (ell : ℝ) := by ring
        _ ≤ 12 * (r0 : ℝ) * Real.logb 2 (N : ℝ) := by gcongr
    push_cast; linarith
  have hGat : (gates : ℝ) ≤ ((2 * c0 + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have hcast : (gates : ℝ) ≤ (((2 * c0 + 1) * N : ℕ) : ℝ) := by exact_mod_cast hGates
    push_cast at hcast ⊢; exact hcast
  exact ⟨hc1 dX hdX_lo, hc2 dX hdX_hi, hc1 dZ hdZ_lo, hc2 dZ hdZ_hi, hDep, hGat⟩

/-- Proof of **Theorem 1** (`FastQLDPC.MainTheorem`). -/
theorem main_theorem : MainTheorem := by
  intro h_hlmrz
  obtain ⟨u, r0, c0, α0, hu, hc0, hc0r0, hα0, hGroupFam⟩ := aligned_lossless_levels h_hlmrz
  refine ⟨α0 / (468 * (u : ℝ) ^ 2), 128 / (u : ℝ), (12 * r0 + 2 : ℕ), (2 * c0 + 1 : ℕ),
    r0 + c0 + 2, 2 * r0 + 2, by positivity, by positivity, by positivity, by positivity,
    by omega, by omega, ?_⟩
  intro N0
  let ellBase : ℕ :=
    max (max N0 4)
      (max (Nat.ceil (4 / α0) + 1)
        (max (Nat.ceil (1 / α0 ^ 2) + 1)
          (max (Nat.ceil (2 * α0) + 1)
            (Nat.ceil (208 * (u : ℝ) ^ 2 * α0 ^ 2) + 2))))
  obtain ⟨G, hGrp, hFin, hDec, hEllGe, hCodeAt⟩ := hGroupFam ellBase
  have hEll_N0 : N0 ≤ Fintype.card G :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hEllGe
  have hEll_4 : 4 ≤ Fintype.card G :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hEllGe
  have hEll_4α : 4 / α0 ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast (by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hEllGe)
        omega : Nat.ceil (4 / α0) ≤ Fintype.card G))
  have hEll_invα2 : 1 / α0 ^ 2 ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast (by
        have := le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hEllGe))
        omega : Nat.ceil (1 / α0 ^ 2) ≤ Fintype.card G))
  have hEll_2α : 2 * α0 ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast (by
        have := le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hEllGe)))
        omega : Nat.ceil (2 * α0) ≤ Fintype.card G))
  have hEll_poly : 208 * (u : ℝ) ^ 2 * α0 ^ 2 ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast (by
        have := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hEllGe)))
        omega : Nat.ceil (208 * (u : ℝ) ^ 2 * α0 ^ 2) ≤ Fintype.card G))
  have hT0_ge4 : (4 : ℝ) ≤ α0 * (Fintype.card G : ℝ) := by
    have := mul_le_mul_of_nonneg_left hEll_4α (le_of_lt hα0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hα0)] at this
  have hT0_ge1 : (1 : ℝ) ≤ α0 * (Fintype.card G : ℝ) := by linarith
  set kT : ℕ := Nat.ceil (α0 * (Fintype.card G : ℝ))
  have hkT4 : 4 ≤ kT := by
    have : (4 : ℝ) ≤ (kT : ℝ) := le_trans hT0_ge4 (Nat.le_ceil _)
    exact_mod_cast this
  set L : ℕ := Nat.log 2 kT + 1
  have hL2 : 2 ≤ L := by
    have : 2 ≤ Nat.log 2 kT :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by norm_num; omega)
    omega
  set Rp : ℕ := Nat.log 2 L + 1
  have hL_le_2Rp : L ≤ 2 ^ Rp := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) L)
  have h2Rp_le_2L : 2 ^ Rp ≤ 2 * L := by
    have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    rw [show Rp = Nat.log 2 L + 1 from rfl, pow_succ, mul_comm]; omega
  have hRp_le_L : Rp ≤ L := by
    have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
    by_cases h0 : Nat.log 2 L = 0
    · omega
    · have hlt : Nat.log 2 L < 2 ^ Nat.log 2 L := Nat.lt_two_pow_self
      omega
  have hT0_2L : α0 * (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ L :=
    le_trans (Nat.le_ceil _)
      (le_of_lt (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) kT))
  have h2Lpred : (2 : ℝ) ^ (L - 1) ≤ 2 * (α0 * (Fintype.card G : ℝ)) := by
    have h1 : 2 ^ (L - 1) ≤ kT := by
      rw [show L - 1 = Nat.log 2 kT by omega]; exact Nat.pow_log_le_self 2 (by omega)
    have h1R : (2 : ℝ) ^ (L - 1) ≤ (kT : ℝ) := by exact_mod_cast h1
    have hceil : (kT : ℝ) < α0 * (Fintype.card G : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let n : Fin (L + Rp + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
  let m : ℕ := mTot (L + Rp) n
  let nt : ℕ := nTot (L + Rp) n
  let nD : ℕ := n (Fin.last (L + Rp))
  let N : ℕ := (nt * nt + m * m) * Fintype.card G
  let K : ℕ := nD * nD * Fintype.card G
  obtain ⟨H1, H2, hProp1⟩ := hCodeAt L Rp (by omega) (by omega)
  have hWidths := staircase_elimination.2 u L Rp hu (by omega) (by omega) hL_le_2Rp
  dsimp only at hWidths
  rcases hWidths with ⟨_, _, hsq_lt⟩
  obtain ⟨hLoc, idx, loc, U, hClif, hEnc, hDepth, hGates⟩ :=
    clifford_encoder G u L Rp r0 c0 hu (by omega) (by omega) hL_le_2Rp hc0 hc0r0 H1 H2 hProp1.1
  obtain ⟨dX, dZ, hdX, hdZ, hdX_lo, hdX_hi, hdZ_lo, hdZ_hi⟩ :=
    global_distance_bounds G u L Rp r0 c0 α0 hu (by omega) (by omega) hL_le_2Rp hc0 hc0r0 hα0 hT0_ge1 hT0_2L
      H1 H2 hProp1
  have hnD_eq : nD = 2 ^ Rp * u := by
    have hnot : ¬ (L + Rp ≤ L) := by omega
    simp [nD, n, chimneyPyramidWidth, hnot]
  have hnD_lo : u * L ≤ nD := by
    rw [hnD_eq, mul_comm u L]; exact Nat.mul_le_mul_right u hL_le_2Rp
  have hnD_hi : nD ≤ 2 * u * L := by
    rw [hnD_eq]; calc 2 ^ Rp * u ≤ (2 * L) * u := Nat.mul_le_mul_right u h2Rp_le_2L
      _ = 2 * u * L := by ring
  have hnt_ge : nD ≤ nt := by change nD ≤ nD + m; omega
  have hN_ge_K : K ≤ N := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul hnt_ge hnt_ge; omega)
  have hN_lt_13K : N < 13 * K := by
    calc (nt * nt + m * m) * Fintype.card G
        < 13 * (nD * nD) * Fintype.card G := Nat.mul_lt_mul_of_pos_right hsq_lt (by omega)
      _ = 13 * K := by ring
  have hnD_ge1 : 1 ≤ nD := by have := Nat.mul_le_mul hu (by omega : 1 ≤ L); omega
  have hnD2_ge1 : 1 ≤ nD * nD := by simpa using Nat.mul_le_mul hnD_ge1 hnD_ge1
  have hK_ge1 : 1 ≤ K := by simpa [K] using Nat.mul_le_mul hnD2_ge1 (by omega : 1 ≤ Fintype.card G)
  have hN_ell : Fintype.card G ≤ N :=
    le_trans (by simpa using Nat.mul_le_mul_right (Fintype.card G) hnD2_ge1) hN_ge_K
  have hN_lo : u * L * (u * L) * Fintype.card G ≤ N :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hnD_lo hnD_lo)) hN_ge_K
  have hN_hi : N ≤ 13 * (2 * u * L * (2 * u * L) * Fintype.card G) :=
    le_trans (le_of_lt hN_lt_13K)
      (Nat.mul_le_mul_left 13 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hnD_hi hnD_hi)))
  have hdX_ge1 : 1 ≤ dX := by exact_mod_cast le_trans hT0_ge1 hdX_lo
  have hdZ_ge1 : 1 ≤ dZ := by exact_mod_cast le_trans hT0_ge1 hdZ_lo
  rcases asymp_bounds hu hα0 hEll_4 hEll_invα2 hEll_2α hEll_poly hL2 hRp_le_L hT0_2L h2Lpred
      hN_ell hN_lo hN_hi hdX_lo hdX_hi hdZ_lo hdZ_hi hDepth hGates with
    ⟨hdX_c1, hdX_c2, hdZ_c1, hdZ_c2, hDep_c3, hGat_c4⟩
  exact ⟨N, K, dX, dZ, G, hGrp, hFin, hDec, m, nt, m, nt, H1, H2, idx, loc, U,
    le_trans hEll_N0 hN_ell, le_trans hEll_4 hN_ell, hK_ge1, hdX_ge1, hdZ_ge1,
    rfl, hN_lt_13K, hdX, hdZ, hdX_c1, hdX_c2, hdZ_c1, hdZ_c2,
    hLoc, hClif, hEnc, hDep_c3, hGat_c4,
    fun loc' V hV => light_cone_depth_lower_bound G H1 H2 idx loc' V hK_ge1 hdX_ge1 hdZ_ge1 hdX hdZ hV⟩

end

end FastQLDPC
end
