module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.UpperBound
public import FastQLDPC.Algebra.AdjointDuality
public import FastQLDPC.Distance.GlobalLowerBound

set_option autoImplicit false

/-!
# Theorem III.4: Global Contraction and Distance Sandwich

Combines `adjoint_duality` (Proposition II.1), `global_distance_lower_bound`
(rowwise geometric decay on a globally minimal-weight cycle), and
`singleton_distance_upper_bound` (terminal-pyramid witness) via `Nat.find` to
establish `α₀ |G| ≤ d_X, d_Z ≤ u |G| + 1`.
-/

@[expose] public section

namespace FastQLDPC

noncomputable section

/-- **Theorem III.4 (Global Contraction & Distance Sandwich)**:
    For every aligned lossless (Prop. III.1) chimney–pyramid staircase code with `1 ≤ α₀ |G| ≤ 2^L`
    and `L ≤ 2^Rp`, both exact distances `d_X` and `d_Z` exist and satisfy
    `α₀ |G| ≤ d_X, d_Z ≤ u |G| + 1`. -/
abbrev GlobalDistanceStmt : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (u L Rp r0 c0 : ℕ) (α0 : ℝ),
    1 ≤ u → 1 ≤ L → 1 ≤ Rp → L ≤ 2 ^ Rp → 1 ≤ c0 → c0 ≤ r0 → 0 < α0 →
    let T0 : ℝ := α0 * (Fintype.card G : ℝ)
    1 ≤ T0 → T0 ≤ (2 : ℝ) ^ L →
    let D := L + Rp
    let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
    ∀ (H1 H2 : RMat G (mTot D n) (nTot D n)),
      IsAlignedLosslessCode G u L Rp r0 c0 α0 H1 H2 →
      ∃ dX dZ : ℕ,
        HasXDistance H1 H2 dX ∧ HasZDistance H1 H2 dZ ∧
        T0 ≤ (dX : ℝ) ∧ dX ≤ u * Fintype.card G + 1 ∧
        T0 ≤ (dZ : ℝ) ∧ dZ ≤ u * Fintype.card G + 1

theorem global_distance_bounds : GlobalDistanceStmt := by
  classical
  intro G _ _ _ u L Rp r0 c0 α0 hu hL hRp _ _ _ _
  dsimp only
  intro _ hT0hi H1 H2 hCode
  obtain ⟨hLoX, hLoZ⟩ :=
    global_distance_lower_bound G u L Rp r0 c0 α0 hRp hT0hi H1 H2 hCode
  obtain ⟨⟨pX0, hpX0, hwX0⟩, ⟨pZ0, hpZ0, hwZ0⟩⟩ :=
    singleton_distance_upper_bound G u L Rp r0 c0 α0 hu hL hRp H1 H2 hCode
  have hExX : ∃ k : ℕ, ∃ p, (lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) ∧ pairWt p = k :=
    ⟨pairWt pX0, pX0, hpX0, rfl⟩
  have hExZ : ∃ k : ℕ, ∃ p, (lpDel1 H2 H1 p = 0 ∧ ∀ W, lpDel2 H2 H1 W ≠ p) ∧ pairWt p = k :=
    ⟨pairWt pZ0, pZ0, hpZ0, rfl⟩
  let dX := Nat.find hExX
  let dZ := Nat.find hExZ
  obtain ⟨pXm, hpXm, hpXm_w⟩ := Nat.find_spec hExX
  obtain ⟨pZm, hpZm, hpZm_w⟩ := Nat.find_spec hExZ
  have hdX_min : ∀ p, (lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) → dX ≤ pairWt p :=
    fun p hp => Nat.find_min' hExX ⟨p, hp, rfl⟩
  have hdZ_min : ∀ p, (lpDel1 H2 H1 p = 0 ∧ ∀ W, lpDel2 H2 H1 W ≠ p) → dZ ≤ pairWt p :=
    fun p hp => Nat.find_min' hExZ ⟨p, hp, rfl⟩
  have hdX : HasXDistance H1 H2 dX := ⟨⟨pXm, hpXm, hpXm_w⟩, hdX_min⟩
  have hdZ : HasZDistance H1 H2 dZ := (adjoint_duality H1 H2).mpr ⟨⟨pZm, hpZm, hpZm_w⟩, hdZ_min⟩
  refine ⟨dX, dZ, hdX, hdZ, ?_, le_trans (hdX_min pX0 hpX0) hwX0, ?_,
    le_trans (hdZ_min pZ0 hpZ0) hwZ0⟩
  · dsimp only [dX]; rw [← hpXm_w]; exact hLoX pXm hpXm
  · dsimp only [dZ]; rw [← hpZm_w]; exact hLoZ pZm hpZm

end

end FastQLDPC
end
