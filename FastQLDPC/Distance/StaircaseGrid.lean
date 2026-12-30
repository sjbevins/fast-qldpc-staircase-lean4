module

public import Mathlib.Algebra.CharP.Two
public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.BlockCell

set_option autoImplicit false

/-!
# Staircase Grid Coordinates and Local Syndrome Bounds (`Distance.StaircaseGrid`)

Provides slice coordinates (`sliceX`, `sliceY`), entrywise evaluation of `H * X` and `Y * H`
for any staircase realization `IsStaircaseApply`, and local cycle syndrome bounds
(`grid_col0_eq`, `grid_cell_syn_le`) for lifted products `LP_G(H₁, H₂)`.
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

/-- Realization of `staircaseApply M` by `H` under coordinate equivalences `(eTot, eLow)`. -/
abbrev IsStaircaseApply {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)) (H : RMat G (mTot D n) (nTot D n))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (eLow : Fin (mTot D n) ≃ LowerIdx D n) : Prop :=
  ∀ (v : TotalIdx D n → GroupAlg G) (i : Fin (mTot D n)),
    (∑ j : Fin (nTot D n), H i j * v (eTot j)) = staircaseApply M v (eLow i)

/-- Slice `(a, b)` of `X : RMat G (nTot D n) (nTot D n)` in `(e1, e2)` coordinates. -/
def sliceX {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (nTot D n) ≃ TotalIdx D n) (X : RMat G (nTot D n) (nTot D n))
    (a b : Fin (D + 1)) : RMat G (n a) (n b) :=
  fun i j => X (e1.symm ⟨a, i⟩) (e2.symm ⟨b, j⟩)

/-- Slice `(a, b)` of `Y : RMat G (mTot D n) (mTot D n)` in `(e1, e2)` coordinates. -/
def sliceY {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (mTot D n) ≃ LowerIdx D n) (Y : RMat G (mTot D n) (mTot D n))
    (a b : Fin D) : RMat G (n a.castSucc) (n b.castSucc) :=
  fun i j => Y (e1.symm ⟨a, i⟩) (e2.symm ⟨b, j⟩)

/-- Hamming weight of `X` equals the double sum of its `sliceX` weights. -/
lemma matWt_eq_sum_sliceX {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (nTot D n) ≃ TotalIdx D n) (X : RMat G (nTot D n) (nTot D n)) :
    matWt X = ∑ a : Fin (D + 1), ∑ b : Fin (D + 1), matWt (sliceX e1 e2 X a b) := by
  rw [matWt_eq_sum_reindex e1 e2 X, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [matWt, sliceX, Fintype.sum_sigma]; exact Finset.sum_comm

/-- Hamming weight of `Y` equals the double sum of its `sliceY` weights. -/
lemma matWt_eq_sum_sliceY {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (mTot D n) ≃ LowerIdx D n) (Y : RMat G (mTot D n) (mTot D n)) :
    matWt Y = ∑ a : Fin D, ∑ b : Fin D, matWt (sliceY e1 e2 Y a b) := by
  rw [matWt_eq_sum_reindex e1 e2 Y, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [matWt, sliceY, Fintype.sum_sigma]; exact Finset.sum_comm

/-- Single `sliceX` weight is bounded above by `matWt X`. -/
lemma matWt_sliceX_le {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (nTot D n) ≃ TotalIdx D n) (X : RMat G (nTot D n) (nTot D n))
    (a b : Fin (D + 1)) : matWt (sliceX e1 e2 X a b) ≤ matWt X := by
  rw [matWt_eq_sum_sliceX e1 e2 X]
  exact le_trans
    (Finset.single_le_sum (f := fun b' => matWt (sliceX e1 e2 X a b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    (Finset.single_le_sum (f := fun a' => ∑ b', matWt (sliceX e1 e2 X a' b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

/-- Single `sliceY` weight is bounded above by `matWt Y`. -/
lemma matWt_sliceY_le {G : Type*} {D : ℕ} {n : Fin (D + 1) → ℕ}
    (e1 e2 : Fin (mTot D n) ≃ LowerIdx D n) (Y : RMat G (mTot D n) (mTot D n))
    (a b : Fin D) : matWt (sliceY e1 e2 Y a b) ≤ matWt Y := by
  rw [matWt_eq_sum_sliceY e1 e2 Y]
  exact le_trans
    (Finset.single_le_sum (f := fun b' => matWt (sliceY e1 e2 Y a b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    (Finset.single_le_sum (f := fun a' => ∑ b', matWt (sliceY e1 e2 Y a' b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private lemma staircase_entry {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    {M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)} {H : RMat G (mTot D n) (nTot D n)}
    {eTot : Fin (nTot D n) ≃ TotalIdx D n} {eLow : Fin (mTot D n) ≃ LowerIdx D n}
    (hA : IsStaircaseApply M H eTot eLow) (a : Fin D) (i : Fin (n a.castSucc))
    (b : Fin (D + 1)) (j : Fin (n b)) :
    H (eLow.symm ⟨a, i⟩) (eTot.symm ⟨b, j⟩) =
      if hb : b = a.succ then M a i (hb ▸ j)
      else if hc : b = a.castSucc then (if (hc ▸ j) = i then 1 else 0) else 0 := by
  classical
  let v : TotalIdx D n → GroupAlg G := fun p => if p = ⟨b, j⟩ then 1 else 0
  have hEq := hA v (eLow.symm ⟨a, i⟩); rw [Equiv.apply_symm_apply] at hEq
  rw [Finset.sum_eq_single (eTot.symm ⟨b, j⟩)] at hEq
  · simp only [v, Equiv.apply_symm_apply, ite_true, mul_one, staircaseApply] at hEq; rw [hEq]
    by_cases hb : b = a.succ
    · subst hb; simp only [dite_true]
      have hne : (⟨a.castSucc, i⟩ : TotalIdx D n) ≠ ⟨a.succ, j⟩ := fun h => by
        have := congrArg (fun p : TotalIdx D n => p.1.val) h; simp at this
      rw [show (if (⟨a.castSucc, i⟩ : TotalIdx D n) = ⟨a.succ, j⟩ then (1 : GroupAlg G) else 0) =
        0 from by simp [hne], add_zero, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [show (⟨a.succ, k⟩ : TotalIdx D n) ≠ ⟨a.succ, j⟩ from
          fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · simp only [hb, dite_false]
      rw [Finset.sum_eq_zero fun k _ => by
        simp [show (⟨a.succ, k⟩ : TotalIdx D n) ≠ ⟨b, j⟩ from
          fun h => hb (congrArg Sigma.fst h).symm], zero_add]
      by_cases hc : b = a.castSucc
      · subst hc; simp only [dite_true]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, show (⟨a.castSucc, i⟩ : TotalIdx D n) ≠ ⟨a.castSucc, j⟩ from
            fun h => hji (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm]
      · simp [hc, show (⟨a.castSucc, i⟩ : TotalIdx D n) ≠ ⟨b, j⟩ from
          fun h => hc (congrArg Sigma.fst h).symm]
  · intro k _ hk
    simp [v, show eTot k ≠ ⟨b, j⟩ from fun h => hk (by simpa using congrArg eTot.symm h)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Entrywise evaluation of `H * X` at row `(a, i)` and arbitrary column `j`. -/
lemma row_mul_H {G : Type*} [Group G] {D c : ℕ} {n : Fin (D + 1) → ℕ}
    {M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)} {H : RMat G (mTot D n) (nTot D n)}
    {eTot : Fin (nTot D n) ≃ TotalIdx D n} {eLow : Fin (mTot D n) ≃ LowerIdx D n}
    (hA : IsStaircaseApply M H eTot eLow) (X : RMat G (nTot D n) c)
    (a : Fin D) (i : Fin (n a.castSucc)) (j : Fin c) :
    (H * X) (eLow.symm ⟨a, i⟩) j =
      (∑ k : Fin (n a.succ), M a i k * X (eTot.symm ⟨a.succ, k⟩) j) +
      X (eTot.symm ⟨a.castSucc, i⟩) j := by
  have hEq := hA (fun p => X (eTot.symm p) j) (eLow.symm ⟨a, i⟩)
  rw [Equiv.apply_symm_apply] at hEq
  simpa only [Matrix.mul_apply, Equiv.symm_apply_apply, staircaseApply] using hEq

/-- Entrywise evaluation of `Y * H` at arbitrary row `i` and column `(b, j)`. -/
lemma col_mul_H {G : Type*} [Group G] {D r : ℕ} {n : Fin (D + 1) → ℕ}
    {M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)} {H : RMat G (mTot D n) (nTot D n)}
    {eTot : Fin (nTot D n) ≃ TotalIdx D n} {eLow : Fin (mTot D n) ≃ LowerIdx D n}
    (hA : IsStaircaseApply M H eTot eLow) (Y : RMat G r (mTot D n))
    (i : Fin r) (b : Fin (D + 1)) (j : Fin (n b)) :
    (Y * H) i (eTot.symm ⟨b, j⟩) =
      ∑ c : Fin D,
        if hb : b = c.succ then
          ∑ k : Fin (n c.castSucc), Y i (eLow.symm ⟨c, k⟩) * M c k (hb ▸ j)
        else if hc : b = c.castSucc then Y i (eLow.symm ⟨c, hc ▸ j⟩) else 0 := by
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_equiv eLow _ (fun q => Y i (eLow.symm q) * H (eLow.symm q) (eTot.symm ⟨b, j⟩))
    (fun _ => by simp), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [staircase_entry hA c _ b j]
  by_cases hb : b = c.succ
  · simp [hb]
  · by_cases hc : b = c.castSucc
    · subst hc; simp only [hb, dite_false, dite_true]; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · simp [hb, hc]

/-- Grid identity at column `0` for any `X`-cycle `H1 * X + Y * H2 = 0`. -/
lemma grid_col0_eq {G : Type*} [Group G] {D : ℕ} (hD : 1 ≤ D) {n : Fin (D + 1) → ℕ}
    {M1 M2 : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot D n) (nTot D n)} {eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n}
    {eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n}
    (hA1 : IsStaircaseApply M1 H1 eTot1 eLow1) (hA2 : IsStaircaseApply M2 H2 eTot2 eLow2)
    {p : RMat G (nTot D n) (nTot D n) × RMat G (mTot D n) (mTot D n)}
    (hDel : lpDel1 H1 H2 p = 0) (a : Fin D) :
    let z0 : Fin D := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hD⟩
    M1 a * sliceX eTot1 eTot2 p.1 a.succ z0.castSucc =
      sliceX eTot1 eTot2 p.1 a.castSucc z0.castSucc + sliceY eLow1 eLow2 p.2 a z0 := by
  intro z0
  apply eq_of_rMat_add_eq_zero
  funext i j
  have h0 := congrFun (congrFun hDel (eLow1.symm ⟨a, i⟩)) (eTot2.symm ⟨z0.castSucc, j⟩)
  simp only [lpDel1, Matrix.add_apply, Matrix.zero_apply] at h0 ⊢
  rw [row_mul_H hA1, col_mul_H hA2, Finset.sum_eq_single z0] at h0
  · have hne : z0.castSucc ≠ z0.succ := fun h => by have := congrArg Fin.val h; simp at this
    simp only [hne, dite_false, dite_true] at h0
    simpa only [Matrix.mul_apply, sliceX, sliceY, add_assoc] using h0
  · intro c _ hc
    have h1 : z0.castSucc ≠ c.succ := fun h => by
      have := congrArg Fin.val h; simp [z0] at this
    have h2 : z0.castSucc ≠ c.castSucc := fun h => hc (Fin.ext (congrArg Fin.val h).symm)
    simp only [h1, h2, dite_false]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Local cell syndrome bound at `(a, b)` for any `X`-cycle `H1 * X + Y * H2 = 0`. -/
lemma grid_cell_syn_le {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    {M1 M2 : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot D n) (nTot D n)} {eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n}
    {eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n}
    (hA1 : IsStaircaseApply M1 H1 eTot1 eLow1) (hA2 : IsStaircaseApply M2 H2 eTot2 eLow2)
    {p : RMat G (nTot D n) (nTot D n) × RMat G (mTot D n) (mTot D n)}
    (hDel : lpDel1 H1 H2 p = 0) (a b : Fin D) :
    matWt (M1 a * sliceX eTot1 eTot2 p.1 a.succ b.succ + sliceY eLow1 eLow2 p.2 a b * M2 b) ≤
      matWt (sliceX eTot1 eTot2 p.1 a.castSucc b.succ) +
      if h : b.val + 1 < D then matWt (sliceY eLow1 eLow2 p.2 a ⟨b.val + 1, h⟩) else 0 := by
  let tail : RMat G (n a.castSucc) (n b.succ) := fun i j =>
    if h : b.val + 1 < D then
      sliceY eLow1 eLow2 p.2 a ⟨b.val + 1, h⟩ i
        ((show (⟨b.val + 1, h⟩ : Fin D).castSucc = b.succ from Fin.ext rfl).symm ▸ j)
    else 0
  have hEq : M1 a * sliceX eTot1 eTot2 p.1 a.succ b.succ + sliceY eLow1 eLow2 p.2 a b * M2 b =
      sliceX eTot1 eTot2 p.1 a.castSucc b.succ + tail := by
    apply eq_of_rMat_add_eq_zero; funext i j
    have h := congrFun (congrFun hDel (eLow1.symm ⟨a, i⟩)) (eTot2.symm ⟨b.succ, j⟩)
    simp only [lpDel1, Matrix.add_apply, Matrix.zero_apply] at h
    have hCol : (p.2 * H2) (eLow1.symm ⟨a, i⟩) (eTot2.symm ⟨b.succ, j⟩) =
        (sliceY eLow1 eLow2 p.2 a b * M2 b) i j + tail i j := by
      rw [col_mul_H hA2]; dsimp only [tail]
      by_cases hlt : b.val + 1 < D
      · simp only [hlt, dite_true]; let b' : Fin D := ⟨b.val + 1, hlt⟩
        have hne : b' ≠ b := fun he => by have := congrArg Fin.val he; dsimp [b'] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ ({b, b'} : Finset (Fin D))),
          Finset.sum_pair hne.symm]
        · have h1 : b.succ ≠ b'.succ := fun he => hne (Fin.succ_injective _ he).symm
          have h2 : b.succ = b'.castSucc := Fin.ext rfl
          simp only [dite_true, h1, dite_false]; simp only [h2, dite_true]; rfl
        · intro c _ hc; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          have h1 : b.succ ≠ c.succ := fun he => hc.1 (Fin.succ_injective _ he).symm
          have h2 : b.succ ≠ c.castSucc := fun he =>
            hc.2 (Fin.ext (by have := congrArg Fin.val he; dsimp [b']; simp at this; omega))
          simp only [h1, h2, dite_false]
      · simp only [hlt, dite_false, add_zero]; rw [Finset.sum_eq_single b]
        · simp only [dite_true]; rfl
        · intro c _ hc
          have h1 : b.succ ≠ c.succ := fun he => hc (Fin.succ_injective _ he).symm
          have h2 : b.succ ≠ c.castSucc := fun he =>
            hlt (by have := congrArg Fin.val he; simp at this; omega)
          simp only [h1, h2, dite_false]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
    rw [row_mul_H hA1, hCol] at h
    calc _ = ((∑ k, M1 a i k * p.1 (eTot1.symm ⟨a.succ, k⟩) (eTot2.symm ⟨b.succ, j⟩)) +
              p.1 (eTot1.symm ⟨a.castSucc, i⟩) (eTot2.symm ⟨b.succ, j⟩)) +
            ((sliceY eLow1 eLow2 p.2 a b * M2 b) i j + tail i j) := by
          simp only [Matrix.add_apply, Matrix.mul_apply, sliceX]; abel
      _ = 0 := h
  rw [hEq]; refine le_trans (matWt_add_le _ _) (Nat.add_le_add_left ?_ _)
  by_cases hlt : b.val + 1 < D
  · simp only [hlt, dite_true]
    have hbEq : (⟨b.val + 1, hlt⟩ : Fin D).castSucc = b.succ := Fin.ext rfl
    have hCast : ∀ {x y : Fin (D + 1)} (he : x = y) (A : RMat G (n a.castSucc) (n x)),
        matWt (fun i j => A i (he.symm ▸ j)) = matWt A := by rintro _ _ rfl _; rfl
    have ht : tail = fun i j => sliceY eLow1 eLow2 p.2 a ⟨b.val + 1, hlt⟩ i (hbEq.symm ▸ j) := by
      funext i j; simp [tail, hlt]
    rw [ht, hCast hbEq]
  · simp only [hlt, dite_false]
    have ht : tail = 0 := by funext i j; simp [tail, hlt]
    rw [ht, matWt_zero]

end
end FastQLDPC
end
