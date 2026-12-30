module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Algebra.StaircaseElim
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Staircase Elimination Matrices (`Algebra.StaircaseMat`)

Realizes the staircase elimination operators `T, T⁻¹` as explicit matrices over `𝔽₂[G]`
satisfying `H T = P_low`, `T T⁻¹ = T⁻¹ T = 1`, and `P_low T⁻¹ = H`, together with the
index dichotomy `Fin (nTot D n) ≃ Fin (n D) ⊕ Fin (mTot D n)`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

variable {G : Type*} [Group G]

/-- Lower-sector column index in `Fin (nTot D n)` corresponding to `a : Fin (mTot D n)`. -/
def lowIdx {D : ℕ} {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (eLow : Fin (mTot D n) ≃ LowerIdx D n) (a : Fin (mTot D n)) : Fin (nTot D n) :=
  eTot.symm ⟨(eLow a).1.castSucc, (eLow a).2⟩

/-- Injectivity of `lowIdx`. -/
lemma lowIdx_inj {D : ℕ} {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (eLow : Fin (mTot D n) ≃ LowerIdx D n) : Function.Injective (lowIdx eTot eLow) := fun _ _ h =>
  let hs := Sigma.mk.inj_iff.mp (eTot.symm.injective h)
  eLow.injective (Sigma.ext (Fin.castSucc_injective D hs.1) hs.2)

/-- Top-sector coordinates `Fin.castAdd` are disjoint from lower-sector coordinates `lowIdx`. -/
lemma castAdd_ne_lowIdx {D : ℕ} {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (eLow : Fin (mTot D n) ≃ LowerIdx D n)
    (hTop : ∀ i : Fin (n (Fin.last D)), eTot (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (i : Fin (n (Fin.last D))) (a : Fin (mTot D n)) :
    Fin.castAdd (mTot D n) i ≠ lowIdx eTot eLow a := fun h => by
  have h1 := congrArg eTot h; rw [hTop i, lowIdx, Equiv.apply_symm_apply] at h1
  exact Fin.castSucc_ne_last (eLow a).1 (Sigma.mk.inj_iff.mp h1).1.symm

/-- Dichotomy of `Fin (nTot D n)` into top-sector `Fin.castAdd` and lower-sector `lowIdx`. -/
lemma fin_nTot_cases {D : ℕ} {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (eLow : Fin (mTot D n) ≃ LowerIdx D n)
    (hTop : ∀ i : Fin (n (Fin.last D)), eTot (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (i : Fin (nTot D n)) :
    (∃ iD : Fin (n (Fin.last D)), i = Fin.castAdd (mTot D n) iD) ∨
    (∃ a : Fin (mTot D n), i = lowIdx eTot eLow a) := by
  have h := eTot.symm_apply_apply i
  generalize eTot i = p at h; rcases p with ⟨b, c⟩
  revert c h; refine Fin.lastCases (fun c h => ?_) (fun a c h => ?_) b
  · exact Or.inl ⟨c, by rw [← h, ← hTop c]; exact eTot.symm_apply_apply _⟩
  · exact Or.inr ⟨eLow.symm ⟨a, c⟩, by rw [lowIdx, Equiv.apply_symm_apply]; exact h.symm⟩

/-- Canonical lower-sector projection matrix `[0 | I]` aligned with `(eTot, eLow)`. -/
def projLowMat {D : ℕ} {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (eLow : Fin (mTot D n) ≃ LowerIdx D n) : RMat G (mTot D n) (nTot D n) :=
  Matrix.of fun a j => if j = lowIdx eTot eLow a then 1 else 0

/-- Elementary staircase shear matrix `E_k` realizing `shearApply M k` via left multiplication. -/
def shearMat {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (k : Fin D) : RMat G (nTot D n) (nTot D n) :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    if h1 : (eTot i).1 = k.castSucc then
      if h2 : (eTot j).1 = k.succ then M k (h1 ▸ (eTot i).2) (h2 ▸ (eTot j).2) else 0
    else 0

/-- Inverse elimination (reconstruction) matrix `T = E_0 * ⋯ * E_{D-1}`. -/
def staircaseTMat {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) : RMat G (nTot D n) (nTot D n) :=
  (List.finRange D).foldr (fun k A => shearMat M eTot k * A) 1

/-- Forward elimination matrix `T⁻¹ = E_{D-1} * ⋯ * E_0`. -/
def staircaseTInvMat {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) : RMat G (nTot D n) (nTot D n) :=
  (List.finRange D).foldl (fun A k => shearMat M eTot k * A) 1

/-- Entrywise left-multiplication formula for `shearMat M eTot k`. -/
lemma shearMat_mul_apply {D p : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (k : Fin D) (X : RMat G (nTot D n) p)
    (i : Fin (nTot D n)) (j : Fin p) :
    (shearMat M eTot k * X) i j = shearApply M k (fun x => X (eTot.symm x) j) (eTot i) := by
  rw [Matrix.mul_apply]; simp only [shearMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ l, (if i = l then (1 : GroupAlg G) else 0) * X l j) = X i j := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (by simp)]; simp
  rw [h1]; generalize he : eTot i = xi; rcases xi with ⟨b, r⟩
  simp only [shearApply, ← he, Equiv.symm_apply_apply]; by_cases hb : b = k.castSucc
  · subst hb; simp only [↓reduceDIte]; congr 1
    rw [Fintype.sum_equiv eTot _ (fun x : TotalIdx D n =>
      (if h2 : x.1 = k.succ then M k r (h2 ▸ x.2) else 0) * X (eTot.symm x) j)
      (fun l => by simp [Equiv.symm_apply_apply])]
    rw [Fintype.sum_sigma, Finset.sum_eq_single k.succ (fun b' _ hb' => by simp [hb']) (by simp)]
    simp
  · simp [hb]

/-- Entrywise right-multiplication formula for `shearMat M eTot k`. -/
lemma mul_shearMat_apply {D p : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (k : Fin D) (X : RMat G p (nTot D n))
    (i : Fin p) (j : Fin (nTot D n)) :
    (X * shearMat M eTot k) i j = X i j +
      if h2 : (eTot j).1 = k.succ then
        ∑ r : Fin (n k.castSucc), X i (eTot.symm ⟨k.castSucc, r⟩) * M k r (h2 ▸ (eTot j).2)
      else 0 := by
  rw [Matrix.mul_apply]; simp only [shearMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ l, X i l * if l = j then (1 : GroupAlg G) else 0) = X i j := by
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]; simp
  rw [h1]; congr 1; by_cases hb : (eTot j).1 = k.succ
  · simp only [hb, ↓reduceDIte]
    rw [Fintype.sum_equiv eTot _ (fun x : TotalIdx D n =>
      X i (eTot.symm x) * if h1 : x.1 = k.castSucc then
        M k (h1 ▸ x.2) (hb ▸ (eTot j).2) else 0) (fun l => by simp [Equiv.symm_apply_apply])]
    rw [Fintype.sum_sigma, Finset.sum_eq_single k.castSucc (fun b' _ hb' => by simp [hb']) (by simp)]
    simp
  · simp [hb]

private lemma foldr_shearMat_mul {D p : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (ks : List (Fin D)) (X : RMat G (nTot D n) p)
    (i : Fin (nTot D n)) (j : Fin p) :
    (ks.foldr (fun k A => shearMat M eTot k * A) 1 * X) i j =
      ks.foldr (fun k acc => shearApply M k acc) (fun x => X (eTot.symm x) j) (eTot i) := by
  induction ks generalizing i with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons, Matrix.mul_assoc, shearMat_mul_apply]
    exact congrFun (congrArg (shearApply M k) (funext fun x => (ih (eTot.symm x)).trans
      (by rw [Equiv.apply_symm_apply]))) (eTot i)

private lemma foldl_shearMat_mul {D p : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (ks : List (Fin D))
    (A : RMat G (nTot D n) (nTot D n)) (X : RMat G (nTot D n) p)
    (i : Fin (nTot D n)) (j : Fin p) :
    (ks.foldl (fun B k => shearMat M eTot k * B) A * X) i j =
      ks.foldl (fun acc k => shearApply M k acc) (fun x => (A * X) (eTot.symm x) j) (eTot i) := by
  induction ks generalizing A with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons]; rw [ih (shearMat M eTot k * A)]
    exact congrFun (congrArg (ks.foldl fun acc k => shearApply M k acc) (funext fun x => by
      rw [Matrix.mul_assoc, shearMat_mul_apply, Equiv.apply_symm_apply])) (eTot i)

/-- Left and right inverse identities `T⁻¹ T = 1` and `T T⁻¹ = 1` from Lemma II.2 (`staircase_elimination`). -/
lemma staircaseTMat_inverses {G : Type} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) :
    staircaseTInvMat M eTot * staircaseTMat M eTot = 1 ∧
    staircaseTMat M eTot * staircaseTInvMat M eTot = 1 := by
  obtain ⟨_, hIT, hTI, _⟩ := staircase_elimination.1 G D n M
  refine ⟨?_, ?_⟩
  · ext i j; rw [staircaseTInvMat, foldl_shearMat_mul, Matrix.one_mul]
    have hEq : (fun x => staircaseTMat M eTot (eTot.symm x) j) =
        staircaseTApply M (fun x => (1 : RMat G (nTot D n) (nTot D n)) (eTot.symm x) j) := by
      funext x; simpa [staircaseTMat, staircaseTApply] using
        foldr_shearMat_mul M eTot (List.finRange D) 1 (eTot.symm x) j
    rw [hEq, show (List.finRange D).foldl (fun acc k => shearApply M k acc) _ =
      staircaseTInvApply M _ from rfl, hIT, Equiv.symm_apply_apply]
  · ext i j; rw [staircaseTMat, foldr_shearMat_mul]
    have hEq : (fun x => staircaseTInvMat M eTot (eTot.symm x) j) =
        staircaseTInvApply M (fun x => (1 : RMat G (nTot D n) (nTot D n)) (eTot.symm x) j) := by
      funext x; simpa [staircaseTInvMat, staircaseTInvApply] using
        foldl_shearMat_mul M eTot (List.finRange D) 1 1 (eTot.symm x) j
    rw [hEq, show (List.finRange D).foldr (fun k acc => shearApply M k acc) _ =
      staircaseTApply M _ from rfl, hTI, Equiv.symm_apply_apply]

/-- Factorization `H * T = P_low` and `P_low * T⁻¹ = H` for any staircase matrix `H`. -/
lemma staircase_factorization {G : Type} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    {M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)} {H : RMat G (mTot D n) (nTot D n)}
    (eTot : Fin (nTot D n) ≃ TotalIdx D n) (eLow : Fin (mTot D n) ≃ LowerIdx D n)
    (hAct : ∀ (v : TotalIdx D n → GroupAlg G) (i : Fin (mTot D n)),
      (∑ j : Fin (nTot D n), H i j * v (eTot j)) = staircaseApply M v (eLow i)) :
    H * staircaseTMat M eTot = projLowMat eTot eLow ∧
    projLowMat eTot eLow * staircaseTInvMat M eTot = H := by
  have hHT : H * staircaseTMat M eTot = projLowMat eTot eLow := by
    obtain ⟨_, _, _, hElim⟩ := staircase_elimination.1 G D n M
    ext a j; rw [Matrix.mul_apply]
    have hEq : ∀ l, staircaseTMat M eTot l j =
        staircaseTApply M (fun x => (1 : RMat G (nTot D n) (nTot D n)) (eTot.symm x) j) (eTot l) :=
      fun l => by simpa [staircaseTMat, staircaseTApply] using
        foldr_shearMat_mul M eTot (List.finRange D) 1 l j
    simp_rw [hEq]; rw [hAct _ a, hElim _ (eLow a).1 (eLow a).2]
    simp only [projLowMat, Matrix.of_apply, lowIdx, Matrix.one_apply]
    by_cases h : j = eTot.symm ⟨(eLow a).1.castSucc, (eLow a).2⟩
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨hHT, ?_⟩
  rw [← hHT, Matrix.mul_assoc, (staircaseTMat_inverses M eTot).2, Matrix.mul_one]

end

end FastQLDPC
end
