module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Algebra.StaircaseMat
public import FastQLDPC.Algebra.ChainDuality
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Canonical Projection Stabilizer Generators (`Encoder.ProjLowCode`)

Computes `chainToBits` for elementary single-entry matrices and evaluates the canonical `X`- and
`Z`-stabilizer generators of the projected staircase code `(P₁, P₂)` on top and lower sectors.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

/-- `chainToBits` of a single-entry matrix on the left (`Q00`) sector. -/
lemma chainToBits_single_inl {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G)) (i : Fin n1) (j : Fin n2)
    (g : G) :
    chainToBits idx (Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)), (0 : RMat G m1 m2)) =
      Pi.single (idx.symm (Sum.inl (i, j, g))) 1 := by
  ext q; simp only [chainToBits, Pi.single_apply, idx.eq_symm_apply]
  rcases hq : idx q with ⟨i', j', g'⟩ | ⟨_, _, _⟩
  · simp only [Matrix.single_apply, Sum.inl.injEq, Prod.mk.injEq]
    rcases eq_or_ne i i' with rfl | hi
    · rcases eq_or_ne j j' with rfl | hj
      · rcases eq_or_ne g' g with rfl | hg <;> simp [MonoidAlgebra.coeff_single, *]
      · simp [hj, hj.symm]
    · simp [hi, hi.symm]
  · simp

/-- `chainToBits` of a single-entry matrix on the right (`Q11`) sector. -/
lemma chainToBits_single_inr {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G)) (a : Fin m1) (b : Fin m2)
    (g : G) :
    chainToBits idx ((0 : RMat G n1 n2), Matrix.single a b (MonoidAlgebra.single g (1 : ZMod 2))) =
      Pi.single (idx.symm (Sum.inr (a, b, g))) 1 := by
  ext q; simp only [chainToBits, Pi.single_apply, idx.eq_symm_apply]
  rcases hq : idx q with ⟨_, _, _⟩ | ⟨a', b', g'⟩
  · simp
  · simp only [Matrix.single_apply, Sum.inr.injEq, Prod.mk.injEq]
    rcases eq_or_ne a a' with rfl | ha
    · rcases eq_or_ne b b' with rfl | hb
      · rcases eq_or_ne g' g with rfl | hg <;> simp [MonoidAlgebra.coeff_single, *]
      · simp [hb, hb.symm]
    · simp [ha, ha.symm]

/-- Bit-vector formula for elementary `X`-stabilizers `(W P₂, P₁ W)` of `(P₁, P₂)`. -/
lemma projLow_Xgen {G : Type*} [Group G] [Fintype G] {D N : ℕ} {n : Fin (D + 1) → ℕ}
    (eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n) (eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n)
    (hTop1 : ∀ i : Fin (n (Fin.last D)), eTot1 (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G))
    (i : Fin (nTot D n)) (b : Fin (mTot D n)) (g : G) :
    let P1 : RMat G (mTot D n) (nTot D n) := projLowMat eTot1 eLow1
    let P2 : RMat G (mTot D n) (nTot D n) := projLowMat eTot2 eLow2
    let W : RMat G (nTot D n) (mTot D n) := Matrix.single i b (MonoidAlgebra.single g (1 : ZMod 2))
    (∀ iD, i = Fin.castAdd (mTot D n) iD → chainToBits idx (W * P2, P1 * W) =
      Pi.single (idx.symm (Sum.inl (Fin.castAdd (mTot D n) iD, lowIdx eTot2 eLow2 b, g))) 1) ∧
    (∀ a, i = lowIdx eTot1 eLow1 a → chainToBits idx (W * P2, P1 * W) =
      Pi.single (idx.symm (Sum.inl (lowIdx eTot1 eLow1 a, lowIdx eTot2 eLow2 b, g))) 1 +
      Pi.single (idx.symm (Sum.inr (a, b, g))) 1) := by
  let P1 : RMat G (mTot D n) (nTot D n) := projLowMat eTot1 eLow1
  let P2 : RMat G (mTot D n) (nTot D n) := projLowMat eTot2 eLow2
  let sg : GroupAlg G := MonoidAlgebra.single g (1 : ZMod 2)
  have hWP : Matrix.single i b sg * P2 = Matrix.single i (lowIdx eTot2 eLow2 b) sg := by
    apply Matrix.ext; intro i' j'
    simp only [Matrix.mul_apply, Matrix.single_apply, P2, projLowMat, Matrix.of_apply]
    rw [Finset.sum_eq_single b (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    rcases eq_or_ne j' (lowIdx eTot2 eLow2 b) with rfl | h2
    · simp
    · simp [h2, h2.symm]
  refine ⟨fun iD hi => ?_, fun a hi => ?_⟩
  · have h0 : P1 * Matrix.single i b sg = 0 := by
      apply Matrix.ext; intro a' b'
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        simp only [P1, projLowMat, Matrix.of_apply, Matrix.single_apply]
        rcases eq_or_ne k (lowIdx eTot1 eLow1 a') with rfl | hk
        · have hne : i ≠ lowIdx eTot1 eLow1 a' := by
            rw [hi]; exact castAdd_ne_lowIdx eTot1 eLow1 hTop1 iD a'
          simp [hne]
        · simp [hk]
    change chainToBits idx (Matrix.single i b sg * P2, P1 * Matrix.single i b sg) = _
    rw [hWP, h0, ← hi]; exact chainToBits_single_inl idx i (lowIdx eTot2 eLow2 b) g
  · subst hi; rw [hWP]
    have h1 : P1 * Matrix.single (lowIdx eTot1 eLow1 a) b sg = Matrix.single a b sg := by
      apply Matrix.ext; intro a' b'
      rw [Matrix.mul_apply]
      simp only [P1, projLowMat, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (lowIdx eTot1 eLow1 a) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      rcases eq_or_ne a a' with rfl | ha
      · simp
      · simp [ha, (lowIdx_inj eTot1 eLow1).ne ha]
    rw [h1]
    have hs := chainToBits_add idx
      (Matrix.single (lowIdx eTot1 eLow1 a) (lowIdx eTot2 eLow2 b) sg, (0 : RMat G _ _))
      ((0 : RMat G _ _), Matrix.single a b sg)
    simp only [add_zero, zero_add] at hs
    exact hs.trans (congrArg₂ (· + ·) (chainToBits_single_inl idx _ _ g)
      (chainToBits_single_inr idx _ _ g))

/-- Bit-vector formula for elementary `Z`-stabilizers `(P₁ᴴ V, V P₂ᴴ)` of `(P₁, P₂)`. -/
lemma projLow_Zgen {G : Type*} [Group G] [Fintype G] {D N : ℕ} {n : Fin (D + 1) → ℕ}
    (eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n) (eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n)
    (hTop2 : ∀ i : Fin (n (Fin.last D)), eTot2 (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G))
    (a : Fin (mTot D n)) (j : Fin (nTot D n)) (g : G) :
    let P1 : RMat G (mTot D n) (nTot D n) := projLowMat eTot1 eLow1
    let P2 : RMat G (mTot D n) (nTot D n) := projLowMat eTot2 eLow2
    let V : RMat G (mTot D n) (nTot D n) := Matrix.single a j (MonoidAlgebra.single g (1 : ZMod 2))
    (∀ jD, j = Fin.castAdd (mTot D n) jD → chainToBits idx (P1ᴴ * V, V * P2ᴴ) =
      Pi.single (idx.symm (Sum.inl (lowIdx eTot1 eLow1 a, Fin.castAdd (mTot D n) jD, g))) 1) ∧
    (∀ b, j = lowIdx eTot2 eLow2 b → chainToBits idx (P1ᴴ * V, V * P2ᴴ) =
      Pi.single (idx.symm (Sum.inl (lowIdx eTot1 eLow1 a, lowIdx eTot2 eLow2 b, g))) 1 +
      Pi.single (idx.symm (Sum.inr (a, b, g))) 1) := by
  let P1 : RMat G (mTot D n) (nTot D n) := projLowMat eTot1 eLow1
  let P2 : RMat G (mTot D n) (nTot D n) := projLowMat eTot2 eLow2
  let sg : GroupAlg G := MonoidAlgebra.single g (1 : ZMod 2)
  have hPV : P1ᴴ * Matrix.single a j sg = Matrix.single (lowIdx eTot1 eLow1 a) j sg := by
    apply Matrix.ext; intro i' j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      P1, projLowMat, Matrix.of_apply]
    rw [Finset.sum_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    rcases eq_or_ne i' (lowIdx eTot1 eLow1 a) with rfl | h1
    · simp
    · simp [h1, h1.symm]
  refine ⟨fun jD hj => ?_, fun b hj => ?_⟩
  · have h0 : Matrix.single a j sg * P2ᴴ = 0 := by
      apply Matrix.ext; intro a' b'
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        simp only [Matrix.conjTranspose_apply, P2, projLowMat, Matrix.of_apply, Matrix.single_apply]
        rcases eq_or_ne k (lowIdx eTot2 eLow2 b') with rfl | hk
        · have hne : j ≠ lowIdx eTot2 eLow2 b' := by
            rw [hj]; exact castAdd_ne_lowIdx eTot2 eLow2 hTop2 jD b'
          simp [hne]
        · simp [hk]
    change chainToBits idx (P1ᴴ * Matrix.single a j sg, Matrix.single a j sg * P2ᴴ) = _
    rw [hPV, h0, ← hj]; exact chainToBits_single_inl idx (lowIdx eTot1 eLow1 a) j g
  · subst hj; rw [hPV]
    have h1 : Matrix.single a (lowIdx eTot2 eLow2 b) sg * P2ᴴ = Matrix.single a b sg := by
      apply Matrix.ext; intro a' b'
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, P2, projLowMat, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (lowIdx eTot2 eLow2 b) (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      rcases eq_or_ne b b' with rfl | hb
      · simp
      · simp [hb, (lowIdx_inj eTot2 eLow2).ne hb]
    rw [h1]
    have hs := chainToBits_add idx
      (Matrix.single (lowIdx eTot1 eLow1 a) (lowIdx eTot2 eLow2 b) sg, (0 : RMat G _ _))
      ((0 : RMat G _ _), Matrix.single a b sg)
    simp only [add_zero, zero_add] at hs
    exact hs.trans (congrArg₂ (· + ·) (chainToBits_single_inl idx _ _ g)
      (chainToBits_single_inr idx _ _ g))

end

end FastQLDPC
end
