module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Bit-Chain Bijection and `dotProduct` Adjointness (`Algebra.ChainDuality`)

Provides the inverse map `bitsToChain` to `chainToBits`, additive homomorphism lemmas,
and the `dotProduct` adjoint identity for two-sided `RMat` multiplication `X ↦ L * X * R`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

/-- Inverse of `chainToBits`: decode an `N`-bit vector over `ZMod 2` into a 1-chain `(X, Y)`. -/
def bitsToChain {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (x : Fin N → ZMod 2) : RMat G n1 n2 × RMat G m1 m2 :=
  (fun i j => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g =>
      x (idx.symm (Sum.inl (i, j, g)))),
   fun i j => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g =>
      x (idx.symm (Sum.inr (i, j, g)))))

/-- `chainToBits` is a left inverse to `bitsToChain`. -/
@[simp] lemma chainToBits_bitsToChain {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G)) (x : Fin N → ZMod 2) :
    chainToBits idx (bitsToChain idx x) = x := by
  ext q; simp only [chainToBits, bitsToChain]
  rcases hq : idx q with ⟨i, j, g⟩ | ⟨i, j, g⟩ <;> simp [idx.symm_apply_eq.mpr hq.symm]

/-- `bitsToChain` is a left inverse to `chainToBits`. -/
@[simp] lemma bitsToChain_chainToBits {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (p : RMat G n1 n2 × RMat G m1 m2) :
    bitsToChain idx (chainToBits idx p) = p := by
  refine Prod.ext ?_ ?_ <;> (ext i j g; simp [bitsToChain, chainToBits])

/-- `chainToBits` preserves entrywise addition. -/
lemma chainToBits_add {G : Type*} {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (p q : RMat G n1 n2 × RMat G m1 m2) :
    chainToBits idx (p.1 + q.1, p.2 + q.2) = chainToBits idx p + chainToBits idx q := by
  ext r; simp only [chainToBits, Pi.add_apply]; cases idx r <;> simp

/-- `chainToBits` maps `(0, 0)` to `0`. -/
@[simp] lemma chainToBits_zero {G : Type*} {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G)) :
    chainToBits idx ((0 : RMat G n1 n2), (0 : RMat G m1 m2)) = 0 := by
  ext r; simp only [chainToBits, Pi.zero_apply]; cases idx r <;> simp

/-- Pointwise evaluation of a finite sum in `GroupAlg G`. -/
lemma coeff_finset_sum {G ι : Type*} (s : Finset ι) (f : ι → GroupAlg G) (g : G) :
    (∑ t ∈ s, f t).coeff g = ∑ t ∈ s, (f t).coeff g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h _ => simp [Finset.sum_insert h]

/-- `dotProduct` adjointness for two-sided `RMat` multiplication `X ↦ L * X * R` on `Q00`. -/
lemma dotProduct_chainToBits_mul {G : Type*} [Group G] [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (L : RMat G n1 n1) (R : RMat G n2 n2) (a x : RMat G n1 n2 × RMat G m1 m2) :
    dotProduct (chainToBits idx (Lᴴ * a.1 * Rᴴ, a.2)) (chainToBits idx x) =
      dotProduct (chainToBits idx a) (chainToBits idx (L * x.1 * R, x.2)) := by
  have hdot : ∀ p q : RMat G n1 n2 × RMat G m1 m2,
      dotProduct (chainToBits idx p) (chainToBits idx q) =
        (∑ i, ∑ j, ∑ g, (p.1 i j).coeff g * (q.1 i j).coeff g) +
        (∑ i, ∑ j, ∑ g, (p.2 i j).coeff g * (q.2 i j).coeff g) := fun p q => by
    unfold dotProduct; rw [Fintype.sum_equiv idx _ (fun t => match t with
      | Sum.inl (i, j, g) => (p.1 i j).coeff g * (q.1 i j).coeff g
      | Sum.inr (i, j, g) => (p.2 i j).coeff g * (q.2 i j).coeff g)
      (fun r => by simp only [chainToBits]; cases idx r <;> rfl)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL : ∀ (A X : RMat G n1 n2),
      (∑ i, ∑ j, ∑ g, ((Lᴴ * A) i j).coeff g * (X i j).coeff g) =
      (∑ i, ∑ j, ∑ g, (A i j).coeff g * ((L * X) i j).coeff g) := fun A X => by
    simp_rw [Matrix.mul_apply, coeff_finset_sum, groupAlg_mul_coeff_fintype,
      Matrix.conjTranspose_apply, groupAlg_star_coeff, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ g, ∑ k, ∑ h, (L k i).coeff h⁻¹ * (A k j).coeff (h⁻¹ * g) * (X i j).coeff g
        = ∑ i, ∑ k, ∑ j, ∑ g, ∑ h,
            (L k i).coeff h⁻¹ * (A k j).coeff (h⁻¹ * g) * (X i j).coeff g :=
          Finset.sum_congr rfl fun _ _ =>
            (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ g, ∑ h,
            (L k i).coeff h⁻¹ * (A k j).coeff (h⁻¹ * g) * (X i j).coeff g := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ g, ∑ h,
            (A k j).coeff g * ((L k i).coeff h * (X i j).coeff (h⁻¹ * g)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
          have h1 : ∀ g, (∑ h, (L k i).coeff h⁻¹ * (A k j).coeff (h⁻¹ * g) * (X i j).coeff g) =
              ∑ h, (L k i).coeff h * (A k j).coeff (h * g) * (X i j).coeff g := fun g =>
            Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => by simp
          simp_rw [h1]; rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun h _ => Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g =>
            by simp [mul_left_comm, mul_comm]).trans Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ g, ∑ i, ∑ h,
            (A k j).coeff g * ((L k i).coeff h * (X i j).coeff (h⁻¹ * g)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hR : ∀ (A X : RMat G n1 n2),
      (∑ i, ∑ j, ∑ g, ((A * Rᴴ) i j).coeff g * (X i j).coeff g) =
      (∑ i, ∑ j, ∑ g, (A i j).coeff g * ((X * R) i j).coeff g) := fun A X => by
    simp_rw [Matrix.mul_apply, coeff_finset_sum, groupAlg_mul_coeff_fintype,
      Matrix.conjTranspose_apply, groupAlg_star_coeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, ∑ g, ∑ k, ∑ h, (A i k).coeff h * (R j k).coeff (h⁻¹ * g)⁻¹ * (X i j).coeff g
        = ∑ j, ∑ k, ∑ g, ∑ h, (A i k).coeff h * (R j k).coeff (g⁻¹ * h) * (X i j).coeff g :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by rw [_root_.mul_inv_rev, inv_inv])
      _ = ∑ k, ∑ j, ∑ g, ∑ h, (A i k).coeff h * (R j k).coeff (g⁻¹ * h) * (X i j).coeff g :=
          Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ h, ∑ g, (A i k).coeff h * ((X i j).coeff g * (R j k).coeff (g⁻¹ * h)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring)
      _ = ∑ k, ∑ h, ∑ j, ∑ g, (A i k).coeff h * ((X i j).coeff g * (R j k).coeff (g⁻¹ * h)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hdot, hdot]; dsimp only; rw [hR, hL, Matrix.mul_assoc]

end

end FastQLDPC
end
