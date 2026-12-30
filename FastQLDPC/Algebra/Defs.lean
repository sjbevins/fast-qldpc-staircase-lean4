module

public import FastQLDPC.Spec
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# Shared Mathlib Instances, Staircase Algebra, and Lossless Definitions (`Algebra.Defs`)

Provides `StarRing (GroupAlg G)`, characteristic-2 lemmas, `matWt` properties,
chimney–pyramid staircase algebra, and lossless-graph matrix realizations shared across all
proofs of Theorem 1.
-/

@[expose] public section

namespace FastQLDPC

open Matrix

noncomputable section

section GroupAlgStarRing

variable {G : Type*} [Group G]

/-- Pointwise evaluation of `star` on `GroupAlg G = MonoidAlgebra (ZMod 2) G`. -/
@[simp] lemma groupAlg_star_coeff (a : GroupAlg G) (g : G) :
    (star a).coeff g = a.coeff g⁻¹ := by
  change (Finsupp.mapDomain (Equiv.inv G) a.coeff) g = a.coeff g⁻¹
  rw [← Finsupp.equivMapDomain_eq_mapDomain (Equiv.inv G) a.coeff]
  exact Finsupp.equivMapDomain_apply (Equiv.inv G) a.coeff g

/-- Support of `star a` is the inverse image of the support of `a`. -/
lemma groupAlg_star_support [DecidableEq G] (a : GroupAlg G) :
    (star a).coeff.support = a.coeff.support.image (·⁻¹) := by
  ext u
  simp only [Finsupp.mem_support_iff, groupAlg_star_coeff, Finset.mem_image]
  exact ⟨fun h => ⟨u⁻¹, h, inv_inv u⟩, fun ⟨x, hx, h⟩ => by subst h; simpa using hx⟩

/-- `GroupAlg G = MonoidAlgebra (ZMod 2) G` is a `StarRing` under `(a*)_g = a_{g⁻¹}`. -/
instance instStarRingGroupAlg : StarRing (GroupAlg G) where
  star_involutive a := by
    apply MonoidAlgebra.ext; ext g; simp
  star_mul a b := by
    classical
    apply MonoidAlgebra.ext; ext g
    simp only [groupAlg_star_coeff, MonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_comm]
    change ∑ y ∈ b.coeff.support, ∑ x ∈ a.coeff.support,
        (if x * y = g⁻¹ then a.coeff x * b.coeff y else 0) =
      ∑ y ∈ (star b).coeff.support, ∑ x ∈ (star a).coeff.support,
        (if y * x = g then (star b).coeff y * (star a).coeff x else 0)
    rw [groupAlg_star_support b, groupAlg_star_support a,
      Finset.sum_image (fun _ _ _ _ h => inv_injective h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => inv_injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : x * y = g⁻¹ ↔ y⁻¹ * x⁻¹ = g := by
      constructor
      · intro h; rw [← _root_.mul_inv_rev, h, inv_inv]
      · intro h; rw [← h, _root_.mul_inv_rev, inv_inv, inv_inv]
    simp [hiff, mul_comm]
  star_add a b := by
    apply MonoidAlgebra.ext; ext g; simp

/-- Characteristic-2 self-cancellation in `GroupAlg G`. -/
@[simp] lemma groupAlg_add_self (a : GroupAlg G) : a + a = 0 := by
  apply MonoidAlgebra.ext; ext g
  exact CharTwo.add_self_eq_zero (a.coeff g)

/-- Characteristic-2 self-cancellation for matrices over `GroupAlg G`. -/
@[simp] lemma rMat_add_self {m n : ℕ} (A : RMat G m n) : A + A = 0 := by
  ext i j g
  exact CharTwo.add_self_eq_zero ((A i j).coeff g)

/-- In characteristic 2, `A + B = 0` implies `A = B`. -/
lemma eq_of_rMat_add_eq_zero {m n : ℕ} {A B : RMat G m n} (h : A + B = 0) : A = B := by
  have := congrArg (· + B) h
  simpa [add_assoc] using this

/-- Entrywise convolution formula for `MonoidAlgebra (ZMod 2) G` when `G` is finite. -/
lemma groupAlg_mul_coeff_fintype [Fintype G] (a b : GroupAlg G) (g : G) :
    (a * b).coeff g = ∑ h : G, a.coeff h * b.coeff (h⁻¹ * g) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  have h1 : a.coeff.sum (fun x r => b.coeff.sum fun y s => if x * y = g then r * s else 0) =
      ∑ x : G, ∑ y : G, if x * y = g then a.coeff x * b.coeff y else 0 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [h1]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (h⁻¹ * g)]
  · simp
  · intro y _ hy; simp [show h * y ≠ g from fun heq => hy (by rw [← heq, inv_mul_cancel_left])]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact bit Hamming weight of zero matrix vanishes. -/
@[simp] lemma matWt_zero {m n : ℕ} : matWt (0 : RMat G m n) = 0 := by
  simp [matWt]

/-- Triangle inequality for exact bit Hamming weight via `Finsupp.support_add`. -/
lemma matWt_add_le {m n : ℕ} (A B : RMat G m n) :
    matWt (A + B) ≤ matWt A + matWt B := by
  classical
  simp only [matWt, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact le_trans (Finset.card_le_card Finsupp.support_add) (Finset.card_union_le _ _)

/-- Exact bit Hamming weight vanishes iff the matrix is zero. -/
lemma matWt_eq_zero_iff {m n : ℕ} {A : RMat G m n} : matWt A = 0 ↔ A = 0 := by
  simp only [matWt, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Finset.card_eq_zero, Finsupp.support_eq_empty]
  constructor
  · intro h; ext i j g
    simpa using congrArg (fun f : G →₀ ZMod 2 => f g) (h i j)
  · intro h i j; simp [h]

/-- Exact bit Hamming weight is invariant under conjugate transpose `Aᴴ`. -/
@[simp] lemma matWt_conjTranspose {m n : ℕ} (A : RMat G m n) :
    matWt Aᴴ = matWt A := by
  classical
  simp only [matWt, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [groupAlg_star_support, Finset.card_image_of_injective _ inv_injective]

end GroupAlgStarRing

section StaircaseAlgebra

/-- Total slice-coordinate index `Σ a : Fin (D + 1), Fin (n a)` of a depth-`D` staircase. -/
abbrev TotalIdx (D : ℕ) (n : Fin (D + 1) → ℕ) := Σ a : Fin (D + 1), Fin (n a)

/-- Lower slice-coordinate index `Σ a : Fin D, Fin (n a.castSucc)` of a depth-`D` staircase. -/
abbrev LowerIdx (D : ℕ) (n : Fin (D + 1) → ℕ) := Σ a : Fin D, Fin (n a.castSucc)

/-- Total lower-slice dimension `m_tot = ∑_{a=0}^{D-1} n_a`. -/
def mTot (D : ℕ) (n : Fin (D + 1) → ℕ) : ℕ :=
  ∑ a : Fin D, n a.castSucc

/-- Total slice dimension `n_tot = n_D + m_tot`. -/
def nTot (D : ℕ) (n : Fin (D + 1) → ℕ) : ℕ :=
  n (Fin.last D) + mTot D n

/-- Chimney–pyramid slice width schedule `n_a = u` (`a ≤ L`), `n_a = 2^{a-L} u` (`a > L`). -/
def chimneyPyramidWidth (u L : ℕ) (a : ℕ) : ℕ :=
  if a ≤ L then u else 2 ^ (a - L) * u

/-- Staircase operator `(H v)_a = M_a v_{a+1} + v_a` on slice-indexed vectors over `𝔽₂[G]`. -/
def staircaseApply {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (v : TotalIdx D n → GroupAlg G) : LowerIdx D n → GroupAlg G :=
  fun ⟨a, i⟩ => (∑ j : Fin (n a.succ), M a i j * v ⟨a.succ, j⟩) + v ⟨a.castSucc, i⟩

/-- Elementary staircase shear `E_k` adding `M_k v_{k+1}` to slice `k`. -/
def shearApply {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (k : Fin D) (v : TotalIdx D n → GroupAlg G) : TotalIdx D n → GroupAlg G :=
  fun ⟨b, i⟩ =>
    if h : b = k.castSucc then
      v ⟨b, i⟩ + ∑ j : Fin (n k.succ), M k (h ▸ i) j * v ⟨k.succ, j⟩
    else v ⟨b, i⟩

/-- Forward elimination cascade `T⁻¹ = E_{D-1} ∘ ⋯ ∘ E_0`. -/
def staircaseTInvApply {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (v : TotalIdx D n → GroupAlg G) : TotalIdx D n → GroupAlg G :=
  (List.finRange D).foldl (fun acc k => shearApply M k acc) v

/-- Inverse elimination cascade `T = E_0 ∘ ⋯ ∘ E_{D-1}`. -/
def staircaseTApply {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (v : TotalIdx D n → GroupAlg G) : TotalIdx D n → GroupAlg G :=
  (List.finRange D).foldr (fun k acc => shearApply M k acc) v

/-- Row bit-Hamming weight of row `i` of `A : RMat G m n`. -/
def matRowWt {G : Type*} {m n : ℕ} (A : RMat G m n) (i : Fin m) : ℕ :=
  ∑ j : Fin n, (A i j).coeff.support.card

/-- Column bit-Hamming weight of column `j` of `A : RMat G m n`. -/
def matColWt {G : Type*} {m n : ℕ} (A : RMat G m n) (j : Fin n) : ℕ :=
  ∑ i : Fin m, (A i j).coeff.support.card

/-- Realization of `staircaseApply M` by `H : RMat G (mTot D n) (nTot D n)`. -/
def IsStaircaseMatrix {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (H : RMat G (mTot D n) (nTot D n)) : Prop :=
  ∃ (eTot : Fin (nTot D n) ≃ TotalIdx D n) (eLow : Fin (mTot D n) ≃ LowerIdx D n),
    (∀ i : Fin (n (Fin.last D)), eTot (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩) ∧
    (∀ (v : TotalIdx D n → GroupAlg G) (i : Fin (mTot D n)),
      (∑ j : Fin (nTot D n), H i j * v (eTot j)) = staircaseApply M v (eLow i))

/-- Structural chimney–pyramid staircase pair `(H₁, H₂)` with row/column weights `(r0, c0)`. -/
def IsChimneyPyramidCode (G : Type*) [Group G] (u L Rp r0 c0 : ℕ)
    (H1 H2 : RMat G (mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))
                    (nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))) : Prop :=
  let D := L + Rp
  let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
  ∃ (MA MB : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)),
    IsStaircaseMatrix MA H1 ∧ IsStaircaseMatrix MB H2 ∧
    (∀ a i, matRowWt (MA a) i ≤ r0) ∧ (∀ a j, matColWt (MA a) j ≤ c0) ∧
    (∀ a i, matRowWt (MB a) i ≤ r0) ∧ (∀ a j, matColWt (MB a) j ≤ c0)

end StaircaseAlgebra

section LosslessLevelMaps

/-- Group-algebra adjacency matrix `M_A` (left-step convention) of a free-`G` graph `Z`. -/
def graphLeftMat {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : RMat G dR dL :=
  letI := Z.decAdj
  fun i' i => MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun h => if Z.adj (1, i) (h⁻¹, i') then 1 else 0)

/-- Group-algebra adjacency matrix `M_B` (right-step convention) of a free-`G` graph `Z`. -/
def graphRightMat {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : RMat G dL dR :=
  letI := Z.decAdj
  fun j j' => MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun h => if Z.adj (1, j) (h, j') then 1 else 0)

/-- Block-diagonal replication predicate for `M : RMat G m n`. -/
def IsBlockDiagCopy {G : Type*} {m n bm bn : ℕ}
    (hbm : 0 < bm) (hbn : 0 < bn) (B : RMat G bm bn) (M : RMat G m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    M i j =
      if i.val / bm = j.val / bn then
        B ⟨i.val % bm, Nat.mod_lt _ hbm⟩ ⟨j.val % bn, Nat.mod_lt _ hbn⟩
      else 0

/-- Aligned lossless-expander chimney–pyramid staircase pair `(H₁, H₂)` built from four aligned
    simple two-sided lossless graphs `(ZA1, ZA2, ZB1, ZB2)`. -/
def IsAlignedLosslessCode (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (u L Rp r0 c0 : ℕ) (α0 : ℝ)
    (H1 H2 : RMat G (mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))
                    (nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))) : Prop :=
  IsChimneyPyramidCode G u L Rp r0 c0 H1 H2 ∧
  let D := L + Rp
  let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
  ∃ (MA MB : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (u1 u2 v1 v2 dA1 dA2 dB1 dB2 : ℕ) (cA1 cA2 cB1 cB2 : ℝ)
    (ZA1 : FreeGBipartiteGraph G u1 u1) (ZA2 : FreeGBipartiteGraph G (2 * u2) u2)
    (ZB1 : FreeGBipartiteGraph G v1 v1) (ZB2 : FreeGBipartiteGraph G v2 (2 * v2))
    (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2),
    IsStaircaseMatrix MA H1 ∧ IsStaircaseMatrix MB H2 ∧
    (∀ a : Fin D,
      if a.val < L then
        IsBlockDiagCopy (by omega : 0 < u1) (by omega : 0 < u1) (graphLeftMat ZA1) (MA a) ∧
        IsBlockDiagCopy (by omega : 0 < v1) (by omega : 0 < v1) (graphRightMat ZB1) (MB a)
      else
        IsBlockDiagCopy (by omega : 0 < u2) (by omega : 0 < 2 * u2) (graphLeftMat ZA2) (MA a) ∧
        IsBlockDiagCopy (by omega : 0 < v2) (by omega : 0 < 2 * v2) (graphRightMat ZB2) (MB a)) ∧
    u1 ∣ u ∧ u2 ∣ u ∧ v1 ∣ u ∧ v2 ∣ u ∧
    96 ≤ dA1 ∧ 96 ≤ dA2 ∧ 96 ≤ dB1 ∧ 96 ≤ dB2 ∧
    0 < cA1 ∧ 0 < cA2 ∧ 0 < cB1 ∧ 0 < cB2 ∧
    let DmaxA := max dA1 (2 * dA2)
    48 * DmaxA ≤ dB1 ∧ 48 * DmaxA ≤ dB2 ∧
    r0 = max (max dA1 (2 * dA2)) (max dB1 (2 * dB2)) ∧
    c0 = max (max dA1 dA2) (max dB1 dB2) ∧
    ZA1.IsBiregular dA1 dA1 ∧ ZA1.IsTwoSidedLossless dA1 dA1 cA1 ((96 : ℝ)⁻¹) ∧
    ZA2.IsBiregular dA2 (2 * dA2) ∧ ZA2.IsTwoSidedLossless dA2 (2 * dA2) cA2 ((96 : ℝ)⁻¹) ∧
    ZB1.IsBiregular dB1 dB1 ∧ ZB1.IsTwoSidedLossless dB1 dB1 cB1 ((48 * (DmaxA : ℝ))⁻¹) ∧
    ZB2.IsBiregular (2 * dB2) dB2 ∧ ZB2.IsTwoSidedLossless (2 * dB2) dB2 cB2 ((48 * (DmaxA : ℝ))⁻¹) ∧
    let cmin := min (min cA1 cA2) (min cB1 cB2)
    let umin := min (min u1 u2) (min v1 v2)
    let wmin := min (min dA1 dA2) (min dB1 dB2)
    α0 * (2 * (r0 : ℝ) ^ 2) = cmin * (umin : ℝ) * (wmin : ℝ)

end LosslessLevelMaps

end

end FastQLDPC
end
