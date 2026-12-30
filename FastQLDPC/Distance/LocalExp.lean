module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# Local Unique-Neighbor Mod-2 Expansion (`Distance.LocalExp`)

Shared matrix-weight, adjacency-convolution, and unique-neighbor mod-2 expansion lemmas
supporting Lemma III.2 and Theorem III.3 (`Distance.LocalCleaning`): `graphLeftMat_mul_coeff`,
`mul_graphRightMat_coeff`, `unique_neighbors_ge_ratio`, and `sum_unique_neighbors_47_48`.
-/

@[expose] public section

namespace FastQLDPC

noncomputable section

section BasicHelpers

/-- Membership characterization of `FreeGBipartiteGraph.rightNbrs`. -/
@[simp] lemma mem_rightNbrs {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (u : G × Fin dL) (v : G × Fin dR) :
    v ∈ Z.rightNbrs u ↔ Z.adj u v := by
  let _ := Z.decAdj; simp [FreeGBipartiteGraph.rightNbrs]

/-- Membership characterization of `FreeGBipartiteGraph.leftNbrs`. -/
@[simp] lemma mem_leftNbrs {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (v : G × Fin dR) (u : G × Fin dL) :
    u ∈ Z.leftNbrs v ↔ Z.adj u v := by
  let _ := Z.decAdj; simp [FreeGBipartiteGraph.leftNbrs]

/-- Two-sided losslessness is monotone in the loss parameter `ε`. -/
lemma isTwoSidedLossless_mono {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {dL dR wL wR : ℕ} {c ε1 ε2 : ℝ} {Z : FreeGBipartiteGraph G dL dR}
    (h : Z.IsTwoSidedLossless wL wR c ε1) (hle : ε1 ≤ ε2) :
    Z.IsTwoSidedLossless wL wR c ε2 :=
  ⟨fun S hS => by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - ε2 ≤ 1 - ε1)
      (by positivity : (0 : ℝ) ≤ (wL : ℝ) * (S.card : ℝ))
    linarith [h.1 S hS],
   fun T hT => by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - ε2 ≤ 1 - ε1)
      (by positivity : (0 : ℝ) ≤ (wR : ℝ) * (T.card : ℝ))
    linarith [h.2 T hT]⟩

/-- Finite sums commute with coefficient extraction in `GroupAlg G`. -/
lemma groupAlg_finset_sum_coeff {G ι : Type*} (s : Finset ι) (f : ι → GroupAlg G) (g : G) :
    (∑ k ∈ s, f k).coeff g = ∑ k ∈ s, (f k).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp

/-- Over `ZMod 2`, a weighted indicator sum equals the filtered support cardinality mod 2. -/
lemma sum_zmod2_indicator {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ZMod 2) :
    (∑ a : α, (if p a then (1 : ZMod 2) else 0) * f a) =
      ((Finset.univ.filter (fun a => f a ≠ 0 ∧ p a)).card : ZMod 2) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : p a
  · simp only [hp, ↓reduceIte, and_true]
    generalize f a = b; fin_cases b <;> decide
  · simp [hp]

/-- Coefficient formula for `graphLeftMat`. -/
@[simp] lemma graphLeftMat_coeff {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (i' : Fin dR) (i : Fin dL) (h : G) :
    let _ := Z.decAdj
    (graphLeftMat Z i' i).coeff h = if Z.adj (1, i) (h⁻¹, i') then 1 else 0 := by
  let _ := Z.decAdj; simp [graphLeftMat]

/-- Coefficient formula for `graphRightMat`. -/
@[simp] lemma graphRightMat_coeff {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (j : Fin dL) (j' : Fin dR) (h : G) :
    let _ := Z.decAdj
    (graphRightMat Z j j').coeff h = if Z.adj (1, j) (h, j') then 1 else 0 := by
  let _ := Z.decAdj; simp [graphRightMat]

/-- Support cardinality of an element of `GroupAlg G` as a filtered `Finset.univ` count. -/
lemma groupAlg_support_card_eq {G : Type*} [Fintype G] (a : GroupAlg G) :
    a.coeff.support.card = (Finset.univ.filter (fun g : G => a.coeff g ≠ 0)).card :=
  congrArg Finset.card (Finset.ext fun g => by simp [Finsupp.mem_support_iff])

/-- Row-support decomposition of `matWt`. -/
lemma sum_row_card_eq_matWt {G : Type*} [Fintype G] {m n : ℕ} (M : RMat G m n) :
    ∑ i : Fin m, (Finset.univ.filter (fun x : G × Fin n => (M i x.2).coeff x.1 ≠ 0)).card =
      matWt M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => by
    rw [← Finset.card_filter]; exact (groupAlg_support_card_eq (M i j)).symm

/-- Inverted-column-support decomposition of `matWt`. -/
lemma sum_col_inv_card_eq_matWt {G : Type*} [Group G] [Fintype G] {m n : ℕ} (M : RMat G m n) :
    ∑ j : Fin n, (Finset.univ.filter (fun p : G × Fin m => (M p.2 j).coeff p.1⁻¹ ≠ 0)).card =
      matWt M := by
  unfold matWt; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  trans (∑ g : G, if (M i j).coeff g ≠ 0 then 1 else 0)
  · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
  · rw [← Finset.card_filter]; exact (groupAlg_support_card_eq (M i j)).symm

/-- Flattened triple-support cardinality equals `matWt`. -/
lemma matWt_eq_card_filter {G : Type*} [Fintype G] {m n : ℕ} (M : RMat G m n) :
    (Finset.univ.filter (fun t : Fin m × Fin n × G => (M t.1 t.2.1).coeff t.2.2 ≠ 0)).card =
      matWt M := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => by
    rw [← Finset.card_filter]; exact (groupAlg_support_card_eq (M i j)).symm

/-- A single basis matrix entry has exact Hamming weight `1`. -/
lemma matWt_single_single {G : Type*} [DecidableEq G] {m n : ℕ}
    (i0 : Fin m) (j0 : Fin n) (g0 : G) :
    matWt (Matrix.single i0 j0 (MonoidAlgebra.single g0 (1 : ZMod 2)) : RMat G m n) = 1 := by
  unfold matWt
  rw [Finset.sum_eq_single i0 _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single j0 _ (fun h => absurd (Finset.mem_univ _) h)]
    · simp only [Matrix.single_apply, true_and, ↓reduceIte]
      have h : (MonoidAlgebra.single g0 (1 : ZMod 2)).coeff.support = {g0} := by
        ext g; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        change Finsupp.single g0 (1 : ZMod 2) g ≠ 0 ↔ g = g0
        simp [Finsupp.single_apply, eq_comm]
      rw [h, Finset.card_singleton]
    · intro j _ hj; simp [hj.symm]
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [hi.symm]

/-- Adjacency-count formula for entries of `graphLeftMat ZA * X`. -/
lemma graphLeftMat_mul_coeff {G : Type*} [Group G] [Fintype G] {a0 a1 b1 : ℕ}
    (ZA : FreeGBipartiteGraph G a0 a1) (X : RMat G a0 b1) (i1 : Fin a1) (j1 : Fin b1) (g2 : G) :
    let _ := ZA.decAdj
    ((graphLeftMat ZA * X) i1 j1).coeff g2 =
      ((Finset.univ.filter (fun p : G × Fin a0 =>
        (X p.2 j1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (g2⁻¹, i1))).card : ZMod 2) := by
  let _ := ZA.decAdj; dsimp only
  trans (∑ p : G × Fin a0,
      (if ZA.adj p (g2⁻¹, i1) then (1 : ZMod 2) else 0) * (X p.2 j1).coeff p.1⁻¹)
  · rw [Matrix.mul_apply, groupAlg_finset_sum_coeff, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i0 _ => ?_
    rw [groupAlg_mul_coeff_fintype]
    refine Fintype.sum_equiv (Equiv.mulLeft g2).symm _ _ fun h => ?_
    have h1 : (g2⁻¹ * h)⁻¹ = h⁻¹ * g2 := by simp [mul_inv_rev]
    have hadj : ZA.adj (1, i0) (h⁻¹, i1) ↔ ZA.adj (g2⁻¹ * h, i0) (g2⁻¹, i1) := by
      simpa [mul_assoc] using (ZA.left_inv (g2⁻¹ * h) 1 h⁻¹ i0 i1).symm
    simp [h1, hadj]
  · exact sum_zmod2_indicator (ZA.adj · (g2⁻¹, i1)) (fun p => (X p.2 j1).coeff p.1⁻¹)

/-- Adjacency-count formula for entries of `Y * graphRightMat ZB`. -/
lemma mul_graphRightMat_coeff {G : Type*} [Group G] [Fintype G] {a1 b0 b1 : ℕ}
    (ZB : FreeGBipartiteGraph G b0 b1) (Y : RMat G a1 b0) (i1 : Fin a1) (j1 : Fin b1) (g2 : G) :
    let _ := ZB.decAdj
    ((Y * graphRightMat ZB) i1 j1).coeff g2 =
      ((Finset.univ.filter (fun q : G × Fin b0 =>
        (Y i1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (g2, j1))).card : ZMod 2) := by
  let _ := ZB.decAdj; dsimp only
  trans (∑ q : G × Fin b0,
      (if ZB.adj q (g2, j1) then (1 : ZMod 2) else 0) * (Y i1 q.2).coeff q.1)
  · rw [Matrix.mul_apply, groupAlg_finset_sum_coeff, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j0 _ => ?_
    rw [groupAlg_mul_coeff_fintype]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hadj : ZB.adj (1, j0) (h⁻¹ * g2, j1) ↔ ZB.adj (h, j0) (g2, j1) := by
      simpa [mul_assoc] using (ZB.left_inv h 1 (h⁻¹ * g2) j0 j1).symm
    simp [hadj, mul_comm]
  · exact sum_zmod2_indicator (ZB.adj · (g2, j1)) (fun q => (Y i1 q.2).coeff q.1)

end BasicHelpers

section UniqueNeighborExpansion

/-- Quantitative unique-neighbor expansion: `(1 - 2ε) wL |S| ≤ |U₁(S)|` for `|S| < c |G| dL`. -/
lemma unique_neighbors_ge_ratio {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {dL dR wL wR : ℕ} {c ε : ℝ} (Z : FreeGBipartiteGraph G dL dR)
    (hBireg : Z.IsBiregular wL wR) (hLoss : Z.IsTwoSidedLossless wL wR c ε)
    (S : Finset (G × Fin dL)) (hSmall : (S.card : ℝ) < c * (Fintype.card G * dL : ℝ)) :
    let _ := Z.decAdj
    (1 - 2 * ε) * (wL : ℝ) * (S.card : ℝ) ≤
      ((Finset.univ.filter (fun v : G × Fin dR => (S.filter (Z.adj · v)).card = 1)).card : ℝ) := by
  let _ := Z.decAdj; dsimp only
  let deg (v : G × Fin dR) := (S.filter (Z.adj · v)).card
  let N := S.biUnion Z.rightNbrs
  let U1 := Finset.univ.filter (fun v => deg v = 1)
  let U2 := Finset.univ.filter (fun v => 2 ≤ deg v)
  have hDisj : Disjoint U1 U2 := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hUnion : U1 ∪ U2 = N := by
    ext v; simp only [U1, U2, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_rightNbrs]
    rw [show (deg v = 1 ∨ 2 ≤ deg v) ↔ 0 < deg v by omega]
    simp [deg, Finset.card_pos, Finset.Nonempty]
  have hNcard : U1.card + U2.card = N.card := by rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hEdges : S.card * wL = ∑ v ∈ N, deg v := calc
    S.card * wL = ∑ u ∈ S, (Z.rightNbrs u).card := by simp [hBireg.1]
    _ = ∑ v : G × Fin dR, deg v := by
      simp only [deg, FreeGBipartiteGraph.rightNbrs, Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ v ∈ N, deg v := (Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u hu ha =>
        hv (Finset.mem_biUnion.mpr ⟨u, hu, (mem_rightNbrs Z u v).mpr ha⟩))).symm
  have hDouble : U1.card + 2 * U2.card ≤ S.card * wL := by
    rw [hEdges, ← hUnion, Finset.sum_union hDisj]
    refine Nat.add_le_add ?_ ?_
    · exact (by simp : U1.card = ∑ _ ∈ U1, 1).trans_le
        (Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.ge)
    · exact (by simp [mul_comm] : 2 * U2.card = ∑ _ ∈ U2, 2).trans_le
        (Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2)
  have hBoundR : 2 * (N.card : ℝ) ≤ (U1.card : ℝ) + (S.card : ℝ) * (wL : ℝ) := by
    exact_mod_cast (by omega : 2 * N.card ≤ U1.card + S.card * wL)
  have hExp : (1 - ε) * (wL : ℝ) * (S.card : ℝ) ≤ (N.card : ℝ) := hLoss.1 S hSmall
  change (1 - 2 * ε) * (wL : ℝ) * (S.card : ℝ) ≤ (U1.card : ℝ)
  nlinarith

/-- Summed `47/48` unique-neighbor lower bound over a finite family of slices. -/
lemma sum_unique_neighbors_47_48 {G ι : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    {dL dR wL wR : ℕ} {c ε : ℝ} (Z : FreeGBipartiteGraph G dL dR) (hε : ε ≤ (96 : ℝ)⁻¹)
    (hBireg : Z.IsBiregular wL wR) (hLoss : Z.IsTwoSidedLossless wL wR c ε)
    (S : ι → Finset (G × Fin dL))
    (hSmall : ((∑ i : ι, (S i).card : ℕ) : ℝ) < c * (Fintype.card G * dL : ℝ)) :
    let _ := Z.decAdj
    47 * wL * (∑ i : ι, (S i).card) ≤
      48 * ∑ i : ι, (Finset.univ.filter (fun v : G × Fin dR =>
        ((S i).filter (Z.adj · v)).card = 1)).card := by
  let _ := Z.decAdj; dsimp only; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : (S i).card ≤ ∑ k : ι, (S k).card :=
    Finset.single_le_sum (f := fun k => (S k).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hR := unique_neighbors_ge_ratio Z hBireg hLoss (S i)
    (lt_of_le_of_lt (by exact_mod_cast hle) hSmall)
  dsimp only at hR
  have hM := mul_le_mul_of_nonneg_right (by linarith : 1 - 2 * (96 : ℝ)⁻¹ ≤ 1 - 2 * ε)
    (by positivity : (0 : ℝ) ≤ (wL : ℝ) * ((S i).card : ℝ))
  exact_mod_cast (by linarith : (47 : ℝ) * (wL : ℝ) * ((S i).card : ℝ) ≤
    (48 : ℝ) * ((Finset.univ.filter (fun v : G × Fin dR =>
      ((S i).filter (Z.adj · v)).card = 1)).card : ℝ))

end UniqueNeighborExpansion

end
end FastQLDPC
end
