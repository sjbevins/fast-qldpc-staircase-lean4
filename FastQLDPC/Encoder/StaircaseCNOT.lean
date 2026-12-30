module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.Algebra.StaircaseMat
public import FastQLDPC.Algebra.ChainDuality
public import FastQLDPC.Encoder.EncoderCNOT
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Staircase CNOT Subcircuit Compiler (`Encoder.StaircaseCNOT`)

Compiles the full two-sided staircase elimination operator `(X, Y) ↦ (T₁⁻¹ X T₂, Y)` into a
depth-`2 r₀ D` Clifford CNOT circuit with `≤ 2 c₀ N` gates by composing `compileSliceShear`
across all `D` staircase levels.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

private lemma zmod2_mul_ite (v w : ZMod 2) : v * w = if v ≠ 0 then w else 0 := by
  have hv : v = 0 ∨ v = 1 := by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hv with rfl | rfl <;> simp [h10]

private lemma card_edges_le_left {V1 V2 : Type*} [Fintype V1] [Fintype V2] {d : ℕ}
    (adj : V1 → V2 → Prop) (h : ∀ u, (Finset.univ.filter fun v => adj u v).card ≤ d) :
    (Finset.univ.filter fun e : V1 × V2 => adj e.1 e.2).card ≤ Fintype.card V1 * d := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc ∑ u : V1, ∑ v : V2, (if adj u v then 1 else 0)
      = ∑ u : V1, (Finset.univ.filter fun v => adj u v).card :=
        Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _ : V1, d := Finset.sum_le_sum fun u _ => h u
    _ = Fintype.card V1 * d := by simp

private lemma card_edges_le_right {V1 V2 : Type*} [Fintype V1] [Fintype V2] {d : ℕ}
    (adj : V1 → V2 → Prop) (h : ∀ v, (Finset.univ.filter fun u => adj u v).card ≤ d) :
    (Finset.univ.filter fun e : V1 × V2 => adj e.1 e.2).card ≤ Fintype.card V2 * d := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc ∑ v : V2, ∑ u : V1, (if adj u v then 1 else 0)
      = ∑ v : V2, (Finset.univ.filter fun u => adj u v).card :=
        Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _ : V2, d := Finset.sum_le_sum fun v _ => h v
    _ = Fintype.card V2 * d := by simp

private lemma sum_n_succ_le_nTot {D : ℕ} (n : Fin (D + 1) → ℕ) :
    (∑ k : Fin D, n k.succ) ≤ nTot D n := by
  have h1 : (∑ a : Fin (D + 1), n a) = n (Fin.last D) + mTot D n := by
    rw [Fin.sum_univ_castSucc, add_comm]; rfl
  have h2 : (∑ a : Fin (D + 1), n a) = n 0 + ∑ k : Fin D, n k.succ := Fin.sum_univ_succ n
  unfold nTot; omega

private lemma foldl_mul_left_eq {G : Type*} [Group G] {p : ℕ} {α : Type*}
    (f : α → RMat G p p) (l : List α) (A X : RMat G p p) :
    l.foldl (fun acc a => f a * acc) (A * X) = l.foldl (fun B a => f a * B) A * X := by
  induction l generalizing A with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, ← Matrix.mul_assoc]; exact ih (f a * A)

private lemma foldl_mul_right_eq {G : Type*} [Group G] {p : ℕ} {α : Type*}
    (f : α → RMat G p p) (l : List α) (X : RMat G p p) :
    l.foldl (fun acc a => acc * f a) X = X * l.foldr (fun a B => f a * B) 1 := by
  induction l generalizing X with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.foldr_cons, ← Matrix.mul_assoc]; exact ih _

/-- Compile the two-sided staircase CNOT circuit realizing `(X, Y) ↦ (T₁⁻¹ X T₂, Y)` in depth
    `2 r₀ D` and `≤ 2 c₀ N` gates. -/
theorem compileStaircaseCNOT {G : Type} [Group G] [Fintype G] {D r0 c0 N : ℕ}
    {n : Fin (D + 1) → ℕ} (hc0r0 : c0 ≤ r0)
    (hN : N = (nTot D n * nTot D n + mTot D n * mTot D n) * Fintype.card G)
    (MA MB : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (hR1 : ∀ a i, (∑ j, (MA a i j).coeff.support.card) ≤ r0)
    (hC1 : ∀ a j, (∑ i, (MA a i j).coeff.support.card) ≤ c0)
    (hR2 : ∀ a i, (∑ j, (MB a i j).coeff.support.card) ≤ r0)
    (hC2 : ∀ a j, (∑ i, (MB a i j).coeff.support.card) ≤ c0)
    (eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n)
    (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G)) :
    ∃ UC : TwoQubitCircuit N, IsCliffordCircuit UC ∧ UC.length = 2 * r0 * D ∧
      UC.gateCount ≤ 2 * c0 * N ∧
      ∀ φ x, applyCircuit UC φ x = φ (chainToBits idx
        (staircaseTInvMat MA eTot1 * (bitsToChain idx x).1 * staircaseTMat MB eTot2,
          (bitsToChain idx x).2)) := by
  let nt := nTot D n
  have hcadd : ∀ (a b : GroupAlg G) (g : G), (a + b).coeff g = a.coeff g + b.coeff g := by
    intro a b g; simp
  have hExL : ∀ k : Fin D, ∃ C : TwoQubitCircuit N, IsCliffordCircuit C ∧ C.length = r0 ∧
      C.gateCount ≤ nt * (n k.succ * Fintype.card G * c0) ∧ ∀ φ x, applyCircuit C φ x =
        φ (chainToBits idx (shearMat MA eTot1 k * (bitsToChain idx x).1,
          (bitsToChain idx x).2)) := fun k => by
    let adj : (Fin (n k.succ) × G) → (Fin (n k.castSucc) × G) → Prop :=
      fun u v => (MA k v.1 u.1).coeff (v.2 * u.2⁻¹) ≠ 0
    have hdL : ∀ u, (Finset.univ.filter fun v => adj u v).card ≤ c0 := fun ⟨c, h⟩ =>
      (card_filter_equiv_wt (fun r => MA k r c) (Equiv.mulRight h⁻¹)).trans_le (hC1 k c)
    have hdR : ∀ v, (Finset.univ.filter fun u => adj u v).card ≤ r0 := fun ⟨r, g⟩ =>
      (card_filter_equiv_wt (fun c => MA k r c)
        ((Equiv.inv G).trans (Equiv.mulLeft g))).trans_le (hR1 k r)
    refine compileSliceShear eTot1 idx (Equiv.refl _) k.succ k.castSucc
      (ne_of_lt (Fin.castSucc_lt_succ (i := k))).symm adj
      (fun u => by convert (hdL u).trans hc0r0) (fun v => by convert hdR v)
      (by simpa [Fintype.card_prod, Fintype.card_fin] using
        card_edges_le_left adj (fun u => by convert hdL u))
      (fun X => shearMat MA eTot1 k * X) ?_ ?_
    · intro X i j g hne
      dsimp only [Equiv.refl_symm, Equiv.refl_apply] at hne
      rw [shearMat_mul_apply]; simp [shearApply, hne]
    · intro x p r g; dsimp only [Equiv.refl_apply]
      rw [shearMat_mul_apply, Equiv.apply_symm_apply]
      simp only [shearApply, ↓reduceDIte, hcadd, coeff_finset_sum, groupAlg_mul_coeff_fintype]
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)).symm _ _ fun h => ?_
      have he : ((Equiv.inv G).trans (Equiv.mulLeft g)).symm h = h⁻¹ * g := by
        simp [Equiv.mulLeft_symm, _root_.mul_inv_rev]
      rw [he, zmod2_mul_ite]
      simp [adj, bitsToChain, _root_.mul_inv_rev]
  have hExR : ∀ k : Fin D, ∃ C : TwoQubitCircuit N, IsCliffordCircuit C ∧ C.length = r0 ∧
      C.gateCount ≤ nt * (n k.succ * Fintype.card G * c0) ∧ ∀ φ x, applyCircuit C φ x =
        φ (chainToBits idx ((bitsToChain idx x).1 * shearMat MB eTot2 k,
          (bitsToChain idx x).2)) := fun k => by
    let adj : (Fin (n k.castSucc) × G) → (Fin (n k.succ) × G) → Prop :=
      fun u v => (MB k u.1 v.1).coeff (u.2⁻¹ * v.2) ≠ 0
    have hdL : ∀ u, (Finset.univ.filter fun v => adj u v).card ≤ r0 := fun ⟨c, h⟩ =>
      (card_filter_equiv_wt (fun r => MB k c r) (Equiv.mulLeft h⁻¹)).trans_le (hR2 k c)
    have hdR : ∀ v, (Finset.univ.filter fun u => adj u v).card ≤ c0 := fun ⟨r, g⟩ =>
      (card_filter_equiv_wt (fun c => MB k c r)
        ((Equiv.inv G).trans (Equiv.mulRight g))).trans_le (hC2 k r)
    refine compileSliceShear eTot2 idx (Equiv.prodComm _ _) k.castSucc k.succ
      (ne_of_lt (Fin.castSucc_lt_succ (i := k))) adj
      (fun u => by convert hdL u) (fun v => by convert (hdR v).trans hc0r0)
      (by simpa [Fintype.card_prod, Fintype.card_fin] using
        card_edges_le_right adj (fun v => by convert hdR v))
      (fun X => X * shearMat MB eTot2 k) ?_ ?_
    · intro X i j g hne
      dsimp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap] at hne
      rw [mul_shearMat_apply]; simp [hne]
    · intro x p r g; dsimp only [Equiv.prodComm_apply, Prod.swap]
      rw [mul_shearMat_apply, Equiv.apply_symm_apply]
      simp only [↓reduceDIte, hcadd, coeff_finset_sum, groupAlg_mul_coeff_fintype]
      congr 1; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => ?_
      rw [mul_comm, zmod2_mul_ite]; simp [adj, bitsToChain]
  choose cL hCL hLenL hGateL hActL using hExL
  choose cR hCR hLenR hGateR hActR using hExR
  let CL : TwoQubitCircuit N := (List.finRange D).reverse.flatMap cL
  let CR : TwoQubitCircuit N := (List.finRange D).reverse.flatMap cR
  have hSumB : (∑ k : Fin D, nt * (n k.succ * Fintype.card G * c0)) ≤ c0 * N := by
    have hfac : (∑ k : Fin D, nt * (n k.succ * Fintype.card G * c0)) =
        c0 * (nt * (∑ k : Fin D, n k.succ) * Fintype.card G) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, hN]
    exact Nat.mul_le_mul_left c0 (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left nt (sum_n_succ_le_nTot n)).trans (Nat.le_add_right _ _)))
  have hGCL : CL.gateCount ≤ c0 * N := by
    rw [gateCount_flatMap]
    calc ((List.finRange D).reverse.map fun k => (cL k).gateCount).sum
        = ((List.finRange D).map fun k => (cL k).gateCount).sum := by
          rw [List.map_reverse, List.sum_reverse]
      _ = ∑ k : Fin D, (cL k).gateCount := by rw [← Fin.sum_univ_def]
      _ ≤ ∑ k : Fin D, nt * (n k.succ * Fintype.card G * c0) :=
          Finset.sum_le_sum fun k _ => hGateL k
      _ ≤ c0 * N := hSumB
  have hGCR : CR.gateCount ≤ c0 * N := by
    rw [gateCount_flatMap]
    calc ((List.finRange D).reverse.map fun k => (cR k).gateCount).sum
        = ((List.finRange D).map fun k => (cR k).gateCount).sum := by
          rw [List.map_reverse, List.sum_reverse]
      _ = ∑ k : Fin D, (cR k).gateCount := by rw [← Fin.sum_univ_def]
      _ ≤ ∑ k : Fin D, nt * (n k.succ * Fintype.card G * c0) :=
          Finset.sum_le_sum fun k _ => hGateR k
      _ ≤ c0 * N := hSumB
  refine ⟨CL ++ CR, ?_, ?_, ?_, ?_⟩
  · intro L hL
    rcases List.mem_append.mp hL with h1 | h2
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h1; exact hCL k L hk
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h2; exact hCR k L hk
  · simp [CL, CR, List.length_flatMap, hLenL, hLenR]; ring
  · simp only [TwoQubitCircuit.gateCount, List.map_append, List.sum_append]
    calc CL.gateCount + CR.gateCount ≤ c0 * N + c0 * N := Nat.add_le_add hGCL hGCR
      _ = 2 * c0 * N := by ring
  · intro φ x; rw [applyCircuit_append]
    have hL : ∀ ψ y, applyCircuit CL ψ y =
        ψ (chainToBits idx (staircaseTInvMat MA eTot1 * (bitsToChain idx y).1,
          (bitsToChain idx y).2)) := fun ψ y => by
      rw [applyCircuit_rev_flatMap cL (fun k z => chainToBits idx
        (shearMat MA eTot1 k * (bitsToChain idx z).1, (bitsToChain idx z).2)) hActL]
      have hfold : ∀ (l : List (Fin D)) (p : RMat G nt nt × RMat G (mTot D n) (mTot D n)),
          l.foldl (fun acc k => chainToBits idx
            (shearMat MA eTot1 k * (bitsToChain idx acc).1, (bitsToChain idx acc).2))
            (chainToBits idx p) =
            chainToBits idx (l.foldl (fun A k => shearMat MA eTot1 k * A) p.1, p.2) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons k t ih => intro p; simp only [List.foldl_cons, bitsToChain_chainToBits]; exact ih _
      have := hfold (List.finRange D) (bitsToChain idx y)
      rw [chainToBits_bitsToChain] at this; rw [this]
      have hm := foldl_mul_left_eq (shearMat MA eTot1) (List.finRange D) 1 (bitsToChain idx y).1
      rw [Matrix.one_mul] at hm; rw [hm]; rfl
    have hR : ∀ ψ y, applyCircuit CR ψ y =
        ψ (chainToBits idx ((bitsToChain idx y).1 * staircaseTMat MB eTot2,
          (bitsToChain idx y).2)) := fun ψ y => by
      rw [applyCircuit_rev_flatMap cR (fun k z => chainToBits idx
        ((bitsToChain idx z).1 * shearMat MB eTot2 k, (bitsToChain idx z).2)) hActR]
      have hfold : ∀ (l : List (Fin D)) (p : RMat G nt nt × RMat G (mTot D n) (mTot D n)),
          l.foldl (fun acc k => chainToBits idx
            ((bitsToChain idx acc).1 * shearMat MB eTot2 k, (bitsToChain idx acc).2))
            (chainToBits idx p) =
            chainToBits idx (l.foldl (fun A k => A * shearMat MB eTot2 k) p.1, p.2) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons k t ih => intro p; simp only [List.foldl_cons, bitsToChain_chainToBits]; exact ih _
      have := hfold (List.finRange D) (bitsToChain idx y)
      rw [chainToBits_bitsToChain] at this; rw [this]
      rw [foldl_mul_right_eq (shearMat MB eTot2) (List.finRange D) (bitsToChain idx y).1]; rfl
    rw [hR, hL, bitsToChain_chainToBits, Matrix.mul_assoc]

end

end FastQLDPC
end
