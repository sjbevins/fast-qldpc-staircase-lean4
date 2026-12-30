module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.Algebra.StaircaseMat
public import FastQLDPC.Algebra.ChainDuality
public import FastQLDPC.Encoder.PauliEncoder
public import FastQLDPC.Encoder.EncoderCNOT
public import FastQLDPC.Encoder.ProjLowCode
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Depth-2 Bell/Hadamard State-Preparation Subcircuit (`Encoder.EncoderPrep`)

Constructs the logical embedding `loc : Fin K ↪ Fin N` and the depth-2 Clifford preparation
circuit `Uprep` (one Hadamard layer + one disjoint CNOT layer) preparing the exact stabilizer
code space of `(P₁, P₂)` from `|ψ⟩_L ⊗ |0⟩^{⊗(N-K)}`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

private lemma padZero_pauliZ_ancilla {K N : ℕ} (loc : Fin K ↪ Fin N) (ψ : QState K) (q : Fin N)
    (hq : ∀ k, loc k ≠ q) : pauliZOp (Pi.single q 1) (padZero loc ψ) = padZero loc ψ := by
  ext x; simp only [pauliZOp, WithLp.ofLp_toLp, dotProduct_single_one, padZero]
  by_cases hx : ∀ r, (∀ k, loc k ≠ r) → x r = 0
  · simp [hx q hq]
  · simp [hx]

/-- Construct the logical embedding `loc` and depth-2 Clifford preparation circuit `Uprep`
    whose image is the exact `+1` stabilizer code space of `(projLowMat 1, projLowMat 2)`. -/
theorem buildPrepCircuit {G : Type} [Group G] [Fintype G] {D N K : ℕ} {n : Fin (D + 1) → ℕ}
    (hN : N = (nTot D n * nTot D n + mTot D n * mTot D n) * Fintype.card G)
    (hK : K = n (Fin.last D) * n (Fin.last D) * Fintype.card G)
    (eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n) (eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n)
    (hTop1 : ∀ i : Fin (n (Fin.last D)), eTot1 (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (hTop2 : ∀ i : Fin (n (Fin.last D)), eTot2 (Fin.castAdd (mTot D n) i) = ⟨Fin.last D, i⟩)
    (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G)) :
    let P1 : RMat G (mTot D n) (nTot D n) := projLowMat eTot1 eLow1
    let P2 : RMat G (mTot D n) (nTot D n) := projLowMat eTot2 eLow2
    ∃ (loc : Fin K ↪ Fin N) (Uprep : TwoQubitCircuit N),
      IsCliffordCircuit Uprep ∧ Uprep.length = 2 ∧ Uprep.gateCount ≤ N ∧
      (∀ ψ W, pauliXOp (chainToBits idx (W * P2, P1 * W))
        (applyCircuit Uprep (padZero loc ψ)) = applyCircuit Uprep (padZero loc ψ)) ∧
      (∀ ψ V, pauliZOp (chainToBits idx (P1ᴴ * V, V * P2ᴴ))
        (applyCircuit Uprep (padZero loc ψ)) = applyCircuit Uprep (padZero loc ψ)) ∧
      (∀ φ, (∀ W, pauliXOp (chainToBits idx (W * P2, P1 * W)) φ = φ) →
        (∀ V, pauliZOp (chainToBits idx (P1ᴴ * V, V * P2ᴴ)) φ = φ) →
        ∃ ψ, applyCircuit Uprep (padZero loc ψ) = φ) := by
  let nt := nTot D n; let m := mTot D n; let nD := n (Fin.last D)
  let low1 := lowIdx eTot1 eLow1; let low2 := lowIdx eTot2 eLow2
  let P1 : RMat G m nt := projLowMat eTot1 eLow1; let P2 : RMat G m nt := projLowMat eTot2 eLow2
  let eK : Fin K ≃ Fin nD × Fin nD × G := Fintype.equivOfCardEq (by
    simp [Fintype.card_prod, Fintype.card_fin, hK, nD, mul_assoc])
  let loc : Fin K ↪ Fin N :=
    ⟨fun k => let p := eK k; idx.symm (Sum.inl (Fin.castAdd m p.1, Fin.castAdd m p.2.1, p.2.2)),
      fun k1 k2 h => eK.injective <| by
        rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective h)) with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
          (Prod.ext (Fin.ext (by simpa using congrArg Fin.val h2)) h3)⟩
  let qH (p : Fin nt × Fin m × G) : Fin N := idx.symm (Sum.inl (p.1, low2 p.2.1, p.2.2))
  let qC (p : Fin m × Fin m × G) : Fin N := idx.symm (Sum.inl (low1 p.1, low2 p.2.1, p.2.2))
  let qT (p : Fin m × Fin m × G) : Fin N := idx.symm (Sum.inr (p.1, p.2.1, p.2.2))
  have hqH_inj : Function.Injective qH := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective h)) with ⟨rfl, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, rfl⟩; exact Prod.ext rfl (Prod.ext (lowIdx_inj _ _ h2) rfl)
  have hqC_inj : Function.Injective qC := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective h)) with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, rfl⟩
    exact Prod.ext (lowIdx_inj _ _ h1) (Prod.ext (lowIdx_inj _ _ h2) rfl)
  have hqT_inj : Function.Injective qT := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    rcases Prod.mk.inj (Sum.inr.inj (idx.symm.injective h)) with ⟨rfl, h23⟩
    rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; rfl
  have hCT_disj : ∀ p1 p2, qC p1 ≠ qT p2 := fun _ _ h => by cases idx.symm.injective h
  let lH : List (Fin nt × Fin m × G) := Finset.univ.toList
  let lC : List (Fin m × Fin m × G) := Finset.univ.toList
  let layer1 : GateLayer N := ⟨lH.map fun p => LocalGate.single (qH p) hadU,
    List.pairwise_map.mpr <| (Finset.univ.nodup_toList).imp fun hne =>
      Finset.disjoint_singleton.mpr (hqH_inj.ne hne)⟩
  let layer2 : GateLayer N := ⟨lC.map fun p => LocalGate.two (qC p) (qT p) (hCT_disj p p) cnotU,
    List.pairwise_map.mpr <| (Finset.univ.nodup_toList).imp fun {p1 p2} hne => by
      simp only [LocalGate.support, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro q (rfl | rfl) (h | h)
      · exact hne (hqC_inj h)
      · exact hCT_disj _ _ h
      · exact hCT_disj _ _ h.symm
      · exact hne (hqT_inj h)⟩
  let Uprep : TwoQubitCircuit N := [layer1, layer2]
  let L2 (x : Fin N → ZMod 2) (q : Fin N) : ZMod 2 :=
    match idx q with | Sum.inl _ => x q | Sum.inr p => x q + x (qC p)
  have hL2_act : ∀ φ x, applyCircuit [layer2] φ x = φ (L2 x) := fun φ x => by
    change (lC.map _).foldl (fun s g => applyLocalGate g s) φ x = φ (L2 x)
    rw [foldl_cnot_disjoint qC qT hCT_disj lC Finset.univ.nodup_toList]
    refine congrArg φ (funext fun q => ?_); dsimp only [L2, lC]
    rcases hq : idx q with ⟨i, j, g⟩ | ⟨a, b, g⟩
    · rw [Finset.sum_eq_zero fun p _ => by
        have : qT p ≠ q := fun h => by
          have := congrArg idx h; rw [hq, Equiv.apply_symm_apply] at this; cases this
        simp [this], add_zero]
    · have hqT : qT (a, b, g) = q := idx.symm_apply_eq.mpr hq.symm
      rw [Finset.toList_toFinset, Finset.sum_eq_single (a, b, g) (fun p _ hp => by
        have : qT p ≠ q := fun h => hp (hqT_inj (h.trans hqT.symm)); simp [this]) (by simp)]
      simp [hqT]
  have hL2_add : ∀ x y, L2 (x + y) = L2 x + L2 y := fun x y => funext fun q => by
    dsimp only [Pi.add_apply, L2]; cases idx q
    · rfl
    · ring
  have hL2_inv : ∀ x, L2 (L2 x) = x := fun x => funext fun q => by
    dsimp only [L2]; rcases hq : idx q with _ | p
    · rfl
    · have hqC : idx (qC p) = Sum.inl (low1 p.1, low2 p.2.1, p.2.2) := Equiv.apply_symm_apply _ _
      simp only [hqC, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hL1_in : ∀ p φ, applyCircuit [layer1] (pauliZOp (Pi.single (qH p) 1) φ) =
      pauliXOp (Pi.single (qH p) 1) (applyCircuit [layer1] φ) := fun p φ => by
    change (lH.map _).foldl _ _ = pauliXOp _ ((lH.map _).foldl _ _); simp_rw [List.foldl_map]
    exact foldl_conj_mem (fun s r => applyLocalGate (.single (qH r) hadU) s) _ _ p lH
      Finset.univ.nodup_toList (Finset.mem_toList.mpr (Finset.mem_univ p))
      (fun ψ => applyLocalGate_had_pauliZ_same (qH p) ψ)
      (fun r _ hr ψ => applyLocalGate_had_pauliZ_ne (fun h => hr (hqH_inj h)) ψ)
      (fun r _ hr ψ => applyLocalGate_had_pauliX_ne (fun h => hr (hqH_inj h)) ψ) φ
  have hL1_out : ∀ q, (∀ p, qH p ≠ q) → ∀ φ, applyCircuit [layer1] (pauliZOp (Pi.single q 1) φ) =
      pauliZOp (Pi.single q 1) (applyCircuit [layer1] φ) := fun q hq φ => by
    change (lH.map _).foldl _ _ = pauliZOp _ ((lH.map _).foldl _ _); simp_rw [List.foldl_map]
    exact foldl_comm (fun s r => applyLocalGate (.single (qH r) hadU) s) _ lH
      (fun r _ ψ => applyLocalGate_had_pauliZ_ne (hq r) ψ) φ
  have hU_A1 : ∀ iD b g φ, let q := idx.symm (Sum.inl (Fin.castAdd m iD, low2 b, g))
      applyCircuit Uprep (pauliZOp (Pi.single q 1) φ) =
        pauliXOp (Pi.single q 1) (applyCircuit Uprep φ) := fun iD b g φ => by
    change applyCircuit [layer2] (applyCircuit [layer1] _) = _; rw [hL1_in (Fin.castAdd m iD, b, g)]
    have hfix : L2 (Pi.single (qH (Fin.castAdd m iD, b, g)) 1) =
        Pi.single (qH (Fin.castAdd m iD, b, g)) 1 := funext fun r => by
      dsimp only [L2]; rcases hr : idx r with _ | p
      · rfl
      · have hne : qC p ≠ qH (Fin.castAdd m iD, b, g) := fun h =>
          castAdd_ne_lowIdx eTot1 eLow1 hTop1 iD p.1
            (Prod.mk.inj (Sum.inl.inj (idx.symm.injective h))).1.symm
        simp [Pi.single_eq_of_ne hne]
    exact (pauliXOp_conj_of_linear _ L2 L2 hL2_act hL2_add hL2_inv _ _).trans (by rw [hfix]; rfl)
  have hU_A2 : ∀ a b g φ, applyCircuit Uprep (pauliZOp (Pi.single (qC (a, b, g)) 1) φ) =
      pauliXOp (Pi.single (qC (a, b, g)) 1 + Pi.single (qT (a, b, g)) 1) (applyCircuit Uprep φ) := by
    intro a b g φ; change applyCircuit [layer2] (applyCircuit [layer1] _) = _
    rw [show qC (a, b, g) = qH (low1 a, b, g) from rfl, hL1_in (low1 a, b, g)]
    have hL2C : L2 (Pi.single (qC (a, b, g)) 1) =
        Pi.single (qC (a, b, g)) 1 + Pi.single (qT (a, b, g)) 1 := funext fun r => by
      dsimp only [L2, Pi.add_apply]; rcases hr : idx r with _ | p
      · have hne : r ≠ qT (a, b, g) := fun h => by
          have := congrArg idx h; rw [hr, Equiv.apply_symm_apply] at this; cases this
        simp [Pi.single_eq_of_ne hne]
      · have hrT : r = qT p := (idx.symm_apply_eq.mpr hr.symm).symm
        by_cases hp : p = (a, b, g)
        · subst hp; rw [hrT]; simp [Pi.single_eq_of_ne (hCT_disj _ _).symm]
        · rw [hrT]; simp [Pi.single_eq_of_ne (hqC_inj.ne hp), Pi.single_eq_of_ne (hqT_inj.ne hp)]
    exact (pauliXOp_conj_of_linear _ L2 L2 hL2_act hL2_add hL2_inv _ _).trans (by rw [hL2C]; rfl)
  have hU_A3 : ∀ a jD g φ, let q := idx.symm (Sum.inl (low1 a, Fin.castAdd m jD, g))
      applyCircuit Uprep (pauliZOp (Pi.single q 1) φ) =
        pauliZOp (Pi.single q 1) (applyCircuit Uprep φ) := fun a jD g φ => by
    let q := idx.symm (Sum.inl (low1 a, Fin.castAdd m jD, g))
    change applyCircuit [layer2] (applyCircuit [layer1] _) =
      pauliZOp _ (applyCircuit [layer2] (applyCircuit [layer1] _))
    rw [hL1_out q (fun p h => castAdd_ne_lowIdx eTot2 eLow2 hTop2 jD p.2.1
      (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (idx.symm.injective h))).2).1.symm)]
    ext x; rw [hL2_act]; simp only [pauliZOp, WithLp.ofLp_toLp, hL2_act, dotProduct_single_one,
      L2, q, Equiv.apply_symm_apply]
  have hU_R : ∀ a b g φ, applyCircuit Uprep (pauliZOp (Pi.single (qT (a, b, g)) 1) φ) =
      pauliZOp (Pi.single (qC (a, b, g)) 1 + Pi.single (qT (a, b, g)) 1) (applyCircuit Uprep φ) := by
    intro a b g φ; change applyCircuit [layer2] (applyCircuit [layer1] _) =
      pauliZOp _ (applyCircuit [layer2] (applyCircuit [layer1] _))
    rw [hL1_out (qT (a, b, g)) (fun p h => by cases idx.symm.injective h)]
    ext x; rw [hL2_act]; simp only [pauliZOp, WithLp.ofLp_toLp, hL2_act, add_dotProduct,
      dotProduct_single_one, L2, qT, Equiv.apply_symm_apply]; rw [add_comm]
  refine ⟨loc, Uprep, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro L hL g hg; rcases List.mem_cons.mp hL with rfl | hL'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact Or.inl rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ((List.mem_singleton.mp hL') ▸ hg); rfl
  · simp only [Uprep, TwoQubitCircuit.gateCount, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, layer1, layer2, List.length_map, lH, lC, Finset.length_toList,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hmn : m ≤ nt := Nat.le_add_left m nD
    rw [hN]; calc nt * (m * Fintype.card G) + m * (m * Fintype.card G)
        = (nt * m + m * m) * Fintype.card G := by ring
      _ ≤ (nt * nt + m * m) * Fintype.card G :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left nt hmn) _)
  · intro ψ W
    refine pauliOp_rmat_closure pauliXOp pauliXOp_zero pauliXOp_add
      (fun A : RMat G (nTot D n) (mTot D n) => chainToBits idx (A * P2, P1 * A))
      (by rw [Matrix.zero_mul, Matrix.mul_zero]; exact chainToBits_zero idx)
      (fun A B => by rw [Matrix.add_mul, Matrix.mul_add]
                     exact chainToBits_add idx (A * P2, P1 * A) (B * P2, P1 * B)) _
      (fun i b g => ?_) W
    rcases fin_nTot_cases eTot1 eLow1 hTop1 i with ⟨iD, hi⟩ | ⟨a, hi⟩
    · rw [(projLow_Xgen eTot1 eTot2 eLow1 eLow2 hTop1 idx i b g).1 iD hi, ← hU_A1 iD b g]
      exact congrArg (applyCircuit Uprep) (padZero_pauliZ_ancilla loc ψ _ fun k h =>
        castAdd_ne_lowIdx eTot2 eLow2 hTop2 (eK k).2.1 b
          (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (idx.symm.injective h))).2).1)
    · rw [(projLow_Xgen eTot1 eTot2 eLow1 eLow2 hTop1 idx i b g).2 a hi, ← hU_A2 a b g]
      exact congrArg (applyCircuit Uprep) (padZero_pauliZ_ancilla loc ψ _ fun k h =>
        castAdd_ne_lowIdx eTot1 eLow1 hTop1 (eK k).1 a
          (Prod.mk.inj (Sum.inl.inj (idx.symm.injective h))).1)
  · intro ψ V
    refine pauliOp_rmat_closure pauliZOp pauliZOp_zero pauliZOp_add
      (fun A : RMat G (mTot D n) (nTot D n) => chainToBits idx (P1ᴴ * A, A * P2ᴴ))
      (by rw [Matrix.mul_zero, Matrix.zero_mul]; exact chainToBits_zero idx)
      (fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
                     exact chainToBits_add idx (P1ᴴ * A, A * P2ᴴ) (P1ᴴ * B, B * P2ᴴ)) _
      (fun a j g => ?_) V
    rcases fin_nTot_cases eTot2 eLow2 hTop2 j with ⟨jD, hj⟩ | ⟨b, hj⟩
    · rw [(projLow_Zgen eTot1 eTot2 eLow1 eLow2 hTop2 idx a j g).1 jD hj, ← hU_A3 a jD g]
      exact congrArg (applyCircuit Uprep) (padZero_pauliZ_ancilla loc ψ _ fun k h =>
        castAdd_ne_lowIdx eTot1 eLow1 hTop1 (eK k).1 a
          (Prod.mk.inj (Sum.inl.inj (idx.symm.injective h))).1)
    · rw [(projLow_Zgen eTot1 eTot2 eLow1 eLow2 hTop2 idx a j g).2 b hj, ← hU_R a b g]
      exact congrArg (applyCircuit Uprep) (padZero_pauliZ_ancilla loc ψ _ fun k h => by
        cases idx.symm.injective h)
  · intro φ hX hZ; let φ0 := applyCircuit (circuitAdj Uprep) φ
    have hU0 : applyCircuit Uprep φ0 = φ := applyCircuit_adj_right Uprep φ
    have hInjU : ∀ ψ1 ψ2, applyCircuit Uprep ψ1 = applyCircuit Uprep ψ2 → ψ1 = ψ2 := fun ψ1 ψ2 h =>
      by rw [← applyCircuit_adj_left Uprep ψ1, h, applyCircuit_adj_left]
    obtain ⟨ψ, hψ⟩ := eq_padZero_of_ancilla_Z loc φ0 fun q hq => hInjU _ _ <| by
      rw [hU0]; rcases hqi : idx q with ⟨i, j, g⟩ | ⟨a, b, g⟩
      · have hqEq : q = idx.symm (Sum.inl (i, j, g)) := (idx.symm_apply_eq.mpr hqi.symm).symm
        rcases fin_nTot_cases eTot1 eLow1 hTop1 i with ⟨iD, hi⟩ | ⟨a, hi⟩ <;>
          rcases fin_nTot_cases eTot2 eLow2 hTop2 j with ⟨jD, hj⟩ | ⟨b, hj⟩
        · refine (hq (eK.symm (iD, jD, g)) ?_).elim
          change idx.symm (Sum.inl _) = q; simp [m, ← hi, ← hj, ← hqEq]
        · rw [hqEq, hi, hj, hU_A1, hU0,
            ← (projLow_Xgen eTot1 eTot2 eLow1 eLow2 hTop1 idx i b g).1 iD hi]; exact hX _
        · rw [hqEq, hi, hj, hU_A3, hU0,
            ← (projLow_Zgen eTot1 eTot2 eLow1 eLow2 hTop2 idx a j g).1 jD hj]; exact hZ _
        · rw [hqEq, hi, hj, show idx.symm (Sum.inl (low1 a, low2 b, g)) = qC (a, b, g) from rfl,
            hU_A2, hU0, ← (projLow_Xgen eTot1 eTot2 eLow1 eLow2 hTop1 idx i b g).2 a hi]; exact hX _
      · rw [show q = qT (a, b, g) from (idx.symm_apply_eq.mpr hqi.symm).symm,
          hU_R, hU0, ← (projLow_Zgen eTot1 eTot2 eLow1 eLow2 hTop2 idx a (low2 b) g).2 b rfl]
        exact hZ _
    exact ⟨ψ, by rw [hψ, hU0]⟩

end

end FastQLDPC
end
