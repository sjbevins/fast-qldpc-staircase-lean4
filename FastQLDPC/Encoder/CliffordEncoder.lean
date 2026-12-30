module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.Encoder.Locality
public import FastQLDPC.Algebra.StaircaseMat
public import FastQLDPC.Algebra.ChainDuality
public import FastQLDPC.Encoder.PauliEncoder
public import FastQLDPC.Encoder.StaircaseCNOT
public import FastQLDPC.Encoder.EncoderPrep
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Theorem II.4: Zero-Workspace Clifford Encoder and Bounded Locality

Combines bounded staircase locality (`hasBoundedLocality_of_staircase`), the depth-2
Bell/Hadamard preparation circuit (`buildPrepCircuit`), and the König-layered staircase
CNOT compiler (`compileStaircaseCNOT`) into an exact zero-workspace Clifford encoder of
depth `≤ 2 r₀ D + 2` and gate count `≤ (2 c₀ + 1) N`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

/-- **Theorem II.4 (Zero-Workspace Clifford Encoder & Bounded Locality)**:
    Every chimney–pyramid staircase code `(H₁, H₂)` has locality `(r₀ + c₀ + 2, 2 r₀ + 2)`
    and an exact zero-workspace Clifford encoder `U` with `depth(U) ≤ 2 r₀ D + 2` and
    `gates(U) ≤ (2 c₀ + 1) N`. -/
abbrev CliffordEncoderStmt : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (u L Rp r0 c0 : ℕ),
    1 ≤ u → 1 ≤ L → 1 ≤ Rp → L ≤ 2 ^ Rp → 1 ≤ c0 → c0 ≤ r0 →
    let D := L + Rp
    let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
    let N := (nTot D n * nTot D n + mTot D n * mTot D n) * Fintype.card G
    let K := n (Fin.last D) * n (Fin.last D) * Fintype.card G
    ∀ (H1 H2 : RMat G (mTot D n) (nTot D n)),
      IsChimneyPyramidCode G u L Rp r0 c0 H1 H2 →
      HasBoundedLocality H1 H2 (r0 + c0 + 2) (2 * r0 + 2) ∧
      ∃ (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G))
        (loc : Fin K ↪ Fin N) (U : TwoQubitCircuit N),
        IsCliffordCircuit U ∧
        IsZeroWorkspaceEncoder H1 H2 idx loc U ∧
        U.length ≤ 2 * r0 * D + 2 ∧
        U.gateCount ≤ (2 * c0 + 1) * N

theorem clifford_encoder : CliffordEncoderStmt := by
  intro G _ _ _ u L Rp r0 c0 _ _ _ _ _ hc0r0 D n N K H1 H2 hCode
  obtain ⟨MA, MB, hS1, hS2, hR1, hC1, hR2, hC2⟩ := hCode
  refine ⟨hasBoundedLocality_of_staircase hc0r0 hS1 hS2 hR1 hC1 hR2 hC2, ?_⟩
  obtain ⟨eTot1, eLow1, hTop1, hAct1⟩ := hS1
  obtain ⟨eTot2, eLow2, hTop2, hAct2⟩ := hS2
  let nt := nTot D n; let m := mTot D n
  let idx : Fin N ≃ (Fin nt × Fin nt × G) ⊕ (Fin m × Fin m × G) := Fintype.equivOfCardEq (by
    simp [N, nt, m, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring)
  obtain ⟨loc, Uprep, hClP, hLenP, hGateP, hPrepX, hPrepZ, hPrepSurj⟩ :=
    buildPrepCircuit rfl rfl eTot1 eTot2 eLow1 eLow2 hTop1 hTop2 idx
  obtain ⟨UC, hClC, hLenC, hGateC, hActC⟩ :=
    compileStaircaseCNOT hc0r0 rfl MA MB hR1 hC1 hR2 hC2 eTot1 eTot2 idx
  let U : TwoQubitCircuit N := Uprep ++ UC
  have hClU : IsCliffordCircuit U := fun L hL => by
    rcases List.mem_append.mp hL with h1 | h2
    · exact hClP L h1
    · exact hClC L h2
  have hLenU : U.length ≤ 2 * r0 * D + 2 := by
    simp [U, hLenP, hLenC, D]; omega
  have hGateU : U.gateCount ≤ (2 * c0 + 1) * N := by
    simp only [U, TwoQubitCircuit.gateCount, List.map_append, List.sum_append]
    calc Uprep.gateCount + UC.gateCount ≤ N + 2 * c0 * N := Nat.add_le_add hGateP hGateC
      _ = (2 * c0 + 1) * N := by ring
  let T1 := staircaseTMat MA eTot1; let T1i := staircaseTInvMat MA eTot1
  let T2 := staircaseTMat MB eTot2; let T2i := staircaseTInvMat MB eTot2
  let P1 : RMat G m nt := projLowMat eTot1 eLow1
  let P2 : RMat G m nt := projLowMat eTot2 eLow2
  obtain ⟨hT1iT1, hT1T1i⟩ := staircaseTMat_inverses MA eTot1
  obtain ⟨hT2iT2, hT2T2i⟩ := staircaseTMat_inverses MB eTot2
  obtain ⟨hH1T1, hP1T1i⟩ := staircase_factorization eTot1 eLow1 hAct1
  obtain ⟨hH2T2, hP2T2i⟩ := staircase_factorization eTot2 eLow2 hAct2
  let Linv (x : Fin N → ZMod 2) :=
    chainToBits idx (T1i * (bitsToChain idx x).1 * T2, (bitsToChain idx x).2)
  let Lfwd (x : Fin N → ZMod 2) :=
    chainToBits idx (T1 * (bitsToChain idx x).1 * T2i, (bitsToChain idx x).2)
  let Ladj (x : Fin N → ZMod 2) :=
    chainToBits idx (T1iᴴ * (bitsToChain idx x).1 * T2ᴴ, (bitsToChain idx x).2)
  have hLinv_add : ∀ x y, Linv (x + y) = Linv x + Linv y := fun x y => by
    have hbc : bitsToChain idx (x + y) =
        ((bitsToChain idx x).1 + (bitsToChain idx y).1,
         (bitsToChain idx x).2 + (bitsToChain idx y).2) := by
      have h := chainToBits_add idx (bitsToChain idx x) (bitsToChain idx y)
      rw [chainToBits_bitsToChain, chainToBits_bitsToChain] at h
      rw [← h, bitsToChain_chainToBits]
    dsimp only [Linv]; rw [hbc, Matrix.mul_add, Matrix.add_mul]
    exact chainToBits_add idx (T1i * (bitsToChain idx x).1 * T2, (bitsToChain idx x).2)
      (T1i * (bitsToChain idx y).1 * T2, (bitsToChain idx y).2)
  have hLinv_fwd : ∀ a, Linv (Lfwd a) = a := fun a => by
    dsimp only [Linv, Lfwd]; rw [bitsToChain_chainToBits]
    have h1 : T1i * (T1 * (bitsToChain idx a).1 * T2i) * T2 = (bitsToChain idx a).1 := by
      calc T1i * (T1 * (bitsToChain idx a).1 * T2i) * T2
          = (T1i * T1) * (bitsToChain idx a).1 * (T2i * T2) := by simp [Matrix.mul_assoc]
        _ = (bitsToChain idx a).1 := by rw [hT1iT1, hT2iT2, Matrix.one_mul, Matrix.mul_one]
    rw [h1, chainToBits_bitsToChain]
  have hLadj_dot : ∀ b x, dotProduct (Ladj b) x = dotProduct b (Linv x) := fun b x => by
    dsimp only [Ladj, Linv]
    conv_lhs => rw [← chainToBits_bitsToChain idx x]
    conv_rhs => rw [← chainToBits_bitsToChain idx b]
    exact dotProduct_chainToBits_mul idx T1i T2 (bitsToChain idx b) (bitsToChain idx x)
  have hUC_X : ∀ p φ, applyCircuit UC (pauliXOp (chainToBits idx p) φ) =
      pauliXOp (chainToBits idx (T1 * p.1 * T2i, p.2)) (applyCircuit UC φ) := fun p φ => by
    have h := pauliXOp_conj_of_linear (applyCircuit UC) Lfwd Linv hActC hLinv_add hLinv_fwd
      (chainToBits idx p) φ
    simpa [Lfwd, bitsToChain_chainToBits] using h
  have hUC_Z : ∀ p φ, applyCircuit UC (pauliZOp (chainToBits idx p) φ) =
      pauliZOp (chainToBits idx (T1iᴴ * p.1 * T2ᴴ, p.2)) (applyCircuit UC φ) := fun p φ => by
    have h := pauliZOp_conj_of_linear (applyCircuit UC) Linv Ladj hActC hLadj_dot
      (chainToBits idx p) φ
    simpa [Ladj, bitsToChain_chainToBits] using h
  have hXeq : ∀ W' : RMat G nt m,
      (T1 * (W' * P2) * T2i, P1 * W') = lpDel2 H1 H2 (T1 * W') := fun W' => by
    refine Prod.ext ?_ ?_
    · calc T1 * (W' * P2) * T2i = (T1 * W') * (P2 * T2i) := by simp [Matrix.mul_assoc]
        _ = (T1 * W') * H2 := by rw [hP2T2i]
    · dsimp only [P1, lpDel2]; rw [← hH1T1, Matrix.mul_assoc]
  have hZeq : ∀ V' : RMat G m nt,
      (T1iᴴ * (P1ᴴ * V') * T2ᴴ, V' * P2ᴴ) = lpCobdry1 H1 H2 (V' * T2ᴴ) := fun V' => by
    refine Prod.ext ?_ ?_
    · calc T1iᴴ * (P1ᴴ * V') * T2ᴴ = (T1iᴴ * P1ᴴ) * (V' * T2ᴴ) := by simp [Matrix.mul_assoc]
        _ = (P1 * T1i)ᴴ * (V' * T2ᴴ) := by rw [Matrix.conjTranspose_mul]
        _ = H1ᴴ * (V' * T2ᴴ) := by rw [hP1T1i]
    · dsimp only [P2, lpCobdry1]; rw [← hH2T2, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨idx, loc, U, hClU, ⟨?_, ?_, ?_⟩, hLenU, hGateU⟩
  · intro ψ; refine ⟨fun W => ?_, fun V => ?_⟩
    · rw [applyCircuit_append]
      have hW : T1 * (T1i * W) = W := by rw [← Matrix.mul_assoc, hT1T1i, Matrix.one_mul]
      rw [← hW, ← hXeq (T1i * W), ← hUC_X ((T1i * W) * P2, P1 * (T1i * W)), hPrepX ψ (T1i * W)]
    · rw [applyCircuit_append]
      have hV : (V * T2iᴴ) * T2ᴴ = V := by
        rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hT2T2i, Matrix.conjTranspose_one,
          Matrix.mul_one]
      rw [← hV, ← hZeq (V * T2iᴴ), ← hUC_Z (P1ᴴ * (V * T2iᴴ), (V * T2iᴴ) * P2ᴴ),
        hPrepZ ψ (V * T2iᴴ)]
  · intro φ ⟨hφX, hφZ⟩; let φ1 := applyCircuit (circuitAdj UC) φ
    have hU1 : applyCircuit UC φ1 = φ := applyCircuit_adj_right UC φ
    have hInjC : ∀ ψ1 ψ2, applyCircuit UC ψ1 = applyCircuit UC ψ2 → ψ1 = ψ2 := fun ψ1 ψ2 h => by
      rw [← applyCircuit_adj_left UC ψ1, h, applyCircuit_adj_left]
    obtain ⟨ψ, hψ⟩ := hPrepSurj φ1
      (fun W' => hInjC _ _ <| by
        rw [hUC_X (W' * P2, P1 * W'), hXeq W', hU1, hφX (T1 * W')])
      (fun V' => hInjC _ _ <| by
        rw [hUC_Z (P1ᴴ * V', V' * P2ᴴ), hZeq V', hU1, hφZ (V' * T2ᴴ)])
    exact ⟨ψ, by rw [applyCircuit_append, hψ, hU1]⟩
  · intro ψ₁ ψ₂; rw [applyCircuit_isometry, padZero_inner]

end

end FastQLDPC
end
