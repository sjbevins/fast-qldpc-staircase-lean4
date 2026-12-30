module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.BlockCell
public import FastQLDPC.Distance.StaircaseGrid
public import FastQLDPC.Distance.CycleMinimality
public import FastQLDPC.Distance.LosslessCells
public import FastQLDPC.Distance.LocalCleaning

set_option autoImplicit false

/-!
# Theorem III.4 (Lower Bound): Minimal-Cycle Contraction and Terminal Solve

Unpacks aligned lossless chimney–pyramid staircase codes (Proposition III.1) into primal
`(MA, MB)` and adjoint-symmetric dual `(MB, MA)` block-cell families via
`aligned_hasBlockCells`, then proves rowwise geometric decay (`2 R_{a+1} ≤ R_a`) on a
globally minimal-weight nontrivial cycle followed by terminal staircase elimination
(`staircase_cycle_lower_bound`) to obtain `α₀ |G| ≤ pairWt p` on `(H₁, H₂)` and `(H₂, H₁)`.
-/

@[expose] public section

namespace FastQLDPC

noncomputable section

private lemma staircase_cycle_lower_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {L Rp : ℕ} (hRp : 1 ≤ Rp) {n : Fin (L + Rp + 1) → ℕ} {T0 : ℝ} (hT0hi : T0 ≤ (2 : ℝ) ^ L)
    {M1 M2 : (a : Fin (L + Rp)) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot (L + Rp) n) (nTot (L + Rp) n)}
    (hSt1 : IsStaircaseMatrix M1 H1) (hSt2 : IsStaircaseMatrix M2 H2)
    (hCells : HasBlockCells T0 M1 M2)
    (p : RMat G (nTot (L + Rp) n) (nTot (L + Rp) n) ×
         RMat G (mTot (L + Rp) n) (mTot (L + Rp) n))
    (hp : lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) : T0 ≤ (pairWt p : ℝ) := by
  classical
  by_contra hlt
  have hEx : ∃ k : ℕ, ∃ q, (lpDel1 H1 H2 q = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ q) ∧ pairWt q = k :=
    ⟨pairWt p, p, hp, rfl⟩
  obtain ⟨q, hq, hqw⟩ := Nat.find_spec hEx
  have hmin : ∀ q', (lpDel1 H1 H2 q' = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ q') → pairWt q ≤ pairWt q' :=
    fun q' hq' => hqw.symm ▸ Nat.find_min' hEx ⟨q', hq', rfl⟩
  have hLtT0 : (pairWt q : ℝ) < T0 :=
    lt_of_le_of_lt (by exact_mod_cast hmin p hp) (lt_of_not_ge hlt)
  rcases hSt1 with ⟨eTot1, eLow1, hTop1, hA1⟩
  rcases hSt2 with ⟨eTot2, eLow2, _, hA2⟩
  let D := L + Rp
  let z0 : Fin D := ⟨0, by omega⟩
  have hB0 : ∀ a : Fin D, 22 * matWt (sliceX eTot1 eTot2 q.1 a.succ z0.castSucc) ≤
      matWt (sliceX eTot1 eTot2 q.1 a.castSucc z0.castSucc) +
      matWt (sliceY eLow1 eLow2 q.2 a z0) := fun a => by
    obtain ⟨C, _, _, hm1, hn1, hm2, _, hBA, _⟩ := hCells a z0
    have hXl : (matWt (sliceX eTot1 eTot2 q.1 a.succ z0.castSucc) : ℝ) ≤ T0 :=
      le_trans (Nat.cast_le.mpr (le_trans (matWt_sliceX_le eTot1 eTot2 q.1 a.succ _)
        (Nat.le_add_right _ _))) hLtT0.le
    have hE := blockDiag_expand_left C hm1 hn1 hm2 (M1 a) hBA _ hXl
    have hEq := grid_col0_eq (by omega : 1 ≤ D) hA1 hA2 hq.1 a
    dsimp only at hEq; rw [hEq] at hE
    have hT := matWt_add_le (sliceX eTot1 eTot2 q.1 a.castSucc z0.castSucc)
      (sliceY eLow1 eLow2 q.2 a z0)
    dsimp only [z0] at hE hT ⊢; omega
  have hCell : ∀ a b : Fin D,
      22 * (matWt (sliceX eTot1 eTot2 q.1 a.succ b.succ) + matWt (sliceY eLow1 eLow2 q.2 a b)) ≤
        matWt (sliceX eTot1 eTot2 q.1 a.castSucc b.succ) +
        if h : b.val + 1 < D then matWt (sliceY eLow1 eLow2 q.2 a ⟨b.val + 1, h⟩) else 0 :=
    fun a b => by
      have hS := grid_cell_syn_le hA1 hA2 hq.1 a b
      obtain ⟨C, _, _, hm1, hn1, hm2, hn2, hBA, hBB⟩ := hCells a b
      have hUV : (matWt (sliceX eTot1 eTot2 q.1 a.succ b.succ) +
          matWt (sliceY eLow1 eLow2 q.2 a b) : ℝ) ≤ T0 := by
        have hN := Nat.add_le_add (matWt_sliceX_le eTot1 eTot2 q.1 a.succ b.succ)
          (matWt_sliceY_le eLow1 eLow2 q.2 a b)
        exact le_trans (by exact_mod_cast hN) hLtT0.le
      obtain ⟨Z, hC1, hC2⟩ := blockDiag_clean C hm1 hn1 hm2 hn2 (M1 a) (M2 b) hBA hBB _ _ hUV
      have hM := minimal_single_cell_bound hA1 hA2 q hq hmin a b Z
      dsimp only [D] at *; omega
  let R : Fin (D + 1) → ℕ := fun a => ∑ b, matWt (sliceX eTot1 eTot2 q.1 a b)
  have hStep : ∀ a : Fin D, 2 * R a.succ ≤ R a.castSucc := fun a => by
    have hSum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hCell a b)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
    have hRs : R a.succ = matWt (sliceX eTot1 eTot2 q.1 a.succ z0.castSucc) +
        ∑ b : Fin D, matWt (sliceX eTot1 eTot2 q.1 a.succ b.succ) := Fin.sum_univ_succ _
    have hRc : R a.castSucc = matWt (sliceX eTot1 eTot2 q.1 a.castSucc z0.castSucc) +
        ∑ b : Fin D, matWt (sliceX eTot1 eTot2 q.1 a.castSucc b.succ) := Fin.sum_univ_succ _
    have hQ : matWt (sliceY eLow1 eLow2 q.2 a z0) +
          (∑ b : Fin D, if h : b.val + 1 < D then
            matWt (sliceY eLow1 eLow2 q.2 a ⟨b.val + 1, h⟩) else 0) =
        ∑ b : Fin D, matWt (sliceY eLow1 eLow2 q.2 a b) := by
      have hcast : ∀ (m k : ℕ) (_ : m = k + 1) (f : Fin m → ℕ),
          f ⟨0, by omega⟩ + (∑ b : Fin m, if hb : b.val + 1 < m then f ⟨b.val + 1, hb⟩ else 0) =
          ∑ b : Fin m, f b := by
        rintro _ k rfl f
        rw [Fin.sum_univ_castSucc (f := fun b : Fin (k + 1) =>
          if hb : b.val + 1 < k + 1 then f ⟨b.val + 1, hb⟩ else 0), Fin.sum_univ_succ (f := f)]
        simp only [Fin.val_last, lt_self_iff_false, dite_false, add_zero]
        exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun b _ => by
          simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, b.isLt, dite_true]; rfl)
      exact hcast D (D - 1) (by omega) (fun b => matWt (sliceY eLow1 eLow2 q.2 a b))
    have h0 := hB0 a; dsimp only [D, R, z0] at hSum hRs hRc hQ h0 ⊢; omega
  have hPow : ∀ k : ℕ, (hk : k ≤ D) → 2 ^ k * R ⟨k, by omega⟩ ≤ R ⟨0, by omega⟩ := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc 2 ^ (k + 1) * R ⟨k + 1, by omega⟩ = 2 ^ k * (2 * R ⟨k + 1, by omega⟩) := by
            rw [pow_succ]; ring
        _ ≤ 2 ^ k * R ⟨k, by omega⟩ := Nat.mul_le_mul_left _ (hStep ⟨k, by omega⟩)
        _ ≤ R ⟨0, by omega⟩ := ih (by omega)
  have hRD0 : R (Fin.last D) = 0 := by
    have hR0 : R ⟨0, by omega⟩ ≤ pairWt q := le_trans (by
      rw [matWt_eq_sum_sliceX eTot1 eTot2 q.1]
      exact Finset.single_le_sum (f := fun a' => ∑ b', matWt (sliceX eTot1 eTot2 q.1 a' b'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) (Nat.le_add_right _ _)
    have hLast : 2 ^ D * R (Fin.last D) ≤ pairWt q :=
      le_trans (by simpa [Fin.last] using hPow D (le_refl D)) hR0
    by_contra hne
    have h2D : 2 ^ D ≤ pairWt q :=
      le_trans (by simpa using Nat.mul_le_mul_left (2 ^ D) (Nat.pos_of_ne_zero hne)) hLast
    have h2L : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ D := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by dsimp only [D]; omega)
    have h2DR : (2 : ℝ) ^ D ≤ (pairWt q : ℝ) := by exact_mod_cast h2D
    linarith
  have hTop : ∀ (i : Fin (n (Fin.last D))) (j : Fin (nTot D n)),
      q.1 (Fin.castAdd (mTot D n) i) j = 0 := fun i j => by
    have hS0 : matWt (sliceX eTot1 eTot2 q.1 (Fin.last D) (eTot2 j).1) = 0 := by
      have := Finset.single_le_sum
        (f := fun b' => matWt (sliceX eTot1 eTot2 q.1 (Fin.last D) b'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (eTot2 j).1)
      change _ ≤ R (Fin.last D) at this; omega
    have hTS : eTot1.symm ⟨Fin.last D, i⟩ = Fin.castAdd (mTot D n) i :=
      eTot1.symm_apply_eq.mpr (hTop1 i).symm
    have hZ := congrFun (congrFun (matWt_eq_zero_iff.mp hS0) i) (eTot2 j).2
    simpa [sliceX, hTS] using hZ
  exact not_top_zero_of_cycle ⟨eTot1, eLow1, hTop1, hA1⟩ hq hTop

/-- **Theorem III.4 (Lower Bound)**: every nontrivial `X`-cycle of `LP_G(H₁, H₂)` and of
    `LP_G(H₂, H₁)` has exact bit Hamming weight at least `α₀ |G|` via rowwise geometric
    decay on a globally minimal-weight cycle and terminal staircase elimination. -/
theorem global_distance_lower_bound
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (u L Rp r0 c0 : ℕ) (α0 : ℝ) (hRp : 1 ≤ Rp)
    (hT0hi : α0 * (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ L)
    (H1 H2 : RMat G (mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))
                      (nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val)))
    (hCode : IsAlignedLosslessCode G u L Rp r0 c0 α0 H1 H2) :
    (∀ p, (lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) →
      α0 * (Fintype.card G : ℝ) ≤ (pairWt p : ℝ)) ∧
    (∀ p, (lpDel1 H2 H1 p = 0 ∧ ∀ W, lpDel2 H2 H1 W ≠ p) →
      α0 * (Fintype.card G : ℝ) ≤ (pairWt p : ℝ)) := by
  obtain ⟨_, _, hSt1, hSt2, hPrimal, hDual⟩ := aligned_hasBlockCells local_quantitative_cleaning hCode
  exact ⟨staircase_cycle_lower_bound hRp hT0hi hSt1 hSt2 hPrimal,
    staircase_cycle_lower_bound hRp hT0hi hSt2 hSt1 hDual⟩

end
end FastQLDPC
end
