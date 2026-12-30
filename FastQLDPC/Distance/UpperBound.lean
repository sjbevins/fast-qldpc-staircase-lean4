module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

/-!
# Singleton Terminal-Pyramid Distance Upper Bound (`Distance.UpperBound`)

Constructs explicit nontrivial `X`-cycles of `LP_G(H₁, H₂)` and `LP_G(H₂, H₁)` of exact bit
Hamming weight at most `u |G| + 1` for every aligned lossless staircase code (Prop. III.1), via
`𝔽₂`-linear pigeonhole on a top-level `b × (2b)` block and `Fin.reverseInduction`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix

noncomputable section

private lemma sum_fin_dite_lt {m k : ℕ} {M : Type*} [AddCommMonoid M] (hkm : k ≤ m)
    (f : Fin k → M) :
    (∑ j : Fin m, if h : j.val < k then f ⟨j.val, h⟩ else 0) = ∑ j : Fin k, f j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkm))),
    Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hkm h)]
  · exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  · intro j _ hj; simp [show ¬ j.val < k from fun h =>
      hj (Finset.mem_image.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)]

/-- Pigeonhole kernel witness on a `b × (2b)` block over `𝔽₂[G]` of weight `≤ b |G| + 1`. -/
private lemma exists_light_block_kernel {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {b : ℕ} (hb : 1 ≤ b) (B : RMat G b (2 * b)) :
    ∃ w : Fin (2 * b) → GroupAlg G, (∃ j, w j ≠ 0) ∧
      (∀ i : Fin b, ∑ j : Fin (2 * b), B i j * w j = 0) ∧
      (∑ j : Fin (2 * b), (w j).coeff.support.card) ≤ b * Fintype.card G + 1 := by
  obtain ⟨S, -, hSCard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * b) × G))) (n := b * Fintype.card G + 1) (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      nlinarith [Nat.mul_pos (by omega : 0 < b) (Fintype.card_pos (α := G))])
  let lift : ({ p // p ∈ S } → ZMod 2) → Fin (2 * b) → GroupAlg G := fun x j =>
    MonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun g => if h : (j, g) ∈ S then x ⟨(j, g), h⟩ else 0)
  have hLiftC : ∀ x j g, (lift x j).coeff g = if h : (j, g) ∈ S then x ⟨(j, g), h⟩ else 0 :=
    fun _ _ _ => rfl
  have hLiftAdd : ∀ x y j, lift (x + y) j = lift x j + lift y j := fun x y j => by
    apply MonoidAlgebra.ext; ext g
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hLiftC, hLiftC, hLiftC]; split_ifs <;> simp
  let act : ({ p // p ∈ S } → ZMod 2) → (Fin b × G → ZMod 2) := fun x p =>
    (∑ j : Fin (2 * b), B p.1 j * lift x j).coeff p.2
  obtain ⟨x1, x2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt act (by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, hSCard]; exact Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨lift (x1 + x2), ?_, ?_, ?_⟩
  · by_contra hAll; apply hne; funext ⟨⟨j, g⟩, hmem⟩
    have hsum : x1 ⟨(j, g), hmem⟩ + x2 ⟨(j, g), hmem⟩ = 0 := by
      have hj : lift (x1 + x2) j = 0 := Classical.byContradiction fun h => hAll ⟨j, h⟩
      simpa [hLiftC, hmem] using congrArg (fun a : GroupAlg G => a.coeff g) hj
    simpa [add_assoc, CharTwo.add_self_eq_zero] using congrArg (· + x2 ⟨(j, g), hmem⟩) hsum
  · intro i; apply MonoidAlgebra.ext; ext g
    have hadd : act (x1 + x2) (i, g) = act x1 (i, g) + act x2 (i, g) := by
      simp [act, hLiftAdd, mul_add, Finset.sum_add_distrib]
    rw [heq, CharTwo.add_self_eq_zero] at hadd; simpa [act] using hadd
  · calc ∑ j, (lift (x1 + x2) j).coeff.support.card
        ≤ ∑ j : Fin (2 * b), (Finset.univ.filter fun g : G => (j, g) ∈ S).card :=
          Finset.sum_le_sum fun j _ => Finset.card_le_card fun g hg => by
            rw [Finsupp.mem_support_iff, hLiftC] at hg; simp only [Finset.mem_filter,
              Finset.mem_univ, true_and]; by_contra h; exact hg (by simp [h])
      _ = b * Fintype.card G + 1 := by
          simp only [Finset.card_filter]; rw [← Fintype.sum_prod_type
            fun p : Fin (2 * b) × G => if p ∈ S then (1 : ℕ) else 0]; simpa using hSCard

/-- Top-block witness for a staircase pair `(H1, H2)` with a `b × (2b)` block (`b ≤ u`). -/
private lemma exists_light_xcycle_of_top_block {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {u D b : ℕ} (hD : 1 ≤ D) (hb : 1 ≤ b) (hbu : b ≤ u) {n : Fin (D + 1) → ℕ}
    (h2b : 2 * b ≤ n (Fin.last D)) (MA MB : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (H1 H2 : RMat G (mTot D n) (nTot D n)) (hH1 : IsStaircaseMatrix MA H1)
    (hH2 : IsStaircaseMatrix MB H2) (B : RMat G b (2 * b))
    (hBlock : IsBlockDiagCopy (by omega : 0 < b) (by omega : 0 < 2 * b) B
      (MA ⟨D - 1, by omega⟩)) :
    ∃ p, (lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) ∧
      pairWt p ≤ u * Fintype.card G + 1 := by
  obtain ⟨eTot1, eLow1, hTop1, hApply1⟩ := hH1
  obtain ⟨eTot2, eLow2, hTop2, hApply2⟩ := hH2
  obtain ⟨w0, ⟨j0, hw0_ne⟩, hw0_ker, hw0_wt⟩ := exists_light_block_kernel hb B
  let aLast : Fin D := ⟨D - 1, by omega⟩
  have haLastSucc : aLast.succ = Fin.last D := Fin.ext (by simp [aLast]; omega)
  let vTot : TotalIdx D n → GroupAlg G := fun p =>
    if p.1 = Fin.last D then (if h : p.2.val < 2 * b then w0 ⟨p.2.val, h⟩ else 0) else 0
  let jTop0 : Fin (nTot D n) := Fin.castAdd (mTot D n) ⟨0, by omega⟩
  let X : RMat G (nTot D n) (nTot D n) := fun r c => if c = jTop0 then vTot (eTot1 r) else 0
  refine ⟨(X, 0), ⟨?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun r c => ?_
    simp only [lpDel1, Matrix.zero_mul, add_zero, Matrix.mul_apply, Matrix.zero_apply]
    by_cases hc : c = jTop0
    · subst hc; simp only [X, ite_true]; rw [hApply1 vTot r]; rcases eLow1 r with ⟨a, i⟩
      simp only [staircaseApply, show vTot ⟨a.castSucc, i⟩ = 0 by
        simp [vTot, (Fin.castSucc_lt_last a).ne], add_zero]
      by_cases ha : a.succ = Fin.last D
      · obtain rfl : a = aLast := Fin.ext (by
          have hv := congrArg Fin.val ha; simp [aLast] at hv ⊢; omega)
        by_cases hi0 : i.val / b = 0
        · rw [Finset.sum_congr rfl fun j _ => (show MA aLast i j * vTot ⟨aLast.succ, j⟩ =
              if h : j.val < 2 * b then
                B ⟨i.val % b, Nat.mod_lt _ (by omega)⟩ ⟨j.val, h⟩ * w0 ⟨j.val, h⟩ else 0 by
            by_cases hlt : j.val < 2 * b
            · rw [hBlock i j, Nat.div_eq_of_lt hlt]; simp only [vTot, haLastSucc, ite_true, hlt,
                dite_true, hi0]; congr 2; exact Fin.ext (Nat.mod_eq_of_lt hlt)
            · simp [vTot, haLastSucc, hlt])]
          rw [sum_fin_dite_lt (haLastSucc.symm ▸ h2b)
            (fun j => B ⟨i.val % b, Nat.mod_lt _ (by omega)⟩ j * w0 j)]
          exact hw0_ker ⟨i.val % b, Nat.mod_lt _ (by omega)⟩
        · refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hlt : j.val < 2 * b
          · rw [hBlock i j, Nat.div_eq_of_lt hlt]; simp [hi0]
          · simp [vTot, haLastSucc, hlt]
      · exact Finset.sum_eq_zero fun j _ => by simp [vTot, ha]
    · exact Finset.sum_eq_zero fun t _ => by simp [X, hc]
  · intro W hW
    let tSlice : (a : Fin (D + 1)) → Fin (n a) → GroupAlg G :=
      Fin.reverseInduction (fun i => if i.val = 0 then 1 else 0)
        (fun a prev i => ∑ j : Fin (n a.succ), MB a i j * prev j)
    let T : RMat G (nTot D n) 1 := fun c _ => tSlice (eTot2 c).1 (eTot2 c).2
    have hH2T : H2 * T = 0 := Matrix.ext fun r _ => by
      rw [Matrix.mul_apply]; change (∑ j, H2 r j * tSlice (eTot2 j).1 (eTot2 j).2) = 0
      rw [hApply2 (fun p => tSlice p.1 p.2) r]; rcases eLow2 r with ⟨a, i⟩
      simp only [staircaseApply, tSlice, Fin.reverseInduction_castSucc]; exact groupAlg_add_self _
    have hXT0 : X * T = 0 := by rw [← show W * H2 = X from congrArg Prod.fst hW,
      Matrix.mul_assoc, hH2T, Matrix.mul_zero]
    let r0Idx : Fin (nTot D n) := Fin.castAdd (mTot D n) (Fin.castLE h2b j0)
    refine hw0_ne ((?_ : (X * T) r0Idx 0 = w0 j0).symm.trans (congrFun (congrFun hXT0 r0Idx) 0))
    rw [Matrix.mul_apply, Finset.sum_eq_single jTop0]
    · simp only [X, ite_true, r0Idx, T]; dsimp only [jTop0]
      rw [hTop1 (Fin.castLE h2b j0), hTop2 ⟨0, by omega⟩]; simp [vTot, tSlice, j0.isLt]
    · intro c _ hc; simp [X, hc]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · change matWt X + matWt (0 : RMat G (mTot D n) (mTot D n)) ≤ _
    rw [matWt_zero, add_zero, matWt, Finset.sum_comm, Finset.sum_eq_single jTop0]
    · simp only [X, ite_true]
      rw [Fintype.sum_equiv eTot1 _ (fun p => (vTot p).coeff.support.card) (fun _ => rfl),
        Fintype.sum_sigma, Finset.sum_eq_single (Fin.last D)]
      · rw [Finset.sum_congr rfl fun i _ => (show (vTot ⟨Fin.last D, i⟩).coeff.support.card =
            if h : i.val < 2 * b then (w0 ⟨i.val, h⟩).coeff.support.card else 0 by
          by_cases h : i.val < 2 * b <;> simp [vTot, h]),
          sum_fin_dite_lt h2b (fun j => (w0 j).coeff.support.card)]
        exact le_trans hw0_wt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbu) 1)
      · intro a _ ha; exact Finset.sum_eq_zero fun i _ => by simp [vTot, ha]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · intro c _ hc; exact Finset.sum_eq_zero fun r _ => by simp [X, hc]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- **Singleton Terminal-Pyramid Upper Bound**: Every aligned lossless staircase code (Prop. III.1)
    `(H₁, H₂)` admits nontrivial `X`-cycles of `(H₁, H₂)` and `(H₂, H₁)` of weight `≤ u |G| + 1`. -/
theorem singleton_distance_upper_bound
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (u L Rp r0 c0 : ℕ) (α0 : ℝ)
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hRp : 1 ≤ Rp)
    (H1 H2 : RMat G (mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val))
                    (nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val)))
    (hCode : IsAlignedLosslessCode G u L Rp r0 c0 α0 H1 H2) :
    (∃ p, (lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p) ∧
      pairWt p ≤ u * Fintype.card G + 1) ∧
    (∃ p, (lpDel1 H2 H1 p = 0 ∧ ∀ W, lpDel2 H2 H1 W ≠ p) ∧
      pairWt p ≤ u * Fintype.card G + 1) := by
  obtain ⟨_, MA, MB, _, u2, _, v2, _, _, _, _, _, _, _, _, _, ZA2, _, ZB2,
    _, hu2, _, hv2, hH1, hH2, hBlocks, _, hu2_dvd, _, hv2_dvd, _⟩ := hCode
  have hu2_le : u2 ≤ u := Nat.le_of_dvd (by omega) hu2_dvd
  have hv2_le : v2 ≤ u := Nat.le_of_dvd (by omega) hv2_dvd
  have hnD : 2 * u ≤ chimneyPyramidWidth u L (Fin.last (L + Rp)).val := by
    simpa [chimneyPyramidWidth, show ¬ (L + Rp ≤ L) by omega] using
      Nat.mul_le_mul_right u (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hRp)
  have hTopBlocks := hBlocks ⟨L + Rp - 1, by omega⟩
  simp only [show ¬ (L + Rp - 1 < L) by omega, ite_false] at hTopBlocks
  exact ⟨exists_light_xcycle_of_top_block (n := fun a => chimneyPyramidWidth u L a.val)
      (by omega) hu2 hu2_le (by omega) MA MB H1 H2 hH1 hH2 (graphLeftMat ZA2) hTopBlocks.1,
    exists_light_xcycle_of_top_block (n := fun a => chimneyPyramidWidth u L a.val)
      (by omega) hv2 hv2_le (by omega) MB MA H2 H1 hH2 hH1 (graphRightMat ZB2) hTopBlocks.2⟩

end

end FastQLDPC
end
