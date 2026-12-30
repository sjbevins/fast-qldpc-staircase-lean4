module

public import Mathlib.Algebra.CharP.Two
public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.StaircaseGrid
public import FastQLDPC.Algebra.StaircaseElim

set_option autoImplicit false

/-!
# Single-Cell Cycle Minimality and Terminal Staircase Solve (`Distance.CycleMinimality`)

Provides the single-cell minimality inequality (`minimal_single_cell_bound`) for minimum-weight
nontrivial `X`-cycles of `LP_G(H₁, H₂)` and the columnwise terminal staircase solve
(`not_top_zero_of_cycle`) via Lemma II.2 (`staircase_elimination`).
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

private lemma sum_shift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g r : ι → ℕ) (p0 : ι) (hrest : ∀ p, p ≠ p0 → g p ≤ f p + r p) :
    (∑ p, g p) + f p0 ≤ (∑ p, f p) + g p0 + ∑ p, r p := by
  have hS := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    show g p + (if p = p0 then f p0 else 0) ≤ f p + (if p = p0 then g p0 else 0) + r p by
      by_cases hp : p = p0
      · subst hp; simp; omega
      · have := hrest p hp; simp [hp]; omega
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hS; omega

private lemma isNontrivial_add_del2 {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    {H1 : RMat G m1 n1} {H2 : RMat G m2 n2} {p : RMat G n1 n2 × RMat G m1 m2}
    (W : RMat G n1 m2) (hp : lpDel1 H1 H2 p = 0 ∧ ∀ W', lpDel2 H1 H2 W' ≠ p) :
    lpDel1 H1 H2 (p.1 + W * H2, p.2 + H1 * W) = 0 ∧
      ∀ W', lpDel2 H1 H2 W' ≠ (p.1 + W * H2, p.2 + H1 * W) := by
  refine ⟨?_, fun W' hW' => hp.2 (W' + W) (Prod.ext ?_ ?_)⟩
  · simp only [lpDel1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    calc H1 * p.1 + H1 * (W * H2) + (p.2 * H2 + H1 * (W * H2))
        = (H1 * p.1 + p.2 * H2) + (H1 * (W * H2) + H1 * (W * H2)) := by abel
      _ = 0 := by rw [rMat_add_self, add_zero]; exact hp.1
  · have h1 : W' * H2 = p.1 + W * H2 := congrArg Prod.fst hW'
    simp only [lpDel2, Matrix.add_mul, h1, add_assoc, rMat_add_self, add_zero]
  · have h2 : H1 * W' = p.2 + H1 * W := congrArg Prod.snd hW'
    simp only [lpDel2, Matrix.mul_add, h2, add_assoc, rMat_add_self, add_zero]

/-- Single-cell minimality inequality: for a minimal-weight nontrivial `X`-cycle `p` and any
    local shift `Z` at `(a, b)`, `|U| + |V| ≤ |U + Z M2| + |V + M1 Z| + 2 |Z|`. -/
lemma minimal_single_cell_bound {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    {M1 M2 : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot D n) (nTot D n)} {eTot1 eTot2 : Fin (nTot D n) ≃ TotalIdx D n}
    {eLow1 eLow2 : Fin (mTot D n) ≃ LowerIdx D n}
    (hA1 : IsStaircaseApply M1 H1 eTot1 eLow1) (hA2 : IsStaircaseApply M2 H2 eTot2 eLow2)
    (p : RMat G (nTot D n) (nTot D n) × RMat G (mTot D n) (mTot D n))
    (hp : lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p)
    (hmin : ∀ q, (lpDel1 H1 H2 q = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ q) → pairWt p ≤ pairWt q)
    (a b : Fin D) (Z : RMat G (n a.succ) (n b.castSucc)) :
    matWt (sliceX eTot1 eTot2 p.1 a.succ b.succ) + matWt (sliceY eLow1 eLow2 p.2 a b) ≤
      matWt (sliceX eTot1 eTot2 p.1 a.succ b.succ + Z * M2 b) +
      matWt (sliceY eLow1 eLow2 p.2 a b + M1 a * Z) + 2 * matWt Z := by
  let W : RMat G (nTot D n) (mTot D n) := fun r c =>
    if hr : (eTot1 r).1 = a.succ then
      if hc : (eLow2 c).1 = b then Z (hr ▸ (eTot1 r).2) (hc ▸ (eLow2 c).2) else 0
    else 0
  have hW : ∀ (a' : Fin (D + 1)) (i : Fin (n a')) (b' : Fin D) (j : Fin (n b'.castSucc)),
      W (eTot1.symm ⟨a', i⟩) (eLow2.symm ⟨b', j⟩) =
        if hr : a' = a.succ then if hc : b' = b then Z (hr ▸ i) (hc ▸ j) else 0 else 0 :=
    fun _ _ _ _ => by dsimp only [W]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hShiftMin := hmin _ (isNontrivial_add_del2 W hp)
  have hWH2 : ∀ (a' b' : Fin (D + 1)), sliceX eTot1 eTot2 (W * H2) a' b' =
      if ha' : a' = a.succ then
        if hb' : b' = b.succ then fun i j => (Z * M2 b) (ha' ▸ i) (hb' ▸ j)
        else if hbc : b' = b.castSucc then fun i j => Z (ha' ▸ i) (hbc ▸ j) else 0
      else 0 := fun a' b' => by
    funext i j; simp only [sliceX]; rw [col_mul_H hA2 W]
    have hZT : ∀ c : Fin D, (∀ k, W (eTot1.symm ⟨a', i⟩) (eLow2.symm ⟨c, k⟩) = 0) →
        (if hb : b' = c.succ then ∑ k, W (eTot1.symm ⟨a', i⟩) (eLow2.symm ⟨c, k⟩) * M2 c k (hb ▸ j)
          else if hc : b' = c.castSucc then W (eTot1.symm ⟨a', i⟩) (eLow2.symm ⟨c, hc ▸ j⟩)
          else 0) = 0 := fun c h0 => by split_ifs <;> simp [h0]
    by_cases ha' : a' = a.succ
    · subst ha'; simp only [dite_true]; rw [Finset.sum_eq_single b]
      · by_cases hb' : b' = b.succ
        · subst hb'; simp [Matrix.mul_apply, hW]
        · by_cases hbc : b' = b.castSucc
          · subst hbc; simp [hb', hW]
          · simp [hb', hbc]
      · intro c _ hc; exact hZT c fun _ => by simp [hW, hc]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    · simp only [ha', dite_false]
      exact Finset.sum_eq_zero fun c _ => hZT c fun _ => by simp [hW, ha']
  have hH1W : ∀ (a' b' : Fin D), sliceY eLow1 eLow2 (H1 * W) a' b' =
      if hb' : b' = b then
        if ha' : a' = a then fun i j => (M1 a * Z) (ha' ▸ i) (hb' ▸ j)
        else if hac : a'.castSucc = a.succ then fun i j => Z (hac ▸ i) (hb' ▸ j) else 0
      else 0 := fun a' b' => by
    funext i j; simp only [sliceY]; rw [row_mul_H hA1 W]
    by_cases hb' : b' = b
    · subst b'; simp only [dite_true]
      by_cases ha' : a' = a
      · subst a'; simp only [dite_true, Matrix.mul_apply, hW]
        simp [show a.castSucc ≠ a.succ from fun h => by have := congrArg Fin.val h; simp at this]
      · simp only [ha', dite_false, hW]
        rw [Finset.sum_eq_zero fun k _ => by
          simp [show a'.succ ≠ a.succ from fun h => ha' (Fin.succ_injective _ h)], zero_add]
        by_cases hac : a'.castSucc = a.succ <;> simp [hac]
    · simp only [hb', dite_false, hW]
      rw [Finset.sum_eq_zero fun k _ => by split_ifs <;> simp]; split_ifs <;> simp
  have hDiffX : matWt (p.1 + W * H2) + matWt (sliceX eTot1 eTot2 p.1 a.succ b.succ) ≤
      matWt p.1 + matWt (sliceX eTot1 eTot2 p.1 a.succ b.succ + Z * M2 b) + matWt Z := by
    rw [matWt_eq_sum_sliceX eTot1 eTot2 (p.1 + W * H2), matWt_eq_sum_sliceX eTot1 eTot2 p.1,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have h := sum_shift_le
      (fun q : Fin (D + 1) × Fin (D + 1) => matWt (sliceX eTot1 eTot2 p.1 q.1 q.2))
      (fun q => matWt (sliceX eTot1 eTot2 (p.1 + W * H2) q.1 q.2))
      (fun q => if q = (a.succ, b.castSucc) then matWt Z else 0) (a.succ, b.succ)
      (fun ⟨a', b'⟩ hq => by
        refine le_trans (matWt_add_le (sliceX eTot1 eTot2 p.1 a' b')
          (sliceX eTot1 eTot2 (W * H2) a' b')) (Nat.add_le_add_left ?_ _); rw [hWH2]
        by_cases ha' : a' = a.succ
        · subst ha'; have hb1 : b' ≠ b.succ := fun hb' => hq (Prod.ext rfl hb')
          by_cases hbc : b' = b.castSucc
          · subst hbc; simp [hb1]
          · simp [hb1, hbc, matWt]
        · simp [ha', matWt])
    have hAt1 : sliceX eTot1 eTot2 (p.1 + W * H2) a.succ b.succ =
        sliceX eTot1 eTot2 p.1 a.succ b.succ + Z * M2 b := by
      change _ + sliceX eTot1 eTot2 (W * H2) a.succ b.succ = _
      rw [hWH2]; simp only [dite_true]; rfl
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hAt1] using h
  have hDiffY : matWt (p.2 + H1 * W) + matWt (sliceY eLow1 eLow2 p.2 a b) ≤
      matWt p.2 + matWt (sliceY eLow1 eLow2 p.2 a b + M1 a * Z) + matWt Z := by
    rw [matWt_eq_sum_sliceY eLow1 eLow2 (p.2 + H1 * W), matWt_eq_sum_sliceY eLow1 eLow2 p.2,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have hCast : ∀ {x y : Fin (D + 1)} (he : x = y) (A : RMat G (n y) (n b.castSucc)),
        matWt (fun i j => A (he ▸ i) j) = matWt A := by rintro _ _ rfl _; rfl
    have h := sum_shift_le
      (fun q : Fin D × Fin D => matWt (sliceY eLow1 eLow2 p.2 q.1 q.2))
      (fun q => matWt (sliceY eLow1 eLow2 (p.2 + H1 * W) q.1 q.2))
      (fun q => if q.2 = b then (if q.1.castSucc = a.succ then matWt Z else 0) else 0) (a, b)
      (fun ⟨a', b'⟩ hq => by
        refine le_trans (matWt_add_le (sliceY eLow1 eLow2 p.2 a' b')
          (sliceY eLow1 eLow2 (H1 * W) a' b')) (Nat.add_le_add_left ?_ _); rw [hH1W]
        by_cases hb' : b' = b
        · subst hb'; have ha1 : a' ≠ a := fun h' => hq (Prod.ext h' rfl)
          by_cases hac : a'.castSucc = a.succ
          · simp only [dite_true, ha1, dite_false, hac, ite_true]; exact (hCast hac Z).le
          · simp [ha1, hac, matWt]
        · simp [hb', matWt])
    have hAt1 : sliceY eLow1 eLow2 (p.2 + H1 * W) a b =
        sliceY eLow1 eLow2 p.2 a b + M1 a * Z := by
      change _ + sliceY eLow1 eLow2 (H1 * W) a b = _; rw [hH1W]; simp only [dite_true]; rfl
    have hSumR : (∑ q : Fin D × Fin D,
        if q.2 = b then (if q.1.castSucc = a.succ then matWt Z else 0) else 0) ≤ matWt Z := by
      rw [Fintype.sum_prod_type]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hlt : a.val + 1 < D
      · rw [Finset.sum_eq_single (⟨a.val + 1, hlt⟩ : Fin D)]
        · simp [Fin.ext_iff]
        · intro a' _ ha'; simp [show a'.castSucc ≠ a.succ from fun h' =>
            ha' (Fin.ext (by have := congrArg Fin.val h'; simp at this; omega))]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]; · omega
        intro a' _; simp [show a'.castSucc ≠ a.succ from fun h' =>
          hlt (by have := congrArg Fin.val h'; simp at this; omega)]
    dsimp only at h; rw [hAt1] at h; omega
  simp only [pairWt] at hShiftMin; omega

/-- No nontrivial `X`-cycle on `LP_G(H₁, H₂)` can vanish on its top row slice `Fin.last D`. -/
lemma not_top_zero_of_cycle {G : Type} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    {M1 : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot D n) (nTot D n)} (hSt1 : IsStaircaseMatrix M1 H1)
    {p : RMat G (nTot D n) (nTot D n) × RMat G (mTot D n) (mTot D n)}
    (hp : lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p)
    (hTop : ∀ (i : Fin (n (Fin.last D))) (j : Fin (nTot D n)),
      p.1 (Fin.castAdd (mTot D n) i) j = 0) : False := by
  rcases hSt1 with ⟨eTot, eLow, heTop, heMul⟩
  rcases staircase_elimination.1 G D n M1 with ⟨_, _, hTinvT, hHT⟩
  have hTlast : ∀ (ks : List (Fin D)) (v : TotalIdx D n → GroupAlg G) (i : Fin (n (Fin.last D))),
      ks.foldr (fun k acc => shearApply M1 k acc) v ⟨Fin.last D, i⟩ = v ⟨Fin.last D, i⟩ := by
    intro ks v i; induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldr_cons, shearApply, show Fin.last D ≠ k.castSucc from fun h => by
        have := congrArg Fin.val h; simp at this; omega, ↓reduceDIte, ih]
  have hTzero : ∀ (ks : List (Fin D)),
      ks.foldr (fun k acc => shearApply M1 k acc) (fun _ => 0) = fun _ => 0 := by
    intro ks; induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldr_cons, ih]; funext ⟨b, i⟩; unfold shearApply; dsimp; split_ifs <;> simp
  let v0 : Fin (mTot D n) → TotalIdx D n → GroupAlg G := fun k ⟨a, i⟩ =>
    if h : a.val < D then p.2 (eLow.symm ⟨⟨a.val, h⟩, i⟩) k else 0
  let W : RMat G (nTot D n) (mTot D n) := fun r k => staircaseTApply M1 (v0 k) (eTot r)
  have hH1W : H1 * W = p.2 := by
    funext i k
    calc (H1 * W) i k = staircaseApply M1 (staircaseTApply M1 (v0 k)) (eLow i) := heMul _ i
      _ = v0 k ⟨(eLow i).1.castSucc, (eLow i).2⟩ := hHT (v0 k) (eLow i).1 (eLow i).2
      _ = p.2 i k := by simp [v0, (eLow i).1.isLt]
  let Xt : RMat G (nTot D n) (nTot D n) := p.1 + W * H2
  have hH1Xt : H1 * Xt = 0 := by
    calc H1 * Xt = H1 * p.1 + H1 * (W * H2) := Matrix.mul_add H1 p.1 _
      _ = H1 * p.1 + (H1 * W) * H2 := by rw [Matrix.mul_assoc]
      _ = lpDel1 H1 H2 p := by rw [hH1W]; rfl
      _ = 0 := hp.1
  have hXt0 : Xt = 0 := by
    funext r j
    let vC : TotalIdx D n → GroupAlg G := fun x => Xt (eTot.symm x) j
    have hvTop : ∀ i, vC ⟨Fin.last D, i⟩ = 0 := fun i => by
      have hs : eTot.symm ⟨Fin.last D, i⟩ = Fin.castAdd (mTot D n) i :=
        eTot.symm_apply_eq.mpr (heTop i).symm
      have hWH : (W * H2) (Fin.castAdd (mTot D n) i) j = 0 := by
        change (∑ k, W (Fin.castAdd (mTot D n) i) k * H2 k j) = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [W, heTop i, staircaseTApply, hTlast]; simp [v0]
      simp [vC, hs, Xt, hTop i j, hWH]
    have hvApp : ∀ x, staircaseApply M1 vC x = 0 := fun x => by
      calc staircaseApply M1 vC x = staircaseApply M1 vC (eLow (eLow.symm x)) := by simp
        _ = ∑ t, H1 (eLow.symm x) t * vC (eTot t) := (heMul vC (eLow.symm x)).symm
        _ = (H1 * Xt) (eLow.symm x) j := by simp [Matrix.mul_apply, vC]
        _ = 0 := by rw [hH1Xt]; rfl
    have hu0 : staircaseTInvApply M1 vC = fun _ => 0 := by
      funext x; rcases x with ⟨a, i⟩; revert i; refine Fin.lastCases ?_ (fun b i => ?_) a
      · intro i; have h1 := congrFun (hTinvT vC) ⟨Fin.last D, i⟩
        rw [staircaseTApply, hTlast] at h1; exact h1.trans (hvTop i)
      · have h1 := hHT (staircaseTInvApply M1 vC) b i
        rw [hTinvT vC] at h1; exact h1.symm.trans (hvApp ⟨b, i⟩)
    have hv0 : vC = fun _ => 0 := by rw [← hTinvT vC, hu0, staircaseTApply, hTzero]
    simpa [vC] using congrFun hv0 (eTot r)
  exact hp.2 W (Prod.ext (eq_of_rMat_add_eq_zero hXt0).symm hH1W)

end
end FastQLDPC
end
