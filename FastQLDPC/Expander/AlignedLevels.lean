module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.NumberTheory.PrimesCongruentOne
set_option autoImplicit false

/-!
# Proposition III.1: Aligned Two-Sided Lossless Level Maps on `PSL₂(𝔽_q)`

Only intermediate result depending on `HLMRZLosslessFactory`: calibrates asymmetric
degrees at `ε_A = 1/96` and `ε_B = (48 D_max^A)⁻¹`, selects `q ≡ 1 (mod 4 ∏ p)` via
Dirichlet's theorem (`Nat.exists_prime_gt_modEq_one`), aligns fiber widths via `Nat.lcm`,
and instantiates `IsAlignedLosslessCode` for arbitrarily large group orders.
-/

@[expose] public section

namespace FastQLDPC
noncomputable section

/-- Transpose a free-`G` bipartite graph, swapping left and right vertex bipartitions. -/
private def swapGraph {G : Type*} [Group G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : FreeGBipartiteGraph G dR dL :=
  ⟨fun v u => Z.adj u v, fun v u => Z.decAdj u v, fun g h1 h2 j i => Z.left_inv g h2 h1 i j⟩
/-- Restrict prime congruence and quadratic threshold from `Q` to any positive divisor `P ∣ Q`. -/
private lemma sub_mod {P Q q : ℕ} (hQ : 1 ≤ Q) (hDvd : P ∣ Q)
    (hMod : ∃ m : ℕ, 1 ≤ m ∧ q = 4 * Q * m + 1) (hSq : 4 * Q < q * q) :
    (∃ m : ℕ, 1 ≤ m ∧ q = 4 * P * m + 1) ∧ 4 * P < q * q := by
  rcases hDvd with ⟨k, rfl⟩; rcases hMod with ⟨m, hm, hq⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h => by simp [h] at hQ
  exact ⟨⟨k * m, Nat.mul_pos hk hm, by rw [hq]; ring⟩,
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right P hk)) hSq⟩
/-- Explicit block-diagonal replication of a `bm × bn` matrix into an `m × n` matrix. -/
private def blkRep {G : Type*} {m n bm bn : ℕ}
    (hbm : 0 < bm) (hbn : 0 < bn) (B : RMat G bm bn) : RMat G m n :=
  fun i j => if i.val / bm = j.val / bn then
    B ⟨i.val % bm, Nat.mod_lt _ hbm⟩ ⟨j.val % bn, Nat.mod_lt _ hbn⟩ else 0
/-- Block-diagonal replication preserves row and column weights when `(m, n) = (k * bm, k * bn)`. -/
private lemma blkRep_wts {G : Type*} {m n bm bn k : ℕ}
    (hbm : 0 < bm) (hbn : 0 < bn) (hm : m = k * bm) (hn : n = k * bn) (B : RMat G bm bn) :
    (∀ i : Fin m, matRowWt (blkRep (m := m) (n := n) hbm hbn B) i =
      matRowWt B ⟨i.val % bm, Nat.mod_lt _ hbm⟩) ∧
    (∀ j : Fin n, matColWt (blkRep (m := m) (n := n) hbm hbn B) j =
      matColWt B ⟨j.val % bn, Nat.mod_lt _ hbn⟩) := by
  have hsum : ∀ {b q : ℕ} (hb : 0 < b) (_ : q < k) (f : Fin b → ℕ),
      (∑ j : Fin (k * b), if q = j.val / b then f ⟨j.val % b, Nat.mod_lt _ hb⟩ else 0) =
        ∑ r : Fin b, f r := fun {b q} hb hq f => by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hv : ∀ (p : Fin k) (r : Fin b), (finProdFinEquiv (p, r)).val = b * p.val + r.val :=
      fun _ _ => by simp [add_comm]
    simp only [hv, Nat.mul_add_div hb, Nat.div_eq_of_lt (Fin.isLt _), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (Fin.isLt _), Fin.eta]
    rw [Finset.sum_eq_single ⟨q, hq⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  have hite (P : Prop) [Decidable P] (x : GroupAlg G) : (if P then x else 0).coeff.support.card =
      if P then x.coeff.support.card else 0 := by split_ifs <;> simp
  subst hm; subst hn; refine ⟨fun i => ?_, fun j => ?_⟩
  · simpa only [matRowWt, blkRep, hite] using hsum hbn
      (Nat.div_lt_of_lt_mul (mul_comm k bm ▸ i.isLt))
      fun r => (B ⟨i.val % bm, Nat.mod_lt _ hbm⟩ r).coeff.support.card
  · simpa only [matColWt, blkRep, eq_comm (a := _ / bm), hite] using hsum hbm
      (Nat.div_lt_of_lt_mul (mul_comm k bn ▸ j.isLt))
      fun r => (B r ⟨j.val % bn, Nat.mod_lt _ hbn⟩).coeff.support.card
/-- Left-step matrix of `Z` equals the right-step matrix of `swapGraph Z`. -/
private lemma leftMat_swap {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : graphLeftMat Z = graphRightMat (swapGraph Z) := by
  let _ := Z.decAdj; ext i' i h
  change (if Z.adj (1, i) (h⁻¹, i') then (1 : ZMod 2) else 0) =
    if Z.adj (h, i) (1, i') then 1 else 0
  exact if_congr (by simpa [mul_one, mul_inv_cancel] using (Z.left_inv h 1 h⁻¹ i i').symm) rfl rfl
/-- Row and column weights of `graphRightMat Z` equal `(wL, wR)`. -/
private lemma rightMat_wts {G : Type*} [Group G] [Fintype G] {dL dR wL wR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (hB : Z.IsBiregular wL wR) :
    (∀ j, matRowWt (graphRightMat Z) j = wL) ∧ (∀ j', matColWt (graphRightMat Z) j' = wR) := by
  let _ := Z.decAdj
  have hind (P : G → Prop) [DecidablePred P] : (MonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun h => if P h then (1 : ZMod 2) else 0)).coeff.support.card
      = ∑ h : G, if P h then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext h
    simp only [Finsupp.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact show (if P h then (1 : ZMod 2) else 0) ≠ 0 ↔ P h by by_cases hp : P h <;> simp [hp]
  refine ⟨fun j => ?_, fun j' => ?_⟩
  · rw [← hB.1 (1, j), FreeGBipartiteGraph.rightNbrs, Finset.card_filter, Fintype.sum_prod_type,
      Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [graphRightMat, hind]
  · rw [← hB.2 (1, j'), FreeGBipartiteGraph.leftNbrs, Finset.card_filter, Fintype.sum_prod_type,
      Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [graphRightMat, hind]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => by
      simp [show Z.adj (1, j) (h, j') ↔ Z.adj (h⁻¹, j) (1, j') by
        simpa [mul_one, inv_mul_cancel] using (Z.left_inv h⁻¹ 1 h j j').symm]
/-- Every level-map family `M` admits a canonical staircase matrix `H`. -/
private lemma exists_staircaseMatrix {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)) :
    ∃ H : RMat G (mTot D n) (nTot D n), IsStaircaseMatrix M H := by
  let split : Fin (n (Fin.last D)) ⊕ LowerIdx D n ≃ TotalIdx D n :=
    ⟨Sum.elim (fun i => ⟨Fin.last D, i⟩) (fun ⟨a, i⟩ => ⟨a.castSucc, i⟩),
     fun x => if h : x.1 = Fin.last D then Sum.inl (h ▸ x.2) else Sum.inr
       ⟨⟨x.1.val, by have := x.1.isLt; have := Fin.val_ne_of_ne h; simp at this; omega⟩, x.2⟩,
     by rintro (i | ⟨a, i⟩) <;> simp [Fin.castSucc_ne_last],
     by rintro ⟨b, i⟩; by_cases hb : b = Fin.last D <;> [subst hb; skip] <;> simp [*]⟩
  let eLow : Fin (mTot D n) ≃ LowerIdx D n := (Fintype.equivFinOfCardEq (by simp [mTot])).symm
  let eTot : Fin (nTot D n) ≃ TotalIdx D n :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr eLow).trans split)
  let entry (row : LowerIdx D n) (col : TotalIdx D n) : GroupAlg G :=
    if h1 : col.1 = row.1.succ then M row.1 row.2 (h1 ▸ col.2)
    else if h2 : col.1 = row.1.castSucc then (if (h2 ▸ col.2) = row.2 then 1 else 0) else 0
  refine ⟨fun i j => entry (eLow i) (eTot j), eTot, eLow, fun i => ?_, fun v i => ?_⟩
  · change split (((Equiv.refl _).sumCongr eLow) (finSumFinEquiv.symm (finSumFinEquiv (.inl i))))
      = _; rw [Equiv.symm_apply_apply]; rfl
  · rw [Fintype.sum_equiv eTot _ (fun x => entry (eLow i) x * v x) (fun _ => rfl)]
    rcases eLow i with ⟨a, r⟩; rw [Fintype.sum_sigma]
    have hne : a.succ ≠ a.castSucc := fun h => by have := congrArg Fin.val h; simp at this
    rw [← Finset.sum_subset (s₁ := {a.succ, a.castSucc}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]; unfold staircaseApply; congr 1
      · exact Finset.sum_congr rfl fun _ _ => by simp [entry]
      · rw [Finset.sum_eq_single r] <;> simp_all [entry, hne.symm]
    · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact Finset.sum_eq_zero fun _ _ => by simp [entry, hb.1, hb.2]
/-- Chimney–pyramid block-diagonal level map inherits row/column weight bounds. -/
private lemma level_wts {G : Type*} {u L D w1 w2 r0 c0 : ℕ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hd1 : w1 ∣ u) (hd2 : w2 ∣ u) (B1 : RMat G w1 w1)
    (B2 : RMat G w2 (2 * w2)) (h1 : (∀ i, matRowWt B1 i ≤ r0) ∧ (∀ j, matColWt B1 j ≤ c0))
    (h2 : (∀ i, matRowWt B2 i ≤ r0) ∧ (∀ j, matColWt B2 j ≤ c0)) (a : Fin D) :
    let n := fun b : Fin (D + 1) => chimneyPyramidWidth u L b.val
    let M : RMat G (n a.castSucc) (n a.succ) :=
      if a.val < L then blkRep hw1 hw1 B1 else blkRep hw2 (by omega) B2
    (∀ i, matRowWt M i ≤ r0) ∧ (∀ j, matColWt M j ≤ c0) := by
  intro n M; by_cases ha : a.val < L
  · rcases hd1 with ⟨k, hk⟩
    have hw := blkRep_wts (m := n a.castSucc) (n := n a.succ) hw1 hw1 (k := k)
      (by simp [n, chimneyPyramidWidth, Nat.le_of_lt ha, hk, mul_comm])
      (by simp [n, chimneyPyramidWidth, Nat.succ_le_of_lt ha, hk, mul_comm]) B1
    exact ⟨fun _ => by simpa only [M, ha, ↓reduceIte, hw.1] using h1.1 _,
      fun _ => by simpa only [M, ha, ↓reduceIte, hw.2] using h1.2 _⟩
  · rcases hd2 with ⟨k, hk⟩
    have hw := blkRep_wts (m := n a.castSucc) (n := n a.succ) hw2 (by omega : 0 < 2 * w2)
      (k := 2 ^ (a.val - L) * k) (by by_cases he : a.val = L <;> [simp [n, chimneyPyramidWidth, he,
        hk]; simp [n, chimneyPyramidWidth, show ¬ a.val ≤ L by omega, hk]] <;> ring)
      (by change chimneyPyramidWidth u L (a.val + 1) = _; simp only [chimneyPyramidWidth,
        show ¬ a.val + 1 ≤ L by omega, ↓reduceIte, show a.val + 1 - L = a.val - L + 1 by omega,
        pow_succ, hk]; ring) B2
    exact ⟨fun _ => by simpa only [M, ha, ↓reduceIte, hw.1] using h2.1 _,
      fun _ => by simpa only [M, ha, ↓reduceIte, hw.2] using h2.2 _⟩

/-- **Proposition III.1 (Aligned Two-Sided Lossless Level Maps)**:
    Conditional on `HLMRZLosslessFactory`, produces universal constants `(u, r₀, c₀, α₀)`
    and arbitrarily large finite groups `G` hosting `IsAlignedLosslessCode` for all `L, Rp ≥ 1`. -/
abbrev AlignedLevelsStmt : Prop :=
  ∀ (_h_hlmrz : HLMRZLosslessFactory),
    ∃ (u r0 c0 : ℕ) (α0 : ℝ),
      1 ≤ u ∧ 1 ≤ c0 ∧ c0 ≤ r0 ∧ 0 < α0 ∧
      ∀ (N0 : ℕ),
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
        N0 ≤ Fintype.card G ∧
        ∀ (L Rp : ℕ), 1 ≤ L → 1 ≤ Rp →
          let D := L + Rp
          let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
          ∃ (H1 H2 : RMat G (mTot D n) (nTot D n)),
            IsAlignedLosslessCode G u L Rp r0 c0 α0 H1 H2

theorem aligned_lossless_levels : AlignedLevelsStmt := by
  intro ⟨G, hG, hF, hD, hCard, hFam⟩
  have hPair : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ dmin : ℕ,
      ∃ (w1 w2 d1 d2 : ℕ) (c1 c2 : ℝ) (ps : List ℕ), 1 ≤ w1 ∧ 1 ≤ w2 ∧ dmin ≤ d1 ∧ dmin ≤ d2 ∧
        0 < c1 ∧ 0 < c2 ∧ (∀ p ∈ ps, Nat.Prime p ∧ p % 4 = 1) ∧
        ∀ q, Nat.Prime q → 5 ≤ q → (∃ m, 1 ≤ m ∧ q = 4 * ps.prod * m + 1) → 4 * ps.prod < q * q →
          (∃ Z : FreeGBipartiteGraph (G q) w1 w1,
            Z.IsBiregular d1 d1 ∧ Z.IsTwoSidedLossless d1 d1 c1 ε) ∧
          (∃ Z : FreeGBipartiteGraph (G q) (2 * w2) w2,
            Z.IsBiregular d2 (2 * d2) ∧ Z.IsTwoSidedLossless d2 (2 * d2) c2 ε) := by
    intro ε hε0 hε1 dmin
    obtain ⟨r1, d0_1, hr1, _, hg1⟩ := hFam ε 1 hε0 hε1 (by norm_num) le_rfl; let g1 := max d0_1 dmin
    obtain ⟨c1, w1, DR1, p1, hc1, hw1, _, _, hE1, _, hP1, hZ1⟩ := hg1 g1 g1 (le_max_left _ _)
      (le_max_left _ _) (by linarith) (by nlinarith [hε0, Nat.cast_nonneg (α := ℝ) g1])
    obtain rfl : w1 = DR1 := hE1 rfl
    obtain ⟨r2, d0_2, hr2, _, hg2⟩ := hFam ε (1 / 2) hε0 hε1 (by norm_num) (by norm_num)
    let g2 := max d0_2 dmin
    obtain ⟨c2, DL2, w2, p2, hc2, _, hw2, _, _, hE2, hP2, hZ2⟩ := hg2 g2 (2 * g2)
      (le_max_left _ _) (by omega) (by push_cast; linarith)
      (by push_cast; nlinarith [hε0, Nat.cast_nonneg (α := ℝ) g2])
    obtain rfl : DL2 = 2 * w2 := hE2 rfl
    refine ⟨w1, w2, r1 * g1, r2 * g2, c1, c2, p1 ++ p2, hw1, hw2,
      by simpa using Nat.mul_le_mul hr1 (le_max_right d0_1 dmin),
      by simpa using Nat.mul_le_mul hr2 (le_max_right d0_2 dmin), hc1, hc2,
      fun p hp => by rcases List.mem_append.mp hp with h | h <;> [exact hP1 p h; exact hP2 p h],
      fun q hqP hq5 hM hS => ?_⟩
    have hQ : 1 ≤ (p1 ++ p2).prod := Nat.succ_le_of_lt <| List.prod_pos fun p hp => by
      rcases List.mem_append.mp hp with h | h <;> [exact (hP1 p h).1.pos; exact (hP2 p h).1.pos]
    have h1 := sub_mod (P := p1.prod) hQ ⟨p2.prod, by simp⟩ hM hS
    have h2 := sub_mod (P := p2.prod) hQ ⟨p1.prod, by simp [mul_comm]⟩ hM hS
    exact ⟨hZ1 q hqP hq5 h1.1 h1.2,
      by simpa [show r2 * (2 * g2) = 2 * (r2 * g2) by ring] using hZ2 q hqP hq5 h2.1 h2.2⟩
  obtain ⟨u1, u2, dA1, dA2, cA1, cA2, pA, hu1, hu2, hdA1, hdA2, hcA1, hcA2, hPA, hZA⟩ :=
    hPair (96 : ℝ)⁻¹ (by positivity) (by norm_num) 96
  let DmaxA := max dA1 (2 * dA2)
  obtain ⟨v1, v2, dB1, dB2, cB1, cB2, pB, hv1, hv2, h48_1, h48_2, hcB1, hcB2, hPB, hZB⟩ :=
    hPair (48 * (DmaxA : ℝ))⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 48 * DmaxA))) (48 * DmaxA)
  let u := (u1.lcm u2).lcm (v1.lcm v2); let r0 := max (max dA1 (2 * dA2)) (max dB1 (2 * dB2))
  let c0 := max (max dA1 dA2) (max dB1 dB2); let cmin := min (min cA1 cA2) (min cB1 cB2)
  let umin := min (min u1 u2) (min v1 v2); let wmin := min (min dA1 dA2) (min dB1 dB2)
  let α0 := cmin * (umin : ℝ) * (wmin : ℝ) / (2 * (r0 : ℝ) ^ 2)
  have hcmin : 0 < cmin := lt_min (lt_min hcA1 hcA2) (lt_min hcB1 hcB2)
  have ⟨humin, hwmin, hr0⟩ : (0 : ℝ) < umin ∧ (0 : ℝ) < wmin ∧ (0 : ℝ) < r0 :=
    ⟨by exact_mod_cast (by omega : 0 < umin), by exact_mod_cast (by omega : 0 < wmin),
     by exact_mod_cast (by omega : 0 < r0)⟩
  have hQ : 1 ≤ (pA ++ pB).prod := Nat.succ_le_of_lt <| List.prod_pos fun p hp => by
    rcases List.mem_append.mp hp with h | h <;> [exact (hPA p h).1.pos; exact (hPB p h).1.pos]
  refine ⟨u, r0, c0, α0, Nat.lcm_pos (Nat.lcm_pos (by omega) (by omega))
    (Nat.lcm_pos (by omega) (by omega)), by omega, by omega, by positivity, fun N0 => ?_⟩
  let M := 4 * (pA ++ pB).prod
  obtain ⟨q, hqP, hBq, hqMod⟩ := Nat.exists_prime_gt_modEq_one (max (max N0 5) M) (by omega : M ≠ 0)
  have hq5 : 5 ≤ q := by omega
  have hMod : ∃ m : ℕ, 1 ≤ m ∧ q = 4 * (pA ++ pB).prod * m + 1 :=
    ⟨q / M, Nat.div_pos (by omega) (by omega), by
      rw [← Eq.trans hqMod (Nat.mod_eq_of_lt (by omega : 1 < M))]; exact (Nat.div_add_mod q M).symm⟩
  have hSq : 4 * (pA ++ pB).prod < q * q :=
    lt_of_lt_of_le (by omega : M < q) (Nat.le_mul_of_pos_right q hqP.pos)
  have hCardN0 : N0 ≤ Fintype.card (G q) := by
    have := hCard q hqP hq5; have := Nat.mul_le_mul_right q (Nat.mul_le_mul hq5 hq5); omega
  have hSA := sub_mod (P := pA.prod) hQ ⟨pB.prod, by simp⟩ hMod hSq
  have hSB := sub_mod (P := pB.prod) hQ ⟨pA.prod, by simp [mul_comm]⟩ hMod hSq
  obtain ⟨⟨ZA1, hA1b, hA1l⟩, ⟨ZA2, hA2b, hA2l⟩⟩ := hZA q hqP hq5 hSA.1 hSA.2
  obtain ⟨⟨ZB1, hB1b, hB1l⟩, ⟨ZB2r, hB2br, hB2lr⟩⟩ := hZB q hqP hq5 hSB.1 hSB.2
  let ZB2 := swapGraph ZB2r; have hB2b : ZB2.IsBiregular (2 * dB2) dB2 := ⟨hB2br.2, hB2br.1⟩
  refine ⟨G q, hG q, hF q, hD q, hCardN0, fun L Rp hL hRp => ?_⟩
  set D := L + Rp; set n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
  have hdu1 : u1 ∣ u := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hdu2 : u2 ∣ u := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hdv1 : v1 ∣ u := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  have hdv2 : v2 ∣ u := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
  let MA (a : Fin D) : RMat (G q) (n a.castSucc) (n a.succ) := if a.val < L then
    blkRep (by omega) (by omega) (graphLeftMat ZA1) else
    blkRep (by omega) (by omega) (graphLeftMat ZA2)
  let MB (a : Fin D) : RMat (G q) (n a.castSucc) (n a.succ) := if a.val < L then
    blkRep (by omega) (by omega) (graphRightMat ZB1) else
    blkRep (by omega) (by omega) (graphRightMat ZB2)
  obtain ⟨H1, hSt1⟩ := exists_staircaseMatrix MA; obtain ⟨H2, hSt2⟩ := exists_staircaseMatrix MB
  have hWA1 := leftMat_swap ZA1 ▸ rightMat_wts (swapGraph ZA1) ⟨hA1b.2, hA1b.1⟩
  have hWA2 := leftMat_swap ZA2 ▸ rightMat_wts (swapGraph ZA2) ⟨hA2b.2, hA2b.1⟩
  have hWB1 := rightMat_wts ZB1 hB1b; have hWB2 := rightMat_wts ZB2 hB2b
  have hMA := level_wts (L := L) (D := D) (r0 := r0) (c0 := c0) (by omega) (by omega) hdu1 hdu2
    (graphLeftMat ZA1) (graphLeftMat ZA2) ⟨fun _ => by rw [hWA1.1]; omega,
    fun _ => by rw [hWA1.2]; omega⟩ ⟨fun _ => by rw [hWA2.1]; omega, fun _ => by rw [hWA2.2]; omega⟩
  have hMB := level_wts (L := L) (D := D) (r0 := r0) (c0 := c0) (by omega) (by omega) hdv1 hdv2
    (graphRightMat ZB1) (graphRightMat ZB2) ⟨fun _ => by rw [hWB1.1]; omega,
    fun _ => by rw [hWB1.2]; omega⟩ ⟨fun _ => by rw [hWB2.1]; omega, fun _ => by rw [hWB2.2]; omega⟩
  refine ⟨H1, H2, ⟨MA, MB, hSt1, hSt2, fun a => (hMA a).1, fun a => (hMA a).2,
    fun a => (hMB a).1, fun a => (hMB a).2⟩, MA, MB, u1, u2, v1, v2, dA1, dA2, dB1, dB2,
    cA1, cA2, cB1, cB2, ZA1, ZA2, ZB1, ZB2, hu1, hu2, hv1, hv2, hSt1, hSt2, fun a => ?_,
    hdu1, hdu2, hdv1, hdv2, hdA1, hdA2, by omega, by omega, hcA1, hcA2, hcB1, hcB2,
    h48_1, h48_2, rfl, rfl, hA1b, hA1l, hA2b, hA2l, hB1b, hB1l, hB2b, ⟨hB2lr.2, hB2lr.1⟩,
    div_mul_cancel₀ _ (by positivity)⟩
  by_cases ha : a.val < L <;>
    (simp only [ha, ↓reduceIte, MA, MB]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
end
end FastQLDPC
end
