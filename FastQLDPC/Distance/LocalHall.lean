module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Distance.LocalExp
public import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false

/-!
# Local Expansion Corollaries and Hall Ownership Partition (`Distance.LocalHall`)

Provides `card_unique_left_ge`, `card_unique_right_ge`, Lemma III.2 mod-2 expansion
(`matWt_left_mul_ge`, `matWt_right_mul_ge`), `wUp_one_forces_T0_lt_one`, and Hall
ownership partition (`hall_ownership_partition`) via Hall's theorem.
-/

@[expose] public section

namespace FastQLDPC
noncomputable section

/-- Left-multiplication unique-neighbor lower bound `47 wDown |X| ≤ 48 |U₁(M_A X)|`. -/
lemma card_unique_left_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b1 wDown wUp : ℕ} {cDown epsDown : ℝ} (ZA : FreeGBipartiteGraph G a0 a1)
    (heD : epsDown ≤ (96 : ℝ)⁻¹) (hAb : ZA.IsBiregular wDown wUp)
    (hAl : ZA.IsTwoSidedLossless wDown wUp cDown epsDown) (X : RMat G a0 b1)
    (hSmall : (matWt X : ℝ) < cDown * (Fintype.card G * a0 : ℝ)) :
    let _ := ZA.decAdj
    47 * wDown * matWt X ≤ 48 * (Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
      (Finset.univ.filter (fun p : G × Fin a0 =>
        (X p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))).card = 1)).card := by
  let _ := ZA.decAdj; dsimp only
  let colX (j1 : Fin b1) := Finset.univ.filter (fun p : G × Fin a0 => (X p.2 j1).coeff p.1⁻¹ ≠ 0)
  have hSum : ∑ j1 : Fin b1, (colX j1).card = matWt X := sum_col_inv_card_eq_matWt X
  have hEq : (Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
      (Finset.univ.filter (fun p : G × Fin a0 =>
        (X p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))).card = 1)).card =
      ∑ j1 : Fin b1, (Finset.univ.filter (fun v : G × Fin a1 =>
        ((colX j1).filter (ZA.adj · v)).card = 1)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i1 _ => Fintype.sum_equiv (Equiv.inv G) _ _ fun g2 => ?_
    have hF : Finset.univ.filter (fun p : G × Fin a0 =>
        (X p.2 j1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (g2⁻¹, i1)) =
        (colX j1).filter (ZA.adj · (g2⁻¹, i1)) := by ext p; simp [colX]
    simp [hF]
  rw [hEq, ← hSum]; exact sum_unique_neighbors_47_48 ZA heD hAb hAl colX (hSum.symm ▸ hSmall)

/-- Right-multiplication unique-neighbor lower bound `47 wRight |Y| ≤ 48 |U₁(Y M_B)|`. -/
lemma card_unique_right_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a1 b0 b1 wRight wLeft : ℕ} {cRight epsRight : ℝ} (ZB : FreeGBipartiteGraph G b0 b1)
    (heR : epsRight ≤ (96 : ℝ)⁻¹) (hBb : ZB.IsBiregular wRight wLeft)
    (hBl : ZB.IsTwoSidedLossless wRight wLeft cRight epsRight) (Y : RMat G a1 b0)
    (hSmall : (matWt Y : ℝ) < cRight * (Fintype.card G * b0 : ℝ)) :
    let _ := ZB.decAdj
    47 * wRight * matWt Y ≤ 48 * (Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
      (Finset.univ.filter (fun q : G × Fin b0 =>
        (Y s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))).card = 1)).card := by
  let _ := ZB.decAdj; dsimp only
  let rowY (i1 : Fin a1) := Finset.univ.filter (fun q : G × Fin b0 => (Y i1 q.2).coeff q.1 ≠ 0)
  have hSum : ∑ i1 : Fin a1, (rowY i1).card = matWt Y := sum_row_card_eq_matWt Y
  have hEq : (Finset.univ.filter (fun s : Fin a1 × Fin b1 × G =>
      (Finset.univ.filter (fun q : G × Fin b0 =>
        (Y s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))).card = 1)).card =
      ∑ i1 : Fin a1, (Finset.univ.filter (fun v : G × Fin b1 =>
        ((rowY i1).filter (ZB.adj · v)).card = 1)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i1 _ => ?_
    simp_rw [Fintype.sum_prod_type]; rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun g2 _ => ?_
    have hF : Finset.univ.filter (fun q : G × Fin b0 =>
        (Y i1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (g2, j1)) =
        (rowY i1).filter (ZB.adj · (g2, j1)) := by ext q; simp [rowY]
    simp [hF]
  rw [hEq, ← hSum]; exact sum_unique_neighbors_47_48 ZB heR hBb hBl rowY (hSum.symm ▸ hSmall)

/-- Left mod-2 expansion `90 |W| ≤ |M_A W|` for `|W| < cDown |G| a0`. -/
lemma matWt_left_mul_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b0 wDown wUp : ℕ} {cDown epsDown : ℝ} (ZA : FreeGBipartiteGraph G a0 a1)
    (hwD : 96 ≤ wDown) (heD : epsDown ≤ (96 : ℝ)⁻¹) (hAb : ZA.IsBiregular wDown wUp)
    (hAl : ZA.IsTwoSidedLossless wDown wUp cDown epsDown) (W : RMat G a0 b0)
    (hSmall : (matWt W : ℝ) < cDown * (Fintype.card G * a0 : ℝ)) :
    90 * matWt W ≤ matWt (graphLeftMat ZA * W) := by
  let _ := ZA.decAdj
  have h1 := card_unique_left_ge ZA heD hAb hAl W hSmall; dsimp only at h1
  have h2 : (Finset.univ.filter (fun s : Fin a1 × Fin b0 × G =>
      (Finset.univ.filter (fun p : G × Fin a0 =>
        (W p.2 s.2.1).coeff p.1⁻¹ ≠ 0 ∧ ZA.adj p (s.2.2⁻¹, s.1))).card = 1)).card ≤
      matWt (graphLeftMat ZA * W) := by
    rw [← matWt_eq_card_filter]
    refine Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [graphLeftMat_mul_coeff ZA W s.1 s.2.1 s.2.2, (Finset.mem_filter.mp hs).2]; decide
  have h3 := Nat.mul_le_mul_right (matWt W) (by omega : 48 * 90 ≤ 47 * wDown); omega

/-- Right mod-2 expansion `90 |W| ≤ |W M_B|` for `|W| < cRight |G| b0`. -/
lemma matWt_right_mul_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a0 b0 b1 wRight wLeft : ℕ} {cRight epsRight : ℝ} (ZB : FreeGBipartiteGraph G b0 b1)
    (hwR : 96 ≤ wRight) (heR : epsRight ≤ (96 : ℝ)⁻¹) (hBb : ZB.IsBiregular wRight wLeft)
    (hBl : ZB.IsTwoSidedLossless wRight wLeft cRight epsRight) (W : RMat G a0 b0)
    (hSmall : (matWt W : ℝ) < cRight * (Fintype.card G * b0 : ℝ)) :
    90 * matWt W ≤ matWt (W * graphRightMat ZB) := by
  let _ := ZB.decAdj
  have h1 := card_unique_right_ge ZB heR hBb hBl W hSmall; dsimp only at h1
  have h2 : (Finset.univ.filter (fun s : Fin a0 × Fin b1 × G =>
      (Finset.univ.filter (fun q : G × Fin b0 =>
        (W s.1 q.2).coeff q.1 ≠ 0 ∧ ZB.adj q (s.2.2, s.2.1))).card = 1)).card ≤
      matWt (W * graphRightMat ZB) := by
    rw [← matWt_eq_card_filter]
    refine Finset.card_le_card fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_graphRightMat_coeff ZB W s.1 s.2.1 s.2.2, (Finset.mem_filter.mp hs).2]; decide
  have h3 := Nat.mul_le_mul_right (matWt W) (by omega : 48 * 90 ≤ 47 * wRight); omega

/-- When `wUp = 1`, right-side losslessness of `ZA` forces `T0 < 1`. -/
lemma wUp_one_forces_T0_lt_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a0 a1 b0 b1 wDown wRight wLeft : ℕ} {cDown cRight : ℝ}
    (ZA : FreeGBipartiteGraph G a0 a1) (ha0 : 1 ≤ a0) (hwD : 96 ≤ wDown)
    (hcD : 0 < cDown) (hAb : ZA.IsBiregular wDown 1)
    (hAl : ZA.IsTwoSidedLossless wDown 1 cDown ((96 : ℝ)⁻¹)) :
    let cmin := min cDown cRight; let umin := min (min a0 a1) (min b0 b1)
    let wmin := min (min wDown 1) (min wRight wLeft)
    let wmax := max (max wDown 1) (max wRight wLeft)
    cmin * (umin : ℝ) * (wmin : ℝ) * (Fintype.card G : ℝ) / (2 * (wmax : ℝ) ^ 2) < 1 := by
  have hSmallC : cDown * (Fintype.card G * a1 : ℝ) ≤ 2 := by
    let u0 : G × Fin a0 := (1, ⟨0, by omega⟩)
    obtain ⟨v1, hv1, v2, hv2, hne⟩ := Finset.one_lt_card.mp (by rw [hAb.1 u0]; omega)
    have ha1 := (mem_rightNbrs ZA u0 v1).mp hv1; have ha2 := (mem_rightNbrs ZA u0 v2).mp hv2
    have hUniq : ∀ v u, ZA.adj u0 v → ZA.adj u v → u = u0 := fun v u h0 hu =>
      Finset.card_le_one.mp (hAb.2 v).le u ((mem_leftNbrs ZA v u).mpr hu)
        u0 ((mem_leftNbrs ZA v u0).mpr h0)
    have hNT : ({v1, v2} : Finset _).biUnion ZA.leftNbrs = {u0} := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, mem_leftNbrs]
      exact ⟨fun ⟨_, h, ha⟩ => h.elim (fun e => hUniq _ u ha1 (e ▸ ha))
        (fun e => hUniq _ u ha2 (e ▸ ha)), fun h => ⟨v1, Or.inl rfl, h ▸ ha1⟩⟩
    by_contra hgt; push Not at hgt
    have hExp := hAl.2 {v1, v2} (by rw [Finset.card_pair hne]; exact_mod_cast hgt)
    rw [hNT, Finset.card_singleton, Finset.card_pair hne] at hExp; norm_num at hExp
  set cmin := min cDown cRight; set umin := min (min a0 a1) (min b0 b1)
  set wmin := min (min wDown 1) (min wRight wLeft); set wmax := max (max wDown 1) (max wRight wLeft)
  have hw96 : (96 : ℝ) ≤ (wmax : ℝ) := by
    exact_mod_cast le_trans hwD (le_trans (le_max_left _ _) (le_max_left _ _))
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  rw [div_lt_one (by positivity)]
  have hcu : cmin * (umin : ℝ) ≤ cDown * (a1 : ℝ) := mul_le_mul (min_le_left _ _)
    (by exact_mod_cast (le_trans (min_le_left _ _) (min_le_right _ _) : umin ≤ a1))
    (Nat.cast_nonneg _) (le_of_lt hcD)
  have hcuw : cmin * (umin : ℝ) * (wmin : ℝ) ≤ cDown * (a1 : ℝ) := by
    simpa [mul_one] using mul_le_mul hcu
      (by exact_mod_cast (le_trans (min_le_left _ _) (min_le_right _ _) : wmin ≤ 1) : (wmin : ℝ) ≤ 1)
      (Nat.cast_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hcuw (le_of_lt hG)]

/-- Hall Ownership Partition (Theorem III.3): any small right subset `v1` admits an owner assignment
    `owner : v1 → V0` with spillover at most `⌈ε w0⌉` per left vertex. -/
lemma hall_ownership_partition {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {dL dR w0 w1 : ℕ} {c ε : ℝ} (Z : FreeGBipartiteGraph G dL dR) (hw1 : 1 ≤ w1)
    (hBireg : Z.IsBiregular w0 w1) (hLoss : Z.IsTwoSidedLossless w0 w1 c ε)
    (v1 : Finset (G × Fin dR))
    (hSmall : (v1.card : ℝ) * (w1 : ℝ) < c * (Fintype.card G * dL : ℝ)) :
    let _ := Z.decAdj
    ∃ owner : (G × Fin dR) → (G × Fin dL),
      (∀ x1 ∈ v1, Z.adj (owner x1) x1) ∧
      (∀ x0 : G × Fin dL,
        (v1.filter (fun x1 => Z.adj x0 x1 ∧ owner x1 ≠ x0)).card ≤ Nat.ceil (ε * (w0 : ℝ))) := by
  let _ := Z.decAdj; dsimp only
  let k0 := Nat.ceil (ε * (w0 : ℝ)); let N1 (x0 : G × Fin dL) := v1.filter (Z.adj x0)
  let cap (x0 : G × Fin dL) := (N1 x0).card - k0
  let ι := (x0 : G × Fin dL) × Fin (cap x0); let t : ι → Finset (G × Fin dR) := fun p => N1 p.1
  have hHall : ∀ S : Finset ι, S.card ≤ (S.biUnion t).card := fun S => by
    let U0 := S.image Sigma.fst; let S1 := S.biUnion t; let N_U0 := U0.biUnion Z.rightNbrs
    have hsub : S ⊆ U0.sigma (fun x0 => (Finset.univ : Finset (Fin (cap x0)))) := fun p hp =>
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    have hS_le : S.card ≤ ∑ x0 ∈ U0, cap x0 :=
      le_trans (Finset.card_le_card hsub) (by rw [Finset.card_sigma]; simp)
    have hPos : ∀ x0 ∈ U0, k0 < (N1 x0).card := fun x0 hx0 => by
      rcases Finset.mem_image.mp hx0 with ⟨p, _, rfl⟩; exact Nat.lt_of_sub_pos p.2.pos
    have hU0_edges : U0.card ≤ v1.card * w1 := calc
      U0.card = ∑ _ ∈ U0, 1 := by simp
      _ ≤ ∑ x0 ∈ U0, (N1 x0).card :=
        Finset.sum_le_sum fun x0 hx0 => Nat.succ_le_of_lt (by have := hPos x0 hx0; omega)
      _ = ∑ x1 ∈ v1, (U0.filter (Z.adj · x1)).card := by
        simp only [N1, Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ x1 ∈ v1, (Z.leftNbrs x1).card := Finset.sum_le_sum fun x1 _ =>
        Finset.card_le_card fun u hu => (mem_leftNbrs Z x1 u).mpr (Finset.mem_filter.mp hu).2
      _ = v1.card * w1 := by simp [hBireg.2]
    have hExp : (1 - ε) * (w0 : ℝ) * (U0.card : ℝ) ≤ (N_U0.card : ℝ) :=
      hLoss.1 U0 (lt_of_le_of_lt (by exact_mod_cast hU0_edges) hSmall)
    have hS1_sub : S1 ⊆ N_U0 := fun x1 hx1 => by
      rcases Finset.mem_biUnion.mp hx1 with ⟨p, hp, hx1'⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image_of_mem _ hp,
        (mem_rightNbrs Z p.1 x1).mpr (Finset.mem_filter.mp hx1').2⟩
    have hS1_eq : (∑ x0 ∈ U0, (N1 x0).card) = ∑ x1 ∈ S1, (U0.filter (Z.adj · x1)).card := by
      rw [show (∑ x1 ∈ S1, (U0.filter (Z.adj · x1)).card) = ∑ x0 ∈ U0, (S1.filter (Z.adj x0)).card
        by simp only [Finset.card_filter]; exact Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 hx0 => congrArg Finset.card (Finset.ext fun x1 => ?_)
      rcases Finset.mem_image.mp hx0 with ⟨p, hp, rfl⟩; simp only [N1, Finset.mem_filter]
      exact ⟨fun ⟨hv, ha⟩ => ⟨Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hv, ha⟩⟩, ha⟩,
        fun ⟨hs, ha⟩ => ⟨by rcases Finset.mem_biUnion.mp hs with ⟨q, _, hq⟩
                            exact (Finset.mem_filter.mp hq).1, ha⟩⟩
    have hOut : (N_U0 \ S1).card ≤ ∑ x1 ∈ N_U0 \ S1, (U0.filter (Z.adj · x1)).card :=
      (by simp : (N_U0 \ S1).card = ∑ _ ∈ N_U0 \ S1, 1).trans_le (Finset.sum_le_sum fun x1 hx1 => by
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx1).1 with ⟨x0, hx0, ha⟩
        exact Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, (mem_rightNbrs Z x0 x1).mp ha⟩⟩)
    have hTot : ∑ x1 ∈ N_U0, (U0.filter (Z.adj · x1)).card = U0.card * w0 := by
      rw [show (∑ x1 ∈ N_U0, (U0.filter (Z.adj · x1)).card) =
          ∑ x0 ∈ U0, (N_U0.filter (Z.adj x0)).card by
        simp only [Finset.card_filter]; exact Finset.sum_comm]
      rw [Finset.sum_congr rfl fun x0 hx0 => by
        have hSub : N_U0.filter (Z.adj x0) = Z.rightNbrs x0 := Finset.ext fun x1 => by
          simp only [Finset.mem_filter, mem_rightNbrs]
          exact ⟨And.right, fun ha => ⟨Finset.mem_biUnion.mpr
            ⟨x0, hx0, (mem_rightNbrs Z x0 x1).mpr ha⟩, ha⟩⟩
        rw [hSub, hBireg.1 x0]]; simp
    have hEdgeSplit : (∑ x0 ∈ U0, (N1 x0).card) + (N_U0 \ S1).card ≤ U0.card * w0 := by
      rw [← Finset.sum_sdiff hS1_sub, ← hS1_eq] at hTot; omega
    have hCapSum : (∑ x0 ∈ U0, cap x0) + k0 * U0.card = ∑ x0 ∈ U0, (N1 x0).card := by
      simpa [Finset.sum_add_distrib, Nat.mul_comm] using
        Finset.sum_congr rfl fun x0 hx0 => Nat.sub_add_cancel (le_of_lt (hPos x0 hx0))
    have hNCard : N_U0.card = S1.card + (N_U0 \ S1).card := by
      simpa [Nat.add_comm] using (Finset.card_sdiff_add_card_eq_card hS1_sub).symm
    have h1 : ((∑ x0 ∈ U0, cap x0 : ℕ) : ℝ) + (k0 : ℝ) * (U0.card : ℝ) =
        ((∑ x0 ∈ U0, (N1 x0).card : ℕ) : ℝ) := by exact_mod_cast hCapSum
    have h2 : ((∑ x0 ∈ U0, (N1 x0).card : ℕ) : ℝ) + ((N_U0 \ S1).card : ℝ) ≤
        (U0.card : ℝ) * (w0 : ℝ) := by exact_mod_cast hEdgeSplit
    have h3 : (N_U0.card : ℝ) = (S1.card : ℝ) + ((N_U0 \ S1).card : ℝ) := by exact_mod_cast hNCard
    have h4 := mul_le_mul_of_nonneg_right (Nat.le_ceil (ε * (w0 : ℝ))) (Nat.cast_nonneg U0.card)
    exact le_trans hS_le (by exact_mod_cast (by linarith : ((∑ x0 ∈ U0, cap x0 : ℕ) : ℝ) ≤ S1.card))
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hFB : ∀ x1, ∃ x0, Z.adj x0 x1 := fun x1 =>
    let ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hBireg.2]; omega)
    ⟨x0, (mem_leftNbrs Z x1 x0).mp hx0⟩
  let owner (x1 : G × Fin dR) :=
    if h : ∃ p : ι, f p = x1 then (Classical.choose h).1 else Classical.choose (hFB x1)
  refine ⟨owner, fun x1 _ => ?_, fun x0 => ?_⟩
  · dsimp [owner]; split_ifs with h
    · have hm := hf_mem (Classical.choose h); rw [Classical.choose_spec h] at hm
      exact (Finset.mem_filter.mp hm).2
    · exact Classical.choose_spec (hFB x1)
  · have hInj : ∀ j ∈ (Finset.univ : Finset (Fin (cap x0))),
        f ⟨x0, j⟩ ∈ (N1 x0).filter (fun x1 => owner x1 = x0) := fun j _ =>
      Finset.mem_filter.mpr ⟨hf_mem ⟨x0, j⟩, by
        have hex : ∃ p : ι, f p = f ⟨x0, j⟩ := ⟨⟨x0, j⟩, rfl⟩
        simp only [owner, hex, ↓reduceDIte]
        exact congrArg Sigma.fst (hf_inj (Classical.choose_spec hex))⟩
    have hCard : cap x0 ≤ ((N1 x0).filter (fun x1 => owner x1 = x0)).card := by
      simpa using Finset.card_le_card_of_injOn (fun j : Fin (cap x0) => f ⟨x0, j⟩) hInj
        fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (hf_inj h)).2
    have hSp := Finset.card_filter_add_card_filter_not (s := N1 x0) (p := fun x1 => owner x1 = x0)
    have hEq : v1.filter (fun x1 => Z.adj x0 x1 ∧ owner x1 ≠ x0) =
        (N1 x0).filter (fun x1 => ¬ owner x1 = x0) := by ext x1; simp [N1, and_assoc]
    rw [hEq]; dsimp [cap] at hCard; omega
end
end FastQLDPC
end
