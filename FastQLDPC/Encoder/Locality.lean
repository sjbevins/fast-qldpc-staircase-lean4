module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Staircase Weights and Bounded LDPC Locality (`Encoder.Locality`)

Derives row/column bit-Hamming weight bounds `≤ (r₀ + 1, c₀ + 1)` for staircase parity-check
matrices realizing `(r₀, c₀)`-bounded slice maps, and proves `(r₀ + c₀ + 2, 2 r₀ + 2)` LDPC
locality for the lifted-product code `LP_G(H₁, H₂)`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

private lemma single_mul_coeff {m k n : ℕ} (i : Fin m) (j : Fin k) (g : G) (B : RMat G k n)
    (a : Fin m) (b : Fin n) (h : G) :
    ((Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)) * B) a b).coeff h =
      if a = i then (B j b).coeff (g⁻¹ * h) else 0 := by
  classical
  rw [Matrix.mul_apply]; by_cases ha : a = i
  · subst ha; simp only [↓reduceIte]
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [Matrix.single, hr.symm]) (by simp)]
    simp only [Matrix.single, groupAlg_mul_coeff_fintype]
    rw [Finset.sum_eq_single g (fun u _ hu => by
      simp [MonoidAlgebra.coeff_single, hu]) (by simp)]
    simp [MonoidAlgebra.coeff_single]
  · rw [Finset.sum_eq_zero (fun r _ => by simp [Matrix.single, Ne.symm ha])]; simp [ha]

private lemma mul_single_coeff {m k n : ℕ} (A : RMat G m k) (i : Fin k) (j : Fin n) (g : G)
    (a : Fin m) (b : Fin n) (h : G) :
    ((A * Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))) a b).coeff h =
      if b = j then (A a i).coeff (h * g⁻¹) else 0 := by
  classical
  rw [Matrix.mul_apply]; by_cases hb : b = j
  · subst hb; simp only [↓reduceIte]
    rw [Finset.sum_eq_single i (fun r _ hr => by simp [Matrix.single, hr.symm]) (by simp)]
    simp only [Matrix.single, groupAlg_mul_coeff_fintype]
    rw [Finset.sum_eq_single (h * g⁻¹) (fun u _ hu => by
      have hne : u⁻¹ * h ≠ g := fun heq => hu (by
        have := congrArg (fun x => u * x * g⁻¹) heq; simpa [mul_assoc] using this.symm)
      simp [MonoidAlgebra.coeff_single, hne]) (by simp)]
    simp [MonoidAlgebra.coeff_single, mul_assoc]
  · rw [Finset.sum_eq_zero (fun r _ => by simp [Matrix.single, Ne.symm hb])]; simp [hb]

omit [Group G] in
private lemma card_supp (x : GroupAlg G) :
    x.coeff.support.card = (Finset.univ.filter fun g : G => x.coeff g ≠ 0).card := by
  congr 1; ext g; simp

private lemma matWt_single_mul {m k n : ℕ} (i : Fin m) (j : Fin k) (g : G) (B : RMat G k n) :
    matWt (Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2)) * B) = matRowWt B j := by
  simp only [matWt, matRowWt, card_supp, single_mul_coeff, Finset.card_filter]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  exact Finset.sum_congr rfl fun _ _ =>
    Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => by dsimp; split_ifs <;> simp_all

private lemma matWt_mul_single {m k n : ℕ} (A : RMat G m k) (i : Fin k) (j : Fin n) (g : G) :
    matWt (A * Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))) = matColWt A i := by
  simp only [matWt, matColWt, card_supp, mul_single_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun _ => by dsimp; split_ifs <;> simp_all

omit [Fintype G] in
/-- Row and column weight bounds for any staircase matrix `H` realizing `M`. -/
lemma staircase_rowCol_wt_le {D r0 c0 : ℕ} {n : Fin (D + 1) → ℕ}
    {M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)} {H : RMat G (mTot D n) (nTot D n)}
    (hH : IsStaircaseMatrix M H) (hR : ∀ a i, matRowWt (M a) i ≤ r0)
    (hC : ∀ a j, matColWt (M a) j ≤ c0) :
    (∀ i, matRowWt H i ≤ r0 + 1) ∧ (∀ j, matColWt H j ≤ c0 + 1) := by
  classical
  obtain ⟨eTot, eLow, _, hAct⟩ := hH
  have hwt : ∀ i j, (H i j).coeff.support.card ≤
      (if h : (eTot j).1 = (eLow i).1.succ then
        (M (eLow i).1 (eLow i).2 (h ▸ (eTot j).2)).coeff.support.card else 0) +
      (if eTot j = ⟨(eLow i).1.castSucc, (eLow i).2⟩ then 1 else 0) := by
    intro i j
    have h1 := hAct (fun x => if x = eTot j then 1 else 0) i
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [eTot.injective.ne hj']) (by simp)] at h1
    simp only [↓reduceIte, mul_one, staircaseApply] at h1
    have hsum : (∑ c, M (eLow i).1 (eLow i).2 c *
        if (⟨(eLow i).1.succ, c⟩ : TotalIdx D n) = eTot j then 1 else 0) =
        if h : (eTot j).1 = (eLow i).1.succ then M (eLow i).1 (eLow i).2 (h ▸ (eTot j).2) else 0 := by
      rcases he : eTot j with ⟨b, c⟩; by_cases hb : b = (eLow i).1.succ
      · subst hb; simp only [↓reduceDIte]
        rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [hc']) (by simp)]; simp
      · simp only [hb, ↓reduceDIte]; exact Finset.sum_eq_zero fun c' _ => by
          simp [show (⟨(eLow i).1.succ, c'⟩ : TotalIdx D n) ≠ ⟨b, c⟩ from fun h =>
            hb (Sigma.mk.inj_iff.mp h).1.symm]
    rw [h1, hsum]; refine (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (by split_ifs <;> simp) ?_))
    by_cases h2 : eTot j = ⟨(eLow i).1.castSucc, (eLow i).2⟩
    · simp only [h2, ↓reduceIte]
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
    · simp [Ne.symm h2, h2]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hstep := fun j => hwt i j
    generalize eLow i = p at hstep; rcases p with ⟨a, r⟩
    calc matRowWt H i ≤ ∑ j, ((if h : (eTot j).1 = a.succ then
            (M a r (h ▸ (eTot j).2)).coeff.support.card else 0) +
            (if eTot j = ⟨a.castSucc, r⟩ then 1 else 0)) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = (∑ x : TotalIdx D n, if h : x.1 = a.succ then (M a r (h ▸ x.2)).coeff.support.card
            else 0) + (∑ x : TotalIdx D n, if x = ⟨a.castSucc, r⟩ then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (Fintype.sum_equiv eTot _ _ fun _ => rfl)
            (Fintype.sum_equiv eTot _ _ fun _ => rfl)
      _ = matRowWt (M a) r + 1 := by
          congr 1
          · rw [Fintype.sum_sigma, Finset.sum_eq_single a.succ (fun b _ hb => by simp [hb])
              (by simp)]; simp [matRowWt]
          · rw [Finset.sum_eq_single ⟨a.castSucc, r⟩ (fun x _ hx => by simp [hx]) (by simp)]; simp
      _ ≤ r0 + 1 := Nat.add_le_add_right (hR a r) 1
  · have hstep := fun i => hwt i j
    generalize eTot j = p at hstep; rcases p with ⟨b, c⟩
    calc matColWt H j ≤ ∑ i, ((if h : b = (eLow i).1.succ then
            (M (eLow i).1 (eLow i).2 (h ▸ c)).coeff.support.card else 0) +
            (if (⟨b, c⟩ : TotalIdx D n) = ⟨(eLow i).1.castSucc, (eLow i).2⟩ then 1 else 0)) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ x : LowerIdx D n, if h : b = x.1.succ then (M x.1 x.2 (h ▸ c)).coeff.support.card
            else 0) + (∑ x : LowerIdx D n, if (⟨b, c⟩ : TotalIdx D n) = ⟨x.1.castSucc, x.2⟩
            then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (Fintype.sum_equiv eLow _ _ fun _ => rfl)
            (Fintype.sum_equiv eLow _ _ fun _ => rfl)
      _ ≤ c0 + 1 := by
          clear hstep; refine Nat.add_le_add ?_ ?_
          · revert c
            refine Fin.cases (fun _ => (Finset.sum_eq_zero fun x _ => by
              simp [(Fin.succ_ne_zero x.1).symm]).trans_le (Nat.zero_le _)) (fun a0 c => ?_) b
            rw [Fintype.sum_sigma, Finset.sum_eq_single a0 (fun a _ ha => by
              simp [Fin.succ_injective _ |>.ne ha.symm]) (by simp)]
            simpa [matColWt] using hC a0 c
          · revert c; refine Fin.lastCases (fun c => ?_) (fun a0 c => ?_) b
            · exact (Finset.sum_eq_zero fun x _ => by
                simp [show (⟨Fin.last D, c⟩ : TotalIdx D n) ≠ ⟨x.1.castSucc, x.2⟩ from fun h =>
                  Fin.castSucc_ne_last x.1 (Sigma.mk.inj_iff.mp h).1.symm]).trans_le (by omega)
            · rw [Fintype.sum_sigma, Finset.sum_eq_single a0 (fun a _ ha =>
                Finset.sum_eq_zero fun r _ => by
                  simp [show (⟨a0.castSucc, c⟩ : TotalIdx D n) ≠ ⟨a.castSucc, r⟩ from fun h =>
                    ha (Fin.castSucc_injective D (Sigma.mk.inj_iff.mp h).1).symm]) (by simp)]
              rw [Finset.sum_eq_single c (fun r _ hr => by simp [hr.symm]) (by simp)]; simp

/-- Bounded locality `(r0 + c0 + 2, 2 r0 + 2)` from staircase matrices of weights `(r0, c0)`. -/
theorem hasBoundedLocality_of_staircase {D r0 c0 : ℕ} {n : Fin (D + 1) → ℕ}
    (hc0r0 : c0 ≤ r0) {MA MB : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)}
    {H1 H2 : RMat G (mTot D n) (nTot D n)}
    (h1 : IsStaircaseMatrix MA H1) (h2 : IsStaircaseMatrix MB H2)
    (hR1 : ∀ a i, matRowWt (MA a) i ≤ r0) (hC1 : ∀ a j, matColWt (MA a) j ≤ c0)
    (hR2 : ∀ a i, matRowWt (MB a) i ≤ r0) (hC2 : ∀ a j, matColWt (MB a) j ≤ c0) :
    HasBoundedLocality H1 H2 (r0 + c0 + 2) (2 * r0 + 2) := by
  obtain ⟨hHR1, hHC1⟩ := staircase_rowCol_wt_le h1 hR1 hC1
  obtain ⟨hHR2, hHC2⟩ := staircase_rowCol_wt_le h2 hR2 hC2
  have hRH : ∀ {m k : ℕ} (A : RMat G m k) (j : Fin k), matRowWt Aᴴ j = matColWt A j := fun A j =>
    Finset.sum_congr rfl fun _ _ => by
      classical
      simp [Matrix.conjTranspose_apply, groupAlg_star_support,
        Finset.card_image_of_injective _ inv_injective]
  have hCH : ∀ {m k : ℕ} (A : RMat G m k) (i : Fin m), matColWt Aᴴ i = matRowWt A i := fun A i =>
    Finset.sum_congr rfl fun _ _ => by
      classical
      simp [Matrix.conjTranspose_apply, groupAlg_star_support,
        Finset.card_image_of_injective _ inv_injective]
  have hHitL : ∀ {m k l : ℕ} (B : RMat G k l) (a : Fin m) (b : Fin l) (h : G),
      (∑ t : Fin m × Fin k × G,
        if (if a = t.1 then (B t.2.1 b).coeff (t.2.2⁻¹ * h) else 0) ≠ 0 then 1 else 0) =
      matColWt B b := fun B a b h => by
    simp only [Fintype.sum_prod_type, matColWt, card_supp, Finset.card_filter]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi.symm]) (by simp)]
    exact Finset.sum_congr rfl fun _ _ =>
      Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight h)) _ _ fun _ => by
        dsimp; split_ifs <;> simp_all
  have hHitR : ∀ {m k l : ℕ} (A : RMat G m k) (a : Fin m) (b : Fin l) (h : G),
      (∑ t : Fin k × Fin l × G,
        if (if b = t.2.1 then (A a t.1).coeff (h * t.2.2⁻¹) else 0) ≠ 0 then 1 else 0) =
      matRowWt A a := fun A a b h => by
    simp only [Fintype.sum_prod_type, matRowWt, card_supp, Finset.card_filter]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj.symm]) (by simp)]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft h)) _ _ fun _ => by
      dsimp; split_ifs <;> simp_all
  refine ⟨fun i j g => ?_, fun i j g => ?_, fun a b h => ?_, fun a b h => ?_⟩
  · simp only [pairWt, lpXGen, lpDel2, matWt_single_mul, matWt_mul_single]
    have := hHR2 j; have := hHC1 i; omega
  · simp only [pairWt, lpZGen, lpCobdry1, matWt_mul_single, matWt_single_mul, hCH, hRH]
    have := hHR1 i; have := hHC2 j; omega
  · simp only [lpXGen, lpZGen, lpDel2, lpCobdry1, Finset.card_filter, single_mul_coeff,
      mul_single_coeff]
    rw [hHitL, hHitR, hRH]; have := hHC2 b; have := hHC1 a; omega
  · simp only [lpXGen, lpZGen, lpDel2, lpCobdry1, Finset.card_filter, single_mul_coeff,
      mul_single_coeff]
    rw [hHitR, hHitL, hCH]; have := hHR1 a; have := hHR2 b; omega

end

end FastQLDPC
end
