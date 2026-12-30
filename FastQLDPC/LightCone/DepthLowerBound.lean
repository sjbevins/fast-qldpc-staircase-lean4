module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.LightCone.Propagation
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

/-!
# Proposition II.6: Causal Light-Cone Depth Lower Bound

Proves `min(d_X, d_Z) ≤ 2^{depth(V)}` and `log₂ min(d_X, d_Z) ≤ depth(V)` for any
zero-workspace two-qubit unitary encoder `V` via Heisenberg Pauli-span propagation
and stabilizer anticommutation on the `+1` code space.
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

private def bitsToChain {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (a : Fin N → ZMod 2) : RMat G n1 n2 × RMat G m1 m2 :=
  (fun i j => MonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun g => a (idx.symm (.inl (i, j, g)))),
   fun i j => MonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm fun g => a (idx.symm (.inr (i, j, g)))))

private lemma chainToBits_bitsToChain {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G)) (a : Fin N → ZMod 2) :
    chainToBits idx (bitsToChain idx a) = a := by
  funext q; unfold chainToBits; cases h : idx q <;> simp [bitsToChain, ← h]

private lemma pairWt_bitsToChain_le {G : Type*} [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    {A : Finset (Fin N)} {a : Fin N → ZMod 2} (ha : ∀ q ∉ A, a q = 0) :
    pairWt (bitsToChain idx a) ≤ A.card := by
  classical
  have hcard : ∀ f : G → ZMod 2,
      (Finsupp.equivFunOnFinite.symm f).support.card = ∑ g : G, if f g ≠ 0 then 1 else 0 :=
    fun f => by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; exact
      Finset.sum_congr (by ext g; simp) fun _ _ => rfl
  have hwt : pairWt (bitsToChain idx a) = ∑ q : Fin N, if a q ≠ 0 then 1 else 0 := by
    simp only [pairWt, matWt, bitsToChain, MonoidAlgebra.coeff_ofCoeff, hcard]
    rw [← Fintype.sum_equiv idx.symm _ _ fun _ => rfl, Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type]
  rw [hwt, ← Finset.sum_subset (Finset.subset_univ A) fun q _ hq => by simp [ha q hq]]
  exact (Finset.sum_le_sum (g := fun _ => 1) fun q _ => by split_ifs <;> omega).trans (by simp)

private def matDot {G : Type*} [Group G] [Fintype G] {m n : ℕ} (A B : RMat G m n) : ZMod 2 :=
  (Matrix.trace (Aᴴ * B)).coeff 1

private lemma coeff_sum {G : Type*} {ι : Type} (s : Finset ι) (f : ι → GroupAlg G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ _ => simp [Finset.sum_cons]

private lemma matDot_eq_sum {G : Type*} [Group G] [Fintype G] {m n : ℕ} (A B : RMat G m n) :
    matDot A B = ∑ i : Fin m, ∑ j : Fin n, ∑ g : G, (A i j).coeff g * (B i j).coeff g := by
  simp only [matDot, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [groupAlg_mul_coeff_fintype]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => by simp

private lemma matDot_mul_right {G : Type*} [Group G] [Fintype G] {m k n : ℕ}
    (X : RMat G m k) (B : RMat G k n) (Y : RMat G m n) :
    matDot (X * B) Y = matDot X (Y * Bᴴ) := by
  have htr : ∀ {p q} (P : RMat G p q) (Q : RMat G q p),
      (Matrix.trace (P * Q)).coeff 1 = (Matrix.trace (Q * P)).coeff 1 := fun P Q => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coeff_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [groupAlg_mul_coeff_fintype, groupAlg_mul_coeff_fintype]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => by simp [mul_comm]
  simp only [matDot, Matrix.conjTranspose_mul, Matrix.mul_assoc]; rw [htr, Matrix.mul_assoc]

private lemma matDot_single {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m n : ℕ}
    (i : Fin m) (j : Fin n) (g : G) (M : RMat G m n) :
    matDot (Matrix.single i j (MonoidAlgebra.single g 1)) M = (M i j).coeff g := by
  rw [matDot_eq_sum,
    Finset.sum_eq_single i (fun _ _ hi => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hi.symm]) (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single j (fun _ _ hj => Finset.sum_eq_zero fun _ _ => by simp [hj.symm])
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single g (fun _ _ hg => by simp [MonoidAlgebra.coeff_single, hg.symm])
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp

private lemma dotProduct_chainToBits {G : Type*} [Group G] [Fintype G] {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (p q : RMat G n1 n2 × RMat G m1 m2) :
    dotProduct (chainToBits idx p) (chainToBits idx q) = matDot p.1 q.1 + matDot p.2 q.2 := by
  rw [dotProduct, matDot_eq_sum, matDot_eq_sum, Fintype.sum_equiv idx _ (fun s => match s with
    | .inl (i, j, g) => (p.1 i j).coeff g * (q.1 i j).coeff g
    | .inr (i, j, g) => (p.2 i j).coeff g * (q.2 i j).coeff g)
    fun r => by unfold chainToBits; cases idx r <;> rfl]
  rw [Fintype.sum_sum_type]; simp only [Fintype.sum_prod_type]

private lemma pauli_expectation_in_codespace {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m1 n1 m2 n2 N dX dZ : ℕ} (H1 : RMat G m1 n1) (H2 : RMat G m2 n2)
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    {A : Finset (Fin N)} {a b : Fin N → ZMod 2} (ha : ∀ q ∉ A, a q = 0) (hb : ∀ q ∉ A, b q = 0)
    (hAdX : A.card < dX) (hAdZ : A.card < dZ)
    (hX : HasXDistance H1 H2 dX) (hZ : HasZDistance H1 H2 dZ)
    {φ : QState N} (hφ : InPlusOneCodeSpace H1 H2 idx φ) (hnorm : @inner ℂ _ _ φ φ = 1) :
    @inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) =
      if lpDel1 H1 H2 (bitsToChain idx a) = 0 ∧ lpCobdry2 H1 H2 (bitsToChain idx b) = 0
      then 1 else 0 := by
  have hex1 : ∀ {m n} (M : RMat G m n), M ≠ 0 → ∃ i j g, (M i j).coeff g = 1 := fun M hM => by
    by_contra hall; push Not at hall
    exact hM <| Matrix.ext fun i j => MonoidAlgebra.ext <| Finsupp.ext fun g => by
      rcases zmod2_eq ((M i j).coeff g) with h | h
      · simpa using h
      · exact (hall i j g h).elim
  have hZadj : ∀ c (u v : QState N),
      @inner ℂ _ _ (pauliZOp c u) v = @inner ℂ _ _ u (pauliZOp c v) := fun c u v => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, pauliZOp, map_mul]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : dotProduct c x = 0 <;> simp [h]
  have hXadj : ∀ c (u v : QState N),
      @inner ℂ _ _ (pauliXOp c u) v = @inner ℂ _ _ u (pauliXOp c v) := fun c u v => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, pauliXOp]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => by
      simp [show x + c + c = x by ext q; simp [add_assoc, CharTwo.add_self_eq_zero]]
  have hml : ∀ {m k n} (P : RMat G m k) (X : RMat G k n) (Y : RMat G m n),
      matDot (P * X) Y = matDot X (Pᴴ * Y) := fun _ _ _ => by
    simp [matDot, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  by_cases hcond : lpDel1 H1 H2 (bitsToChain idx a) = 0 ∧ lpCobdry2 H1 H2 (bitsToChain idx b) = 0
  · simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨W, hW⟩ : ∃ W, lpDel2 H1 H2 W = bitsToChain idx a := by
      by_contra hno; push Not at hno
      have := hX.2 (bitsToChain idx a) ⟨hcond.1, hno⟩; have := pairWt_bitsToChain_le idx ha; omega
    obtain ⟨V, hV⟩ : ∃ V, lpCobdry1 H1 H2 V = bitsToChain idx b := by
      by_contra hno; push Not at hno
      have := hZ.2 (bitsToChain idx b) ⟨hcond.2, hno⟩; have := pairWt_bitsToChain_le idx hb; omega
    rw [show pauliXOp a φ = φ by rw [← chainToBits_bitsToChain idx a, ← hW]; exact hφ.1 W,
        show pauliZOp b φ = φ by rw [← chainToBits_bitsToChain idx b, ← hV]; exact hφ.2 V, hnorm]
  · simp only [hcond, ↓reduceIte]
    by_cases h1 : lpDel1 H1 H2 (bitsToChain idx a) ≠ 0
    · obtain ⟨i, j, g, hijg⟩ := hex1 _ h1
      set E := Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))
      set zc := chainToBits idx (lpCobdry1 H1 H2 E)
      have hdot : dotProduct zc a = 1 := by
        rw [← chainToBits_bitsToChain idx a, dotProduct_chainToBits, lpCobdry1, hml,
          matDot_mul_right]
        simp only [Matrix.conjTranspose_conjTranspose]
        rw [show matDot E (H1 * (bitsToChain idx a).1) + matDot E ((bitsToChain idx a).2 * H2) =
            matDot E (lpDel1 H1 H2 (bitsToChain idx a)) by
            simp [matDot, lpDel1, Matrix.mul_add, Matrix.trace_add], matDot_single, hijg]
      have hneg : @inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) =
          -@inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) :=
        calc @inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ))
            = @inner ℂ _ _ (pauliZOp zc φ) (pauliZOp b (pauliXOp a φ)) := by rw [hφ.2 E]
          _ = @inner ℂ _ _ φ (pauliZOp zc (pauliZOp b (pauliXOp a φ))) := hZadj zc _ _
          _ = @inner ℂ _ _ φ (pauliZOp b (pauliZOp zc (pauliXOp a φ))) := by
              congr 1; ext x; simp only [pauliZOp]; ring
          _ = @inner ℂ _ _ φ (pauliZOp b ((-1 : ℂ) • pauliXOp a (pauliZOp zc φ))) := by
              rw [pauliZOp_pauliXOp]; simp [zSign, hdot]
          _ = -@inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) := by
              rw [hφ.2 E, show pauliZOp b ((-1 : ℂ) • pauliXOp a φ) =
                (-1 : ℂ) • pauliZOp b (pauliXOp a φ) from by ext x; simp [pauliZOp],
                inner_smul_right]; ring
      exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left
        (by norm_num)
    · push Not at h1
      obtain ⟨i, j, g, hijg⟩ := hex1 _ (fun heq => hcond ⟨h1, heq⟩)
      set E := Matrix.single i j (MonoidAlgebra.single g (1 : ZMod 2))
      set xc := chainToBits idx (lpDel2 H1 H2 E)
      have hdot : dotProduct b xc = 1 := by
        rw [dotProduct_comm, ← chainToBits_bitsToChain idx b, dotProduct_chainToBits, lpDel2,
          matDot_mul_right, hml,
          show matDot E ((bitsToChain idx b).1 * H2ᴴ) + matDot E (H1ᴴ * (bitsToChain idx b).2) =
            matDot E (lpCobdry2 H1 H2 (bitsToChain idx b)) by
            simp [matDot, lpCobdry2, Matrix.mul_add, Matrix.trace_add], matDot_single, hijg]
      have hneg : @inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) =
          -@inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) :=
        calc @inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ))
            = @inner ℂ _ _ (pauliXOp xc φ) (pauliZOp b (pauliXOp a φ)) := by rw [hφ.1 E]
          _ = @inner ℂ _ _ φ (pauliXOp xc (pauliZOp b (pauliXOp a φ))) := hXadj xc _ _
          _ = @inner ℂ _ _ φ ((-1 : ℂ) • pauliZOp b (pauliXOp a (pauliXOp xc φ))) := by
              congr 1; ext x
              have hz := congrArg (fun s : QState N => s.ofLp x)
                (pauliZOp_pauliXOp b xc (pauliXOp a φ))
              simp only [pauliZOp, pauliXOp, PiLp.smul_apply, smul_eq_mul, zSign, hdot,
                show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at hz ⊢
              rw [show x + a + xc = x + xc + a by ext q; simp [add_right_comm]]
              linear_combination hz
          _ = -@inner ℂ _ _ φ (pauliZOp b (pauliXOp a φ)) := by
              rw [hφ.1 E, inner_smul_right]; ring
      exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left
        (by norm_num)

/-- **Proposition II.6 (Causal Light-Cone Depth Lower Bound)**:
    Every zero-workspace two-qubit unitary circuit `V` encoding `LP_G(H₁, H₂)` satisfies
    `min(d_X, d_Z) ≤ 2^{V.length}` and `log₂ min(d_X, d_Z) ≤ V.length`. -/
abbrev DepthLowerBoundStmt : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    {m1 n1 m2 n2 N K dX dZ : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2)
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (loc : Fin K ↪ Fin N) (V : TwoQubitCircuit N),
    1 ≤ K → 1 ≤ dX → 1 ≤ dZ →
    HasXDistance H1 H2 dX → HasZDistance H1 H2 dZ →
    IsZeroWorkspaceEncoder H1 H2 idx loc V →
    min dX dZ ≤ 2 ^ V.length ∧ Real.logb 2 (min dX dZ : ℝ) ≤ (V.length : ℝ)

theorem light_cone_depth_lower_bound : DepthLowerBoundStmt := by
  intro G _ _ _ m1 n1 m2 n2 N K dX dZ H1 H2 idx loc V hK hdX hdZ hX hZ hEnc
  set q0 : Fin N := loc ⟨0, hK⟩
  set A : Finset (Fin N) := lightCone V {q0}
  have hA_card : A.card ≤ 2 ^ V.length := by simpa [A] using lightCone_card_le V {q0}
  have hpow : min dX dZ ≤ 2 ^ V.length := by
    by_contra hlt; push Not at hlt
    have hAdX : A.card < dX := lt_of_le_of_lt hA_card (lt_of_lt_of_le hlt (min_le_left dX dZ))
    have hAdZ : A.card < dZ := lt_of_le_of_lt hA_card (lt_of_lt_of_le hlt (min_le_right dX dZ))
    have hZ0 : InSpan {q0} (pauliZOp (Pi.single q0 1)) := by
      have heq : pauliZOp (Pi.single q0 1) = fun ψ => pauliZOp (Pi.single q0 1) (pauliXOp 0 ψ) :=
        funext fun ψ => by congr 1; ext x; simp [pauliXOp]
      rw [heq]; exact .pauli (fun _ _ => rfl) fun r hr =>
        Pi.single_eq_of_ne (Finset.notMem_singleton.mp hr) 1
    have hspan := circuit_conj_inSpan V {q0} _ hZ0
    let mk (z : Fin K → ZMod 2) : QState K := WithLp.toLp 2 fun w => if w = z then 1 else 0
    have hnorm : ∀ z, @inner ℂ _ _ (applyCircuit V (padZero loc (mk z)))
        (applyCircuit V (padZero loc (mk z))) = 1 := fun z => by
      rw [hEnc.2.2, PiLp.inner_apply, Finset.sum_eq_single z (fun _ _ hw => by simp [mk, hw])
        (fun hm => (hm (Finset.mem_univ _)).elim)]; simp [mk]
    have hexp : ∀ z, @inner ℂ _ _ (applyCircuit V (padZero loc (mk z)))
        (applyCircuit V (pauliZOp (Pi.single q0 1)
          (applyCircuit (circuitAdj V) (applyCircuit V (padZero loc (mk z)))))) =
        zSign (z ⟨0, hK⟩) := fun z => by
      rw [applyCircuit_adj_left, applyCircuit_isometry]
      have heig : pauliZOp (Pi.single q0 1) (padZero loc (mk z)) =
          zSign (z ⟨0, hK⟩) • padZero loc (mk z) := by
        ext x; simp only [pauliZOp, padZero, mk, PiLp.smul_apply, smul_eq_mul, dot_single, one_mul]
        by_cases hanc : ∀ q, (∀ k, loc k ≠ q) → x q = 0
        · by_cases hz : x ∘ loc = z
          · have hq0 : x q0 = z ⟨0, hK⟩ := by
              simpa [Function.comp_apply, q0] using congrFun hz ⟨0, hK⟩
            change zSign (x q0) * (if _ then _ else _) = zSign (z ⟨0, hK⟩) * (if _ then _ else _)
            simp [hz, hq0]
          · simp [hz]
        · simp [hanc]
      rw [heig, inner_smul_right, padZero_inner, ← hEnc.2.2, hnorm z, mul_one]
    have hsame : ∀ {T}, InSpan A T →
        @inner ℂ _ _ (applyCircuit V (padZero loc (mk 0)))
            (T (applyCircuit V (padZero loc (mk 0)))) =
          @inner ℂ _ _ (applyCircuit V (padZero loc (mk (Pi.single ⟨0, hK⟩ 1))))
            (T (applyCircuit V (padZero loc (mk (Pi.single ⟨0, hK⟩ 1))))) := by
      intro T hT; induction hT with
      | pauli ha hb =>
        rw [pauli_expectation_in_codespace H1 H2 idx ha hb hAdX hAdZ hX hZ (hEnc.1 _) (hnorm _),
            pauli_expectation_in_codespace H1 H2 idx ha hb hAdX hAdZ hX hZ (hEnc.1 _) (hnorm _)]
      | smul _ _ ih => simp only [inner_smul_right, ih]
      | add _ _ ih1 ih2 => simp only [inner_add_right, ih1, ih2]
    have heq := hsame hspan; rw [hexp, hexp] at heq
    simp only [Pi.zero_apply, Pi.single_eq_same, zSign, ↓reduceIte,
      show (1 : ZMod 2) ≠ 0 by decide] at heq
    norm_num at heq
  refine ⟨hpow, ?_⟩
  have hmin_pos : (0 : ℝ) < (min dX dZ : ℝ) := by exact_mod_cast (by omega : 0 < min dX dZ)
  calc Real.logb 2 (min dX dZ : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ V.length) :=
        Real.logb_le_logb_of_le (by norm_num) hmin_pos (by exact_mod_cast hpow)
    _ = (V.length : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

end
end FastQLDPC
end
