module

public import FastQLDPC.Spec
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.Algebra.ChainDuality
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Pauli Conjugation, Hadamard Algebra, and Ancilla Projection (`Encoder.PauliEncoder`)

Provides circuit right-inverse `applyCircuit_adj_right`, `pauliXOp`/`pauliZOp` homomorphism
and linear-map conjugation lemmas, `hadU` Pauli conjugations, `List.foldl` conjugation helpers,
`RMat` generator closure, and the ancilla-`Z` surjectivity projection `eq_padZero_of_ancilla_Z`.
-/

@[expose] public section

namespace FastQLDPC

open Matrix
open scoped Classical

noncomputable section

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Right inverse cancellation for `applyCircuit`. -/
lemma applyCircuit_adj_right {N : ℕ} (C : TwoQubitCircuit N) (ψ : QState N) :
    applyCircuit C (applyCircuit (circuitAdj C) ψ) = ψ := by
  have hg : ∀ g : LocalGate N, g.adj.adj = g := fun g => by cases g <;> simp [LocalGate.adj]
  have hL : ∀ L : GateLayer N, L.adj.adj = L := fun L => by
    cases L; simp [GateLayer.adj, List.map_reverse, List.map_map, Function.comp_def, hg]
  have hC : circuitAdj (circuitAdj C) = C := by
    simp [circuitAdj, List.map_reverse, List.map_map, Function.comp_def, hL]
  simpa [hC] using applyCircuit_adj_left (circuitAdj C) ψ

/-- Commute an endomorphism `T` across `List.foldl` when it commutes with every element. -/
lemma foldl_comm {α β : Type*} (f : β → α → β) (T : β → β) :
    ∀ (l : List α), (∀ a ∈ l, ∀ x, f (T x) a = T (f x a)) → ∀ x, l.foldl f (T x) = T (l.foldl f x)
  | [], _, _ => rfl
  | a :: t, h, x => by
    rw [List.foldl_cons, h a List.mem_cons_self, List.foldl_cons]
    exact foldl_comm f T t (fun b hb => h b (List.mem_cons_of_mem a hb)) _

/-- Conjugate `T1` to `T2` across a duplicate-free `List.foldl` at its unique member `p`. -/
lemma foldl_conj_mem {α β : Type*} (f : β → α → β) (T1 T2 : β → β) (p : α) :
    ∀ (l : List α), l.Nodup → p ∈ l → (∀ x, f (T1 x) p = T2 (f x p)) →
      (∀ a ∈ l, a ≠ p → ∀ x, f (T1 x) a = T1 (f x a)) →
      (∀ a ∈ l, a ≠ p → ∀ x, f (T2 x) a = T2 (f x a)) →
      ∀ x, l.foldl f (T1 x) = T2 (l.foldl f x)
  | [], _, hm, _, _, _, _ => (List.not_mem_nil hm).elim
  | a :: t, hnd, hm, hp, h1, h2, x => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, List.foldl_cons]; by_cases hap : a = p
    · subst hap; rw [hp x]
      exact foldl_comm f T2 t (fun b hb => h2 b (List.mem_cons_of_mem a hb) fun h => ha (h ▸ hb)) _
    · rw [h1 a List.mem_cons_self hap x]
      exact foldl_conj_mem f T1 T2 p t ht ((List.mem_cons.mp hm).resolve_left (Ne.symm hap)) hp
        (fun b hb => h1 b (List.mem_cons_of_mem a hb))
        (fun b hb => h2 b (List.mem_cons_of_mem a hb)) _

/-- `pauliXOp 0` is the identity. -/
lemma pauliXOp_zero {N : ℕ} (ψ : QState N) : pauliXOp 0 ψ = ψ := by ext x; simp [pauliXOp]

/-- `pauliXOp` is a group homomorphism from `(Fin N → ZMod 2, +)`. -/
lemma pauliXOp_add {N : ℕ} (a b : Fin N → ZMod 2) (ψ : QState N) :
    pauliXOp (a + b) ψ = pauliXOp a (pauliXOp b ψ) := by
  ext x; simp [pauliXOp, add_assoc]

/-- `pauliZOp 0` is the identity. -/
lemma pauliZOp_zero {N : ℕ} (ψ : QState N) : pauliZOp 0 ψ = ψ := by ext x; simp [pauliZOp]

/-- `pauliZOp` is a group homomorphism from `(Fin N → ZMod 2, +)`. -/
lemma pauliZOp_add {N : ℕ} (a b : Fin N → ZMod 2) (ψ : QState N) :
    pauliZOp (a + b) ψ = pauliZOp a (pauliZOp b ψ) := by
  ext x; simp only [pauliZOp, WithLp.ofLp_toLp, add_dotProduct]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one (dotProduct a x) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (dotProduct b x) with hv | hv <;> simp [hu, hv, h11, h10]

/-- `dotProduct` with `Pi.single q 1` evaluates `x q`. -/
@[simp] lemma dotProduct_single_one {N : ℕ} (q : Fin N) (x : Fin N → ZMod 2) :
    dotProduct (Pi.single q (1 : ZMod 2)) x = x q := by
  unfold dotProduct; rw [Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp)]; simp

/-- Conjugation of `pauliXOp` across a `ZMod 2`-linear computational-basis permutation. -/
lemma pauliXOp_conj_of_linear {N : ℕ} (U : QState N → QState N)
    (L_fwd L_inv : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (hU : ∀ φ x, U φ x = φ (L_inv x)) (hadd : ∀ x y, L_inv (x + y) = L_inv x + L_inv y)
    (hinv : ∀ a, L_inv (L_fwd a) = a) (a : Fin N → ZMod 2) (φ : QState N) :
    U (pauliXOp a φ) = pauliXOp (L_fwd a) (U φ) := by
  ext x; rw [hU]; simp only [pauliXOp, WithLp.ofLp_toLp]; rw [hU, hadd, hinv]

/-- Conjugation of `pauliZOp` across a `ZMod 2`-linear computational-basis permutation. -/
lemma pauliZOp_conj_of_linear {N : ℕ} (U : QState N → QState N)
    (L_inv L_adj : (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (hU : ∀ φ x, U φ x = φ (L_inv x))
    (hadj : ∀ b x, dotProduct (L_adj b) x = dotProduct b (L_inv x))
    (b : Fin N → ZMod 2) (φ : QState N) :
    U (pauliZOp b φ) = pauliZOp (L_adj b) (U φ) := by
  ext x; rw [hU]; simp only [pauliZOp, WithLp.ofLp_toLp]; rw [hU, hadj]

/-- Computational-basis formula for a single Hadamard gate `hadU`. -/
lemma applyLocalGate_had_apply {N : ℕ} (q : Fin N) (ψ : QState N) (x : Fin N → ZMod 2) :
    applyLocalGate (.single q hadU) ψ x =
      (Real.sqrt 2 : ℂ)⁻¹ * ψ (Function.update x q 0) +
      (Real.sqrt 2 : ℂ)⁻¹ * (if x q = 1 then -1 else 1) * ψ (Function.update x q 1) := by
  rw [applyLocalGate_single_apply]
  change ∑ b : Fin 2, hadU.1 (x q) b * ψ (Function.update x q b) = _
  rw [Fin.sum_univ_two]; simp only [hadU, hadMat]
  change ((Real.sqrt 2 : ℂ)⁻¹ * (if x q * 0 = 1 then -1 else 1)) * ψ (Function.update x q 0) +
    ((Real.sqrt 2 : ℂ)⁻¹ * (if x q * 1 = 1 then -1 else 1)) * ψ (Function.update x q 1) = _
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [h01]

/-- Hadamard on `q` conjugates `Z_q` to `X_q`. -/
lemma applyLocalGate_had_pauliZ_same {N : ℕ} (q : Fin N) (ψ : QState N) :
    applyLocalGate (.single q hadU) (pauliZOp (Pi.single q 1) ψ) =
      pauliXOp (Pi.single q 1) (applyLocalGate (.single q hadU) ψ) := by
  ext x; simp only [pauliXOp, WithLp.ofLp_toLp, applyLocalGate_had_apply, pauliZOp,
    dotProduct_single_one, Function.update_self]
  have hupd : ∀ b : ZMod 2, Function.update (x + Pi.single q 1) q b = Function.update x q b :=
    fun b => funext fun r => by
      by_cases hr : r = q
      · subst hr; simp
      · simp [hr]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [hupd 0, hupd 1]; simp only [Pi.add_apply, Pi.single_eq_same]
  rcases zmod2_eq_zero_or_one (x q) with hv | hv <;> simp [hv, h11, h10, h01]

/-- Hadamard on `q` commutes with `Z_{q'}` for `q ≠ q'`. -/
lemma applyLocalGate_had_pauliZ_ne {N : ℕ} {q q' : Fin N} (hne : q ≠ q') (ψ : QState N) :
    applyLocalGate (.single q hadU) (pauliZOp (Pi.single q' 1) ψ) =
      pauliZOp (Pi.single q' 1) (applyLocalGate (.single q hadU) ψ) := by
  ext x; simp only [pauliZOp, WithLp.ofLp_toLp, applyLocalGate_had_apply, dotProduct_single_one,
    Function.update_of_ne hne.symm]; ring

/-- Hadamard on `q` commutes with `X_{q'}` for `q ≠ q'`. -/
lemma applyLocalGate_had_pauliX_ne {N : ℕ} {q q' : Fin N} (hne : q ≠ q') (ψ : QState N) :
    applyLocalGate (.single q hadU) (pauliXOp (Pi.single q' 1) ψ) =
      pauliXOp (Pi.single q' 1) (applyLocalGate (.single q hadU) ψ) := by
  ext x; simp only [pauliXOp, WithLp.ofLp_toLp, applyLocalGate_had_apply, Pi.add_apply,
    Pi.single_eq_of_ne hne, add_zero]
  have hcomm : ∀ b : ZMod 2, Function.update x q b + Pi.single q' 1 =
      Function.update (x + Pi.single q' 1) q b := fun b => funext fun r => by
    by_cases hr : r = q
    · subst hr; simp [hne]
    · simp [hr]
  rw [hcomm 0, hcomm 1]

/-- Any additive `F : RMat G r c → (Fin N → ZMod 2)` stabilizes `ψ` on all `M` if it does on
    every basis matrix `Matrix.single i j (MonoidAlgebra.single g 1)`. -/
lemma pauliOp_rmat_closure {G : Type*} [Fintype G] {r c N : ℕ}
    (op : (Fin N → ZMod 2) → QState N → QState N)
    (h0 : ∀ ψ, op 0 ψ = ψ) (hadd : ∀ a b ψ, op (a + b) ψ = op a (op b ψ))
    (F : RMat G r c → (Fin N → ZMod 2)) (hF0 : F 0 = 0) (hFadd : ∀ A B, F (A + B) = F A + F B)
    (ψ : QState N) (hgen : ∀ i j g, op (F (Matrix.single i j (MonoidAlgebra.single g 1))) ψ = ψ)
    (M : RMat G r c) : op (F M) ψ = ψ := by
  let sumB (S : Finset (Fin r × Fin c × G)) : RMat G r c :=
    ∑ t ∈ S, Matrix.single t.1 t.2.1 (MonoidAlgebra.single t.2.2 1)
  have hM : M = sumB (Finset.univ.filter fun t : Fin r × Fin c × G =>
      (M t.1 t.2.1).coeff t.2.2 ≠ 0) := by
    ext i j g; simp only [sumB, Matrix.sum_apply, coeff_finset_sum]
    by_cases h : (M i j).coeff g = 0
    · rw [h, Finset.sum_eq_zero]; intro ⟨i', j', g'⟩ ht
      by_cases he : i' = i ∧ j' = j ∧ g' = g
      · rcases he with ⟨rfl, rfl, rfl⟩; simp [h] at ht
      · simp only [Matrix.single_apply]; split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩
          have hg : g ≠ g' := fun he' => he ⟨rfl, rfl, he'.symm⟩
          simp [MonoidAlgebra.coeff_single, hg]
        · simp
    · have hmem : (i, j, g) ∈ Finset.univ.filter
          (fun t : Fin r × Fin c × G => (M t.1 t.2.1).coeff t.2.2 ≠ 0) := by simp [h]
      rw [Finset.sum_eq_single (i, j, g) (fun ⟨i', j', g'⟩ _ hne => by
        simp only [Matrix.single_apply]; split_ifs with h1
        · rcases h1 with ⟨rfl, rfl⟩
          have hg : g' ≠ g := fun he => hne (by subst he; rfl)
          simp [MonoidAlgebra.coeff_single, hg.symm]
        · simp) (fun hm => (hm hmem).elim)]
      rcases zmod2_eq_zero_or_one ((M i j).coeff g) with hv | hv <;>
        simp_all [MonoidAlgebra.coeff_single]
  rw [hM]; induction (Finset.univ.filter fun t : Fin r × Fin c × G => (M t.1 t.2.1).coeff t.2.2 ≠ 0)
      using Finset.induction_on with
  | empty => simp [sumB, hF0, h0]
  | insert t s ht ih =>
    simp only [sumB, Finset.sum_insert ht, hFadd, hadd, ih, hgen t.1 t.2.1 t.2.2]

/-- Any state fixed by `+Z_q` for every non-logical ancilla `q ∉ range loc` lies in the image of
    `padZero loc`. -/
lemma eq_padZero_of_ancilla_Z {K N : ℕ} (loc : Fin K ↪ Fin N) (φ : QState N)
    (hZ : ∀ q, (∀ k, loc k ≠ q) → pauliZOp (Pi.single q 1) φ = φ) :
    ∃ ψ : QState K, padZero loc ψ = φ := by
  let embed : (Fin K → ZMod 2) → (Fin N → ZMod 2) := fun z q =>
    if h : ∃ k : Fin K, loc k = q then z h.choose else 0
  refine ⟨WithLp.toLp 2 fun z => φ (embed z), ?_⟩
  ext x; simp only [padZero, WithLp.ofLp_toLp]; split_ifs with hx
  · refine congrArg φ (funext fun q => ?_); simp only [embed]; split_ifs with hq
    · exact congrArg x hq.choose_spec
    · exact (hx q fun k hk => hq ⟨k, hk⟩).symm
  · push Not at hx; obtain ⟨q, hq, hxq⟩ := hx
    have heq := congrArg (fun s : QState N => s x) (hZ q hq)
    simp only [pauliZOp, WithLp.ofLp_toLp, dotProduct_single_one, hxq, ↓reduceIte, neg_mul,
      one_mul] at heq
    have h2 : (2 : ℂ) * φ x = 0 := by linear_combination -heq
    exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm

end

end FastQLDPC
end
