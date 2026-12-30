module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Shared Quantum Circuit & Unitary Gate Helpers (`Encoder.Quantum`)

Provides unitary gate adjoints, circuit reversibility, inner-product isometry,
`hadU`/`cnotU` elements of `Matrix.unitaryGroup`, and `padZero_inner` shared across
`Encoder.CliffordEncoder` and `LightCone.DepthLowerBound` (causal light-cone lower bound).
-/

@[expose] public section

namespace FastQLDPC

open Matrix

noncomputable section

section UnitaryGates

/-- Entrywise formula `(U⁻¹).1 a b = star (U.1 b a)` for any `U ∈ Matrix.unitaryGroup α ℂ`. -/
lemma unitary_inv_apply {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (a b : α) :
    (U⁻¹).1 a b = star (U.1 b a) := by
  have h1 : (U⁻¹).1 * U.1 = 1 := by simp
  have h2 : U.1 * U.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2)
  have heq : (U⁻¹).1 = U.1ᴴ := by
    calc (U⁻¹).1 = (U⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (U⁻¹).1 * (U.1 * U.1ᴴ) := by rw [h2]
      _ = ((U⁻¹).1 * U.1) * U.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * U.1ᴴ := by rw [h1]
      _ = U.1ᴴ := Matrix.one_mul _
  rw [heq, Matrix.conjTranspose_apply]

/-- `hadMat` is Hermitian (`hadMatᴴ = hadMat`). -/
lemma hadMat_conjTranspose : hadMatᴴ = hadMat := by
  ext a b
  simp only [Matrix.conjTranspose_apply, hadMat, Matrix.of_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, mul_comm b a]
  split_ifs <;> simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `hadMat` belongs to `Matrix.unitaryGroup (ZMod 2) ℂ`. -/
def hadU : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨hadMat, by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hmul : hadMat * hadMat = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      change ∑ x : Fin 2, hadMat a x * hadMat x b = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) a b
      rw [Fin.sum_univ_two]
      change hadMat a 0 * hadMat 0 b + hadMat a 1 * hadMat 1 b = _
      simp only [hadMat, Matrix.of_apply, Matrix.one_apply, mul_zero, zero_mul, mul_one, one_mul,
        h01, ↓reduceIte]
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        simp only [h01, h01.symm, ↓reduceIte] <;> ring_nf <;> simp [hsq]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadMat_conjTranspose]
    exact hmul⟩

/-- `cnotMat` is Hermitian (`cnotMatᴴ = cnotMat`). -/
lemma cnotMat_conjTranspose : cnotMatᴴ = cnotMat := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.conjTranspose_apply, cnotMat, Matrix.of_apply]
  have hiff : (a1 = b1 ∧ a2 = b1 + b2) ↔ (b1 = a1 ∧ b2 = a1 + a2) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
  simp only [hiff]
  split_ifs <;> simp

/-- `cnotMat` belongs to `Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ`. -/
def cnotU : Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
  ⟨cnotMat, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cnotMat_conjTranspose]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (a1, a1 + a2)]
    · simp only [cnotMat, Matrix.of_apply, Matrix.one_apply, true_and, ↓reduceIte, one_mul]
      have hiff : (b1 = a1 ∧ b2 = a1 + (a1 + a2)) ↔ (a1, a2) = (b1, b2) := by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, Prod.mk.injEq]
        tauto
      simp only [hiff]
    · intro p _ hp
      have hnot : ¬ (p.1 = a1 ∧ p.2 = a1 + a2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      simp [cnotMat, hnot]
    · intro hm; exact (hm (Finset.mem_univ _)).elim⟩

/-- Adjoint of a local unitary gate via group inversion in `Matrix.unitaryGroup`. -/
def LocalGate.adj {N : ℕ} : LocalGate N → LocalGate N
  | .single q U => .single q U⁻¹
  | .two q1 q2 hne U => .two q1 q2 hne U⁻¹

@[simp] lemma LocalGate.support_adj {N : ℕ} (g : LocalGate N) : g.adj.support = g.support := by
  cases g <;> rfl

/-- Adjoint of a parallel gate layer (reversed gate list with adjoint gates). -/
def GateLayer.adj {N : ℕ} (L : GateLayer N) : GateLayer N where
  gates := L.gates.reverse.map LocalGate.adj
  disjoint := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact L.disjoint.imp fun h => by simpa using h.symm

/-- Adjoint of a two-qubit unitary circuit. -/
def circuitAdj {N : ℕ} (C : TwoQubitCircuit N) : TwoQubitCircuit N :=
  C.reverse.map GateLayer.adj

/-- Pointwise evaluation of a single-qubit `LocalGate`. -/
lemma applyLocalGate_single_apply {N : ℕ} (q : Fin N) (U : Matrix.unitaryGroup (ZMod 2) ℂ)
    (ψ : QState N) (x : Fin N → ZMod 2) :
    applyLocalGate (.single q U) ψ x =
      ∑ b : ZMod 2, U.1 (x q) b * ψ (Function.update x q b) := rfl

/-- Pointwise evaluation of a two-qubit `LocalGate`. -/
lemma applyLocalGate_two_apply {N : ℕ} (q1 q2 : Fin N) (hne : q1 ≠ q2)
    (U : Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ) (ψ : QState N) (x : Fin N → ZMod 2) :
    applyLocalGate (.two q1 q2 hne U) ψ x =
      ∑ p : ZMod 2 × ZMod 2,
        U.1 (x q1, x q2) p * ψ (Function.update (Function.update x q1 p.1) q2 p.2) := rfl

/-- Action of `cnotU` simplifies to computational-basis CNOT `(x c, x t) ↦ (x c, x c + x t)`. -/
lemma applyLocalGate_cnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) (ψ : QState N)
    (x : Fin N → ZMod 2) :
    applyLocalGate (.two c t hne cnotU) ψ x = ψ (Function.update x t (x c + x t)) := by
  rw [applyLocalGate_two_apply, Finset.sum_eq_single (x c, x c + x t)]
  · simp [cnotU, cnotMat]
  · intro p _ hp
    have hnot : ¬ (p.1 = x c ∧ p.2 = x c + x t) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
    simp [cnotU, cnotMat, hnot]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left inverse cancellation for `applyLocalGate`. -/
lemma applyLocalGate_adj_left {N : ℕ} (g : LocalGate N) (ψ : QState N) :
    applyLocalGate g.adj (applyLocalGate g ψ) = ψ := by
  ext x
  cases g with
  | single q U =>
    simp only [LocalGate.adj, applyLocalGate_single_apply]
    simp_rw [Function.update_self, Function.update_idem, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hU : (U⁻¹).1 * U.1 = 1 := by simp
    calc ∑ c : ZMod 2, ∑ b : ZMod 2, (U⁻¹).1 (x q) b * (U.1 b c * ψ (Function.update x q c))
        = ∑ c : ZMod 2, ((∑ b : ZMod 2, (U⁻¹).1 (x q) b * U.1 b c) * ψ (Function.update x q c)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c : ZMod 2, ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) (x q) c * ψ (Function.update x q c)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Matrix.mul_apply, hU]
      _ = ψ (Function.update x q (x q)) := by simp [Matrix.one_apply]
      _ = ψ x := by simp
  | two q1 q2 hne U =>
    simp only [LocalGate.adj, applyLocalGate_two_apply]
    have hupd : ∀ (p r : ZMod 2 × ZMod 2),
        Function.update (Function.update (Function.update (Function.update x q1 p.1) q2 p.2) q1 r.1) q2 r.2 =
        Function.update (Function.update x q1 r.1) q2 r.2 := by
      intro p r; ext k
      by_cases hk2 : k = q2
      · subst hk2; simp
      · by_cases hk1 : k = q1
        · subst hk1; simp [hk2]
        · simp [hk1, hk2]
    have hq1 : ∀ p : ZMod 2 × ZMod 2,
        Function.update (Function.update x q1 p.1) q2 p.2 q1 = p.1 := fun p => by simp [hne]
    have hq2 : ∀ p : ZMod 2 × ZMod 2,
        Function.update (Function.update x q1 p.1) q2 p.2 q2 = p.2 := fun p => by simp
    simp_rw [hq1, hq2, hupd, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hU : (U⁻¹).1 * U.1 = 1 := by simp
    calc ∑ r : ZMod 2 × ZMod 2, ∑ p : ZMod 2 × ZMod 2,
          (U⁻¹).1 (x q1, x q2) p * (U.1 p r * ψ (Function.update (Function.update x q1 r.1) q2 r.2))
        = ∑ r : ZMod 2 × ZMod 2,
            ((∑ p : ZMod 2 × ZMod 2, (U⁻¹).1 (x q1, x q2) p * U.1 p r) *
              ψ (Function.update (Function.update x q1 r.1) q2 r.2)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ r : ZMod 2 × ZMod 2,
            ((1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (x q1, x q2) r *
              ψ (Function.update (Function.update x q1 r.1) q2 r.2)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Matrix.mul_apply, hU]
      _ = ψ (Function.update (Function.update x q1 (x q1)) q2 (x q2)) := by
            simp [Matrix.one_apply]
      _ = ψ x := by simp

/-- Right inverse cancellation for `applyLocalGate`. -/
lemma applyLocalGate_adj_right {N : ℕ} (g : LocalGate N) (ψ : QState N) :
    applyLocalGate g (applyLocalGate g.adj ψ) = ψ := by
  have h := applyLocalGate_adj_left g.adj ψ
  have hinv : g.adj.adj = g := by cases g <;> simp [LocalGate.adj]
  simpa [hinv] using h

/-- Adjoint identity for `applyLocalGate` with respect to `EuclideanSpace ℂ` inner product. -/
lemma applyLocalGate_inner {N : ℕ} (g : LocalGate N) (φ ψ : QState N) :
    @inner ℂ _ _ (applyLocalGate g φ) ψ = @inner ℂ _ _ φ (applyLocalGate g.adj ψ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  cases g with
  | single q U =>
    simp only [LocalGate.adj, applyLocalGate_single_apply, RCLike.inner_apply, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    let e : (Fin N → ZMod 2) × ZMod 2 ≃ (Fin N → ZMod 2) × ZMod 2 :=
      { toFun := fun p => (Function.update p.1 q p.2, p.1 q)
        invFun := fun p => (Function.update p.1 q p.2, p.1 q)
        left_inv := fun ⟨x, b⟩ => by ext k <;> simp
        right_inv := fun ⟨x, b⟩ => by ext k <;> simp }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨x, b⟩ _ => ?_
    simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_idem, Function.update_eq_self]
    rw [← Complex.star_def, ← unitary_inv_apply]
    ring
  | two q1 q2 hne U =>
    simp only [LocalGate.adj, applyLocalGate_two_apply, RCLike.inner_apply, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
    let swap : (Fin N → ZMod 2) × (ZMod 2 × ZMod 2) → (Fin N → ZMod 2) × (ZMod 2 × ZMod 2) :=
      fun p => (Function.update (Function.update p.1 q1 p.2.1) q2 p.2.2, (p.1 q1, p.1 q2))
    have hinv : Function.Involutive swap := by
      intro ⟨x, a, b⟩
      dsimp only [swap]
      refine Prod.ext ?_ (Prod.ext (by simp [hne]) (by simp))
      ext k
      by_cases hk2 : k = q2
      · subst hk2; simp
      · by_cases hk1 : k = q1
        · subst hk1; simp [hk2]
        · simp [hk1, hk2]
    let e : (Fin N → ZMod 2) × (ZMod 2 × ZMod 2) ≃ (Fin N → ZMod 2) × (ZMod 2 × ZMod 2) :=
      ⟨swap, swap, hinv, hinv⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨x, a, b⟩ _ => ?_
    have h1 : (swap (x, (a, b))).1 q1 = a := by simp [swap, hne]
    have h2 : (swap (x, (a, b))).1 q2 = b := by simp [swap]
    have h3 : Function.update (Function.update (swap (x, (a, b))).1 q1 (x q1)) q2 (x q2) = x := by
      ext k
      by_cases hk2 : k = q2
      · subst hk2; simp [swap]
      · by_cases hk1 : k = q1
        · subst hk1; simp [swap, hk2]
        · simp [swap, hk1, hk2]
    change ψ (swap (x, (a, b))).1 *
        ((starRingEnd ℂ) (U.1 ((swap (x, (a, b))).1 q1, (swap (x, (a, b))).1 q2) (x q1, x q2)) *
          (starRingEnd ℂ) (φ (Function.update (Function.update (swap (x, (a, b))).1 q1 (x q1)) q2 (x q2)))) =
      (U⁻¹).1 (x q1, x q2) (a, b) * ψ (Function.update (Function.update x q1 a) q2 b) *
        (starRingEnd ℂ) (φ x)
    rw [h1, h2, h3, ← Complex.star_def, ← unitary_inv_apply]
    dsimp only [swap]
    ring

/-- Circuit concatenation acts sequentially via `List.foldl_append`. -/
lemma applyCircuit_append {N : ℕ} (C1 C2 : TwoQubitCircuit N) (ψ : QState N) :
    applyCircuit (C1 ++ C2) ψ = applyCircuit C2 (applyCircuit C1 ψ) := by
  simp [applyCircuit, List.foldl_append]

private lemma applyCircuit_cons {N : ℕ} (L : GateLayer N) (C : TwoQubitCircuit N) (ψ : QState N) :
    applyCircuit (L :: C) ψ = applyCircuit C (L.gates.foldl (fun s g => applyLocalGate g s) ψ) := rfl

private lemma circuitAdj_cons {N : ℕ} (L : GateLayer N) (C : TwoQubitCircuit N) :
    circuitAdj (L :: C) = circuitAdj C ++ [L.adj] := by
  simp [circuitAdj]

private lemma foldl_gates_inner {N : ℕ} (gs : List (LocalGate N)) (φ ψ : QState N) :
    @inner ℂ _ _ (gs.foldl (fun s g => applyLocalGate g s) φ) ψ =
      @inner ℂ _ _ φ ((gs.reverse.map LocalGate.adj).foldl (fun s g => applyLocalGate g s) ψ) := by
  induction gs generalizing φ ψ with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_nil]
    rw [ih, applyLocalGate_inner]

private lemma foldl_gates_adj_left {N : ℕ} (gs : List (LocalGate N)) (ψ : QState N) :
    (gs.reverse.map LocalGate.adj).foldl (fun s g => applyLocalGate g s)
      (gs.foldl (fun s g => applyLocalGate g s) ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_nil]
    rw [ih, applyLocalGate_adj_left]

/-- Adjoint identity for `applyCircuit`. -/
lemma applyCircuit_inner {N : ℕ} (C : TwoQubitCircuit N) (φ ψ : QState N) :
    @inner ℂ _ _ (applyCircuit C φ) ψ = @inner ℂ _ _ φ (applyCircuit (circuitAdj C) ψ) := by
  induction C generalizing φ ψ with
  | nil => simp [applyCircuit, circuitAdj]
  | cons L C ih =>
    rw [applyCircuit_cons, circuitAdj_cons, applyCircuit_append, ih, foldl_gates_inner]
    rfl

/-- Left inverse cancellation for `applyCircuit`. -/
lemma applyCircuit_adj_left {N : ℕ} (C : TwoQubitCircuit N) (ψ : QState N) :
    applyCircuit (circuitAdj C) (applyCircuit C ψ) = ψ := by
  induction C generalizing ψ with
  | nil => simp [applyCircuit, circuitAdj]
  | cons L C ih =>
    rw [applyCircuit_cons, circuitAdj_cons, applyCircuit_append, ih]
    exact foldl_gates_adj_left L.gates ψ

/-- Every two-qubit unitary circuit is an exact isometry on `QState N`. -/
lemma applyCircuit_isometry {N : ℕ} (C : TwoQubitCircuit N) (φ ψ : QState N) :
    @inner ℂ _ _ (applyCircuit C φ) (applyCircuit C ψ) = @inner ℂ _ _ φ ψ := by
  rw [applyCircuit_inner, applyCircuit_adj_left]

/-- Zero-padding `padZero loc` is an exact isometry from `QState K` to `QState N`. -/
lemma padZero_inner {K N : ℕ} (loc : Fin K ↪ Fin N) (ψ₁ ψ₂ : QState K) :
    @inner ℂ _ _ (padZero loc ψ₁) (padZero loc ψ₂) = @inner ℂ _ _ ψ₁ ψ₂ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let embed : (Fin K → ZMod 2) → (Fin N → ZMod 2) := fun z q =>
    if h : ∃ k : Fin K, loc k = q then z h.choose else 0
  have hembed_comp : ∀ z, embed z ∘ loc = z := by
    intro z; ext k
    simp only [Function.comp_apply, embed]
    split_ifs with h
    · exact congrArg z (loc.injective h.choose_spec)
    · exact (h ⟨k, rfl⟩).elim
  have hembed_zero : ∀ z q, (∀ k, loc k ≠ q) → embed z q = 0 := by
    intro z q hq
    have hnot : ¬ ∃ k : Fin K, loc k = q := fun ⟨k, hk⟩ => hq k hk
    simp [embed, hnot]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fin N → ZMod 2 => ∀ q, (∀ k, loc k ≠ q) → x q = 0)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin N → ZMod 2 => ¬ ∀ q, (∀ k, loc k ≠ q) → x q = 0),
      @inner ℂ _ _ (padZero loc ψ₁ x) (padZero loc ψ₂ x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hnot := (Finset.mem_filter.mp hx).2
    simp [padZero, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun x _ => x ∘ loc) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x hx y hy hxy
    have hx0 := (Finset.mem_filter.mp hx).2
    have hy0 := (Finset.mem_filter.mp hy).2
    ext q
    by_cases hq : ∃ k : Fin K, loc k = q
    · obtain ⟨k, rfl⟩ := hq; exact congrFun hxy k
    · have hq' : ∀ k, loc k ≠ q := fun k hk => hq ⟨k, hk⟩
      rw [hx0 q hq', hy0 q hq']
  · intro z _
    refine ⟨embed z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hembed_zero z⟩, hembed_comp z⟩
  · intro x hx
    have hx0 := (Finset.mem_filter.mp hx).2
    simp only [padZero]
    split_ifs; tauto

end UnitaryGates

end

end FastQLDPC
end
