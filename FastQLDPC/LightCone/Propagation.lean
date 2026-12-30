module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum

set_option autoImplicit false

/-!
# Causal Light-Cone and Inductive Heisenberg Pauli-Span (`LightCone.Propagation`)

Defines `lightCone C S` (`|lightCone C S| ≤ 2 ^ C.length * |S|`) and the inductive Pauli span
`InSpan A T`, proving Heisenberg propagation `InSpan S T → InSpan (lightCone C S) (C ∘ T ∘ C†)`.
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod2_eq (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Complex sign character `(-1)^u` on `ZMod 2`. -/
def zSign (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

/-- Multiplicativity of `zSign` under addition in `ZMod 2`. -/
lemma zSign_add (u v : ZMod 2) : zSign (u + v) = zSign u * zSign v := by
  rcases zmod2_eq u with rfl | rfl <;> rcases zmod2_eq v with rfl | rfl <;>
    simp [zSign, CharTwo.add_self_eq_zero]

/-- Dot product against a single-coordinate vector `Pi.single q u`. -/
lemma dot_single {N : ℕ} (q : Fin N) (u : ZMod 2) (x : Fin N → ZMod 2) :
    dotProduct (Pi.single q u) x = u * x q := by
  rw [dotProduct, Finset.sum_eq_single q (fun _ _ h => by simp [Pi.single_eq_of_ne h])
    (fun h => (h (Finset.mem_univ _)).elim)]; simp

private lemma qstate_sum_apply {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → QState N)
    (x : Fin N → ZMod 2) : (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s _ ih => simp [Finset.sum_cons, ih]

/-- Support of the unique gate in `L` acting on qubit `q`, or `{q}` if `q` is idle. -/
def gatePartner {N : ℕ} (L : GateLayer N) (q : Fin N) : Finset (Fin N) :=
  match L.gates.find? (fun g => decide (q ∈ g.support)) with
  | some g => g.support
  | none => {q}

/-- Forward causal light-cone of qubit subset `S` through two-qubit circuit `C`. -/
def lightCone {N : ℕ} (C : TwoQubitCircuit N) (S : Finset (Fin N)) : Finset (Fin N) :=
  C.foldl (fun A L => A.biUnion (gatePartner L)) S

private lemma pairwise_disjoint_ne {N : ℕ} {gs : List (LocalGate N)}
    (hp : gs.Pairwise fun g1 g2 => Disjoint g1.support g2.support)
    {g1 g2 : LocalGate N} (h1 : g1 ∈ gs) (h2 : g2 ∈ gs) (hne : g1 ≠ g2) :
    Disjoint g1.support g2.support := by
  induction gs with
  | nil => cases h1
  | cons g gs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · exact hp.1 g2 h2'
    · exact (hp.1 g1 h1').symm
    · exact ih hp.2 h1' h2'

private lemma subset_biUnion_partner {N : ℕ} (L : GateLayer N) (S : Finset (Fin N)) :
    S ⊆ S.biUnion (gatePartner L) := fun q hq => Finset.mem_biUnion.mpr ⟨q, hq, by
  unfold gatePartner
  cases hf : L.gates.find? (fun g => decide (q ∈ g.support)) with
  | none => exact Finset.mem_singleton_self q
  | some g => simpa using List.find?_some hf⟩

private lemma gate_subset_or_disjoint {N : ℕ} (L : GateLayer N) (S : Finset (Fin N))
    {g : LocalGate N} (hg : g ∈ L.gates) :
    g.support ⊆ S.biUnion (gatePartner L) ∨ Disjoint g.support (S.biUnion (gatePartner L)) := by
  by_cases h : ∃ q ∈ S, q ∈ g.support
  · rcases h with ⟨q, hqS, hqg⟩; left
    have hpeq : gatePartner L q = g.support := by
      unfold gatePartner
      cases hf : L.gates.find? (fun g' => decide (q ∈ g'.support)) with
      | none => exact absurd (decide_eq_true hqg) (by simpa using List.find?_eq_none.mp hf g hg)
      | some g' =>
        have hq' : q ∈ g'.support := by simpa using List.find?_some hf
        have heq : g' = g := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwise_disjoint_ne L.disjoint (List.mem_of_find?_eq_some hf) hg hne) hq' hqg
        simp [heq]
    rw [← hpeq]; exact Finset.subset_biUnion_of_mem (gatePartner L) hqS
  · right; push Not at h
    refine Finset.disjoint_left.mpr fun r hrg hrU => ?_
    rcases Finset.mem_biUnion.mp hrU with ⟨q, hqS, hrp⟩
    unfold gatePartner at hrp
    cases hf : L.gates.find? (fun g' => decide (q ∈ g'.support)) with
    | none => rw [hf] at hrp; exact h q hqS (Finset.mem_singleton.mp hrp ▸ hrg)
    | some g' =>
      rw [hf] at hrp
      have hq' : q ∈ g'.support := by simpa using List.find?_some hf
      exact Finset.disjoint_left.mp (pairwise_disjoint_ne L.disjoint hg
        (List.mem_of_find?_eq_some hf) (fun heq => h q hqS (heq ▸ hq'))) hrg hrp

/-- Exponential light-cone growth bound `|lightCone C S| ≤ 2 ^ C.length * |S|`. -/
lemma lightCone_card_le {N : ℕ} (C : TwoQubitCircuit N) (S : Finset (Fin N)) :
    (lightCone C S).card ≤ 2 ^ C.length * S.card := by
  induction C generalizing S with
  | nil => simp [lightCone]
  | cons L C ih =>
    have hL : (S.biUnion (gatePartner L)).card ≤ 2 * S.card :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 2) fun q _ => by
        unfold gatePartner
        cases L.gates.find? (fun g => decide (q ∈ g.support)) with
        | none => simp
        | some g => cases g <;> simp [LocalGate.support, Finset.card_le_two]).trans
        (by simp [mul_comm])
    calc (lightCone (L :: C) S).card ≤ 2 ^ C.length * (S.biUnion (gatePartner L)).card := ih _
      _ ≤ 2 ^ C.length * (2 * S.card) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ (L :: C).length * S.card := by simp [pow_succ]; ring

/-- Inductive complex linear span of Pauli operators `Z(b) X(a)` supported inside `A`. -/
inductive InSpan {N : ℕ} (A : Finset (Fin N)) : (QState N → QState N) → Prop
  | pauli {a b : Fin N → ZMod 2} (ha : ∀ q ∉ A, a q = 0) (hb : ∀ q ∉ A, b q = 0) :
      InSpan A (fun ψ => pauliZOp b (pauliXOp a ψ))
  | smul (c : ℂ) {T} : InSpan A T → InSpan A (fun ψ => c • T ψ)
  | add {T1 T2} : InSpan A T1 → InSpan A T2 → InSpan A (fun ψ => T1 ψ + T2 ψ)

/-- Monotonicity of `InSpan` under subset inclusion `A ⊆ B`. -/
lemma InSpan.mono {N : ℕ} {A B : Finset (Fin N)} (hAB : A ⊆ B)
    {T : QState N → QState N} (hT : InSpan A T) : InSpan B T := by
  induction hT with
  | pauli ha hb =>
    exact .pauli (fun q hq => ha q (fun h => hq (hAB h)))
      (fun q hq => hb q (fun h => hq (hAB h)))
  | smul c _ ih => exact .smul c ih
  | add _ _ ih1 ih2 => exact .add ih1 ih2

private lemma InSpan.sum {N : ℕ} {ι : Type} {A : Finset (Fin N)} (s : Finset ι)
    (F : ι → QState N → QState N) (hF : ∀ i ∈ s, InSpan A (F i)) :
    InSpan A (fun ψ => ∑ i ∈ s, F i ψ) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul] using
      (.smul 0 (.pauli (fun _ _ => rfl) (fun _ _ => rfl)) : InSpan A _)
  | cons i s _ ih =>
    simpa only [Finset.sum_cons] using .add (hF i (Finset.mem_cons_self _ _))
      (ih fun j hj => hF j (Finset.mem_cons_of_mem hj))

private lemma InSpan.linear {N : ℕ} {A : Finset (Fin N)} {T : QState N → QState N}
    (hT : InSpan A T) :
    (∀ (c : ℂ) ψ, T (c • ψ) = c • T ψ) ∧ (∀ u v, T (u + v) = T u + T v) := by
  induction hT with
  | pauli => exact ⟨fun _ _ => by ext x; simp [pauliZOp, pauliXOp],
      fun _ _ => by ext x; simp [pauliZOp, pauliXOp, mul_add]⟩
  | smul d _ ih => exact ⟨fun c ψ => by dsimp only; rw [ih.1, smul_comm],
      fun u v => by dsimp only; rw [ih.2, smul_add]⟩
  | add _ _ ih1 ih2 => exact ⟨fun c ψ => by dsimp only; rw [ih1.1, ih2.1, smul_add],
      fun u v => by dsimp only; rw [ih1.2, ih2.2]; abel⟩

/-- Pauli `Z(c)` and `X(a)` commute up to the phase `(-1)^{c ⬝ᵥ a}`. -/
lemma pauliZOp_pauliXOp {N : ℕ} (c a : Fin N → ZMod 2) (ψ : QState N) :
    pauliZOp c (pauliXOp a ψ) = zSign (dotProduct c a) • pauliXOp a (pauliZOp c ψ) := by
  ext x; simp only [pauliZOp, pauliXOp, PiLp.smul_apply, smul_eq_mul]
  have hs : zSign (dotProduct c x) = zSign (dotProduct c a) * zSign (dotProduct c (x + a)) := by
    rw [← zSign_add, ← dotProduct_add]
    congr 2; ext q; simp [add_comm (x q), ← add_assoc, CharTwo.add_self_eq_zero]
  change zSign (dotProduct c x) * ψ.ofLp (x + a) =
    zSign (dotProduct c a) * (zSign (dotProduct c (x + a)) * ψ.ofLp (x + a))
  rw [hs, mul_assoc]

private lemma InSpan.comp {N : ℕ} {A : Finset (Fin N)} {T1 T2 : QState N → QState N}
    (h1 : InSpan A T1) (h2 : InSpan A T2) : InSpan A (fun ψ => T1 (T2 ψ)) := by
  induction h2 with
  | pauli ha2 hb2 =>
    induction h1 with
    | pauli ha1 hb1 =>
      rename_i a2 b2 a1 b1; dsimp only
      have heq : (fun ψ => pauliZOp b1 (pauliXOp a1 (pauliZOp b2 (pauliXOp a2 ψ)))) =
          fun ψ => zSign (dotProduct b2 a1) • pauliZOp (b1 + b2) (pauliXOp (a1 + a2) ψ) := by
        funext ψ; ext x; simp only [pauliZOp, pauliXOp, PiLp.smul_apply, smul_eq_mul]
        have hz : zSign (dotProduct b1 x) * zSign (dotProduct b2 (x + a1)) =
            zSign (dotProduct b2 a1) * zSign (dotProduct (b1 + b2) x) := by
          rw [dotProduct_add, add_dotProduct, zSign_add, zSign_add]; ring
        change zSign (dotProduct b1 x) * (zSign (dotProduct b2 (x + a1)) * ψ.ofLp (x + a1 + a2)) =
          zSign (dotProduct b2 a1) * (zSign (dotProduct (b1 + b2) x) * ψ.ofLp (x + (a1 + a2)))
        rw [add_assoc]; linear_combination ψ.ofLp (x + (a1 + a2)) * hz
      rw [heq]; exact .smul _ (.pauli (fun q hq => by simp [ha1 q hq, ha2 q hq])
        (fun q hq => by simp [hb1 q hq, hb2 q hq]))
    | smul c _ ih => exact .smul c ih
    | add _ _ ih1 ih2 => exact .add ih1 ih2
  | smul c _ ih => simpa only [h1.linear.1] using .smul c ih
  | add _ _ ih1 ih2 => simpa only [h1.linear.2] using .add ih1 ih2

private def E1 {N : ℕ} (q : Fin N) (r s : ZMod 2) (ψ : QState N) : QState N :=
  WithLp.toLp 2 fun x => if x q = r then ψ.ofLp (Function.update x q s) else 0

private lemma E1_inSpan {N : ℕ} {A : Finset (Fin N)} {q : Fin N} (hq : q ∈ A) (r s : ZMod 2) :
    InSpan A (E1 q r s) := by
  have heq : E1 q r s = fun ψ => (2 : ℂ)⁻¹ •
      (pauliZOp 0 (pauliXOp (Pi.single q (r + s)) ψ) +
        zSign r • pauliZOp (Pi.single q 1) (pauliXOp (Pi.single q (r + s)) ψ)) := by
    funext ψ; ext x
    simp only [E1, pauliZOp, pauliXOp, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      zero_dotProduct, dot_single, one_mul, ↓reduceIte]
    by_cases hxr : x q = r
    · have hupd : x + Pi.single q (r + s) = Function.update x q s := funext fun k => by
        by_cases hk : k = q
        · subst hk; simp [hxr, ← add_assoc, CharTwo.add_self_eq_zero]
        · simp [hk]
      rw [hxr, hupd]; simp only [↓reduceIte]
      rcases zmod2_eq r with rfl | rfl <;>
        simp [zSign, show (1 : ZMod 2) ≠ 0 by decide] <;> ring
    · have hne : zSign r * (if x q = 0 then (1 : ℂ) else -1) = -1 := by
        rcases zmod2_eq r with rfl | rfl <;> rcases zmod2_eq (x q) with h | h
        · exact (hxr h).elim
        · rw [h]; simp [zSign, show (1 : ZMod 2) ≠ 0 by decide]
        · rw [h]; simp [zSign, show (1 : ZMod 2) ≠ 0 by decide]
        · exact (hxr h).elim
      simp only [hxr, ↓reduceIte]; rw [← mul_assoc, hne]; ring
  rw [heq]
  have hsq : ∀ (u : ZMod 2) k, k ∉ A → (Pi.single q u : Fin N → ZMod 2) k = 0 := fun u k hk => by
    simp [show k ≠ q from fun h => hk (h ▸ hq)]
  exact .smul _ (.add (.pauli (hsq _) (fun _ _ => rfl)) (.smul _ (.pauli (hsq _) (hsq _))))

private lemma applyLocalGate_inSpan {N : ℕ} (g : LocalGate N) :
    InSpan g.support (applyLocalGate g) := by
  cases g with
  | single q U =>
    have heq : applyLocalGate (.single q U) = fun ψ =>
        ∑ r : ZMod 2, ∑ s : ZMod 2, U.1 r s • E1 q r s ψ := by
      funext ψ; ext x; rw [applyLocalGate_single_apply, qstate_sum_apply]
      simp only [qstate_sum_apply, PiLp.smul_apply, smul_eq_mul, E1]
      rw [Finset.sum_eq_single (x q) (fun r _ hr => Finset.sum_eq_zero fun _ _ => by simp [hr.symm])
        (fun h => (h (Finset.mem_univ _)).elim)]; simp
    rw [heq]; exact InSpan.sum _ _ fun r _ => InSpan.sum _ _ fun s _ =>
      .smul _ (E1_inSpan (Finset.mem_singleton_self q) r s)
  | two q1 q2 hne U =>
    have heq : applyLocalGate (.two q1 q2 hne U) = fun ψ =>
        ∑ r : ZMod 2 × ZMod 2, ∑ s : ZMod 2 × ZMod 2,
          U.1 r s • E1 q1 r.1 s.1 (E1 q2 r.2 s.2 ψ) := by
      funext ψ; ext x; rw [applyLocalGate_two_apply, qstate_sum_apply]
      simp only [qstate_sum_apply, PiLp.smul_apply, smul_eq_mul, E1, Function.update_of_ne hne.symm]
      rw [Finset.sum_eq_single (x q1, x q2) (fun r _ hr => Finset.sum_eq_zero fun _ _ => by
        by_cases h1 : x q1 = r.1
        · simp [show x q2 ≠ r.2 from fun h2 => hr (Prod.ext h1.symm h2.symm)]
        · simp [h1]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
    rw [heq]; exact InSpan.sum _ _ fun r _ => InSpan.sum _ _ fun s _ =>
      .smul _ ((E1_inSpan (by simp [LocalGate.support]) r.1 s.1).comp
        (E1_inSpan (by simp [LocalGate.support]) r.2 s.2))

private lemma applyLocalGate_comm_inSpan {N : ℕ} {A : Finset (Fin N)} {g : LocalGate N}
    (hdisj : Disjoint g.support A) {T : QState N → QState N} (hT : InSpan A T) (ψ : QState N) :
    applyLocalGate g (T ψ) = T (applyLocalGate g ψ) := by
  induction hT with
  | smul c _ ih =>
    dsimp only; rw [← ih]; ext x; cases g <;>
      simp [applyLocalGate_single_apply, applyLocalGate_two_apply, Finset.mul_sum, mul_left_comm]
  | add _ _ ih1 ih2 =>
    dsimp only; rw [← ih1, ← ih2]; ext x; cases g <;>
      simp [applyLocalGate_single_apply, applyLocalGate_two_apply, mul_add, Finset.sum_add_distrib]
  | pauli ha hb =>
    rename_i a b; ext x
    cases g with
    | single q U =>
      have hq : q ∉ A := Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self q)
      simp only [applyLocalGate_single_apply, pauliZOp, pauliXOp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hd : dotProduct b (Function.update x q u) = dotProduct b x :=
        Finset.sum_congr rfl fun r _ => by by_cases hr : r = q <;> simp [hr, hb q hq]
      have hu : Function.update x q u + a = Function.update (x + a) q u := funext fun r => by
        by_cases hr : r = q <;> simp [hr, ha q hq]
      change U.1 (x q) u * (zSign (dotProduct b (Function.update x q u)) *
          ψ.ofLp (Function.update x q u + a)) =
        zSign (dotProduct b x) * (U.1 ((x + a) q) u * ψ.ofLp (Function.update (x + a) q u))
      rw [hd, hu]; simp [ha q hq]; ring
    | two q1 q2 hne U =>
      have hq1 : q1 ∉ A := Finset.disjoint_left.mp hdisj (by simp [LocalGate.support])
      have hq2 : q2 ∉ A := Finset.disjoint_left.mp hdisj (by simp [LocalGate.support])
      simp only [applyLocalGate_two_apply, pauliZOp, pauliXOp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hd : dotProduct b (Function.update (Function.update x q1 p.1) q2 p.2) =
          dotProduct b x := Finset.sum_congr rfl fun r _ => by
        by_cases hr2 : r = q2; · simp [hr2, hb q2 hq2]
        by_cases hr1 : r = q1 <;> simp [hr1, hr2, hb q1 hq1]
      have hu : Function.update (Function.update x q1 p.1) q2 p.2 + a =
          Function.update (Function.update (x + a) q1 p.1) q2 p.2 := funext fun r => by
        by_cases hr2 : r = q2
        · subst hr2; simp [ha r hq2]
        · by_cases hr1 : r = q1
          · subst hr1; simp [hr2, ha r hq1]
          · simp [hr1, hr2]
      change U.1 (x q1, x q2) p *
          (zSign (dotProduct b (Function.update (Function.update x q1 p.1) q2 p.2)) *
            ψ.ofLp (Function.update (Function.update x q1 p.1) q2 p.2 + a)) =
        zSign (dotProduct b x) * (U.1 ((x + a) q1, (x + a) q2) p *
            ψ.ofLp (Function.update (Function.update (x + a) q1 p.1) q2 p.2))
      rw [hd, hu]; simp [ha q1 hq1, ha q2 hq2]; ring

/-- Heisenberg light-cone propagation: `InSpan S T` implies `InSpan (lightCone C S) (C ∘ T ∘ C†)`. -/
theorem circuit_conj_inSpan {N : ℕ} (C : TwoQubitCircuit N) :
    ∀ (S : Finset (Fin N)) (T : QState N → QState N), InSpan S T →
      InSpan (lightCone C S) (fun ψ => applyCircuit C (T (applyCircuit (circuitAdj C) ψ))) := by
  have hgates : ∀ (A : Finset (Fin N)) (gs : List (LocalGate N)),
      (∀ g ∈ gs, g.support ⊆ A ∨ Disjoint g.support A) →
      ∀ T, InSpan A T →
        InSpan A (fun ψ => gs.foldl (fun s g => applyLocalGate g s)
          (T ((gs.reverse.map LocalGate.adj).foldl (fun s g => applyLocalGate g s) ψ))) := by
    intro A gs; induction gs with
    | nil => intro _ T hT; exact hT
    | cons g gs ih =>
      intro hgs T hT
      have h1 : InSpan A (fun ψ => applyLocalGate g (T (applyLocalGate g.adj ψ))) := by
        rcases hgs g (List.mem_cons_self ..) with hsub | hdisj
        · exact ((applyLocalGate_inSpan g).mono hsub).comp
            (hT.comp ((applyLocalGate_inSpan g.adj).mono (g.support_adj.symm ▸ hsub)))
        · simpa only [applyLocalGate_comm_inSpan hdisj hT, applyLocalGate_adj_right] using hT
      simpa only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.foldl_append, List.foldl_nil] using
        ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ h1
  induction C with
  | nil => intro S T hT; simpa [lightCone, applyCircuit, circuitAdj] using hT
  | cons L C ih =>
    intro S T hT
    have hC := ih (S.biUnion (gatePartner L)) _ <| hgates (S.biUnion (gatePartner L)) L.gates
      (fun g hg => gate_subset_or_disjoint L S hg) T (hT.mono (subset_biUnion_partner L S))
    have heq : (fun ψ => applyCircuit (L :: C) (T (applyCircuit (circuitAdj (L :: C)) ψ))) =
        (fun ψ => applyCircuit C (L.gates.foldl (fun s g => applyLocalGate g s)
          (T ((L.gates.reverse.map LocalGate.adj).foldl (fun s g => applyLocalGate g s)
            (applyCircuit (circuitAdj C) ψ))))) := funext fun ψ => by
      have hadj : circuitAdj (L :: C) = circuitAdj C ++ [L.adj] := by simp [circuitAdj]
      rw [hadj, applyCircuit_append]; rfl
    rw [heq]; exact hC

end
end FastQLDPC
end
