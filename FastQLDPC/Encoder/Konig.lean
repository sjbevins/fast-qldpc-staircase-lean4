module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

/-!
# König Bipartite Edge Coloring (`Encoder.Konig`)

Provides König's `Δ`-edge-coloring theorem for finite bipartite graphs via alternating
`(α, β)`-Kempe chain swaps (`Equiv.swap α β`), used to decompose each staircase CNOT
shear into `r₀` parallel depth-1 layers.
-/

@[expose] public section

namespace FastQLDPC

open scoped Classical

noncomputable section

/-- Proper `r0`-edge-coloring predicate for a bipartite adjacency relation `adj`. -/
def IsProperColoring {V1 V2 : Type*} {r0 : ℕ} (adj : V1 → V2 → Prop)
    (c : V1 → V2 → Option (Fin r0)) : Prop :=
  (∀ u v, adj u v ↔ (c u v).isSome) ∧
  (∀ u v1 v2 k, c u v1 = some k → c u v2 = some k → v1 = v2) ∧
  (∀ u1 u2 v k, c u1 v = some k → c u2 v = some k → u1 = u2)

private inductive AltReach {V1 V2 : Type*} {r0 : ℕ}
    (c : V1 → V2 → Option (Fin r0)) (α β : Fin r0) (v0 : V2) : V1 ⊕ V2 → Prop
  | base : AltReach c α β v0 (Sum.inr v0)
  | stepA {u v} : AltReach c α β v0 (Sum.inr v) → c u v = some α → AltReach c α β v0 (Sum.inl u)
  | stepB {u v} : AltReach c α β v0 (Sum.inl u) → c u v = some β → AltReach c α β v0 (Sum.inr v)

private def kempeSwap {V1 V2 : Type*} {r0 : ℕ}
    (c : V1 → V2 → Option (Fin r0)) (α β : Fin r0) (v0 : V2) (u : V1) (v : V2) : Option (Fin r0) :=
  if AltReach c α β v0 (Sum.inl u) then (c u v).map (Equiv.swap α β) else c u v

private lemma kempeSwap_eq_right {V1 V2 : Type*} {r0 : ℕ} {adj : V1 → V2 → Prop}
    {c : V1 → V2 → Option (Fin r0)} (hc : IsProperColoring adj c) {α β : Fin r0} {v0 : V2}
    (hβ : ∀ u', c u' v0 ≠ some β) (u : V1) (v : V2) :
    kempeSwap c α β v0 u v =
      if AltReach c α β v0 (Sum.inr v) then (c u v).map (Equiv.swap α β) else c u v := by
  unfold kempeSwap; cases h : c u v with
  | none => simp
  | some k =>
    by_cases h1 : k = α
    · subst h1
      have : AltReach c k β v0 (Sum.inl u) ↔ AltReach c k β v0 (Sum.inr v) :=
        ⟨fun hu => by cases hu with | stepA hv' h' => exact hc.2.1 u _ v k h' h ▸ hv',
         fun hv => AltReach.stepA hv h⟩
      simp only [this]
    · by_cases h2 : k = β
      · subst h2
        have : AltReach c α k v0 (Sum.inl u) ↔ AltReach c α k v0 (Sum.inr v) :=
          ⟨fun hu => AltReach.stepB hu h, fun hv => by
            cases hv with
            | base => exact (hβ u h).elim
            | stepB hu' h' => exact hc.2.2 _ u v k h' h ▸ hu'⟩
        simp only [this]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma kempeSwap_proper {V1 V2 : Type*} {r0 : ℕ} {adj : V1 → V2 → Prop}
    {c : V1 → V2 → Option (Fin r0)} (hc : IsProperColoring adj c) {α β : Fin r0}
    {u0 : V1} {v0 : V2} (hα : ∀ v, c u0 v ≠ some α) (hβ : ∀ u, c u v0 ≠ some β) :
    IsProperColoring adj (kempeSwap c α β v0) ∧
    (∀ v, kempeSwap c α β v0 u0 v ≠ some α) ∧ (∀ u, kempeSwap c α β v0 u v0 ≠ some α) := by
  refine ⟨⟨fun u v => by unfold kempeSwap; split_ifs <;> simp [hc.1 u v], ?_, ?_⟩, ?_, ?_⟩
  · intro u v1 v2 k h1 h2; unfold kempeSwap at h1 h2; split_ifs at h1 h2
    · obtain ⟨k1, hk1, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨k2, hk2, heq⟩ := Option.map_eq_some_iff.mp h2
      exact hc.2.1 u v1 v2 k1 hk1 ((Equiv.swap α β).injective heq ▸ hk2)
    · exact hc.2.1 u v1 v2 k h1 h2
  · intro u1 u2 v k h1 h2
    rw [kempeSwap_eq_right hc hβ u1 v] at h1; rw [kempeSwap_eq_right hc hβ u2 v] at h2
    split_ifs at h1 h2
    · obtain ⟨k1, hk1, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨k2, hk2, heq⟩ := Option.map_eq_some_iff.mp h2
      exact hc.2.2 u1 u2 v k1 hk1 ((Equiv.swap α β).injective heq ▸ hk2)
    · exact hc.2.2 u1 u2 v k h1 h2
  · intro v; have hn : ¬ AltReach c α β v0 (Sum.inl u0) := fun h => by
      cases h with | stepA _ h' => exact hα _ h'
    simpa [kempeSwap, hn] using hα v
  · intro u h; rw [kempeSwap_eq_right hc hβ u v0] at h; simp only [AltReach.base, ite_true] at h
    obtain ⟨k, hk, hsw⟩ := Option.map_eq_some_iff.mp h
    exact hβ u ((Equiv.swap α β).injective (hsw.trans (Equiv.swap_apply_right α β).symm) ▸ hk)

private lemma insertEdge_proper {V1 V2 : Type*} {r0 : ℕ} {adj : V1 → V2 → Prop}
    {c : V1 → V2 → Option (Fin r0)} {u0 : V1} {v0 : V2} {α : Fin r0} (hadj : adj u0 v0)
    (hc : IsProperColoring (fun u v => adj u v ∧ ¬(u = u0 ∧ v = v0)) c)
    (hL : ∀ v, c u0 v ≠ some α) (hR : ∀ u, c u v0 ≠ some α) :
    IsProperColoring adj (fun u v => if u = u0 ∧ v = v0 then some α else c u v) := by
  refine ⟨fun u v => ?_, fun u v1 v2 k h1 h2 => ?_, fun u1 u2 v k h1 h2 => ?_⟩
  · by_cases huv : u = u0 ∧ v = v0
    · rcases huv with ⟨rfl, rfl⟩; simp [hadj]
    · simp [huv, ← hc.1 u v]
  · dsimp only at h1 h2; split_ifs at h1 h2 with h10 h20 h20
    · exact h10.2.trans h20.2.symm
    · exact (hL v2 (h10.1 ▸ (Option.some.inj h1 ▸ h2))).elim
    · exact (hL v1 (h20.1 ▸ (Option.some.inj h2 ▸ h1))).elim
    · exact hc.2.1 u v1 v2 k h1 h2
  · dsimp only at h1 h2; split_ifs at h1 h2 with h10 h20 h20
    · exact h10.1.trans h20.1.symm
    · exact (hR u2 (h10.2 ▸ (Option.some.inj h1 ▸ h2))).elim
    · exact (hR u1 (h20.2 ▸ (Option.some.inj h2 ▸ h1))).elim
    · exact hc.2.2 u1 u2 v k h1 h2

private lemma exists_free_color {W : Type*} [Fintype W] {r0 : ℕ}
    (p : W → Prop) (f : W → Option (Fin r0)) (hdom : ∀ w, p w ↔ (f w).isSome)
    (hlt : (Finset.univ.filter p).card < r0) : ∃ α : Fin r0, ∀ w, f w ≠ some α := by
  let S := Finset.univ.filter p
  have hcard : (S.biUnion fun w => (f w).toFinset).card ≤ S.card :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum (g := fun _ => 1) fun w _ => by
      cases f w <;> simp).trans_eq (by simp)
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show _ < (Finset.univ : Finset (Fin r0)).card by simpa using lt_of_le_of_lt hcard hlt)
  exact ⟨α, fun w hfw => hα <| Finset.mem_biUnion.mpr ⟨w, by simp [S, hdom, hfw], by simp [hfw]⟩⟩

private lemma card_filter_erase_lt {W : Type*} [Fintype W] {r0 : ℕ} {p : W → Prop} {w0 : W}
    (hw0 : p w0) (hle : (Finset.univ.filter p).card ≤ r0) :
    (Finset.univ.filter fun w => p w ∧ w ≠ w0).card < r0 := by
  have heq : (Finset.univ.filter fun w => p w ∧ w ≠ w0) = (Finset.univ.filter p).erase w0 := by
    ext w; simp [and_comm]
  have hm : w0 ∈ Finset.univ.filter p := by simp [hw0]
  have := Finset.card_pos.mpr ⟨w0, hm⟩; rw [heq, Finset.card_erase_of_mem hm]; omega

private lemma konig_by_edges {V1 V2 : Type*} [Fintype V1] [Fintype V2] (r0 : ℕ) :
    ∀ (m : ℕ) (adj : V1 → V2 → Prop),
      (Finset.univ.filter fun p : V1 × V2 => adj p.1 p.2).card = m →
      (∀ u, (Finset.univ.filter fun v => adj u v).card ≤ r0) →
      (∀ v, (Finset.univ.filter fun u => adj u v).card ≤ r0) →
      ∃ c : V1 → V2 → Option (Fin r0), IsProperColoring adj c := by
  intro m; induction m with
  | zero =>
    intro adj hm _ _
    have he := Finset.card_eq_zero.mp hm
    refine ⟨fun _ _ => none, fun u v => ?_, (fun _ _ _ _ h => by cases h),
      (fun _ _ _ _ h => by cases h)⟩
    have hn : ¬ adj u v := fun h =>
      Finset.notMem_empty (u, v) <| he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [hn]
  | succ k ih =>
    intro adj hm hL hR
    obtain ⟨⟨u0, v0⟩, hmem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun p : V1 × V2 => adj p.1 p.2).card)
    have hadj : adj u0 v0 := (Finset.mem_filter.mp hmem).2
    let adj' : V1 → V2 → Prop := fun u v => adj u v ∧ ¬(u = u0 ∧ v = v0)
    have hcard' : (Finset.univ.filter fun p : V1 × V2 => adj' p.1 p.2).card = k := by
      have heq : (Finset.univ.filter fun p : V1 × V2 => adj' p.1 p.2) =
          (Finset.univ.filter fun p : V1 × V2 => adj p.1 p.2).erase (u0, v0) := by
        ext ⟨u, v⟩; simp [adj', and_comm]
      rw [heq, Finset.card_erase_of_mem hmem, hm]; omega
    obtain ⟨c, hc⟩ := ih adj' (by convert hcard')
      (fun u => (Finset.card_le_card fun v hv => by simp_all [adj']).trans (hL u))
      (fun v => (Finset.card_le_card fun u hu => by simp_all [adj']).trans (hR v))
    obtain ⟨α, hα⟩ := exists_free_color (adj' u0) (c u0) (hc.1 u0)
      (by simpa [adj'] using card_filter_erase_lt (p := adj u0) hadj (hL u0))
    obtain ⟨β, hβ⟩ := exists_free_color (fun u => adj' u v0) (fun u => c u v0)
      (fun u => hc.1 u v0) (by simpa [adj'] using card_filter_erase_lt (p := (adj · v0)) hadj (hR v0))
    obtain ⟨hc1, hL1, hR1⟩ := kempeSwap_proper hc hα hβ
    exact ⟨_, insertEdge_proper hadj hc1 hL1 hR1⟩

/-- **König's Line-Coloring Theorem**: every finite bipartite graph of max degree `≤ r0`
    admits a proper `r0`-edge-coloring. -/
theorem konig_edge_coloring {V1 V2 : Type*} [Fintype V1] [Fintype V2] (r0 : ℕ)
    (adj : V1 → V2 → Prop) (hL : ∀ u, (Finset.univ.filter fun v => adj u v).card ≤ r0)
    (hR : ∀ v, (Finset.univ.filter fun u => adj u v).card ≤ r0) :
    ∃ c : V1 → V2 → Option (Fin r0), IsProperColoring adj c :=
  konig_by_edges r0 (Finset.univ.filter fun p : V1 × V2 => adj p.1 p.2).card adj rfl hL hR

end

end FastQLDPC
end
