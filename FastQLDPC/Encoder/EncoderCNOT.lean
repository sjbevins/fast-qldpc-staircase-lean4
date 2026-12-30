module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs
public import FastQLDPC.Encoder.Quantum
public import FastQLDPC.Encoder.Konig
public import FastQLDPC.Algebra.ChainDuality
public import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# König-Layered CNOT Slice Compiler (`Encoder.EncoderCNOT`)

Provides `foldl_cnot_disjoint`, circuit flattening/chaining helpers, and the unified
König-layered CNOT compiler `compileSliceShear` realizing any sparse slice shear in
depth `r₀` with `IsCliffordCircuit`.
-/

@[expose] public section

namespace FastQLDPC

open scoped Classical

noncomputable section

/-- Exact `ZMod 2` basis action of a duplicate-free CNOT list with disjoint controls and targets. -/
lemma foldl_cnot_disjoint {α : Type*} [DecidableEq α] {N : ℕ} (fc ft : α → Fin N)
    (hdisj : ∀ a b, fc a ≠ ft b) :
    ∀ (l : List α), l.Nodup → ∀ (φ : QState N) (x : Fin N → ZMod 2),
      (l.map fun a => LocalGate.two (fc a) (ft a) (hdisj a a) cnotU).foldl
        (fun s g => applyLocalGate g s) φ x =
        φ (fun q => x q + ∑ a ∈ l.toFinset, if ft a = q then x (fc a) else 0)
  | [], _, _, x => by simp
  | a :: t, hl, φ, x => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    have haF : a ∉ t.toFinset := List.mem_toFinset.not.mpr ha
    rw [List.map_cons, List.foldl_cons, foldl_cnot_disjoint fc ft hdisj t ht, applyLocalGate_cnot]
    refine congrArg φ (funext fun q => ?_); by_cases hq : q = ft a
    · subst hq
      have hcf : ∑ b ∈ t.toFinset, (if ft b = fc a then x (fc b) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [(hdisj a b).symm]
      simp [Function.update_self, hcf, List.toFinset_cons, Finset.sum_insert haF]; ring
    · simp [Function.update_of_ne hq, List.toFinset_cons, Finset.sum_insert haF, Ne.symm hq]

/-- Flatten `applyCircuit` across all layers into a single gate fold. -/
lemma applyCircuit_flatMap {N : ℕ} (C : TwoQubitCircuit N) (φ : QState N) :
    applyCircuit C φ = (C.flatMap (·.gates)).foldl (fun s g => applyLocalGate g s) φ := by
  induction C generalizing φ with
  | nil => rfl
  | cons L C ih =>
    change applyCircuit C (L.gates.foldl (fun s g => applyLocalGate g s) φ) = _
    rw [ih]; simp [List.foldl_append]

/-- Chaining circuits acting via `step a` in reverse order yields `List.foldl`. -/
lemma applyCircuit_rev_flatMap {α : Type*} {N : ℕ} (circ : α → TwoQubitCircuit N)
    (step : α → (Fin N → ZMod 2) → (Fin N → ZMod 2))
    (hstep : ∀ a φ x, applyCircuit (circ a) φ x = φ (step a x)) :
    ∀ (l : List α) (φ : QState N) (x : Fin N → ZMod 2),
      applyCircuit (l.reverse.flatMap circ) φ x = φ (l.foldl (fun acc a => step a acc) x)
  | [], _, _ => rfl
  | a :: t, φ, x => by
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_cons]
    rw [applyCircuit_append, hstep a]; exact applyCircuit_rev_flatMap circ step hstep t φ _

/-- Gate count of a `flatMap` circuit equals the sum of component gate counts. -/
lemma gateCount_flatMap {α : Type*} {N : ℕ} (c : α → TwoQubitCircuit N) :
    ∀ l : List α, TwoQubitCircuit.gateCount (l.flatMap c) = (l.map fun a => (c a).gateCount).sum
  | [] => rfl
  | a :: t => by
    simp only [List.flatMap_cons, TwoQubitCircuit.gateCount, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact congrArg _ (gateCount_flatMap c t)

/-- Reindex a filtered matrix-slice cardinality over `α × G` by an equivalence `e : G ≃ G`. -/
lemma card_filter_equiv_wt {α G : Type*} [Fintype α] [Fintype G]
    (M : α → GroupAlg G) (e : G ≃ G) :
    (Finset.univ.filter fun p : α × G => (M p.1).coeff (e p.2) ≠ 0).card =
      ∑ a : α, (M a).coeff.support.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : (M a).coeff.support.card = (Finset.univ.filter fun g : G => (M a).coeff g ≠ 0).card := by
    congr 1; ext g; simp
  rw [hs, Finset.card_filter]; exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Unified König-layered compiler for any elementary staircase shear (`swap = refl` for left
    shears, `swap = prodComm` for right shears) realizing `fMat` on `Q00`. -/
theorem compileSliceShear {G : Type} [Group G] [Fintype G] {D r0 B N : ℕ}
    {n : Fin (D + 1) → ℕ} (eTot : Fin (nTot D n) ≃ TotalIdx D n)
    (idx : Fin N ≃ (Fin (nTot D n) × Fin (nTot D n) × G) ⊕ (Fin (mTot D n) × Fin (mTot D n) × G))
    (swap : Fin (nTot D n) × Fin (nTot D n) ≃ Fin (nTot D n) × Fin (nTot D n))
    (kSrc kTgt : Fin (D + 1)) (hne : kSrc ≠ kTgt)
    (adj : (Fin (n kSrc) × G) → (Fin (n kTgt) × G) → Prop)
    (hdegL : ∀ u, (Finset.univ.filter fun v => adj u v).card ≤ r0)
    (hdegR : ∀ v, (Finset.univ.filter fun u => adj u v).card ≤ r0)
    (hEdges : (Finset.univ.filter fun e : (Fin (n kSrc) × G) × (Fin (n kTgt) × G) =>
      adj e.1 e.2).card ≤ B)
    (fMat : RMat G (nTot D n) (nTot D n) → RMat G (nTot D n) (nTot D n))
    (hOff : ∀ X i j g, (eTot (swap.symm (i, j)).1).1 ≠ kTgt → (fMat X i j).coeff g = (X i j).coeff g)
    (hOn : ∀ x p r g, let ij := swap (eTot.symm ⟨kTgt, r⟩, p)
      (fMat (bitsToChain idx x).1 ij.1 ij.2).coeff g =
        ((bitsToChain idx x).1 ij.1 ij.2).coeff g +
        ∑ u : Fin (n kSrc) × G, if adj u (r, g) then
          x (idx.symm (Sum.inl ((swap (eTot.symm ⟨kSrc, u.1⟩, p)).1,
            (swap (eTot.symm ⟨kSrc, u.1⟩, p)).2, u.2))) else 0) :
    ∃ C : TwoQubitCircuit N, IsCliffordCircuit C ∧ C.length = r0 ∧
      C.gateCount ≤ nTot D n * B ∧ ∀ φ x, applyCircuit C φ x =
        φ (chainToBits idx (fMat (bitsToChain idx x).1, (bitsToChain idx x).2)) := by
  let nt := nTot D n; let V1 := Fin (n kSrc) × G; let V2 := Fin (n kTgt) × G
  obtain ⟨color, hdom, hcolL, hcolR⟩ := konig_edge_coloring r0 adj hdegL hdegR
  let fMap (k : Fin (D + 1)) (p : Fin nt) (u : Fin (n k) × G) : Fin N :=
    idx.symm (Sum.inl ((swap (eTot.symm ⟨k, u.1⟩, p)).1, (swap (eTot.symm ⟨k, u.1⟩, p)).2, u.2))
  have hInj : ∀ k, Function.Injective fun pu : Fin nt × Fin (n k) × G => fMap k pu.1 pu.2 := by
    rintro k ⟨p1, c1, g1⟩ ⟨p2, c2, g2⟩ h
    rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective h)) with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, rfl⟩
    rcases Prod.mk.inj (swap.injective (Prod.ext h1 h2)) with ⟨hc, rfl⟩
    exact Prod.ext rfl (Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (eTot.symm.injective hc)).2) rfl)
  let edgeSet (k : Fin r0) := Finset.univ.filter fun t : Fin nt × V1 × V2 => color t.2.1 t.2.2 = some k
  let fc (t : Fin nt × V1 × V2) := fMap kSrc t.1 t.2.1
  let ft (t : Fin nt × V1 × V2) := fMap kTgt t.1 t.2.2
  have hdisj : ∀ t1 t2, fc t1 ≠ ft t2 := fun t1 t2 h => by
    rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective h)) with ⟨h1, h23⟩
    exact hne (Sigma.mk.inj_iff.mp (eTot.symm.injective
      (Prod.mk.inj (swap.injective (Prod.ext h1 (Prod.mk.inj h23).1))).1)).1
  let layerOf (k : Fin r0) : GateLayer N :=
    ⟨(edgeSet k).toList.map fun t => LocalGate.two (fc t) (ft t) (hdisj t t) cnotU,
      List.pairwise_map.mpr <| (edgeSet k).nodup_toList.imp_of_mem fun {t1 t2} ht1 ht2 hneT => by
        rcases t1 with ⟨p1, u1, v1⟩; rcases t2 with ⟨p2, u2, v2⟩
        have hc1 := (Finset.mem_filter.mp (Finset.mem_toList.mp ht1)).2
        have hc2 := (Finset.mem_filter.mp (Finset.mem_toList.mp ht2)).2
        simp only [LocalGate.support, Finset.disjoint_left, Finset.mem_insert,
          Finset.mem_singleton]; rintro q (rfl | rfl) (h | h)
        · rcases Prod.mk.inj (hInj kSrc h) with ⟨rfl, rfl⟩
          exact hneT (Prod.ext rfl (Prod.ext rfl (hcolL _ _ _ k hc1 hc2)))
        · exact hdisj _ _ h
        · exact hdisj _ _ h.symm
        · rcases Prod.mk.inj (hInj kTgt h) with ⟨rfl, rfl⟩
          exact hneT (Prod.ext rfl (Prod.ext (hcolR _ _ _ k hc1 hc2) rfl))⟩
  let C : TwoQubitCircuit N := (List.finRange r0).map layerOf
  let allT := (List.finRange r0).flatMap fun k => (edgeSet k).toList
  have hallNd : allT.Nodup := List.nodup_flatMap.mpr ⟨fun k _ => (edgeSet k).nodup_toList,
    (List.nodup_finRange r0).imp_of_mem fun _ _ hneK _ h1 h2 => hneK (Option.some.inj
      ((Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_toList.mp h2)).2))⟩
  let S := Finset.univ.filter fun t : Fin nt × V1 × V2 => adj t.2.1 t.2.2
  have hallFin : allT.toFinset = S := by
    ext ⟨p, u, v⟩; simp [allT, edgeSet, S, hdom u v, Option.isSome_iff_exists]
  refine ⟨C, ?_, by simp [C], ?_, ?_⟩
  · intro L hL g hg; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hL
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg; rfl
  · rw [show C.gateCount = allT.length by
      simp [C, TwoQubitCircuit.gateCount, allT, List.length_flatMap, List.map_map,
        Function.comp_def, layerOf],
      ← List.toFinset_card_of_nodup hallNd, hallFin,
      show S = (Finset.univ : Finset (Fin nt)) ×ˢ
        (Finset.univ.filter fun e : V1 × V2 => adj e.1 e.2) by ext ⟨p, u, v⟩; simp [S],
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left nt hEdges
  · intro φ x; rw [applyCircuit_flatMap, show C.flatMap (·.gates) =
        allT.map fun t => LocalGate.two (fc t) (ft t) (hdisj t t) cnotU by
      simp [C, layerOf, allT, List.flatMap_map, List.map_flatMap],
      foldl_cnot_disjoint fc ft hdisj allT hallNd φ x]
    refine congrArg φ (funext fun q => ?_); rw [hallFin]
    rcases hq : idx q with ⟨i, j, g⟩ | ⟨r, k, g⟩
    · have hqEq : q = idx.symm (Sum.inl (i, j, g)) := (idx.symm_apply_eq.mpr hq.symm).symm
      rcases hsw : swap.symm (i, j) with ⟨i', p⟩
      have hij : swap (i', p) = (i, j) := by rw [← hsw, Equiv.apply_symm_apply]
      rcases he : eTot i' with ⟨b, r⟩; by_cases hb : b = kTgt
      · subst b
        have hqMap : q = fMap kTgt p (r, g) := by
          dsimp only [fMap]; rw [← (eTot.symm_apply_eq.mpr he.symm).symm, hij]; exact hqEq
        rw [hqMap]; simp only [chainToBits, fMap, Equiv.apply_symm_apply, hOn x p r g]
        congr 1; dsimp only [S]
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single p (fun p' _ hp' =>
          Finset.sum_eq_zero fun uv _ => by
            have hneP : ft (p', uv) ≠ fMap kTgt p (r, g) :=
              fun h => hp' (Prod.mk.inj (hInj kTgt h)).1
            dsimp only [ft, fMap] at hneP ⊢; simp [hneP]) (by simp)]
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (r, g) (fun v _ hv => by
          have hneV : ft (p, u, v) ≠ fMap kTgt p (r, g) :=
            fun h => hv (Prod.mk.inj (hInj kTgt h)).2
          dsimp only [ft, fMap] at hneV ⊢; simp [hneV]) (by simp)]
        dsimp only [ft, fc, fMap]; simp
      · have hzero : ∑ t ∈ S, (if ft t = q then x (fc t) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by
            have hneQ : ft t ≠ q := fun h => by
              rcases Prod.mk.inj (Sum.inl.inj (idx.symm.injective (h.trans hqEq))) with ⟨h1, h23⟩
              have hs : (eTot.symm ⟨kTgt, t.2.2.1⟩, t.1) = (i', p) := by
                rw [← hsw, ← (Prod.ext h1 (Prod.mk.inj h23).1 :
                  swap (eTot.symm ⟨kTgt, t.2.2.1⟩, t.1) = (i, j)), Equiv.symm_apply_apply]
              have hs1 := congrArg eTot (Prod.mk.inj hs).1
              rw [Equiv.apply_symm_apply, he] at hs1; exact hb (Sigma.mk.inj_iff.mp hs1).1.symm
            simp [hneQ]
        rw [hzero, add_zero]; simp only [chainToBits, hq, hOff _ i j g (by rw [hsw, he]; exact hb)]
        simp [bitsToChain, ← hqEq]
    · have hzero : ∑ t ∈ S, (if ft t = q then x (fc t) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          have : ft t ≠ q := fun h => by
            have := congrArg idx h; rw [hq, Equiv.apply_symm_apply] at this; cases this
          simp [this]
      rw [hzero, add_zero]; simp [chainToBits, bitsToChain, hq, idx.symm_apply_eq.mpr hq.symm]

end

end FastQLDPC
end
