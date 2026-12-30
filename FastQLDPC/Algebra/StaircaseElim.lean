module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs

set_option autoImplicit false

/-!
# Lemma II.2: Fill-In-Free Staircase Elimination and Chimney–Pyramid Rate

Proves involutivity `E_k² = I`, `T⁻¹ T = T T⁻¹ = I`, `H T = [0 | I]`, and the
chimney–pyramid rate inequality `n_tot² + m_tot² < 13 n_D²`.
-/

@[expose] public section

namespace FastQLDPC

noncomputable section

private lemma shear_involutive {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)) (k : Fin D)
    (v : TotalIdx D n → GroupAlg G) :
    shearApply M k (shearApply M k v) = v := by
  funext ⟨b, i⟩
  unfold shearApply
  by_cases h : b = k.castSucc
  · have hne : k.succ ≠ k.castSucc := fun heq => by
      have := congrArg Fin.val heq; simp at this
    simp only [h, hne, ↓reduceDIte, add_assoc, groupAlg_add_self, add_zero]
  · simp [h]

private lemma foldl_foldr_cancel {α : Type*} {D : ℕ} {f : Fin D → α → α}
    (hinv : ∀ k x, f k (f k x) = x) (ks : List (Fin D)) (v : α) :
    ks.foldl (fun acc k => f k acc) (ks.foldr f v) = v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp [List.foldl_cons, List.foldr_cons, hinv, ih]

private lemma foldr_foldl_cancel {α : Type*} {D : ℕ} {f : Fin D → α → α}
    (hinv : ∀ k x, f k (f k x) = x) (ks : List (Fin D)) (v : α) :
    ks.foldr f (ks.foldl (fun acc k => f k acc) v) = v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp [List.foldl_cons, List.foldr_cons, ih, hinv]

private lemma foldr_shear_of_forall_ne {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (ks : List (Fin D)) (b : Fin (D + 1)) (i : Fin (n b))
    (hks : ∀ k ∈ ks, k.castSucc ≠ b) (v : TotalIdx D n → GroupAlg G) :
    ks.foldr (fun k acc => shearApply M k acc) v ⟨b, i⟩ = v ⟨b, i⟩ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hne : b ≠ k.castSucc := (hks k (by simp)).symm
    simp only [List.foldr_cons, shearApply]
    split_ifs with h
    · exact (hne h).elim
    · exact ih (fun k' hk' => hks k' (by simp [hk']))

private lemma finRange_drop_cons {D : ℕ} (a : Fin D) :
    (List.finRange D).drop a.val = a :: (List.finRange D).drop (a.val + 1) := by
  refine List.ext_getElem (by simp; omega) (fun n h1 h2 => ?_)
  cases n with
  | zero => simp [List.getElem_drop, List.getElem_finRange]
  | succ m =>
    simp [List.getElem_drop, List.getElem_finRange]
    omega

private lemma staircase_elim_coord {G : Type*} [Group G] {D : ℕ} {n : Fin (D + 1) → ℕ}
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ))
    (v : TotalIdx D n → GroupAlg G) (a : Fin D) (i : Fin (n a.castSucc)) :
    staircaseApply M (staircaseTApply M v) ⟨a, i⟩ = v ⟨a.castSucc, i⟩ := by
  have hsplit : List.finRange D = (List.finRange D).take a.val ++ (List.finRange D).drop a.val :=
    (List.take_append_drop a.val (List.finRange D)).symm
  have htake_lt : ∀ k ∈ (List.finRange D).take a.val, k.val < a.val := by
    intro k hk
    rw [List.mem_iff_getElem] at hk
    obtain ⟨idx, hidx, rfl⟩ := hk
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    simp only [List.length_take, List.length_finRange] at hidx
    omega
  have hdrop_ge : ∀ m : ℕ, ∀ k ∈ (List.finRange D).drop m, m ≤ k.val := by
    intro m k hk
    rw [List.mem_iff_getElem] at hk
    obtain ⟨idx, hidx, rfl⟩ := hk
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    omega
  let suf := ((List.finRange D).drop (a.val + 1)).foldr (fun k acc => shearApply M k acc) v
  have hT_eq : staircaseTApply M v =
      ((List.finRange D).take a.val).foldr (fun k acc => shearApply M k acc)
        (shearApply M a suf) := by
    simp only [staircaseTApply]
    conv_lhs => rw [hsplit, List.foldr_append, finRange_drop_cons a, List.foldr_cons]
  have hcast : staircaseTApply M v ⟨a.castSucc, i⟩ = (shearApply M a suf) ⟨a.castSucc, i⟩ := by
    rw [hT_eq]
    exact foldr_shear_of_forall_ne M _ a.castSucc i
      (fun k hk heq => by
        have := htake_lt k hk; have := congrArg Fin.val heq; simp at this; omega) _
  have hsucc : ∀ j, staircaseTApply M v ⟨a.succ, j⟩ = suf ⟨a.succ, j⟩ := by
    intro j
    rw [hT_eq]
    have h1 := foldr_shear_of_forall_ne M ((List.finRange D).take a.val) a.succ j
      (fun k hk heq => by
        have := htake_lt k hk; have := congrArg Fin.val heq; simp at this; omega)
      (shearApply M a suf)
    have hne : a.succ ≠ a.castSucc := fun heq => by
      have := congrArg Fin.val heq; simp at this
    simpa [shearApply, hne] using h1
  have hsuf_a : suf ⟨a.castSucc, i⟩ = v ⟨a.castSucc, i⟩ :=
    foldr_shear_of_forall_ne M _ a.castSucc i
      (fun k hk heq => by
        have := hdrop_ge (a.val + 1) k hk; have := congrArg Fin.val heq; simp at this; omega) v
  simp only [staircaseApply, hcast, hsucc, shearApply, ↓reduceDIte, hsuf_a]
  rw [add_comm (v ⟨a.castSucc, i⟩), ← add_assoc, groupAlg_add_self, zero_add]

private lemma sum_two_pow_range (R : ℕ) :
    ∑ k ∈ Finset.range R, 2 ^ k = 2 ^ R - 1 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hge : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    omega

/-- **Lemma II.2 (Staircase Elimination & Rate)**:
    Every depth-`D` staircase satisfies `E_k² = I`, `T⁻¹ T = T T⁻¹ = I`, `H T = [0 | I]`,
    and under the chimney–pyramid schedule `L ≤ 2^Rp` satisfies `n_tot² + m_tot² < 13 n_D²`. -/
abbrev StaircaseElimStmt : Prop :=
  (∀ (G : Type) [Group G] (D : ℕ) (n : Fin (D + 1) → ℕ)
    (M : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)),
    (∀ k v, shearApply M k (shearApply M k v) = v) ∧
    (∀ v, staircaseTInvApply M (staircaseTApply M v) = v) ∧
    (∀ v, staircaseTApply M (staircaseTInvApply M v) = v) ∧
    (∀ v a i, staircaseApply M (staircaseTApply M v) ⟨a, i⟩ = v ⟨a.castSucc, i⟩)) ∧
  (∀ (u L Rp : ℕ), 1 ≤ u → 1 ≤ L → 1 ≤ Rp → L ≤ 2 ^ Rp →
    let D := L + Rp
    let n : Fin (D + 1) → ℕ := fun a => chimneyPyramidWidth u L a.val
    mTot D n = u * L + (2 ^ Rp - 1) * u ∧
    nTot D n = 2 ^ Rp * u + mTot D n ∧
    nTot D n * nTot D n + mTot D n * mTot D n < 13 * (n (Fin.last D) * n (Fin.last D)))

theorem staircase_elimination : StaircaseElimStmt := by
  refine ⟨?_, ?_⟩
  · intro G _ D n M
    exact ⟨shear_involutive M,
      foldl_foldr_cancel (shear_involutive M) (List.finRange D),
      foldr_foldl_cancel (shear_involutive M) (List.finRange D),
      staircase_elim_coord M⟩
  · intro u L Rp hu hL hRp hLRp
    dsimp only
    have hm : mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) =
        u * L + (2 ^ Rp - 1) * u := by
      change ∑ a : Fin (L + Rp), chimneyPyramidWidth u L a.val = _
      rw [Fin.sum_univ_eq_sum_range (fun a => chimneyPyramidWidth u L a), Finset.sum_range_add]
      have h1 : ∑ x ∈ Finset.range L, chimneyPyramidWidth u L x = u * L := by
        have hcongr : ∀ x ∈ Finset.range L, chimneyPyramidWidth u L x = u := fun x hx => by
          simp [chimneyPyramidWidth, show x ≤ L by have := Finset.mem_range.mp hx; omega]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have h2 : ∑ x ∈ Finset.range Rp, chimneyPyramidWidth u L (L + x) = (2 ^ Rp - 1) * u := by
        have hcongr : ∀ x ∈ Finset.range Rp, chimneyPyramidWidth u L (L + x) = 2 ^ x * u := by
          intro x _
          by_cases hx : x = 0
          · subst hx; simp [chimneyPyramidWidth]
          · simp [chimneyPyramidWidth, show ¬ (L + x ≤ L) by omega]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, sum_two_pow_range]
      rw [h1, h2]
    have hnD : chimneyPyramidWidth u L (L + Rp) = 2 ^ Rp * u := by
      simp [chimneyPyramidWidth, show ¬ (L + Rp ≤ L) by omega]
    have hnt : nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) =
        2 ^ Rp * u + mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) := by
      change chimneyPyramidWidth u L (L + Rp) + _ = _
      rw [hnD]
    refine ⟨hm, hnt, ?_⟩
    set nD := 2 ^ Rp * u
    have hm_lt : mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) < 2 * nD := by
      rw [hm]
      have hLu : u * L ≤ nD := by
        rw [mul_comm u L]; exact Nat.mul_le_mul_right u hLRp
      have h2p : 1 ≤ 2 ^ Rp := Nat.one_le_two_pow
      have hsub : (2 ^ Rp - 1) * u + u = nD := by
        calc (2 ^ Rp - 1) * u + u = (2 ^ Rp - 1 + 1) * u := by ring
          _ = 2 ^ Rp * u := by rw [Nat.sub_add_cancel h2p]
      omega
    have hnt_lt : nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) < 3 * nD := by
      rw [hnt]; omega
    change nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) *
        nTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) +
        mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) *
        mTot (L + Rp) (fun a => chimneyPyramidWidth u L a.val) <
      13 * (chimneyPyramidWidth u L (L + Rp) * chimneyPyramidWidth u L (L + Rp))
    rw [hnD]
    nlinarith

end

end FastQLDPC
end
