module

public import Mathlib.Algebra.CharP.Two
public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs

set_option autoImplicit false

/-!
# Block-Diagonal Cell Lifting (`Distance.BlockCell`)

Provides the swapped free-`G` bipartite graph `FreeGBipartiteGraph.swap`, adjoint identities
for `graphLeftMat`/`graphRightMat`, the `BlockCell` structure with adjoint symmetry `BlockCell.adj`,
and block-diagonal lifting of Theorem III.3 expansion and cleaning (`HasBlockCells`).
-/

@[expose] public section

namespace FastQLDPC
open Matrix
noncomputable section

/-- Swapped free-`G` bipartite graph exchanging left and right vertex sets. -/
def FreeGBipartiteGraph.swap {G : Type*} [Group G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : FreeGBipartiteGraph G dR dL where
  adj v u := Z.adj u v
  decAdj v u := Z.decAdj u v
  left_inv g h1 h2 i j := Z.left_inv g h2 h1 j i

/-- Adjoint of `graphLeftMat Z` equals `graphLeftMat Z.swap`. -/
lemma conjTranspose_graphLeftMat {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : (graphLeftMat Z)ᴴ = graphLeftMat Z.swap := by
  let _ := Z.decAdj; ext i i' h
  have hiff : Z.adj (1, i) (h, i') ↔ Z.adj (h⁻¹, i) (1, i') := by
    simpa [mul_inv_cancel, mul_one] using Z.left_inv h h⁻¹ 1 i i'
  simp only [Matrix.conjTranspose_apply, groupAlg_star_coeff, graphLeftMat,
    FreeGBipartiteGraph.swap, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.equivFunOnFinite_symm_apply_apply, inv_inv]
  by_cases hadj : Z.adj (1, i) (h, i') <;> simp [hadj, hiff.mp, mt hiff.mpr]

/-- Adjoint of `graphRightMat Z` equals `graphRightMat Z.swap`. -/
lemma conjTranspose_graphRightMat {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) : (graphRightMat Z)ᴴ = graphRightMat Z.swap := by
  let _ := Z.decAdj; ext j' j h
  have hiff : Z.adj (1, j) (h⁻¹, j') ↔ Z.adj (h, j) (1, j') := by
    simpa [inv_mul_cancel, mul_one] using Z.left_inv h⁻¹ h 1 j j'
  simp only [Matrix.conjTranspose_apply, groupAlg_star_coeff, graphRightMat,
    FreeGBipartiteGraph.swap, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases hadj : Z.adj (1, j) (h⁻¹, j') <;> simp [hadj, hiff.mp, mt hiff.mpr]

/-- Taking the conjugate transpose preserves `IsBlockDiagCopy`. -/
lemma isBlockDiagCopy_conjTranspose {G : Type*} [Group G] {m n bm bn : ℕ}
    {hbm : 0 < bm} {hbn : 0 < bn} {B : RMat G bm bn} {M : RMat G m n}
    (h : IsBlockDiagCopy hbm hbn B M) : IsBlockDiagCopy hbn hbm Bᴴ Mᴴ := by
  intro i j; simp only [Matrix.conjTranspose_apply, h j i, eq_comm]; split_ifs <;> simp

/-- Reindex `matWt` across arbitrary row and column equivalences. -/
lemma matWt_eq_sum_reindex {G : Type*} {m1 m2 : ℕ} {ι1 ι2 : Type*} [Fintype ι1] [Fintype ι2]
    (e1 : Fin m1 ≃ ι1) (e2 : Fin m2 ≃ ι2) (X : RMat G m1 m2) :
    matWt X = ∑ p1 : ι1, ∑ p2 : ι2, (X (e1.symm p1) (e2.symm p2)).coeff.support.card := by
  simp only [matWt]
  exact Fintype.sum_equiv e1 _ _ fun _ => Fintype.sum_equiv e2 _ _ fun _ => by simp

/-- Division-remainder equivalence `Fin m ≃ Fin k × Fin a` when `m = k * a` and `0 < a`. -/
def divModEquiv {m k a : ℕ} (hm : m = k * a) (ha : 0 < a) : Fin m ≃ Fin k × Fin a where
  toFun i := (⟨i.val / a, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩,
    ⟨i.val % a, Nat.mod_lt _ ha⟩)
  invFun p := ⟨p.1.val * a + p.2.val, by
    have : p.1.val * a + a ≤ m := by
      rw [hm]; simpa [add_mul, one_mul] using Nat.mul_le_mul_right a p.1.isLt
    omega⟩
  left_inv i := Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod i.val a)
  right_inv p := Prod.ext
    (Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt p.2.isLt, add_zero]))
    (Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]))

/-- Extract the `(p1, p2)` sub-block of an `m1 × m2` matrix under block equivalences. -/
def subMat {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ} (e1 : Fin m1 ≃ Fin k1 × Fin a1)
    (e2 : Fin m2 ≃ Fin k2 × Fin a2) (X : RMat G m1 m2) (p1 : Fin k1) (p2 : Fin k2) :
    RMat G a1 a2 := fun r c => X (e1.symm (p1, r)) (e2.symm (p2, c))

/-- Assemble a matrix from its `(p1, p2)` sub-blocks. -/
def assembleMat {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ} (e1 : Fin m1 ≃ Fin k1 × Fin a1)
    (e2 : Fin m2 ≃ Fin k2 × Fin a2) (F : Fin k1 → Fin k2 → RMat G a1 a2) : RMat G m1 m2 :=
  fun i j => F (e1 i).1 (e2 j).1 (e1 i).2 (e2 j).2

private lemma divMod_symm_dm {m k a : ℕ} (hm : m = k * a) (ha : 0 < a) (p : Fin k) (r : Fin a) :
    ((divModEquiv hm ha).symm (p, r)).val / a = p.val ∧
    ((divModEquiv hm ha).symm (p, r)).val % a = r.val := by
  have h := (divModEquiv hm ha).apply_symm_apply (p, r)
  exact ⟨by simpa [divModEquiv] using congrArg (fun x : Fin k × Fin a => x.1.val) h,
    by simpa [divModEquiv] using congrArg (fun x : Fin k × Fin a => x.2.val) h⟩

private lemma subMat_assembleMat {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ}
    (e1 : Fin m1 ≃ Fin k1 × Fin a1) (e2 : Fin m2 ≃ Fin k2 × Fin a2)
    (F : Fin k1 → Fin k2 → RMat G a1 a2) (p1 : Fin k1) (p2 : Fin k2) :
    subMat e1 e2 (assembleMat e1 e2 F) p1 p2 = F p1 p2 := by ext r c; simp [subMat, assembleMat]

private lemma subMat_add {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ} (e1 : Fin m1 ≃ Fin k1 × Fin a1)
    (e2 : Fin m2 ≃ Fin k2 × Fin a2) (A B : RMat G m1 m2) (p1 : Fin k1) (p2 : Fin k2) :
    subMat e1 e2 (A + B) p1 p2 = subMat e1 e2 A p1 p2 + subMat e1 e2 B p1 p2 := rfl

private lemma subMat_conjTranspose {G : Type*} [Group G] {m1 m2 k1 k2 a1 a2 : ℕ}
    (e1 : Fin m1 ≃ Fin k1 × Fin a1) (e2 : Fin m2 ≃ Fin k2 × Fin a2)
    (X : RMat G m1 m2) (p1 : Fin k1) (p2 : Fin k2) :
    subMat e2 e1 Xᴴ p2 p1 = (subMat e1 e2 X p1 p2)ᴴ := rfl

private lemma matWt_eq_sum_subMat {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ}
    (e1 : Fin m1 ≃ Fin k1 × Fin a1) (e2 : Fin m2 ≃ Fin k2 × Fin a2) (X : RMat G m1 m2) :
    matWt X = ∑ p1 : Fin k1, ∑ p2 : Fin k2, matWt (subMat e1 e2 X p1 p2) := by
  rw [matWt_eq_sum_reindex e1 e2 X, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [matWt, subMat, Fintype.sum_prod_type]; exact Finset.sum_comm

private lemma matWt_subMat_le {G : Type*} {m1 m2 k1 k2 a1 a2 : ℕ}
    (e1 : Fin m1 ≃ Fin k1 × Fin a1) (e2 : Fin m2 ≃ Fin k2 × Fin a2) (X : RMat G m1 m2)
    (p1 : Fin k1) (p2 : Fin k2) : matWt (subMat e1 e2 X p1 p2) ≤ matWt X := by
  rw [matWt_eq_sum_subMat e1 e2 X]
  exact le_trans
    (Finset.single_le_sum (f := fun q2 => matWt (subMat e1 e2 X p1 q2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p2))
    (Finset.single_le_sum (f := fun q1 => ∑ q2, matWt (subMat e1 e2 X q1 q2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p1))

private lemma subMat_mul_left_blockDiag {G : Type*} [Group G] {m1 n1 m2 k1 k2 a1 a0 b : ℕ}
    (hm1 : m1 = k1 * a1) (hn1 : n1 = k1 * a0) (ha1 : 0 < a1) (ha0 : 0 < a0)
    (e2 : Fin m2 ≃ Fin k2 × Fin b) (B1 : RMat G a1 a0) (M1 : RMat G m1 n1)
    (hM1 : IsBlockDiagCopy ha1 ha0 B1 M1) (U : RMat G n1 m2) (p1 : Fin k1) (p2 : Fin k2) :
    subMat (divModEquiv hm1 ha1) e2 (M1 * U) p1 p2 =
      B1 * subMat (divModEquiv hn1 ha0) e2 U p1 p2 := by
  let eM1 := divModEquiv hm1 ha1; let eN1 := divModEquiv hn1 ha0
  funext r c; simp only [subMat, Matrix.mul_apply]
  rw [Fintype.sum_equiv eN1 _ (fun q =>
    M1 (eM1.symm (p1, r)) (eN1.symm q) * U (eN1.symm q) (e2.symm (p2, c)))
    (fun _ => by simp [eM1, eN1]), Fintype.sum_prod_type, Finset.sum_eq_single p1]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have h1 := divMod_symm_dm hm1 ha1 p1 r; have h2 := divMod_symm_dm hn1 ha0 p1 s
    dsimp only [eM1, eN1]
    rw [hM1, h1.1, h2.1]; simp only [ite_true]
    rw [show (⟨((divModEquiv hm1 ha1).symm (p1, r)).val % a1, Nat.mod_lt _ ha1⟩ : Fin a1) = r from
          Fin.ext h1.2,
        show (⟨((divModEquiv hn1 ha0).symm (p1, s)).val % a0, Nat.mod_lt _ ha0⟩ : Fin a0) = s from
          Fin.ext h2.2]
  · intro q _ hq; refine Finset.sum_eq_zero fun s _ => ?_
    have h1 := divMod_symm_dm hm1 ha1 p1 r; have h2 := divMod_symm_dm hn1 ha0 q s
    dsimp only [eM1, eN1]
    rw [hM1, h1.1, h2.1]; simp [show p1.val ≠ q.val from fun hv => hq (Fin.ext hv).symm]
  · intro hm; exact (hm (Finset.mem_univ p1)).elim

private lemma subMat_mul_right_blockDiag {G : Type*} [Group G] {m1 m2 n2 k1 k2 a b0 b1 : ℕ}
    (hm2 : m2 = k2 * b0) (hn2 : n2 = k2 * b1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (e1 : Fin m1 ≃ Fin k1 × Fin a) (B2 : RMat G b0 b1) (M2 : RMat G m2 n2)
    (hM2 : IsBlockDiagCopy hb0 hb1 B2 M2) (V : RMat G m1 m2) (p1 : Fin k1) (p2 : Fin k2) :
    subMat e1 (divModEquiv hn2 hb1) (V * M2) p1 p2 =
      subMat e1 (divModEquiv hm2 hb0) V p1 p2 * B2 := by
  have hL := subMat_mul_left_blockDiag hn2 hm2 hb1 hb0 e1 B2ᴴ M2ᴴ
    (isBlockDiagCopy_conjTranspose hM2) Vᴴ p2 p1
  rw [← Matrix.conjTranspose_mul, subMat_conjTranspose, subMat_conjTranspose] at hL
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hL

/-- Bundled Theorem III.3 block cell `(A, B)` with expansion and quantitative cleaning up to `T0`. -/
structure BlockCell (G : Type) [Group G] [Fintype G] [DecidableEq G] (T0 : ℝ) where
  /-- Cell block dimensions `(a0, a1, b0, b1)` and positivity proofs. -/
  (a0 a1 b0 b1 : ℕ) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
  /-- Left and right cell incidence matrices `A` and `B`. -/
  (A : RMat G a1 a0) (B : RMat G b0 b1)
  /-- Single-cell left and right expansion (`90 |W| ≤ |A W|` and `90 |W| ≤ |W B|`). -/
  hExp : ∀ W : RMat G a0 b0, (matWt W : ℝ) ≤ T0 →
    90 * matWt W ≤ matWt (A * W) ∧ 90 * matWt W ≤ matWt (W * B)
  /-- Single-cell quantitative cleaning with factor `24` and symmetric gauge bound `90 |Z|`. -/
  hClean : ∀ (U : RMat G a0 b1) (V : RMat G a1 b0), (matWt U + matWt V : ℝ) ≤ T0 →
    ∃ Z : RMat G a0 b0,
      24 * (matWt (U + Z * B) + matWt (V + A * Z)) ≤ matWt (A * U + V * B) ∧
      90 * matWt Z ≤ (matWt U + matWt V) + (matWt (U + Z * B) + matWt (V + A * Z))

/-- Dual `BlockCell` on `(Bᴴ, Aᴴ)` obtained by transposing inputs and outputs via `ᴴ`. -/
def BlockCell.adj {G : Type} [Group G] [Fintype G] [DecidableEq G] {T0 : ℝ}
    (C : BlockCell G T0) : BlockCell G T0 where
  a0 := C.b0; a1 := C.b1; b0 := C.a0; b1 := C.a1
  ha0 := C.hb0; ha1 := C.hb1; hb0 := C.ha0; hb1 := C.ha1
  A := C.Bᴴ; B := C.Aᴴ
  hExp W hW := by
    have h := C.hExp Wᴴ (by simpa using hW)
    exact ⟨by simpa [← matWt_conjTranspose (C.Bᴴ * W), Matrix.conjTranspose_mul] using h.2,
      by simpa [← matWt_conjTranspose (W * C.Aᴴ), Matrix.conjTranspose_mul] using h.1⟩
  hClean U V hUV := by
    obtain ⟨Zd, h1, h2⟩ := C.hClean Vᴴ Uᴴ (by simpa [add_comm] using hUV)
    have hw1 : matWt (Vᴴ + Zd * C.B) = matWt (V + C.Bᴴ * Zdᴴ) := by
      rw [← matWt_conjTranspose]; simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
    have hw2 : matWt (Uᴴ + C.A * Zd) = matWt (U + Zdᴴ * C.Aᴴ) := by
      rw [← matWt_conjTranspose]; simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
    have hws : matWt (C.A * Vᴴ + Uᴴ * C.B) = matWt (C.Bᴴ * U + V * C.Aᴴ) := by
      rw [← matWt_conjTranspose]
      simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm]
    rw [hw1, hw2, hws] at h1; rw [hw1, hw2, matWt_conjTranspose, matWt_conjTranspose] at h2
    exact ⟨Zdᴴ, by omega, by rw [matWt_conjTranspose]; omega⟩

/-- Block-diagonal lifting of Theorem III.3 quantitative cleaning for a `BlockCell`. -/
lemma blockDiag_clean {G : Type} [Group G] [Fintype G] [DecidableEq G] {T0 : ℝ}
    (C : BlockCell G T0) {m1 n1 m2 n2 k1 k2 : ℕ}
    (hm1 : m1 = k1 * C.a1) (hn1 : n1 = k1 * C.a0) (hm2 : m2 = k2 * C.b0) (hn2 : n2 = k2 * C.b1)
    (M1 : RMat G m1 n1) (M2 : RMat G m2 n2)
    (hM1 : IsBlockDiagCopy C.ha1 C.ha0 C.A M1) (hM2 : IsBlockDiagCopy C.hb0 C.hb1 C.B M2)
    (U : RMat G n1 n2) (V : RMat G m1 m2) (hUV : (matWt U + matWt V : ℝ) ≤ T0) :
    ∃ Z : RMat G n1 m2,
      24 * (matWt (U + Z * M2) + matWt (V + M1 * Z)) ≤ matWt (M1 * U + V * M2) ∧
      90 * matWt Z ≤ (matWt U + matWt V) + (matWt (U + Z * M2) + matWt (V + M1 * Z)) := by
  let eM1 := divModEquiv hm1 C.ha1; let eN1 := divModEquiv hn1 C.ha0
  let eM2 := divModEquiv hm2 C.hb0; let eN2 := divModEquiv hn2 C.hb1
  choose Zblk hZ1 hZ2 using fun p1 p2 =>
    C.hClean (subMat eN1 eN2 U p1 p2) (subMat eM1 eM2 V p1 p2) (by
      have h1 : (matWt (subMat eN1 eN2 U p1 p2) : ℝ) ≤ matWt U :=
        Nat.cast_le.mpr (matWt_subMat_le eN1 eN2 U p1 p2)
      have h2 : (matWt (subMat eM1 eM2 V p1 p2) : ℝ) ≤ matWt V :=
        Nat.cast_le.mpr (matWt_subMat_le eM1 eM2 V p1 p2)
      linarith)
  let Z := assembleMat eN1 eM2 Zblk
  refine ⟨Z, ?_, ?_⟩
  · rw [matWt_eq_sum_subMat eN1 eN2 (U + Z * M2), matWt_eq_sum_subMat eM1 eM2 (V + M1 * Z),
      matWt_eq_sum_subMat eM1 eN2 (M1 * U + V * M2)]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => ?_
    dsimp only [eM1, eN1, eM2, eN2, Z]
    rw [subMat_add, subMat_add, subMat_add,
      subMat_mul_right_blockDiag hm2 hn2 C.hb0 C.hb1 _ C.B M2 hM2,
      subMat_mul_left_blockDiag hm1 hn1 C.ha1 C.ha0 _ C.A M1 hM1,
      subMat_mul_left_blockDiag hm1 hn1 C.ha1 C.ha0 _ C.A M1 hM1,
      subMat_mul_right_blockDiag hm2 hn2 C.hb0 C.hb1 _ C.B M2 hM2, subMat_assembleMat]
    exact hZ1 p1 p2
  · rw [matWt_eq_sum_subMat eN1 eM2 Z, matWt_eq_sum_subMat eN1 eN2 U,
      matWt_eq_sum_subMat eM1 eM2 V, matWt_eq_sum_subMat eN1 eN2 (U + Z * M2),
      matWt_eq_sum_subMat eM1 eM2 (V + M1 * Z)]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => ?_
    dsimp only [eM1, eN1, eM2, eN2, Z]
    rw [subMat_add, subMat_add, subMat_mul_right_blockDiag hm2 hn2 C.hb0 C.hb1 _ C.B M2 hM2,
      subMat_mul_left_blockDiag hm1 hn1 C.ha1 C.ha0 _ C.A M1 hM1, subMat_assembleMat]
    exact hZ2 p1 p2

/-- Block-diagonal left expansion (`90 |W| ≤ |M1 W|`) for a `BlockCell`. -/
lemma blockDiag_expand_left {G : Type} [Group G] [Fintype G] [DecidableEq G] {T0 : ℝ}
    (C : BlockCell G T0) {m1 n1 n2 k1 k2 : ℕ}
    (hm1 : m1 = k1 * C.a1) (hn1 : n1 = k1 * C.a0) (hn2 : n2 = k2 * C.b0)
    (M1 : RMat G m1 n1) (hM1 : IsBlockDiagCopy C.ha1 C.ha0 C.A M1)
    (W : RMat G n1 n2) (hW : (matWt W : ℝ) ≤ T0) : 90 * matWt W ≤ matWt (M1 * W) := by
  let eM1 := divModEquiv hm1 C.ha1; let eN1 := divModEquiv hn1 C.ha0
  let eN2 := divModEquiv hn2 C.hb0
  rw [matWt_eq_sum_subMat eN1 eN2 W, matWt_eq_sum_subMat eM1 eN2 (M1 * W)]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ => ?_
  rw [subMat_mul_left_blockDiag hm1 hn1 C.ha1 C.ha0 eN2 C.A M1 hM1]
  exact (C.hExp _ (le_trans (Nat.cast_le.mpr (matWt_subMat_le eN1 eN2 W p1 p2)) hW)).1

/-- Family of `BlockCell` witnesses covering every staircase level pair `(a, b)` of `(M1, M2)`. -/
def HasBlockCells {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {D : ℕ} {n : Fin (D + 1) → ℕ} (T0 : ℝ)
    (M1 M2 : (a : Fin D) → RMat G (n a.castSucc) (n a.succ)) : Prop :=
  ∀ a b : Fin D, ∃ (C : BlockCell G T0) (k1 k2 : ℕ),
    n a.castSucc = k1 * C.a1 ∧ n a.succ = k1 * C.a0 ∧
    n b.castSucc = k2 * C.b0 ∧ n b.succ = k2 * C.b1 ∧
    IsBlockDiagCopy C.ha1 C.ha0 C.A (M1 a) ∧ IsBlockDiagCopy C.hb0 C.hb1 C.B (M2 b)

end
end FastQLDPC
end
