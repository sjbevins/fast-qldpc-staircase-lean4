module

public import FastQLDPC.Spec
public import FastQLDPC.Algebra.Defs

set_option autoImplicit false

/-!
# Proposition II.1: Cyclic-Trace Adjoint Duality

Proves `HasZDistance H₁ H₂ d ↔ HasXDistance H₂ H₁ d` via the involutive
conjugate-transpose map `A ↦ Aᴴ` over `𝔽₂[G]` (`Matrix.conjTranspose_mul`).
-/

@[expose] public section

namespace FastQLDPC

open Matrix

noncomputable section

private lemma cocycle_iff_cycle {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (p : RMat G n1 n2 × RMat G m1 m2) :
    (lpCobdry2 H1 H2 p = 0 ∧ ∀ V, lpCobdry1 H1 H2 V ≠ p) ↔
    (lpDel1 H2 H1 (p.1ᴴ, p.2ᴴ) = 0 ∧ ∀ W, lpDel2 H2 H1 W ≠ (p.1ᴴ, p.2ᴴ)) := by
  have hker : lpCobdry2 H1 H2 p = 0 ↔ lpDel1 H2 H1 (p.1ᴴ, p.2ᴴ) = 0 := by
    constructor <;> intro h <;>
      simpa [lpCobdry2, lpDel1, Matrix.conjTranspose_add, Matrix.conjTranspose_mul] using
        congrArg Matrix.conjTranspose h
  have him : (∀ V, lpCobdry1 H1 H2 V ≠ p) ↔ (∀ W, lpDel2 H2 H1 W ≠ (p.1ᴴ, p.2ᴴ)) := by
    constructor
    · intro h W hW
      apply h Wᴴ
      rcases Prod.mk.inj hW with ⟨h1, h2⟩
      exact Prod.ext
        (by simpa [lpCobdry1, lpDel2, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1)
        (by simpa [lpCobdry1, lpDel2, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h2)
    · intro h V hV
      apply h Vᴴ
      rcases Prod.mk.inj hV with ⟨h1, h2⟩
      exact Prod.ext
        (by simpa [lpCobdry1, lpDel2, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1)
        (by simpa [lpCobdry1, lpDel2, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h2)
  exact and_congr hker him

/-- **Proposition II.1 (Adjoint Duality)**: for every `(H₁, H₂)` over `𝔽₂[G]`,
    `d_Z(LP_G(H₁, H₂)) = d ↔ d_X(LP_G(H₂, H₁)) = d`. -/
theorem adjoint_duality {G : Type} [Group G] {m1 n1 m2 n2 d : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) :
    HasZDistance H1 H2 d ↔ HasXDistance H2 H1 d := by
  constructor
  · rintro ⟨⟨p, hp, hwt⟩, hmin⟩
    refine ⟨⟨(p.1ᴴ, p.2ᴴ), (cocycle_iff_cycle H1 H2 p).mp hp, by simpa [pairWt] using hwt⟩, ?_⟩
    intro q hq
    have hp' := (cocycle_iff_cycle H1 H2 (q.1ᴴ, q.2ᴴ)).mpr (by simpa using hq)
    simpa [pairWt] using hmin (q.1ᴴ, q.2ᴴ) hp'
  · rintro ⟨⟨q, hq, hwt⟩, hmin⟩
    refine ⟨⟨(q.1ᴴ, q.2ᴴ), (cocycle_iff_cycle H1 H2 (q.1ᴴ, q.2ᴴ)).mpr (by simpa using hq),
      by simpa [pairWt] using hwt⟩, ?_⟩
    intro p hp
    simpa [pairWt] using hmin (p.1ᴴ, p.2ᴴ) ((cocycle_iff_cycle H1 H2 p).mp hp)

end

end FastQLDPC
end
