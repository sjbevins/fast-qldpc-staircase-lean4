module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
set_option autoImplicit false

/-!
# Linear-Size, Logarithmic-Depth qLDPC Codes: Specification

Self-contained definitions and formal statement of **Theorem 1** of
*Linear-Size, Logarithmic-Depth qLDPC Codes with Almost-Linear Distance*.
Contains definitions and statements only (no proof tactics).

## Main results

* `FastQLDPC.HLMRZLosslessFactory` — Explicit hypothesis encapsulating the
  FOCS 2025 free `PSL₂(𝔽_q)` two-sided lossless vertex expander construction
  (`arXiv:2504.15087`).
* `FastQLDPC.MainTheorem` — Full statement of Theorem 1.
-/
@[expose] public section
namespace FastQLDPC
open Matrix
noncomputable section

/-! ## Binary Group Algebra `𝔽₂[G]` and Lifted Products `LP_G(H₁, H₂)` -/
section LiftedProduct
/-- Binary group algebra `𝔽₂[G]` (`MonoidAlgebra (ZMod 2) G`). -/
abbrev GroupAlg (G : Type*) := MonoidAlgebra (ZMod 2) G
/-- Anti-involution `(a*)_g = a_{g⁻¹}` on `𝔽₂[G]`, enabling `Matrix.conjTranspose` (`ᴴ`). -/
instance instStarGroupAlg {G : Type*} [Group G] : Star (GroupAlg G) :=
  ⟨MonoidAlgebra.mapDomain (·⁻¹)⟩
/-- `m × n` matrix over `𝔽₂[G]` (`Matrix`). -/
abbrev RMat (G : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) (GroupAlg G)
/-- Exact bit Hamming weight of an `𝔽₂[G]`-matrix via `Finsupp.support.card`. -/
def matWt {G : Type*} {m n : ℕ} (A : RMat G m n) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j).coeff.support.card
/-- Boundary map `∂₂(W) = (W H₂, H₁ W)` from `C₂` to `C₁ = Q00 ⊕ Q11`. -/
def lpDel2 {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (W : RMat G n1 m2) :
    RMat G n1 n2 × RMat G m1 m2 :=
  (W * H2, H1 * W)
/-- Boundary map `∂₁(X, Y) = H₁ X + Y H₂` from `C₁` to `C₀`. -/
def lpDel1 {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (p : RMat G n1 n2 × RMat G m1 m2) :
    RMat G m1 n2 :=
  H1 * p.1 + p.2 * H2
/-- Coboundary map `∂₁ᵀ(V) = (H₁ᴴ V, V H₂ᴴ)` from `C₀` to `C₁`. -/
def lpCobdry1 {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (V : RMat G m1 n2) :
    RMat G n1 n2 × RMat G m1 m2 :=
  (H1ᴴ * V, V * H2ᴴ)
/-- Coboundary map `∂₂ᵀ(U, U') = U H₂ᴴ + H₁ᴴ U'` from `C₁` to `C₂`. -/
def lpCobdry2 {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (p : RMat G n1 n2 × RMat G m1 m2) :
    RMat G n1 m2 :=
  p.1 * H2ᴴ + H1ᴴ * p.2
/-- Total exact bit Hamming weight `|X| + |Y|` of a 1-chain `(X, Y) ∈ C₁`. -/
def pairWt {G : Type*} {m1 n1 m2 n2 : ℕ} (p : RMat G n1 n2 × RMat G m1 m2) : ℕ :=
  matWt p.1 + matWt p.2
/-- Exact `X`-distance `d_X(LP_G(H₁, H₂)) = d` (attained minimum on `ker ∂₁ \ im ∂₂`). -/
def HasXDistance {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (d : ℕ) : Prop :=
  let IsCycle p := lpDel1 H1 H2 p = 0 ∧ ∀ W, lpDel2 H1 H2 W ≠ p
  (∃ p, IsCycle p ∧ pairWt p = d) ∧ (∀ p, IsCycle p → d ≤ pairWt p)
/-- Exact `Z`-distance `d_Z(LP_G(H₁, H₂)) = d` (attained minimum on `ker ∂₂ᵀ \ im ∂₁ᵀ`). -/
def HasZDistance {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (d : ℕ) : Prop :=
  let IsCocycle p := lpCobdry2 H1 H2 p = 0 ∧ ∀ V, lpCobdry1 H1 H2 V ≠ p
  (∃ p, IsCocycle p ∧ pairWt p = d) ∧ (∀ p, IsCocycle p → d ≤ pairWt p)
/-- Canonical `+1`-sign `X`-stabilizer generator attached to basis 2-cell `(i, j, g)`. -/
def lpXGen {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (i : Fin n1) (j : Fin m2) (g : G) :
    RMat G n1 n2 × RMat G m1 m2 :=
  lpDel2 H1 H2 (Matrix.single i j (MonoidAlgebra.single g 1))
/-- Canonical `+1`-sign `Z`-stabilizer generator attached to basis 0-cell `(i, j, g)`. -/
def lpZGen {G : Type*} [Group G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (i : Fin m1) (j : Fin n2) (g : G) :
    RMat G n1 n2 × RMat G m1 m2 :=
  lpCobdry1 H1 H2 (Matrix.single i j (MonoidAlgebra.single g 1))
/-- Bounded LDPC locality: every canonical generator has weight `≤ w0`, and every qubit in
    `Q00 ⊕ Q11` participates in at most `q0` canonical generators in total. -/
def HasBoundedLocality {G : Type*} [Group G] [Fintype G] {m1 n1 m2 n2 : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2) (w0 q0 : ℕ) : Prop :=
  (∀ i j g, pairWt (lpXGen H1 H2 i j g) ≤ w0) ∧
  (∀ i j g, pairWt (lpZGen H1 H2 i j g) ≤ w0) ∧
  (∀ (a : Fin n1) (b : Fin n2) (h : G),
    (Finset.univ.filter fun t : Fin n1 × Fin m2 × G =>
      ((lpXGen H1 H2 t.1 t.2.1 t.2.2).1 a b).coeff h ≠ 0).card +
    (Finset.univ.filter fun t : Fin m1 × Fin n2 × G =>
      ((lpZGen H1 H2 t.1 t.2.1 t.2.2).1 a b).coeff h ≠ 0).card ≤ q0) ∧
  (∀ (a : Fin m1) (b : Fin m2) (h : G),
    (Finset.univ.filter fun t : Fin n1 × Fin m2 × G =>
      ((lpXGen H1 H2 t.1 t.2.1 t.2.2).2 a b).coeff h ≠ 0).card +
    (Finset.univ.filter fun t : Fin m1 × Fin n2 × G =>
      ((lpZGen H1 H2 t.1 t.2.1 t.2.2).2 a b).coeff h ≠ 0).card ≤ q0)
end LiftedProduct

/-! ## Hilbert Space `EuclideanSpace ℂ (Fin N → ZMod 2)` and Unitary / Clifford Circuits -/
section QuantumCircuits
/-- `N`-qubit Hilbert space `(ℂ²)^{⊗ N}` via `EuclideanSpace ℂ`. -/
abbrev QState (N : ℕ) := EuclideanSpace ℂ (Fin N → ZMod 2)
/-- Unsigned `X`-type Pauli operator `X(a) |x⟩ = |x + a⟩`. -/
def pauliXOp {N : ℕ} (a : Fin N → ZMod 2) (ψ : QState N) : QState N :=
  WithLp.toLp 2 fun x => ψ (x + a)
/-- Unsigned `Z`-type Pauli operator `Z(b) |x⟩ = (-1)^{b ⬝ᵥ x} |x⟩` via `dotProduct`. -/
def pauliZOp {N : ℕ} (b : Fin N → ZMod 2) (ψ : QState N) : QState N :=
  WithLp.toLp 2 fun x => (if dotProduct b x = 0 then (1 : ℂ) else -1) * ψ x
/-- Convert a 1-chain `(X, Y)` to an `N`-bit vector over `ZMod 2` via qubit bijection `idx`. -/
def chainToBits {G : Type*} {m1 n1 m2 n2 N : ℕ}
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (p : RMat G n1 n2 × RMat G m1 m2) : Fin N → ZMod 2 :=
  fun q => match idx q with
    | Sum.inl (i, j, g) => (p.1 i j).coeff g
    | Sum.inr (i, j, g) => (p.2 i j).coeff g
/-- Exact `+1`-sign CSS code space fixed with eigenvalue `+1` by `+X(∂₂ W)` and `+Z(∂₁ᵀ V)`. -/
def InPlusOneCodeSpace {G : Type*} [Group G] {m1 n1 m2 n2 N : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2)
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (ψ : QState N) : Prop :=
  (∀ W, pauliXOp (chainToBits idx (lpDel2 H1 H2 W)) ψ = ψ) ∧
  (∀ V, pauliZOp (chainToBits idx (lpCobdry1 H1 H2 V)) ψ = ψ)
/-- A 1-qubit `U(2)` or 2-qubit `U(4)` gate via `Matrix.unitaryGroup`. -/
inductive LocalGate (N : ℕ) where
  | single (q : Fin N) (U : Matrix.unitaryGroup (ZMod 2) ℂ)
  | two (q1 q2 : Fin N) (hne : q1 ≠ q2) (U : Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ)
/-- Qubit support of a local gate. -/
def LocalGate.support {N : ℕ} : LocalGate N → Finset (Fin N)
  | .single q _ => {q}
  | .two q1 q2 _ _ => {q1, q2}
/-- Action of a 1- or 2-qubit unitary gate on `QState N`. -/
def applyLocalGate {N : ℕ} (g : LocalGate N) (ψ : QState N) : QState N :=
  match g with
  | .single q U =>
    WithLp.toLp 2 fun x => ∑ b : ZMod 2, U.1 (x q) b * ψ (Function.update x q b)
  | .two q1 q2 _ U =>
    WithLp.toLp 2 fun x => ∑ p : ZMod 2 × ZMod 2,
      U.1 (x q1, x q2) p * ψ (Function.update (Function.update x q1 p.1) q2 p.2)
/-- Parallel depth-1 layer of pairwise-disjoint 1- and 2-qubit unitary gates. -/
structure GateLayer (N : ℕ) where
  /-- Gates executed in parallel during this layer. -/
  gates : List (LocalGate N)
  /-- Pairwise disjointness of qubit supports within the layer. -/
  disjoint : gates.Pairwise (fun g1 g2 => Disjoint g1.support g2.support)
/-- Zero-workspace two-qubit unitary circuit (`depth = C.length`). -/
abbrev TwoQubitCircuit (N : ℕ) := List (GateLayer N)
/-- Total gate count across all layers of a circuit. -/
def TwoQubitCircuit.gateCount {N : ℕ} (C : TwoQubitCircuit N) : ℕ :=
  (C.map (·.gates.length)).sum
/-- Unitary action of `C` on `QState N`. -/
def applyCircuit {N : ℕ} (C : TwoQubitCircuit N) (ψ : QState N) : QState N :=
  C.foldl (fun s L => L.gates.foldl (fun s' g => applyLocalGate g s') s) ψ
/-- Elementary Hadamard matrix `(1/√2) [[1, 1], [1, -1]]`. -/
def hadMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => ((Real.sqrt 2 : ℂ)⁻¹) * (if a * b = 1 then -1 else 1)
/-- Elementary phase matrix `S = diag(1, i)`. -/
def phaseMat : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => if a = b then (if a = 1 then Complex.I else 1) else 0
/-- Elementary CNOT matrix `|c, t⟩ ↦ |c, c + t⟩`. -/
def cnotMat : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  Matrix.of fun p q => if q.1 = p.1 ∧ q.2 = p.1 + p.2 then 1 else 0
/-- Predicate asserting every gate in `C` is an elementary Clifford gate (`H`, `S`, or `CNOT`). -/
def IsCliffordCircuit {N : ℕ} (C : TwoQubitCircuit N) : Prop :=
  ∀ L ∈ C, ∀ g ∈ L.gates, match g with
    | .single _ U => U.1 = hadMat ∨ U.1 = phaseMat
    | .two _ _ _ U => U.1 = cnotMat
/-- Embed a `K`-qubit state into `N` qubits with all non-logical qubits initialized in `|0⟩`. -/
def padZero {K N : ℕ} (loc : Fin K ↪ Fin N) (ψ : QState K) : QState N :=
  WithLp.toLp 2 fun x =>
    if ∀ q : Fin N, (∀ k : Fin K, loc k ≠ q) → x q = 0 then ψ (x ∘ loc) else 0
/-- Exact zero-workspace unitary encoder: `U ∘ padZero loc` maps `QState K` isometrically
    (via `inner ℂ`) and surjectively onto `InPlusOneCodeSpace`. -/
def IsZeroWorkspaceEncoder {G : Type*} [Group G] {m1 n1 m2 n2 N K : ℕ}
    (H1 : RMat G m1 n1) (H2 : RMat G m2 n2)
    (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
    (loc : Fin K ↪ Fin N) (U : TwoQubitCircuit N) : Prop :=
  (∀ ψ : QState K, InPlusOneCodeSpace H1 H2 idx (applyCircuit U (padZero loc ψ))) ∧
  (∀ φ : QState N, InPlusOneCodeSpace H1 H2 idx φ →
    ∃ ψ : QState K, applyCircuit U (padZero loc ψ) = φ) ∧
  (∀ ψ₁ ψ₂ : QState K,
    @inner ℂ _ _ (applyCircuit U (padZero loc ψ₁)) (applyCircuit U (padZero loc ψ₂)) =
      @inner ℂ _ _ ψ₁ ψ₂)
end QuantumCircuits

/-! ## Free-`G` Bipartite Expanders and Lossless Expander Hypothesis -/
section ExternalHypothesis
/-- Simple bipartite graph on `(G × Fin dL) ⊔ (G × Fin dR)` with free left `G`-equivariance. -/
structure FreeGBipartiteGraph (G : Type*) [Group G] (dL dR : ℕ) where
  /-- Adjacency relation between left and right vertices. -/
  adj : (G × Fin dL) → (G × Fin dR) → Prop
  /-- Decidability of adjacency. -/
  decAdj : DecidableRel adj
  /-- Free left `G`-equivariance of edges. -/
  left_inv : ∀ (g h1 h2 : G) (i : Fin dL) (j : Fin dR),
    adj (g * h1, i) (g * h2, j) ↔ adj (h1, i) (h2, j)
/-- Right neighborhood finset of a left vertex `u`. -/
def FreeGBipartiteGraph.rightNbrs {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (u : G × Fin dL) : Finset (G × Fin dR) :=
  letI := Z.decAdj; Finset.univ.filter (Z.adj u)
/-- Left neighborhood finset of a right vertex `v`. -/
def FreeGBipartiteGraph.leftNbrs {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (v : G × Fin dR) : Finset (G × Fin dL) :=
  letI := Z.decAdj; Finset.univ.filter (fun u => Z.adj u v)
/-- Biregularity `(wL, wR)` of a free-`G` bipartite graph. -/
def FreeGBipartiteGraph.IsBiregular {G : Type*} [Group G] [Fintype G] {dL dR : ℕ}
    (Z : FreeGBipartiteGraph G dL dR) (wL wR : ℕ) : Prop :=
  (∀ u, (Z.rightNbrs u).card = wL) ∧ (∀ v, (Z.leftNbrs v).card = wR)
/-- Two-sided `(c, ε)`-lossless vertex expansion via `Finset.biUnion`. -/
def FreeGBipartiteGraph.IsTwoSidedLossless {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {dL dR : ℕ} (Z : FreeGBipartiteGraph G dL dR) (wL wR : ℕ) (c ε : ℝ) : Prop :=
  (∀ S : Finset (G × Fin dL), (S.card : ℝ) < c * (Fintype.card G * dL : ℝ) →
    (1 - ε) * (wL : ℝ) * (S.card : ℝ) ≤ ((S.biUnion Z.rightNbrs).card : ℝ)) ∧
  (∀ T : Finset (G × Fin dR), (T.card : ℝ) < c * (Fintype.card G * dR : ℝ) →
    (1 - ε) * (wR : ℝ) * (T.card : ℝ) ≤ ((T.biUnion Z.leftNbrs).card : ℝ))
/-- Two-sided lossless free `PSL₂(𝔽_q)` expander family from
    Hsieh–Lubotzky–Mohanty–Reiner–Zhang (FOCS 2025, Theorems 2.2 & 3.5, `arXiv:2504.15087`):
    biregular bipartite expanders of order `|G q| = q(q²-1)/2` (division-free `2 |G q| + q = q³`)
    for primes `q ≡ 1 (mod 4 ∏ p)` with `q² > 4 ∏ p`. -/
def HLMRZLosslessFactory : Prop :=
  ∃ (G : ℕ → Type) (_ : ∀ q, Group (G q)) (_ : ∀ q, Fintype (G q)) (_ : ∀ q, DecidableEq (G q)),
    (∀ q, Nat.Prime q → 5 ≤ q → 2 * Fintype.card (G q) + q = q * q * q) ∧
    (∀ (ε β : ℝ), 0 < ε → ε ≤ 1 → 0 < β → β ≤ 1 →
      ∃ (r d0 : ℕ), 1 ≤ r ∧ 1 ≤ d0 ∧
      ∀ (dLg dRg : ℕ), d0 ≤ dLg → d0 ≤ dRg →
        β * (dRg : ℝ) ≤ (dLg : ℝ) → (dLg : ℝ) ≤ (β + ε) * (dRg : ℝ) →
        ∃ (c : ℝ) (DL DR : ℕ) (primes : List ℕ),
          0 < c ∧ 1 ≤ DL ∧ 1 ≤ DR ∧ DL * dLg = DR * dRg ∧
          (dLg = dRg → DL = DR) ∧ (dRg = 2 * dLg → DL = 2 * DR) ∧
          (∀ p ∈ primes, Nat.Prime p ∧ p % 4 = 1) ∧
          ∀ (q : ℕ), Nat.Prime q → 5 ≤ q →
            (∃ m : ℕ, 1 ≤ m ∧ q = 4 * primes.prod * m + 1) → 4 * primes.prod < q * q →
            ∃ Z : FreeGBipartiteGraph (G q) DL DR,
              Z.IsBiregular (r * dLg) (r * dRg) ∧
              Z.IsTwoSidedLossless (r * dLg) (r * dRg) c ε)
end ExternalHypothesis

/-! ## Main Theorem (Theorem 1) -/
section MainStatement
/-- **Theorem 1 (Linear-Size, Logarithmic-Depth qLDPC Codes with Almost-Linear Distance)**:
    Conditional solely on `HLMRZLosslessFactory`, there exist constants `c1, c2, c3, c4 > 0`
    and `w0, q0 ≥ 1`, and an infinite family of binary CSS codes `LP_G(H₁, H₂)` on `N → ∞`
    physical qubits achieving `K > N/13`, sharp two-sided distance `Θ(N / log₂² N)`, bounded
    locality `(w0, q0)`, an exact zero-workspace Clifford encoder of depth `≤ c3 log₂ N` and
    gate count `≤ c4 N`, and the matching causal light-cone lower bound `2^t ≥ min(d_X, d_Z)`. -/
abbrev MainTheorem : Prop :=
  HLMRZLosslessFactory →
  ∃ (c1 c2 c3 c4 : ℝ) (w0 q0 : ℕ),
    0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 1 ≤ w0 ∧ 1 ≤ q0 ∧
    ∀ (N0 : ℕ),
    ∃ (N K dX dZ : ℕ)
      (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (m1 n1 m2 n2 : ℕ) (H1 : RMat G m1 n1) (H2 : RMat G m2 n2)
      (idx : Fin N ≃ (Fin n1 × Fin n2 × G) ⊕ (Fin m1 × Fin m2 × G))
      (loc : Fin K ↪ Fin N) (U : TwoQubitCircuit N),
      N0 ≤ N ∧ 4 ≤ N ∧ 1 ≤ K ∧ 1 ≤ dX ∧ 1 ≤ dZ ∧
      N = (n1 * n2 + m1 * m2) * Fintype.card G ∧ N < 13 * K ∧
      HasXDistance H1 H2 dX ∧ HasZDistance H1 H2 dZ ∧
      c1 * (N : ℝ) ≤ (dX : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ∧
      (dX : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤ c2 * (N : ℝ) ∧
      c1 * (N : ℝ) ≤ (dZ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ∧
      (dZ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤ c2 * (N : ℝ) ∧
      HasBoundedLocality H1 H2 w0 q0 ∧
      IsCliffordCircuit U ∧ IsZeroWorkspaceEncoder H1 H2 idx loc U ∧
      (U.length : ℝ) ≤ c3 * Real.logb 2 (N : ℝ) ∧
      (U.gateCount : ℝ) ≤ c4 * (N : ℝ) ∧
      (∀ (loc' : Fin K ↪ Fin N) (V : TwoQubitCircuit N),
        IsZeroWorkspaceEncoder H1 H2 idx loc' V →
        min dX dZ ≤ 2 ^ V.length ∧ Real.logb 2 (min dX dZ : ℝ) ≤ (V.length : ℝ))
/-- Formal statement of **Theorem 1** (`FastQLDPC.MainTheorem`). -/
theorem main_theorem : MainTheorem := by
  sorry
end MainStatement
end
end FastQLDPC
end
