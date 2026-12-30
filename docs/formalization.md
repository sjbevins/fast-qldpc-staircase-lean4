# Formalization Notes and Paper Correspondence

This document accompanies the Lean 4 formalization (`FastQLDPC/`) of **Theorem 1** (Sections II–III) from *"Linear-Size, Logarithmic-Depth qLDPC Codes with Almost-Linear Distance"*. It covers verification scope, a guide to reading `FastQLDPC/Spec.lean`, the correspondence between the manuscript's proofs and the Lean modules, independent kernel checks, and the full module index.

---

## Verification Scope and External Assumption

Only **Theorem 1** (Sections II–III of the manuscript) is formalized in Lean 4:

| Manuscript Result | Verification | External Dependency / Notes |
| :--- | :--- | :--- |
| **Prop. II.1** — Cyclic-trace adjoint duality | Lean 4 (`Algebra.AdjointDuality`) | None (unconditional) |
| **Lem. II.2** — Zero-fill-in elimination and $K/N > 1/13$ | Lean 4 (`Algebra.StaircaseElim`) | None (unconditional); $K/N \le 2/17$ is analytic Rem. II.3 |
| **Thm. II.4** — Locality and fast $a = 0$ Clifford encoder | Lean 4 (`Encoder.CliffordEncoder`) | None (unconditional) |
| **Prop. II.6** — Light-cone depth lower bound $2^t \ge \min(d_X, d_Z)$ | Lean 4 (`LightCone.DepthLowerBound`) | None (unconditional) |
| **Prop. III.1** — Aligned lossless level maps | Lean 4 (`Expander.AlignedLevels`) | `HLMRZLosslessFactory` ([arXiv:2504.15087](https://arxiv.org/abs/2504.15087)) |
| **Lem. III.2 & Thm. III.3** — Local expansion and quantitative cleaning | Lean 4 (`Distance.LocalCleaning`) | None (unconditional) |
| **Thm. III.4** — Global contraction and $u\lvert G \rvert + 1$ upper bound | Lean 4 (`Distance.GlobalDistance`) | None (unconditional) |
| **Theorem 1** — Full main theorem | Lean 4 (`Main`) | Solely `HLMRZLosslessFactory` (via Prop. III.1) |
| **Theorem 2** ($\mathrm{Cone}_5^{\mathrm{simp}}$) and **Cor. V.2** | Analytic proof + Python | [`python_verification/verify_cone5.py`](../python_verification/verify_cone5.py) |
| **Theorem 3** (LPS) and **Theorem B.1** (6 primes) | Analytic proof + Python | Four scripts in [`python_verification/`](../python_verification/README.md) |
| **Ex. II.5** and **App. C.1** (Finite staircase codes) | Analytic proof + Python | [`python_verification/verify_algebra_and_finite_examples.py`](../python_verification/verify_algebra_and_finite_examples.py) |
| **Theorems 4 & 5** (Impossibility A1 & A2) | Analytic proof | Section VI (unconditional) |

Six of the seven main intermediate results in Lean are unconditional; only `Expander.AlignedLevels` (Proposition III.1), and therefore `Main.main_theorem` (Theorem 1), takes `HLMRZLosslessFactory` as an explicit hypothesis.

### Breakdown of `HLMRZLosslessFactory`

Rather than declaring a global axiom, the two-sided lossless vertex expander construction of Hsieh, Lubotzky, Mohanty, Reiner, and Zhang (FOCS 2025, Theorems 2.2 & 3.5, [arXiv:2504.15087](https://arxiv.org/abs/2504.15087)) is passed explicitly as a hypothesis in `FastQLDPC/Spec.lean` (`L223–L238`):

| Clause | Lean Expression (`Spec.lean`) | Mathematical Meaning | HLMRZ (FOCS 2025) Ref. |
| :--- | :--- | :--- | :--- |
| Group family | `G : ℕ → Type`, `[Group/Fintype/DecidableEq (G q)]` | Finite groups $G(q) = \mathrm{PSL}_2(\mathbb{F}_q)$ | Thm. 2.2 & Sec. 3 |
| Group order | `2 * Fintype.card (G q) + q = q * q * q` | Division-free $\lvert G(q) \rvert = q(q^2 - 1)/2$ ($q \ge 5$ prime) | Sec. 3 |
| Regime quantifiers | `∀ ε β ∈ (0, 1], ∃ r d0 ≥ 1, ∀ dLg dRg ≥ d0` | Universal regularity lift $r$ and base threshold $d_0$ | Thm. 2.2 & 3.5 |
| Balanced sizes | `DL * dLg = DR * dRg` (`1:1` and `2:1` cases) | Aligned multiplicities for square and $2{:}1$ level maps | Prop. A.3 & Thm. 3.5 |
| Congruence primes | `∀ p ∈ primes, Nat.Prime p ∧ p % 4 = 1`, `q = 4 * primes.prod * m + 1`, `4 * primes.prod < q * q` | Common arithmetic progression of primes $q$ | Lem. 2.8, 4.8 & 4.10 |
| Free action | `FreeGBipartiteGraph (G q) DL DR` | Simple bipartite graph with free left $G(q)$-equivariance | Thm. 2.2 |
| Biregularity & losslessness | `Z.IsBiregular (r * dLg) (r * dRg)` and `Z.IsTwoSidedLossless ... c ε` | Constant degrees and $(1 - \varepsilon)$ two-sided vertex expansion | Thm. 2.2 & 3.5 |

`HLMRZLosslessFactory` mentions only finite groups and bipartite vertex expanders—no CSS codes, chain complexes, staircases, Hilbert spaces, or Clifford circuits.

---

## Reading `Spec.lean`

Once Lean's kernel (and external checkers) confirms that `FastQLDPC.main_theorem : FastQLDPC.MainTheorem` depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`, verifying that the formal statement matches Theorem 1 requires reading only [`FastQLDPC/Spec.lean`](../FastQLDPC/Spec.lean) (mirrored verbatim in [`Challenge.lean`](../Challenge.lean) as the statement file for `lake comparator`):

- **`FastQLDPC/Spec.lean`:** `276` lines (`267` non-empty lines, `198` code lines, `16,126` bytes LF, `0` proof tactics)
- **`Challenge.lean`:** `279` lines (`270` non-empty lines, `200` code lines, `16,243` bytes LF, Mathlib-only imports, unproved `main_theorem` statement only)
- **Compiler setting:** `module` system enabled on all 34 `.lean` files; `set_option autoImplicit false`
- **SHA-256 (LF):**
  - `FastQLDPC/Spec.lean`: `27fda30f7c3ae4bfa3557e66a81241ddde4277ad8e2a351daf23c3788152ea7a`
  - `Challenge.lean`: `a36c657120e40af6a81cb3f6b87996befc34c530289cb5d77e0c8c35c4ac3494`

1. **Imports and header (`L1–L28`):** `module` header plus six Mathlib imports only (`ZMod.Basic`, `MonoidAlgebra.Basic`, `Matrix.ConjTranspose`, `UnitaryGroup`, `InnerProductSpace.PiL2`, `SpecialFunctions.Log.Base`).
2. **Binary group algebra $\mathbb{F}_2[G]$ (`L30–L42`):** `GroupAlg G := MonoidAlgebra (ZMod 2) G`, `instStarGroupAlg` sending $g \mapsto g^{-1}$, `RMat G m n := Matrix (Fin m) (Fin n) (GroupAlg G)`, and exact Hamming weight `matWt A` via `Finsupp.support.card`.
3. **Lifted products, distances, and locality (`L43–L101`):** `lpDel2`, `lpDel1`, `lpCobdry1`, `lpCobdry2` using `Matrix.conjTranspose` (`ᴴ`). Both `HasXDistance` and `HasZDistance` require an explicit minimizing operator witness alongside universal minimality (avoiding `sInf ∅ = 0`). `HasBoundedLocality` bounds every canonical generator weight by `w0` and total $X + Z$ incidence per qubit by `q0`.
4. **Hilbert space, exact $+1$ code space, and circuits (`L104–L171`):** `QState N := EuclideanSpace ℂ (Fin N → ZMod 2)`, unsigned `+X(a)` and `+Z(b)`, exact `+1` eigenspace `InPlusOneCodeSpace`, `LocalGate` over `Matrix.unitaryGroup` (1- and 2-qubit gates on distinct wires), `GateLayer.disjoint` enforcing non-overlapping supports per depth layer, and `IsCliffordCircuit` restricting gates to `{H, S, CNOT}`.
5. **Zero-workspace encoder (`L172–L187`):** `padZero loc ψ` fixes all `N - K` non-logical qubits to `|0⟩` ($a = 0$). `IsZeroWorkspaceEncoder` enforces range in `InPlusOneCodeSpace`, surjectivity onto it, and preservation of `inner ℂ` on `QState K`.
6. **External expander hypothesis (`L190–L239`):** `FreeGBipartiteGraph`, `IsBiregular`, `IsTwoSidedLossless` (using `Finset.biUnion`), and `HLMRZLosslessFactory` (using the division-free identity `2 * Fintype.card (G q) + q = q * q * q`).
7. **Main theorem (`L242–L273`):** `MainTheorem` quantifies universal constants `c1, c2, c3, c4 > 0` and `w0, q0 ≥ 1` outside `∀ N0`, asserts `N ≥ max(N0, 4)`, `K ≥ 1`, `N < 13 * K`, attained `dX, dZ` satisfying `c1 * N ≤ d_α * (logb 2 N)^2 ≤ c2 * N` in `ℝ`, bounded locality, zero-workspace Clifford encoder of depth `≤ c3 * logb 2 N` and gate count `≤ c4 * N`, and `min dX dZ ≤ 2 ^ V.length` for every arbitrary `U(2)/U(4)` zero-workspace encoder `V` and logical placement `loc'`. Classical polynomial-time compilation and prime-gap density sit outside `MainTheorem` and are proved in Section IV.D.

---

## Paper-to-Lean Proof Correspondence

To ensure that the natural-language proofs in Sections II–III follow the same intermediate arguments as the Lean modules rather than diverging onto a different route (see Bastounis, Circelli, and Hansen, [arXiv:2610.08144](https://arxiv.org/abs/2610.08144)), each section maps directly to its Lean counterpart:

| Manuscript Result | Proof Route in Sections II–III | Lean Module(s) and Key Declarations |
| :--- | :--- | :--- |
| **Prop. II.1** (Sec. II.B) | Cyclic trace $\tau(CD) = \tau(DC)$, adjoint pairing $\langle AX, U \rangle = \langle X, A^{\ast} U \rangle$, and $d_Z(H_1, H_2) = d \iff d_X(H_2, H_1) = d$ via $(U, U') \mapsto (U^{\ast}, U'^{\ast})$. | [`Algebra/AdjointDuality.lean`](../FastQLDPC/Algebra/AdjointDuality.lean) (`adjoint_duality` via `Matrix.conjTranspose_mul`); [`Algebra/ChainDuality.lean`](../FastQLDPC/Algebra/ChainDuality.lean) (`dotProduct_chainToBits_mul`) and [`LightCone/DepthLowerBound.lean`](../FastQLDPC/LightCone/DepthLowerBound.lean) (`matDot`). |
| **Lem. II.2** & **Rem. II.3** (Sec. II.C) | $E_k^2 = I$, $T^{-1} T = T T^{-1} = I$, $HT = [0 \mid I]$, unique pivot lift $v = T(0, y)$, and $n_{\mathrm{tot}}^2 + m_{\mathrm{tot}}^2 < 13 n_D^2$ ($K/N > 1/13$). Upper bound $K/N \le 2/17$ is Rem. II.3 (analytic). | [`Algebra/StaircaseElim.lean`](../FastQLDPC/Algebra/StaircaseElim.lean) (`staircase_elimination`); pivot lift in [`Distance/CycleMinimality.lean`](../FastQLDPC/Distance/CycleMinimality.lean) (`not_top_zero_of_cycle`) and [`Distance/UpperBound.lean`](../FastQLDPC/Distance/UpperBound.lean). |
| **Thm. II.4** (Sec. II.D) | Factorization $U = U_C \circ U_{\mathrm{prep}}$: depth-2 $U_{\mathrm{prep}}$ prepares exact $+1$ code space of trivial $(P_1, P_2)$; König-layered pure-CNOT $U_C$ maps $(X, Y) \mapsto (T_1 X T_2^{-1}, Y)$ and conjugates $(W' P_2, P_1 W') \mapsto \partial_2(T_1 W')$ and $(P_1^{\ast} V', V' P_2^{\ast}) \mapsto \partial_1^{\mathsf{T}}(V' T_2^{\ast})$ with $+1$ signs. | [`Encoder/CliffordEncoder.lean`](../FastQLDPC/Encoder/CliffordEncoder.lean) (`clifford_encoder`), `Encoder/EncoderPrep.lean`, `StaircaseCNOT.lean`, `EncoderCNOT.lean`, `Konig.lean`, `Locality.lean`, `PauliEncoder.lean`, `ProjLowCode.lean`. *(Left/right shears commute; Ex. II.5 draws right-then-left while `StaircaseCNOT` composes left-then-right.)* |
| **Prop. II.6** (Sec. II.F) | Heisenberg evolution of $Z_{q_0}$ lands in the Pauli span on light cone $A$ ($\lvert A \rvert \le 2^t$); stabilizer anticommutation makes $\langle \phi \mid Z(b) X(a) \mid \phi \rangle$ state-independent for $\lvert A \rvert < \min(d_X, d_Z)$, contradicting $+1 \neq -1$ on $\lvert \overline{0} \rangle, \lvert \overline{1} \rangle$. | [`LightCone/DepthLowerBound.lean`](../FastQLDPC/LightCone/DepthLowerBound.lean) (`light_cone_depth_lower_bound`, `pauli_expectation_in_codespace`), [`LightCone/Propagation.lean`](../FastQLDPC/LightCone/Propagation.lean). |
| **Prop. III.1** (Sec. III.A) | Asymmetric calibration of $(Z_{A1}, Z_{A2}, Z_{B1}, Z_{B2})$ from `HLMRZLosslessFactory`, Dirichlet common prime $q$, and `Nat.lcm` width alignment. | [`Expander/AlignedLevels.lean`](../FastQLDPC/Expander/AlignedLevels.lean) (`aligned_lossless_levels`); $\alpha_0 \lvert G \rvert \ge 4 \ge 1$ enforced in [`Main.lean`](../FastQLDPC/Main.lean). |
| **Lem. III.2 & Thm. III.3** (Sec. III.B) | Guard $w_{\uparrow} = 1 \implies T_0 < 1$; for $w_{\uparrow} \ge 2$, integer potential $\Phi(Z) = w_{\downarrow} \lvert X' \rvert + w_{\rightarrow} \lvert Y' \rvert$ and Hall ownership partition give $24(\lvert X' \rvert + \lvert Y' \rvert) \le \lvert S \rvert$ and $90 \lvert Z \rvert \le \lvert Y \rvert + \lvert Y' \rvert$. | [`Distance/LocalCleaning.lean`](../FastQLDPC/Distance/LocalCleaning.lean) (`local_quantitative_cleaning`), `Distance/LocalExp.lean`, `LocalHall.lean`, `LocalSquares.lean`, `LocalBounds.lean`. |
| **Thm. III.4** (Sec. III.C) | Globally minimal-weight nontrivial $1$-cycle $q$: single-cell minimality and symmetric $90 \lvert Z \rvert$ give $2 R_{a+1} \le R_a$, forcing $2^D R_D \le R_0 < T_0 \le 2^L \le 2^D$ and $X_{D,\cdot} = 0$. Dual $d_Z$ via bipartition swap (`BlockCell.adj`). Upper bound $u \lvert G \rvert + 1$ via pigeonhole and backward recurrence. | [`Distance/GlobalDistance.lean`](../FastQLDPC/Distance/GlobalDistance.lean) (`global_distance_bounds`), [`Distance/GlobalLowerBound.lean`](../FastQLDPC/Distance/GlobalLowerBound.lean) (`global_distance_lower_bound`, via private `staircase_cycle_lower_bound`), [`Distance/UpperBound.lean`](../FastQLDPC/Distance/UpperBound.lean) (`singleton_distance_upper_bound`), `Distance/LosslessCells.lean`, `CycleMinimality.lean`, `StaircaseGrid.lean`, `BlockCell.lean`. |
| **Theorem 1** (Sec. I.B, III.D) | Chimney–pyramid schedule $L = \lfloor \log_2\thinspace \lceil T_0 \rceil \rfloor + 1$, $R_{\mathrm{pyr}} = \lfloor \log_2\thinspace L \rfloor + 1$, combining all seven results above. | [`Main.lean`](../FastQLDPC/Main.lean) (`main_theorem`). |

---

## Independent Kernel Checks and Module Index

Continuous integration (`.github/workflows/lean_ci.yml`) validates all 34 `.lean` files under Lean `v4.36.0` (Mathlib4 `fc4f59e5`, full `module` system, `0` warnings outside the unproved theorem declaration in `Challenge.lean`), checks `scripts/check_lean_sources.py` (module headers, `Challenge.lean` line/byte caps and Mathlib-only imports, `comparator.json`, and `formalization.yaml`), verifies `FastQLDPC/Spec.lean` and `Challenge.lean` digests plus the absence of `sorry`, `admit`, `axiom`, `opaque`, `implemented_by`, and `unsafe` across all 33 proof/library files, checks `#print axioms FastQLDPC.main_theorem` equals `[propext, Classical.choice, Quot.sound]`, replays `FastQLDPC` with **`leanchecker --fresh`**, verifies `Solution.lean` against `Challenge.lean` via **`lake comparator`** inside `bwrap` using the Lean default kernel, **`con-ron`** (`26,645` declarations accepted), and **`nanoda`**, and runs standalone **`nanoda`** over `FastQLDPC.main_theorem`'s closed transitive cone (`28,137` declarations, `0` typechecker errors).

| Module | Non-empty LOC | Role |
| :--- | ---: | :--- |
| `Challenge.lean` | 270 | Self-contained Mathlib-only theorem statement (`lake comparator` input) |
| `Solution.lean` | 8 | Solution module re-exporting `FastQLDPC.main_theorem` |
| `FastQLDPC.lean` | 3 | Package entrypoint importing `Spec` and `Main` |
| `FastQLDPC/Spec.lean` | 267 | Definitions, `HLMRZLosslessFactory`, and `MainTheorem` (Theorem 1) |
| `FastQLDPC/Algebra/Defs.lean` | 232 | Group-algebra weights, staircase definitions, `IsAlignedLosslessCode` |
| `FastQLDPC/Algebra/ChainDuality.lean` | 115 | Cyclic trace and adjoint pairing helpers |
| `FastQLDPC/Algebra/AdjointDuality.lean` | 55 | Proposition II.1 (`adjoint_duality`) |
| `FastQLDPC/Algebra/StaircaseElim.lean` | 180 | Lemma II.2 (`staircase_elimination`) and rate bound $K/N > 1/13$ |
| `FastQLDPC/Algebra/StaircaseMat.lean` | 179 | Matrix realization of shears $E_k$, $T$, and $T^{-1}$ |
| `FastQLDPC/Encoder/Quantum.lean` | 324 | Unitary gate adjoints, circuit composition, and isometry lemmas |
| `FastQLDPC/Encoder/Konig.lean` | 156 | König bipartite edge-coloring theorem |
| `FastQLDPC/Encoder/Locality.lean` | 191 | Canonical stabilizer weight and qubit-degree bounds |
| `FastQLDPC/Encoder/PauliEncoder.lean` | 192 | Pauli conjugation utilities for Clifford circuits |
| `FastQLDPC/Encoder/ProjLowCode.lean` | 157 | Trivial projected code $(P_1, P_2)$ |
| `FastQLDPC/Encoder/EncoderCNOT.lean` | 194 | König-layered CNOT compilation of sparse matrix shears |
| `FastQLDPC/Encoder/StaircaseCNOT.lean` | 216 | Staircase CNOT subcircuit $U_C$ |
| `FastQLDPC/Encoder/EncoderPrep.lean` | 237 | Depth-2 Bell/Hadamard preparation subcircuit $U_{\mathrm{prep}}$ |
| `FastQLDPC/Encoder/CliffordEncoder.lean` | 152 | Theorem II.4 (`clifford_encoder`) |
| `FastQLDPC/LightCone/Propagation.lean` | 309 | Heisenberg Pauli-span propagation across circuits of depth $t$ |
| `FastQLDPC/LightCone/DepthLowerBound.lean` | 256 | Proposition II.6 (`light_cone_depth_lower_bound`) |
| `FastQLDPC/Expander/AlignedLevels.lean` | 249 | Proposition III.1 (`aligned_lossless_levels`) |
| `FastQLDPC/Distance/LocalExp.lean` | 220 | Graph-matrix convolution and unique-neighbor ratios |
| `FastQLDPC/Distance/LocalHall.lean` | 242 | Mod-2 expansion, $w_{\uparrow} = 1$ guard, and Hall ownership partition |
| `FastQLDPC/Distance/LocalSquares.lean` | 231 | Square-counting helper inequalities |
| `FastQLDPC/Distance/LocalBounds.lean` | 221 | Three-set non-Abelian square collision bound |
| `FastQLDPC/Distance/LocalCleaning.lean` | 252 | Lemma III.2 & Theorem III.3 (`local_quantitative_cleaning`) |
| `FastQLDPC/Distance/BlockCell.lean` | 239 | `BlockCell` structure, `BlockCell.adj`, and block-diagonal lifting |
| `FastQLDPC/Distance/StaircaseGrid.lean` | 232 | Block slicing of staircase chains on the $(D + 1) \times (D + 1)$ grid |
| `FastQLDPC/Distance/CycleMinimality.lean` | 224 | Single-cell minimality and terminal staircase solve |
| `FastQLDPC/Distance/LosslessCells.lean` | 166 | Primal and dual `HasBlockCells` unpacking |
| `FastQLDPC/Distance/UpperBound.lean` | 171 | Terminal-pyramid $u \lvert G \rvert + 1$ witness (`singleton_distance_upper_bound`) |
| `FastQLDPC/Distance/GlobalLowerBound.lean` | 148 | Theorem III.4 lower bound (`global_distance_lower_bound`) |
| `FastQLDPC/Distance/GlobalDistance.lean` | 65 | Theorem III.4 (`global_distance_bounds`) |
| `FastQLDPC/Main.lean` | 292 | Theorem 1 assembly (`main_theorem`) |
