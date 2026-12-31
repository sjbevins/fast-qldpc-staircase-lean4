# Linear-Size, Logarithmic-Depth qLDPC Codes with Almost-Linear Distance

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![CI](https://github.com/sjbevins/fast-qldpc-staircase-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/sjbevins/fast-qldpc-staircase-lean4/actions/workflows/lean_ci.yml)

This repository contains the Lean 4 formalization of **Theorem 1**, the bundled manuscript preprint ([`manuscript/fast_qldpc_staircase_preprint.pdf`](manuscript/fast_qldpc_staircase_preprint.pdf)) and its full REVTeX 4.2 LaTeX sources ([`manuscript/latex/`](manuscript/latex/)), and the companion Python verification scripts ([`python_verification/`](python_verification/README.md)). The manuscript is currently being prepared for upload to **arXiv**; comments, critiques, and bug reports on either the Lean 4 formalization or the natural-language proof are warmly welcomed via [GitHub Issues](https://github.com/sjbevins/fast-qldpc-staircase-lean4/issues). For a line-by-line guide to `Spec.lean` and the correspondence with Sections II–III of the paper, see [`docs/formalization.md`](docs/formalization.md).

## Verification Scope

Only **Theorem 1** (Sections II–III of the paper) is formalized in Lean 4:

- **Lean 4 formalization (`FastQLDPC/`):** Theorem 1 (constant rate $K/N > 1/13$, sharp $\Theta(N / \log_2^2\thinspace N)$ two-sided distance, bounded locality, zero-workspace logarithmic-depth linear-size Clifford encoder, and matching causal light-cone depth lower bound), conditional solely on the explicit hypothesis [`HLMRZLosslessFactory`](FastQLDPC/Spec.lean#L223-L238) from Hsieh, Lubotzky, Mohanty, Reiner, and Zhang ([arXiv:2504.15087](https://arxiv.org/abs/2504.15087)).
- **Analytic proofs with Python checks (`python_verification/`):** The weight-5 cone reduction $\mathrm{Cone}_5^{\mathrm{simp}}$ (Theorem 2, Corollary V.2), the self-contained LPS Ramanujan instantiation removing HLMRZ (Theorem 3), the explicit-prime certificates (Appendix B, Theorem B.1), and the worked finite examples ($[[20, 4, 3; 5]]$, $[[104, 8, 6; 6]]$, $[[234, 18, 6; 6]]$).
- **Analytic proofs only:** The Abelian-lift width barrier and universal skip-staircase distance ceiling (Theorems 4 and 5, Section VI).

## Main Formalized Result (Theorem 1)

`FastQLDPC.main_theorem : FastQLDPC.MainTheorem` proves, conditional solely on `HLMRZLosslessFactory`, that there exist universal constants $c_1, c_2, c_3, c_4 > 0$ and $w_0, q_0 \ge 1$ such that for every target size $N_0 \in \mathbb{N}$ there exists a binary CSS lifted-product code $\mathcal{Q} = \mathrm{LP}_G(H_1, H_2)$ over $\mathbb{F}_2[G]$ on $N \ge \max(N_0, 4)$ physical qubits encoding $K \ge 1$ logical qubits with:

1. **Constant rate:** $N = (n_1 n_2 + m_1 m_2)\lvert G \rvert < 13 K$ ($K / N > 1/13$).
2. **Sharp two-sided distance:** $c_1 N / \log_2^2\thinspace N \le d_X, d_Z \le c_2 N / \log_2^2\thinspace N$, both witnessed as attained minima over $\ker\thinspace \partial_1 \setminus \mathrm{im}\thinspace \partial_2$ and $\ker\thinspace \partial_2^{\mathsf{T}} \setminus \mathrm{im}\thinspace \partial_1^{\mathsf{T}}$.
3. **Bounded locality:** Every canonical $+1$-sign $X$- and $Z$-stabilizer generator has Hamming weight $\le w_0$, and every physical qubit participates in $\le q_0$ canonical generators.
4. **Fast zero-workspace Clifford encoder:** A measurement-free circuit $U$ over $\lbrace H, S, \mathrm{CNOT} \rbrace$ acting exclusively on the $N$ code qubits ($n_{\mathrm{anc}} = 0$ extra ancillae), mapping $\lvert\psi\rangle \otimes \lvert 0\rangle^{\otimes(N-K)}$ isometrically and surjectively onto the exact $+1$ CSS code space $\mathcal{C}(\mathcal{Q})$, with $\mathrm{depth}(U) \le c_3 \log_2\thinspace N$ and $\mathrm{gates}(U) \le c_4 N$.
5. **Matching depth lower bound:** Every zero-workspace two-qubit unitary circuit $V$ of depth $t$ (over arbitrary $U(2)/U(4)$ gates) encoding $\mathcal{C}(\mathcal{Q})$ satisfies $2^t \ge \min(d_X, d_Z)$ and $t \ge \log_2\thinspace \min(d_X, d_Z)$.

| Summary | Value |
| :--- | :--- |
| **Toolchain** | Lean `v4.36.0` · Mathlib4 `fc4f59e5` (`autoImplicit = false`, Lean 4 `module` system) |
| **Specification** | [`FastQLDPC/Spec.lean`](FastQLDPC/Spec.lean) (`267` non-empty lines, `0` tactics) · [`Challenge.lean`](Challenge.lean) (`279` total lines, Mathlib-only) |
| **Axioms** | `[propext, Classical.choice, Quot.sound]` (zero custom axioms) |
| **Checkers (CI)** | Lean 4 kernel, `leanchecker --fresh`, `lake comparator` (`con-ron` + `nanoda`), and direct Rust `nanoda` |
| **Metadata** | [`formalization.yaml`](formalization.yaml) (`v0.4`) and [`comparator.json`](comparator.json) |
| **External hypothesis** | [`HLMRZLosslessFactory`](FastQLDPC/Spec.lean#L223-L238) (used in Prop. III.1 only; 6 of 7 intermediate results are unconditional) |

## Comparison with Prior Constructions

All encoders below are strictly in-place ($n_{\mathrm{anc}} = 0$ extra ancillae beyond the $n$ physical code qubits). Here $k$ is the number of logical qubits, $d = \min(d_X, d_Z)$ is the minimum distance, $w = \max(w_X, w_Z)$ is the maximum check weight, $q$ is the maximum total qubit degree, and $O_\Delta(1)$ denotes a large $n$-independent constant.

| Construction | $k$ | $d$ | $w$ | $q$ | Depth | Gates | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 2D Surface Code ([Kitaev 2003](https://doi.org/10.1016/S0003-4916(02)00018-0); [Higgott et al. 2021](https://arxiv.org/abs/2002.00362)) | $\Theta(1)$ | $\Theta(n^{1/2})$ | $4$ | $4$ | $O(n^{1/2})$ | $O(n)$ | Analytic (qLDPC) |
| Hypergraph Product ([Tillich–Zémor 2014](https://arxiv.org/abs/0903.0566)) | $\Theta(n)$ | $\Theta(n^{1/2})$ | $O(1)$ | $O(1)$ | $O(n^{1/2})$§ | $O(n^{3/2})$§ | Analytic (factorwise) |
| Random Clifford ([Brown–Fawzi 2013](https://arxiv.org/abs/1312.7646); [Anand et al. 2026](https://arxiv.org/abs/2608.18536)) | $\Theta(n)$ | $\Theta(n)$ | $\Theta(n)$ | $\Theta(n)$ | $O(\log_2\thinspace n)$ | $O(n\thinspace \log_2\thinspace n)$ | Analytic (non-LDPC) |
| Linear-Time QEC ([Wills–Lin–Zhang–Hsieh 2026](https://arxiv.org/abs/2603.04543); [Zhang 2026](https://arxiv.org/abs/2610.01277)) | $\Theta(n)$ | $\Theta(n)$ | non-LDPC | non-LDPC | $O(\log_2\thinspace n)$ | $O(n)$ | Analytic (non-LDPC) |
| Good qLDPC ([Panteleev–Kalachev 2022](https://arxiv.org/abs/2111.03654); [Leverrier–Zémor 2022](https://arxiv.org/abs/2202.13641); [Dinur et al. 2023](https://arxiv.org/abs/2206.07750)) | $\Theta(n)$ | $\Theta(n)$ | $O_\Delta(1)$ | $O_\Delta(1)$ | $O(n)$† | $O(n^2 / \log_2\thinspace n)$† | Analytic (generic enc.) |
| Iterated Quantum Tanner ([Zhu–Lin–Zheng–Wang 2026](https://arxiv.org/abs/2612.26879)) | $\Theta(n)$ | $\Theta(n)$ | $O_\Delta(1)$ | $O_\Delta(1)$ | $\Theta(\log_2\thinspace n)$ | $n (\log_2\thinspace n)^{1/2 + o(1)}$ | Analytic (in-block borrow)‡ |
| **Theorem 1** (Raw Staircase, this work) | $> n / 13$ | $\Theta(n / \log_2^2\thinspace n)$ | $w_0 = O(1)$ | $q_0 = O(1)$ | $\Theta(\log_2\thinspace n)$ | $O(n)$ | **Lean 4** (cond. HLMRZ) |
| **Theorems 3 + 2** (LPS + $\mathrm{Cone}_5^{\mathrm{simp}}$, this work) | $\Omega(\Delta_0^{-8} n)$ | $\Theta(n / \log_2^2\thinspace n)$ | $\le 5$ | $\le 6$ | $\Theta(\log_2\thinspace n)$ | $O(n)$ | Analytic + Python |
| **Corollary V.2** ([Zhu et al.](https://arxiv.org/abs/2612.26879) + $\mathrm{Cone}_5^{\mathrm{simp}}$, this work) | $\Theta_\Delta(n)$ | $\Theta(n)$ | $\le 5$ | $\le 6$ | $\Theta(\log_2\thinspace n)$ | $n (\log_2\thinspace n)^{1/2 + o(1)}$ | Analytic + Python |

† Generic stabilizer encoding via Gaussian elimination / Patel–Markov–Hayes ([Cleve–Gottesman 1997](https://arxiv.org/abs/quant-ph/9607030), [Patel–Markov–Hayes 2008](https://arxiv.org/abs/quant-ph/0302002), [Bravyi–Maslov 2021](https://arxiv.org/abs/2003.09412)).  
‡ Ref. [arXiv:2612.26879](https://arxiv.org/abs/2612.26879) additionally proves single-shot decoding and Gibbs-state preparation (not claimed here).  
§ Generic factorwise Gaussian elimination on $\Theta(n^{1/2})\times\Theta(n^{1/2})$ classical HGP factors takes $O(n^{3/2})$ gates and $O(n^{1/2})$ depth ($O(n)$ gates only when the classical factors admit linear-time encoders).

## Paper-to-Lean Map

| Manuscript Result | Lean Statement | Lean Proof Module | Uses `HLMRZLosslessFactory`? |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Sec. I.B, III.D) | [`Spec.lean`](FastQLDPC/Spec.lean#L249-L272) (`MainTheorem`) | [`Main.lean`](FastQLDPC/Main.lean) (`main_theorem`) | Yes (via Prop. III.1) |
| **Prop. II.1** (Sec. II.B) | `adjoint_duality` | [`Algebra/AdjointDuality.lean`](FastQLDPC/Algebra/AdjointDuality.lean) | No |
| **Lem. II.2** (Sec. II.C) | `staircase_elimination` | [`Algebra/StaircaseElim.lean`](FastQLDPC/Algebra/StaircaseElim.lean) | No ($K/N \le 2/17$ is Rem. II.3) |
| **Thm. II.4** (Sec. II.D) | `clifford_encoder` | [`Encoder/CliffordEncoder.lean`](FastQLDPC/Encoder/CliffordEncoder.lean) | No |
| **Prop. II.6** (Sec. II.F) | `light_cone_depth_lower_bound` | [`LightCone/DepthLowerBound.lean`](FastQLDPC/LightCone/DepthLowerBound.lean) | No |
| **Prop. III.1** (Sec. III.A) | `aligned_lossless_levels` | [`Expander/AlignedLevels.lean`](FastQLDPC/Expander/AlignedLevels.lean) | Yes |
| **Lem. III.2 & Thm. III.3** (Sec. III.B) | `local_quantitative_cleaning` | [`Distance/LocalCleaning.lean`](FastQLDPC/Distance/LocalCleaning.lean) | No |
| **Thm. III.4** (Sec. III.C) | `global_distance_bounds` | [`Distance/GlobalDistance.lean`](FastQLDPC/Distance/GlobalDistance.lean) | No |

A complete line-by-line guide to `Spec.lean` and `Challenge.lean`, the clause-by-clause breakdown of `HLMRZLosslessFactory`, the proof-correspondence table, and the 34-file module index appear in [`docs/formalization.md`](docs/formalization.md).

## Reproducing the Verification

```bash
git clone https://github.com/sjbevins/fast-qldpc-staircase-lean4.git
cd fast-qldpc-staircase-lean4
./scripts/verify_all.sh
# To also run the 6 companion Python verification scripts:
./scripts/verify_all.sh --with-python
```

Manual Lean 4 commands:

```bash
lake exe cache get
lake build
lake env lean --stdin <<'EOF'
import FastQLDPC.Main
#print axioms FastQLDPC.main_theorem
EOF
# Expected: 'FastQLDPC.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]

# Optional independent kernel and Comparator checks (Linux with bwrap):
lake env leanchecker --fresh FastQLDPC
./scripts/verify_comparator.sh
./scripts/verify_all.sh --skip-build --skip-leanchecker --require-nanoda
```

## Repository Layout

```text
fast-qldpc-staircase-lean4/
├── Challenge.lean                    # Self-contained Mathlib-only theorem statement
├── Solution.lean                     # Proved solution re-exporting FastQLDPC.main_theorem
├── comparator.json                   # lake comparator declaration configuration
├── formalization.yaml                # Project metadata and provenance (v0.4)
├── FastQLDPC.lean                    # Package entrypoint
├── FastQLDPC/
│   ├── Spec.lean                     # Definitions, HLMRZLosslessFactory, and MainTheorem
│   ├── Algebra/                      # Group algebra, adjoint duality, staircase elimination
│   ├── Encoder/                      # König edge coloring, locality, Clifford encoder
│   ├── LightCone/                    # Pauli propagation and depth lower bound
│   ├── Expander/                     # Aligned lossless level maps (Prop. III.1)
│   ├── Distance/                     # Local cleaning, global contraction, upper bound
│   └── Main.lean                     # Proof of Theorem 1
├── docs/formalization.md             # Spec guide, HLMRZ table, correspondence, module index
├── manuscript/                       # Bundled preprint PDF and REVTeX 4.2 LaTeX sources
│   ├── fast_qldpc_staircase_preprint.pdf
│   └── latex/                        # main.tex, references.bib, sections, appendices, figures
├── python_verification/              # Companion Python scripts and numerical certificates
├── scripts/
│   ├── check_lean_sources.py         # Module-header, Challenge cap, comparator & YAML checks
│   ├── verify_comparator.sh          # lake comparator with bundled con-ron & nanoda (bwrap)
│   └── verify_all.sh                 # Build, checksums, axioms, and kernel replays
├── lakefile.toml                     # Package config (Mathlib4 fc4f59e5, autoImplicit = false)
├── lake-manifest.json                # Pinned Mathlib4 and transitive Lake manifest
├── lean-toolchain                    # Lean v4.36.0
├── .github/workflows/lean_ci.yml     # CI: Lean build, leanchecker, comparator, nanoda, Python
├── CITATION.cff
└── LICENSE                           # Apache-2.0
```

## Origin and Acknowledgments

This construction was discovered accidentally by a swarm of **Gemini 4 Neon** agents while the authors were exploring a different open problem in the QIQC Open Problem Zoo: Problem [`op_ad474bf3083462b6`](https://qiqc-op.com/problem/op_ad474bf3083462b6/) (*"Square-root distance bound for weight-four stabilizer codes"*), posed in *Theory of low-weight quantum codes* by Wei, Han, He, Li, and Liu ([arXiv:2601.19848](https://arxiv.org/abs/2601.19848)).

That work studies stabilizer codes parameterized as $[[n, k, d; w]]$, where $w$ is the maximum check weight, and conjectures $d = O(n^{1/2})$ whenever $w \le 4$ and $k \ge 1$. To survey the low-weight landscape more broadly, the authors extended this notation to $[[n, k, d; w, T]]$, tracking the Clifford encoding-depth scaling $T$ across regimes such as $O(1)$, $O(\log_2\thinspace n)$, $O(n^{1/2})$, and $O(n)$ alongside $w$. While tree-product coning hit a structural weight-5 floor rather than breaking the conjectured weight-4 bound, examining lifted-product factors and coning complexes under this $(w, T)$ lens led the swarm to observe that upper-bidiagonal staircase factors eliminate with zero Gaussian fill-in ($T = \Theta(\log_2\thinspace n)$, $O(n)$ gates, $d = \Theta(n / \log_2^2\thinspace n)$, and $n_{\mathrm{anc}} = 0$) and that a three-layer cone reduces check weight to $w \le 5$ in constant extra depth. This unexpectedly addressed Open Problem 3 of Wills, Lin, Zhang, and Hsieh ([arXiv:2603.04543](https://arxiv.org/abs/2603.04543), QIQC Problem [`op_62c9d73ced040f87`](https://qiqc-op.com/problem/op_62c9d73ced040f87/)).

We credit the **Gemini 4 Neon** agent swarm for this accidental discovery and for assisting with Lean 4 proof search. The human authors directed the research program, reviewed the formal specification and proofs, and take full responsibility for every claim.

## Authors

- **Samuel Bevins** — Department of Physics, William & Mary
- **Yunus Bidav** — Independent Researcher

## Companion Formalizations

This repository is part of the five-paper [**Lean 4 qLDPC Formalization Suite**](https://github.com/sjbevins/qldpc-lean4-suite) ([interactive verification portal](https://sjbevins.github.io/qldpc-lean4-suite/)):

- **`fast-qldpc-staircase-lean4`** *(this repository)* — Linear-size, log-depth qLDPC encoders with almost-linear distance
- [**`css-systole-cut-lean4`**](https://github.com/sjbevins/css-systole-cut-lean4) — Per-class systole–cut inequality for graph-like CSS codes
- [**`qldpc-depth-hierarchy-lean4`**](https://github.com/sjbevins/qldpc-depth-hierarchy-lean4) — Fixed-depth algebraic encoding hierarchy and Bell-Ricochet separation
- [**`qldpc-encoding-barriers-lean4`**](https://github.com/sjbevins/qldpc-encoding-barriers-lean4) — Four structural encoding barriers for asymptotically good CSS qLDPC codes
- [**`qldpc-energy-barrier-presentation-lean4`**](https://github.com/sjbevins/qldpc-energy-barrier-presentation-lean4) — Presentation-dependent energy-barrier collapse and cycle-fibre bounds
