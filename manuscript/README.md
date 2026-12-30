# Manuscript Preprint

This folder contains the current preprint of:

> **Samuel Bevins** (Department of Physics, William & Mary) and **Yunus Bidav** (Independent Researcher), *"Linear-Size, Logarithmic-Depth qLDPC Codes with Almost-Linear Distance"* (2026).

- **PDF:** [`fast_qldpc_staircase_preprint.pdf`](fast_qldpc_staircase_preprint.pdf)
- **Status:** Preparing for upload to **arXiv** (`quant-ph` primary).
- **Feedback:** Comments, questions, and issue reports on both the Lean 4 formalization and the natural-language proof are welcome via [GitHub Issues](https://github.com/sjbevins/fast-qldpc-staircase-lean4/issues).

## Verification Scope

- **Lean 4 formalization:** Theorem 1 (Sections II–III), conditional solely on `HLMRZLosslessFactory`. See [`../docs/formalization.md`](../docs/formalization.md).
- **Analytic proofs with Python checks:** Theorem 2 ($\mathrm{Cone}_5^{\mathrm{simp}}$), Corollary V.2, Theorem 3 (LPS instantiation), Theorem B.1 (explicit-prime certificates), and the worked finite examples. See [`../python_verification/README.md`](../python_verification/README.md).
- **Analytic proofs:** Impossibility Theorems 4 and 5 (Section VI).
