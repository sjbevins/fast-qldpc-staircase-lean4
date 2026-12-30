# Python Numerical Verification and Companion Data

This directory contains six standalone Python scripts and companion data files that computationally verify the worked finite examples (Section II.E, Appendix C.1), the LPS Ramanujan instantiation and explicit-prime certificates (Section IV, Appendices A–B), and the weight-5 cone reduction $\mathrm{Cone}_5^{\mathrm{simp}}$ (Section V, Appendix C.2).

These checks are separate from the Lean 4 formalization of **Theorem 1** in [`../FastQLDPC/`](../FastQLDPC/). Neither $\mathrm{Cone}_5^{\mathrm{simp}}$, the LPS instantiation, nor Impossibility Theorems 4–5 is formalized in Lean 4.

## Prerequisites

Python 3.10+ with `numpy`, `scipy`, and `mpmath`. Distance proofs use solver-free exhaustive meet-in-the-middle (with HiGHS via `scipy.optimize.milp` only as an optional secondary cross-check); no script depends on `stim`.

## Scripts

| Script | Scope in Manuscript |
| :--- | :--- |
| `verify_spectral.py` | Prop. IV.1 and App. A.1, A.3: LPS arithmetic across 13 prime pairs, sharpness witness `(29, 5)`, exact-integer shifted-Cholesky Ramanujan spectra on `Cay(PSL(2,13), S_17)` and `Cay(PSL(2,17), S_13)`, four-shape mixing, and Kronecker/Steinberg obstructions. |
| `verify_algebra_and_finite_examples.py` | Sec. II.E and App. C.1: `[[20,4,3;5]]` over `C_4`, `[[104,8,6;6]]` over `Q_8`, `[[234,18,6;6]]` over `C_2`, JSON/OpenQASM circuit match, `+1` Pauli tableau, solver-free MITM exact distances, and $2^{20}$ statevector simulation. |
| `verify_constituents_puncturing.py` | Sec. IV.B and App. A–B: zero-matrix support criterion, unconditioned rank stratification, puncturing reduction, Grassmann filtering, and hypothesis-necessity checks. |
| `verify_psl2_indexing.py` | Sec. IV.D, Lem. II.2, and Rem. II.3: unsigned-safe `PSL(2, q)` bijection, streaming GCD, exact integer `L`, deterministic overlap pairing, and exact rate range $K/N \in (1/13, 2/17]$. |
| `certify_explicit_primes.py` | App. B / Thm. B.1: zero-`float64` `ExactRatIV` + 100-digit `mpmath.iv` + recursive Pratt–Lucas primality certificates for all 6 explicit primes down to `342,000,097`, plus the fixed-schedule witness `p_low = 335,000,033`. |
| `verify_cone5.py` | Sec. V / Thm. 2 and App. C.2: three-layer prism-and-cap complex $X_{\mathrm{simp}}(\Gamma)$ across 347 subcubic graphs (35 structured + 312 random/disconnected), 11 end-to-end CSS codes (including the doubly-disconnected $2\times$ Steane test), exact `+1` signs, and counterexample `CE-1` (Rem. V.3). |

## Companion Data Directories

- `certificates/explicit_prime_certificates.json` — outward-rounded dual-backend certificates regenerated deterministically by `certify_explicit_primes.py`.
- `supplementary/finite_codes/` — JSON definitions of `[[20,4,3;5]]`, `[[104,8,6;6]]`, and `[[234,18,6;6]]`.
- `supplementary/encoder_circuits/` — matching JSON and OpenQASM 2.0 zero-workspace Clifford encoders.
- `supplementary/numerical_certificates/lps_certified_regimes.json` — compact summary of the six explicit-prime regimes cross-checked by `certify_explicit_primes.py`.

## Running All Scripts

```bash
cd python_verification
python3 -B -W error verify_spectral.py
python3 -B -W error verify_algebra_and_finite_examples.py
python3 -B -W error verify_constituents_puncturing.py
python3 -B -W error verify_psl2_indexing.py
python3 -B -W error certify_explicit_primes.py
python3 -B -W error verify_cone5.py
```

All six scripts exit with code `0` and zero warnings.
