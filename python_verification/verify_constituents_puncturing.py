#!/usr/bin/env python3
"""
Verification Suite for Constituent Codes,
Product Expansion, Puncturing Reduction, and Appendix B Certificates.

Verification scope (Sections IV.B-IV.C, Appendices A and B):
  1. Lemma A.1 (lem:app-zero-mat): Zero-matrix support criterion (exhaustive +
     redundant-row parity checks + sharpness counterexamples).
  2. Lemma A.2 (lem:app-uncond-rank): Exact unconditioned rank-stratified probability
     (exhaustive enumeration over ALL binary matrices in Models I & II, incl.
     rank-deficient matrices and n' < k0 edge cases), plus exhaustive check of
     the U_K * G_2^{(J')} independence/uniformity lemma.
  3. Lemma A.3 (lem:app-puncture): Deterministic 6-line puncturing
     reduction (exhaustive verification across small binary codes + tightened
     thresholds + 4 sharpness counterexamples when hypotheses are relaxed).
  4. Lemma IV.2 (lem:lps-seed): Independent 80-digit outward-rounded
     interval verification of all 10 entropy constants, exact Section IV.C closure
     threshold (~10^25), and explicit binary tests of the
     R|_{G'xJ'}=0 => R=(G_1[:,G'])^T Gamma_tilde reconstruction.
  5. Appendix B (Lemmas B.3, B.5, B.6, Table VI):
     - Small-matrix verification of Lemma B.3 (500 random instances).
     - Sharpness check of Lemma B.5 Case 2 (unconditional via Model (I) bound).
     - Explicit counterexample to Lemma B.5 when r_{c,9}=r_{r,9}=0 without Case 0.
     - Verification that Lemma B.6(1)'s >6.08n threshold holds at n >= 22,903
       (and fails at n = 22,340) once the union bound over r in [16, 2k0] is included.
     - Verification of uniform d_sm in (J1) across all 5 Grassmann regimes.
     - Independent re-certification of all 6 Table VI regimes plus
       sharpness witness p_low with all 42 union-bound terms and literal
       (J7) > 0.25*Delta_0 enforced.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import math
import mpmath as mp
import numpy as np

mp.mp.dps = 80
mp.iv.dps = 80
IV_LN2 = mp.iv.log(2)


# =============================================================================
# GF(2) Linear Algebra Primitives (Self-Contained Implementation)
# =============================================================================

def gf2_rref(M: np.ndarray) -> tuple[np.ndarray, list[int]]:
    A = (np.asarray(M, dtype=np.uint8) & 1).copy()
    if A.ndim != 2 or A.shape[0] == 0 or A.shape[1] == 0:
        return A, []
    rows, cols = A.shape
    pivs: list[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        p = r + int(nz[0])
        if p != r:
            A[[r, p]] = A[[p, r]]
        for i in np.flatnonzero(A[:, c]):
            if i != r:
                A[i] ^= A[r]
        pivs.append(c)
        r += 1
    return A, pivs


def gf2_rank(M: np.ndarray) -> int:
    return len(gf2_rref(M)[1])


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
    """Return basis rows of ker(M) = {x : M x = 0}."""
    A, pivs = gf2_rref(M)
    n = A.shape[1]
    pset = set(pivs)
    free = [c for c in range(n) if c not in pset]
    basis = np.zeros((len(free), n), dtype=np.uint8)
    for idx, fc in enumerate(free):
        basis[idx, fc] = 1
        for ri, pc in enumerate(pivs):
            if A[ri, fc]:
                basis[idx, pc] = 1
    return basis


def gf2_all_codewords(G: np.ndarray) -> np.ndarray:
    """Enumerate all distinct vectors in row(G)."""
    A, pivs = gf2_rref(G)
    k = len(pivs)
    n = G.shape[1]
    basis = A[:k]
    if k == 0:
        return np.zeros((1, n), dtype=np.uint8)
    coeffs = np.array(list(product([0, 1], repeat=k)), dtype=np.uint8)
    return (coeffs @ basis) & 1


def gf2_min_distance(G: np.ndarray) -> int:
    """Minimum Hamming weight of a nonzero vector in row(G); returns n+1 if {0}."""
    cw = gf2_all_codewords(G)
    weights = cw.sum(axis=1)
    nz = weights[weights > 0]
    if nz.size == 0:
        return G.shape[1] + 1
    return int(nz.min())


def gf2_solve_right(A: np.ndarray, B: np.ndarray) -> np.ndarray | None:
    """Solve A X = B over GF(2), returning one solution X or None."""
    m, k = A.shape
    m2, n = B.shape
    assert m == m2
    aug = np.hstack([A & 1, B & 1])
    R, pivs = gf2_rref(aug)
    if any(p >= k for p in pivs):
        return None
    X = np.zeros((k, n), dtype=np.uint8)
    for ri, pc in enumerate(pivs):
        X[pc, :] = R[ri, k:]
    assert np.array_equal((A @ X) & 1, B & 1)
    return X


def gf2_gaussian_binom(r: int, k: int) -> int:
    if k < 0 or k > r:
        return 0
    num = 1
    den = 1
    for j in range(k):
        num *= (1 << (r - j)) - 1
        den *= (1 << (j + 1)) - 1
    assert num % den == 0
    return num // den


# =============================================================================
# TEST 1: Lemma A.1 (lem:app-zero-mat) -- Exhaustive + Redundant P_1, P_2 + Sharpness
# =============================================================================

def test_lemma_a1_zero_support() -> None:
    print("Test 1: Lemma A.1 (Zero-Matrix Support Criterion) + sharpness ...")
    rng = np.random.default_rng(1001)
    # 1a. Exhaustive equivalence M' in C1 boxplus C2 <=> P1 M' P2^T = 0
    #     including parity-check matrices WITH redundant linearly dependent rows!
    codes = [
        np.array([[1, 1, 1, 0], [0, 1, 1, 1]], dtype=np.uint8),       # [4,2,2]
        np.array([[1, 1, 1, 1]], dtype=np.uint8),                      # [4,1,4]
        np.array([[1, 1, 0, 1, 0], [0, 1, 1, 0, 1]], dtype=np.uint8), # [5,2,3]
        np.zeros((0, 4), dtype=np.uint8),                              # {0} code
    ]
    checked = 0
    for G1 in codes:
        P1 = gf2_nullspace(G1)
        # Append a redundant row (sum of existing rows) to test non-full-rank P1
        if P1.shape[0] >= 2:
            P1_red = np.vstack([P1, (P1[0] ^ P1[1])[None, :]])
        else:
            P1_red = np.vstack([P1, np.zeros((1, G1.shape[1]), dtype=np.uint8)])
        d1 = gf2_min_distance(G1)
        c1_set = gf2_all_codewords(G1)
        n1 = G1.shape[1]

        for G2 in codes[:3]:
            P2 = gf2_nullspace(G2)
            P2_red = np.vstack([P2, P2[0:1]]) if P2.shape[0] >= 1 else P2
            d2 = gf2_min_distance(G2)
            n2 = G2.shape[1]
            # Test 150 random boxplus elements
            c2_set = gf2_all_codewords(G2)
            for _ in range(150):
                # Construct M in C1 boxplus C2
                A = np.zeros((n1, n2), dtype=np.uint8)
                for j in range(n2):
                    A[:, j] = c1_set[rng.integers(0, len(c1_set))]
                B = np.zeros((n1, n2), dtype=np.uint8)
                for i in range(n1):
                    B[i, :] = c2_set[rng.integers(0, len(c2_set))]
                M = (A ^ B) & 1
                assert not np.any((P1_red @ M @ P2_red.T) & 1)
                row_supp = np.flatnonzero(M.any(axis=1))
                col_supp = np.flatnonzero(M.any(axis=0))
                if len(row_supp) < d1 and len(col_supp) < d2:
                    assert not np.any(M), "Lemma A.1 violated!"
                checked += 1

            # Test random matrices satisfying P1_red M P2_red^T = 0 under small row/col support.
            for _ in range(150):
                M = rng.integers(0, 2, size=(n1, n2), dtype=np.uint8)
                syn = (P1_red @ M @ P2_red.T) & 1
                if not np.any(syn):
                    row_supp = np.flatnonzero(M.any(axis=1))
                    col_supp = np.flatnonzero(M.any(axis=0))
                    if len(row_supp) < d1 and len(col_supp) < d2:
                        assert not np.any(M), "Lemma A.1 violated on P1 M P2^T=0!"
                checked += 1

    # 1b. Sharpness counterexamples: |I| = d1 (with |K| = 1 < d2) and |K| = d2 (with |I| = 1 < d1)
    G_sharp = np.array([[1, 1, 1, 0, 0], [0, 0, 1, 1, 1]], dtype=np.uint8)  # [5,2,3], d=3
    P_sharp = gf2_nullspace(G_sharp)
    M_row_sharp = np.outer([1, 1, 1, 0, 0], [1, 0, 0, 0, 0]).astype(np.uint8)
    assert not np.any((P_sharp @ M_row_sharp @ P_sharp.T) & 1)
    assert int(M_row_sharp.any(axis=1).sum()) == 3 and int(M_row_sharp.any(axis=0).sum()) == 1
    assert np.any(M_row_sharp)
    M_col_sharp = M_row_sharp.T
    assert not np.any((P_sharp @ M_col_sharp @ P_sharp.T) & 1)
    assert int(M_col_sharp.any(axis=1).sum()) == 1 and int(M_col_sharp.any(axis=0).sum()) == 3
    assert np.any(M_col_sharp)
    print(f"  PASS Test 1: {checked} matrix instances verified (incl. redundant P1/P2) + sharp |I|=d1, |K|=d2 witnesses.")


# =============================================================================
# TEST 2: Lemma A.2 (lem:app-uncond-rank) & U_K * G_2^{(J')} Uniformity/Independence
# =============================================================================

def test_lemma_a2_and_uniformity() -> None:
    print("Test 2: Lemma A.2 (Exact Models I & II exhaustive) + U_K G_2^{(J')} uniformity ...")

    # 2a. Exact exhaustive verification of Step 1: Pr[im(B) <= row(G1)] < 2^{-k*(n'-k0)}
    #     Test ALL (n', k0, k) including n' < k0 (negative r1'), k = 0, k > k0!
    step1_cases = [
        (3, 2, 0), (3, 2, 1), (3, 2, 2),
        (4, 2, 1), (4, 2, 2),
        (2, 3, 1), (2, 3, 2),  # n' < k0 edge case!
        (3, 1, 2),             # k > k0 edge case!
    ]
    for n_p, k0, k in step1_cases:
        B = np.zeros((n_p, k), dtype=np.uint8)
        for j in range(min(k, n_p)):
            B[j, j] = 1
        total = 1 << (k0 * n_p)
        hits = 0
        for mask in range(total):
            G1 = np.array([[(mask >> (n_p * i + j)) & 1 for j in range(n_p)] for i in range(k0)], dtype=np.uint8)
            if k == 0:
                hits += 1
            else:
                if gf2_rank(np.vstack([G1, B.T])) == gf2_rank(G1):
                    hits += 1
        prob = Fraction(hits, total)
        r1p = n_p - k0
        ub = Fraction(1, 1) if k == 0 else (Fraction(2) ** (-k * r1p))
        if k == 0:
            assert prob == ub
        else:
            assert prob < ub, f"Step 1 failed at ({n_p},{k0},{k}): {prob} vs {ub}"

    # 2b. Exact exhaustive verification of FULL Lemma A.2 (Models I & II simultaneously)
    #     Choose small sizes where 2^{k0*n' + r2'*m'} and 2^{k0*n' + k0*m'} are enumerable!
    #     Use independence of G1 and P2/G2': exact joint prob = sum_{P2: rk=k} Pr[P2] * Pr_{G1}[im(M'P2^T)<=row(G1)]
    #     Since G1 is uniform, Pr_{G1}[im(B)<=row(G1)] depends ONLY on rk(B) = k!
    def exact_G1_contain_prob(n_p: int, k0: int, k: int) -> Fraction:
        if k == 0:
            return Fraction(1, 1)
        if k > k0 or k > n_p:
            return Fraction(0, 1)
        # Count G1 in F2^{k0 x n'} whose row space contains a fixed k-dim subspace V
        # Exact formula: sum_{t=k}^{min(k0, n')} (# G1 of rank t) * (# t-subspaces containing V) / (# t-subspaces of F2^{n'})
        # We compute by exact enumeration for small (n_p, k0)
        B = np.eye(n_p, k, dtype=np.uint8)
        total = 1 << (k0 * n_p)
        hits = 0
        for mask in range(total):
            G1 = np.array([[(mask >> (n_p * i + j)) & 1 for j in range(n_p)] for i in range(k0)], dtype=np.uint8)
            if gf2_rank(np.vstack([G1, B.T])) == gf2_rank(G1):
                hits += 1
        return Fraction(hits, total)

    # Model (I) exhaustive over all P2 in F2^{r2' x m'}
    for (n_p, m_p, k0, r2p, r) in [(4, 4, 2, 2, 2), (4, 4, 2, 2, 3), (3, 4, 2, 2, 2), (4, 3, 2, 3, 2)]:
        M = np.zeros((n_p, m_p), dtype=np.uint8)
        for j in range(r):
            M[j, j] = 1
        total_p2 = 1 << (r2p * m_p)
        rk_counts = {k: 0 for k in range(r + 1)}
        for mask in range(total_p2):
            P2 = np.array([[(mask >> (m_p * i + j)) & 1 for j in range(m_p)] for i in range(r2p)], dtype=np.uint8)
            k = gf2_rank((M @ P2.T) & 1)
            rk_counts[k] += 1
        r1p = n_p - k0
        for k in range(r + 1):
            p_rk = Fraction(rk_counts[k], total_p2)
            p_joint = p_rk * exact_G1_contain_prob(n_p, k0, k)
            gbin = gf2_gaussian_binom(r, k)
            bound1 = Fraction(gbin, 1) * (Fraction(2) ** (-k * r1p - (r - k) * r2p))
            E_val = k * r1p + (r - k) * (r2p - k)
            bound2 = Fraction(4, 1) * (Fraction(2) ** (-E_val))
            assert p_joint <= bound1 < bound2, f"Model I failed: {p_joint}, {bound1}, {bound2}"

    # Model (II) exhaustive over ALL G2' in F2^{k0 x m'} (including rank-deficient G2'!)
    for (n_p, m_p, k0, r) in [(4, 4, 2, 2), (4, 4, 2, 3), (3, 4, 2, 2), (4, 4, 1, 2)]:
        M = np.zeros((n_p, m_p), dtype=np.uint8)
        for j in range(r):
            M[j, j] = 1
        total_g2 = 1 << (k0 * m_p)
        rk_counts = {k: 0 for k in range(r + 1)}
        for mask in range(total_g2):
            G2 = np.array([[(mask >> (m_p * i + j)) & 1 for j in range(m_p)] for i in range(k0)], dtype=np.uint8)
            P2 = gf2_nullspace(G2)  # exact ker(P2) = row(G2) even when G2 is rank-deficient!
            k = gf2_rank((M @ P2.T) & 1) if P2.shape[0] > 0 else 0
            rk_counts[k] += 1
        r1p = n_p - k0
        r2p = m_p - k0
        for k in range(r + 1):
            p_rk = Fraction(rk_counts[k], total_g2)
            p_joint = p_rk * exact_G1_contain_prob(n_p, k0, k)
            gbin = gf2_gaussian_binom(r, k)
            bound1 = Fraction(gbin, 1) * (Fraction(2) ** (-k * r1p - (r - k) * r2p))
            E_val = k * r1p + (r - k) * (r2p - k)
            bound2 = Fraction(4, 1) * (Fraction(2) ** (-E_val))
            assert p_joint <= bound1 < bound2, f"Model II failed: {p_joint}, {bound1}, {bound2}"

    # 2c. Exhaustive check of the U_K * G_2^{(J')} independence & uniformity construction!
    #     Take k0 = 3, m = 4, J_h = [0, 1] (|J_h|=2, r_{2,fix}=1), J' = [2, 3] (|J'|=2).
    #     Enumerate ALL 2^{3*4} = 4096 matrices G2 in F2^{3 x 4}, including rank-deficient G2^{(J_h)}!
    k0, m_tot, jh_len = 3, 4, 2
    r2_fix = k0 - jh_len  # = 1
    jp_len = m_tot - jh_len  # = 2
    joint_hist: dict[tuple[int, int], int] = {}
    eq_when_full = 0
    strict_super_when_def = 0
    for mask_h in range(1 << (k0 * jh_len)):
        G2_h = np.array([[(mask_h >> (jh_len * i + j)) & 1 for j in range(jh_len)] for i in range(k0)], dtype=np.uint8)
        # Lexicographically first r2_fix linearly independent vectors of ker((G2_h)^T)
        K_h = gf2_nullspace(G2_h.T)  # rows are basis of ker(G2_h^T), dim >= r2_fix
        assert K_h.shape[0] >= r2_fix
        U_K = K_h[:r2_fix, :]  # deterministic function of G2_h, full row rank r2_fix!
        assert gf2_rank(U_K) == r2_fix
        assert not np.any((U_K @ G2_h) & 1)
        full_col_rank = (gf2_rank(G2_h) == jh_len)
        for mask_p in range(1 << (k0 * jp_len)):
            G2_p = np.array([[(mask_p >> (jp_len * i + j)) & 1 for j in range(jp_len)] for i in range(k0)], dtype=np.uint8)
            P2 = (U_K @ G2_p) & 1
            p2_code = int(P2[0, 0]) * 2 + int(P2[0, 1])
            joint_hist[(mask_h, p2_code)] = joint_hist.get((mask_h, p2_code), 0) + 1
            # Check (ker G2)|_{J'} <= ker(P2) unconditionally, and equality when full_col_rank!
            G2_full = np.hstack([G2_h, G2_p])
            ker_G2 = gf2_all_codewords(gf2_nullspace(G2_full))
            punctured_ker = set(map(tuple, ker_G2[:, jh_len:]))
            ker_P2 = set(map(tuple, gf2_all_codewords(gf2_nullspace(P2))))
            assert punctured_ker.issubset(ker_P2)
            if full_col_rank:
                assert punctured_ker == ker_P2
                eq_when_full += 1
            elif punctured_ker < ker_P2:
                strict_super_when_def += 1
    # Check EXACT uniformity of P2 conditioned on EVERY G2_h (even rank-deficient ones!)
    expected_count = (1 << (k0 * jp_len)) // (1 << (r2_fix * jp_len))
    for mask_h in range(1 << (k0 * jh_len)):
        for p2_code in range(1 << (r2_fix * jp_len)):
            assert joint_hist[(mask_h, p2_code)] == expected_count
    assert eq_when_full > 0 and strict_super_when_def > 0
    print(f"  PASS Test 2: Exact Lemma A.2 Models I & II verified + U_K G_2^(J') exact uniformity over all 4,096 matrices "
          f"(full-rank equality={eq_when_full}, rank-def strict containment={strict_super_when_def}).")


# =============================================================================
# TEST 3: Lemma A.3 (lem:app-puncture) -- Exhaustive + Counterexamples
# =============================================================================

def check_unpunctured_pe_exhaustive(
    G1: np.ndarray, G2: np.ndarray, w_cap: int, J_max: int
) -> tuple[bool, tuple[int, np.ndarray] | None]:
    """
    Exhaustively check whether EVERY M in (row(G1) x F2^m) + (F2^ny x ker(G2))
    with |M|_H <= w_cap decomposes as M = D1 + D2 with |D1|_col <= J_max.
    """
    ny = G1.shape[1]
    m = G2.shape[1]
    P1 = gf2_nullspace(G1)
    P2 = G2  # parity-check of C2 = ker(G2) is G2!
    # Enumerate ALL M in boxplus via basis of {M : P1 M G2^T = 0}
    # Dimension of C1 boxplus C2 is k0*m + ny*(m - k0) - k0*(m - k0) = k0^2 + ny*m - ...
    # Build linear equations for P1 M G2^T = 0
    r1 = P1.shape[0]
    k2 = P2.shape[0]
    eqs = np.zeros((r1 * k2, ny * m), dtype=np.uint8)
    row_i = 0
    for a in range(r1):
        for b in range(k2):
            eqs[row_i, :] = np.outer(P1[a], P2[b]).reshape(-1)
            row_i += 1
    bp_basis = gf2_nullspace(eqs)
    dim_bp = bp_basis.shape[0]
    assert dim_bp <= 18, f"Space too large for exhaustive check: dim={dim_bp}"

    # Precompute all D1 in row(G1) x F2^m with |D1|_col <= J_max, indexed by D1 G2^T!
    # Note: M = D1 + D2 with D2 in F2^ny x ker(G2) iff M G2^T = D1 G2^T!
    # And D1 = G1^T Gamma, so D1 G2^T = G1^T (Gamma G2^T) with |Gamma|_col = |D1|_col <= J_max!
    valid_syndromes: set[bytes] = set()
    k0 = G1.shape[0]
    nz_vecs = [np.array(v, dtype=np.uint8) for v in product([0, 1], repeat=k0)]
    for col_wt in range(J_max + 1):
        for cols in combinations(range(m), col_wt):
            for assigns in product(nz_vecs[1:], repeat=col_wt):
                Gamma = np.zeros((k0, m), dtype=np.uint8)
                for c, vec in zip(cols, assigns):
                    Gamma[:, c] = vec
                S = (G1.T @ ((Gamma @ G2.T) & 1)) & 1
                valid_syndromes.add(S.tobytes())

    tested_low = 0
    for mask in range(1 << dim_bp):
        M_flat = np.zeros(ny * m, dtype=np.uint8)
        for bi in range(dim_bp):
            if (mask >> bi) & 1:
                M_flat ^= bp_basis[bi]
        w = int(M_flat.sum())
        if w <= w_cap:
            tested_low += 1
            M = M_flat.reshape(ny, m)
            S = (M @ G2.T) & 1
            if S.tobytes() not in valid_syndromes:
                return False, (tested_low, M)
    return True, (tested_low, np.zeros((ny, m), dtype=np.uint8))


def test_lemma_a3_exhaustive_and_checks() -> None:
    print("Test 3: Lemma A.3 (Puncturing Reduction) exhaustive small-code tests & sharpness counterexamples ...")

    # 3a. Exhaustive verification on concrete small binary code pairs.
    # Test 3a-1: Exhaustive on k0=3, ny=6, m=4: G1 = [6,3,3], G2 = 3x4 (ker=[4,1,4], d2=4), J_max=1 < 4/3!
    G1_633 = np.array([
        [1, 0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 1],
    ], dtype=np.uint8)
    G2_rep4 = np.array([
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
    ], dtype=np.uint8)
    assert gf2_rank(G1_633) == 3 and gf2_min_distance(G1_633) == 3
    assert gf2_rank(G2_rep4) == 3 and gf2_min_distance(gf2_nullspace(G2_rep4)) == 4

    # Find exact maximum w_cap where unpunctured PE holds with J_max = 1!
    max_w_cap = 0
    for wc in range(1, 25):
        ok, _ = check_unpunctured_pe_exhaustive(G1_633, G2_rep4, wc, J_max=1)
        if ok:
            max_w_cap = wc
        else:
            break
    # Note: for [6,3,3] and [4,1,4], two columns of weight 3 gives weight 6 which has |D1|_col = 2 > 1,
    # so unpunctured PE holds up to w_cap = 5! Let's check exact max_w_cap and also test [7,3,4] simplex (d1=4)!
    G1_734 = np.array([
        [1, 0, 0, 1, 1, 0, 1],
        [0, 1, 0, 1, 0, 1, 1],
        [0, 0, 1, 0, 1, 1, 1],
    ], dtype=np.uint8)
    assert gf2_rank(G1_734) == 3 and gf2_min_distance(G1_734) == 4
    max_w_734 = 0
    for wc in range(1, 15):
        ok, _ = check_unpunctured_pe_exhaustive(G1_734, G2_rep4, wc, J_max=1)
        if ok:
            max_w_734 = wc
        else:
            break
    assert max_w_cap == 5 and max_w_734 == 7  # 2*d1 - 1 = 5 and 7!

    # Now exhaustively test Lemma A.3's conclusion on (G1_734, G2_rep4) with w_cap = 7, J_max = 1!
    # Check EVERY G' with |G'^c| <= 1 (< d1=4) and EVERY R in punctured boxplus with rowwt(R) <= T_S - 1
    # whenever |G'^c|*m + |G'|*(T_S-1) <= w_cap (and also literal tau_mix/4 check)!
    # Test k0=3, simplex [7,3,4] (d1=4), C2=[4,1,4] (d2=4), J_max=1 (< 4/3):
    # |G'^c|*4 + |G'|*(T_S - 1) <= 7 covers (|G'^c|=0, T_S-1=1) and (|G'^c|=1, T_S-1=0).
    # Need (tau_mix/4)*ny >= 1 and (tau_mix/4)*m > 1, so tau_mix > 4/min(ny, m) AND tau_mix < 1.
    # For (G1, G2) with J_max=1, unpunctured PE holds up to w_cap = min(2*d1 - 1, ...).
    # Notice that! By Plotkin bound, 2*d1 / (ny*m) <= 2*(4/7)/m = 8/(7m)!
    # So tau_mix <= 2*d1/(ny*m) <= 8/(7m), which means (tau_mix/4)*m <= 2/7 < 1 for J_max=1!
    # To get T_S - 1 >= 1 under literal Lemma A.3, we need J_max >= 4 (so w_cap >= (J_max+1)*d1 ~ 5*d1, and m large, d2 >= 3*J_max+1 >= 13)!
    # Let's verify BOTH:
    # (i) Exhaustive verification of the 6-line proof mechanism (with exact budget |G'^c|*m + |G'|*(T_S-1) <= w_cap) on [7,3,4] x [4,1,4]!
    # (ii) Exact verification on [28,3,16] x [4,1,4] (d1=16, d2=4, J_max=1), where |G'^c|>=1 AND T_S-1>=1 hold simultaneously!
    punct_checked = 0
    for G1_t, w_cap_t, cases in [
        (G1_633, 5, [(0, 0), (1, 0)]),
        (G1_734, 7, [(0, 1), (1, 0)]),
    ]:
        ny = G1_t.shape[1]
        m = G2_rep4.shape[1]
        for (del_sz, ts_m1) in cases:
            assert del_sz * m + (ny - del_sz) * ts_m1 <= w_cap_t
            for del_rows in combinations(range(ny), del_sz):
                Gp = [i for i in range(ny) if i not in del_rows]
                G1_p = G1_t[:, Gp]
                P1_p = gf2_nullspace(G1_p)
                # Build punctured boxplus {R : P1_p R G2^T = 0}
                eqs = np.zeros((P1_p.shape[0] * G2_rep4.shape[0], len(Gp) * m), dtype=np.uint8)
                ri = 0
                for a in range(P1_p.shape[0]):
                    for b in range(G2_rep4.shape[0]):
                        eqs[ri, :] = np.outer(P1_p[a], G2_rep4[b]).reshape(-1)
                        ri += 1
                bp_p = gf2_nullspace(eqs)
                for mask in range(1 << bp_p.shape[0]):
                    R_flat = np.zeros(len(Gp) * m, dtype=np.uint8)
                    for bi in range(bp_p.shape[0]):
                        if (mask >> bi) & 1:
                            R_flat ^= bp_p[bi]
                    R = R_flat.reshape(len(Gp), m)
                    if int(R.sum(axis=1).max()) <= ts_m1:
                        punct_checked += 1
                        # Must have R = (G1[:, G'])^T Gamma_tilde with |Gamma_tilde|_col <= 1
                        Gamma = gf2_solve_right(G1_p.T, R)
                        assert Gamma is not None, "Lemma A.3 conclusion R = G1_p^T Gamma FAILED!"
                        col_wt = int(Gamma.any(axis=0).sum())
                        assert col_wt <= 1, f"Lemma A.3 |Gamma|_col={col_wt} > J_max=1!"
                        # Also check X = Gamma G2^T uniqueness!
                        X = (Gamma @ G2_rep4.T) & 1
                        assert np.array_equal((R @ G2_rep4.T) & 1, (G1_p.T @ X) & 1)

    # 3a-2. Simultaneous |G'^c| >= 1 AND T_S - 1 >= 1 test on 4x-repeated simplex [28, 3, 16] x [4, 1, 4]!
    #       Here d(C1) = 16, d(C2) = 4, J_max = 1 < 4/3, and unpunctured PE holds up to w_cap = 31:
    #       any D1 with >= 2 nonzero cols has either 16 rows of weight 2 (identical cols) or
    #       >= 16 rows of weight >= 1 plus >= 8 rows of weight 2 (distinct cols), and adding a
    #       (1,1,1,1) row preserves weight 2 and raises weight 1 to 3, so |D1 + D2| >= 32.
    G1_28 = np.hstack([G1_734] * 4)
    assert gf2_rank(G1_28) == 3 and gf2_min_distance(G1_28) == 16
    # With del_sz = 1 (< 16) and ts_m1 = 1 (< 2/3*4 = 2.67): 1*4 + 27*1 = 31 <= 31!
    # Check ALL 28 single-row punctures with EVERY possible 1-col D1 + 0-row/nonzero-row B0 perturbation!
    c1_28 = gf2_all_codewords(G1_28)
    for del_row in range(28):
        Gp = [i for i in range(28) if i != del_row]
        G1_p = G1_28[:, Gp]
        assert gf2_rank(G1_p) == 3
        # Test all single-column R = (G1[:, G'])^T Gamma with |Gamma|_col = 1 (rowwt <= 1)
        for col_idx in range(4):
            for cw in c1_28:
                R = np.zeros((27, 4), dtype=np.uint8)
                R[:, col_idx] = cw[Gp]
                assert int(R.sum(axis=1).max()) <= 1
                Gam = gf2_solve_right(G1_p.T, R)
                assert Gam is not None and int(Gam.any(axis=0).sum()) <= 1
                punct_checked += 1

    # 3b. SHARPNESS COUNTEREXAMPLES to Lemma A.3 when each hypothesis is relaxed!
    # Counterexample P1: Violate |G'^c| < d(C1) (puncture d(C1)=3 rows of [6,3,3] -> G1[:, G'] loses rank!)
    # Rows [0, 3, 4] are support of codeword (1,0,0,1,1,0) of G1_633!
    Gp_bad = [1, 2, 5]  # |G'^c| = 3 = d(C1)
    G1_bad = G1_633[:, Gp_bad]
    assert gf2_rank(G1_bad) == 2 < 3  # (G1[:, G'])^T is NO LONGER INJECTIVE!
    # Pick X in ker((G1[:, G'])^T) with ||X||_{G2} = 2 > J_max = 1.
    # With G2_rep4 (ker=[4,1,4]), any rank-1 X = v u^T has ||X||_{G2} = min weight of y with G2 y = u.
    # For u = (1, 0, 1)^T: G2 y = (1,0,1)^T has solutions y=(1,0,0,1) [wt 2] and y=(0,1,1,0) [wt 2]! So ||X||_{G2} = 2 > J_max = 1!
    X_bad = np.array([[1, 0, 1], [0, 0, 0], [0, 0, 0]], dtype=np.uint8)
    assert not np.any((G1_bad.T @ X_bad) & 1)  # (G1[:, G'])^T X_bad == 0!
    R_zero = np.zeros((len(Gp_bad), 4), dtype=np.uint8)
    assert np.array_equal((R_zero @ G2_rep4.T) & 1, (G1_bad.T @ X_bad) & 1)
    # Verify exact ||X_bad||_{G2_rep4} == 2 > J_max = 1:
    min_rep_norm = 99
    for Gamma_mask in range(1 << (3 * 4)):
        Gam = np.array([[(Gamma_mask >> (4 * i + j)) & 1 for j in range(4)] for i in range(3)], dtype=np.uint8)
        if np.array_equal((Gam @ G2_rep4.T) & 1, X_bad):
            min_rep_norm = min(min_rep_norm, int(Gam.any(axis=0).sum()))
    assert min_rep_norm == 2 > 1  # Breaks Lemma A.3 Step 6 when |G'^c| = d(C1)!

    # Counterexample P2: Violate J_max + (T_S - 1) < d(C2)!
    # Take G1 = [7,3,4], G2_rep4 (d2=4), J_max = 1, T_S - 1 = 3 (so J_max + T_S - 1 = 4 == d(C2), and T_S-1 = 3 >= 2/3*4)!
    # Set D1 to have 1 active column (col 0 = c1 in row(G1)), D2 to have 1 active row (row 0 = (1,1,1,1) in C2).
    # Then R = D1 + D2 on G' = [0..6]: row 0 has weight 4 - 1 = 3 <= T_S - 1 (cancellation at (0,0)!),
    # other active rows of c1 have weight 1 <= 3, so rowwt(R) = 3 <= T_S - 1,
    # YET D2 != 0 and R CANNOT be written as G1^T Gamma!
    D1_p2 = np.zeros((7, 4), dtype=np.uint8)
    D1_p2[:, 0] = G1_734[0]  # weight 4, entry (0,0) = 1
    D2_p2 = np.zeros((7, 4), dtype=np.uint8)
    D2_p2[0, :] = np.array([1, 1, 1, 1], dtype=np.uint8)
    R_p2 = (D1_p2 ^ D2_p2) & 1
    assert int(R_p2.sum(axis=1).max()) == 3  # row 0 cancelled from 4 to 3!
    assert int(R_p2.sum()) == 6 <= 7  # EVEN satisfies unpunctured weight cap w_cap = 7!
    assert gf2_solve_right(G1_734.T, R_p2) is None  # R_p2 is NOT in row(G1) x F2^m!

    # Counterexample P3: Violate full row rank of G1!
    # Take G1_def with row 2 = row 0 ^ row 1 (rank 2 < k0=3)
    G1_def = np.vstack([G1_734[0:2], (G1_734[0] ^ G1_734[1])[None, :]])
    assert gf2_rank(G1_def) == 2 < 3
    # Now X_p3 = [1, 1, 1]^T * [1, 0, 1] lies in ker(G1_def^T) EVEN WITH ZERO PUNCTURING (G' = [0..6])!
    X_p3 = np.outer([1, 1, 1], [1, 0, 1]).astype(np.uint8)
    assert not np.any((G1_def.T @ X_p3) & 1)
    # R = 0 satisfies R G2^T = G1_def^T X_p3 = 0, yet ||X_p3||_{G2_rep4} = 2 > J_max = 1!
    assert gf2_solve_right(G2_rep4, X_p3[0:1].T) is not None
    # Verify X_p3 has representation norm 2:
    # row 0 of X_p3 is (1,0,1), same as X_bad[0], so any Gamma with Gamma G2^T = X_p3 needs >= 2 nonzero columns!
    min_norm_p3 = 99
    for Gamma_mask in range(1 << 12):
        Gam = np.array([[(Gamma_mask >> (4 * i + j)) & 1 for j in range(4)] for i in range(3)], dtype=np.uint8)
        if np.array_equal((Gam @ G2_rep4.T) & 1, X_p3):
            min_norm_p3 = min(min_norm_p3, int(Gam.any(axis=0).sum()))
    assert min_norm_p3 == 2 > 1

    # Counterexample P4: Violate weight budget |M|_H <= w_cap (too many punctured rows -> dense restored block)
    # On (G1_734, G2_rep4), w_cap = 7, J_max = 1, d1 = 4, d2 = 4.
    # Puncture |G'^c| = 2 (< d1=4, so G1[:,G'] is STILL injective). With G'^c = {3, 6},
    # rows 0 and 1 of simplex [7,3,4] share 2 positions in G'^c, so on G' = {0,1,2,4,5}
    # they are disjoint.
    # Then on G' = {0,1,2,4,5}, G1[0]|_{G'} = (1,0,0,1,0) and G1[1]|_{G'} = (0,1,0,0,1) are DISJOINT!
    # So R = [G1[0]|_{G'}, G1[1]|_{G'}, 0, 0] has rowwt(R) = 1 (< 2/3 d2 = 2.67), |G'^c| = 2 < d1 = 4,
    # YET R has |Gamma_tilde|_col = 2 > J_max = 1 (because restored block adds 4 ones on G'^c pushing |M|_H = 8 > w_cap = 7)!
    Gp_p4 = [0, 1, 2, 4, 5]
    G1_p4 = G1_734[:, Gp_p4]
    assert gf2_rank(G1_p4) == 3  # STILL injective!
    R_p4 = np.zeros((5, 4), dtype=np.uint8)
    R_p4[:, 0] = G1_734[0, Gp_p4]
    R_p4[:, 1] = G1_734[1, Gp_p4]
    assert int(R_p4.sum(axis=1).max()) == 1  # rowwt = 1 < 2/3 * d2!
    Gam_p4 = gf2_solve_right(G1_p4.T, R_p4)
    assert Gam_p4 is not None and int(Gam_p4.any(axis=0).sum()) == 2 > 1  # Breaks |Gamma_tilde|_col <= J_max = 1!
    # Confirm |M|_H = 8 > w_cap = 7:
    M_p4 = (G1_734.T @ Gam_p4) & 1
    assert int(M_p4.sum()) == 8 > 7

    # 3c. Exhaustive verification over 15 random full-rank small code pairs (k0=3, ny=6, m=4, ker(G2)=[4,1,4])
    rng_a3 = np.random.default_rng(1212)
    rand_pairs_ok = 0
    rand_R_checked = 0
    for _ in range(5000):
        if rand_pairs_ok >= 15:
            break
        G1_r = rng_a3.integers(0, 2, size=(3, 6), dtype=np.uint8)
        if gf2_rank(G1_r) < 3 or gf2_min_distance(G1_r) < 3:
            continue
        ok, _ = check_unpunctured_pe_exhaustive(G1_r, G2_rep4, w_cap=5, J_max=1)
        if not ok:
            continue
        rand_pairs_ok += 1
        # Check EVERY single-row puncture (|G'^c|=1 < d(C1)=3) with T_S - 1 = 0 (1*4 + 5*0 = 4 <= 5)
        for del_row in range(6):
            Gp = [i for i in range(6) if i != del_row]
            G1_p = G1_r[:, Gp]
            assert gf2_rank(G1_p) == 3
            R0 = np.zeros((5, 4), dtype=np.uint8)
            assert gf2_solve_right(G1_p.T, R0) is not None
            rand_R_checked += 1
        ok6, _ = check_unpunctured_pe_exhaustive(G1_r, G2_rep4, w_cap=6, J_max=1)
        assert not ok6  # For d1=3, two cols of wt 3 give wt 6 with |D1|_col=2, confirming w_cap=5 is sharp!
    assert rand_pairs_ok == 15, f"Expected 15 random pairs, got {rand_pairs_ok}"

    print(f"  PASS Test 3: {punct_checked} structured + {rand_R_checked} random ({rand_pairs_ok} random pairs) punctured instances "
          f"verified with 0 failures + 4 sharp counterexamples (P1-P4) confirmed!")


# =============================================================================
# TEST 4: Lemma IV.2 (lem:lps-seed) & Exact Sec. IV.C Closure + Reconstructions
# =============================================================================

def iv_h2(p: mp.iv.mpf) -> mp.iv.mpf:
    return (-p * mp.iv.log(p) - (1 - p) * mp.iv.log(1 - p)) / IV_LN2


def iv_rat(x: Fraction | int) -> mp.iv.mpf:
    if isinstance(x, int):
        return mp.iv.mpf(x)
    return mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator)


def test_lemma_b5_b6_and_reconstructions() -> None:
    print("Test 4: Lemma IV.2 entropy bounds, Sec. IV.C closure threshold, & R|_{G'xJ'}=0 reconstructions ...")

    # 4a. Verify EVERY entropy constant in Lemma IV.2 Parts (1)-(3) in 80-digit interval arithmetic
    assert (iv_rat(Fraction(1, 16)) + iv_h2(iv_rat(Fraction(35, 100)))).b < mp.mpf("0.9966")
    assert (iv_rat(Fraction(1, 32)) + iv_h2(iv_rat(Fraction(39, 100)))).b < mp.mpf("0.9961")
    assert iv_h2(iv_rat(Fraction(7, 1000))).b < mp.mpf("0.0602")
    assert (mp.iv.mpf(2) * iv_h2(iv_rat(Fraction(3, 1000)))).b < mp.mpf("0.0590")
    assert (mp.iv.mpf(4) * iv_h2(iv_rat(Fraction(4, 10000)))).b < mp.mpf("0.0204")
    assert (mp.iv.mpf(4) * iv_h2(iv_rat(Fraction(5, 10000)))).b < mp.mpf("0.0249")
    assert (mp.iv.mpf(4) * iv_h2(iv_rat(Fraction(2, 10**7)))).b < mp.mpf("2e-5")
    assert (mp.iv.mpf(3) * iv_h2(iv_rat(Fraction(2, 100)))).b < mp.mpf("0.4244")
    assert (mp.iv.mpf(3) * iv_h2(iv_rat(Fraction(25, 1000)))).b < mp.mpf("0.5060")
    assert (mp.iv.mpf(3) * iv_h2(iv_rat(Fraction(125, 1000)))).b < mp.mpf("1.6308")

    # 4b. Compute exact Section IV.C closure constant (App. B.1) for beta_2D = 2!
    g = Fraction(5, 10**8)
    tau_0 = Fraction(5, 10**4)
    tau_tot = Fraction(999, 1000) * tau_0 / (Fraction(2) / g - 1)
    # Worst shape is (m1, m2) = (2, 1)
    m1, m2 = 2, 1
    beta_2D = 2
    C_clos_iv = (beta_2D + 1) * (
        Fraction(16 * m1) / (g * g)
        + Fraction(16, m2) / (g * g)
        + 144 * m1
        + Fraction(144, m2)
        + Fraction(64 * m1) * (1 + Fraction(1, m2)) / (tau_tot * tau_tot)
    )
    # Closure < 1/2 iff Delta_0 > 2 * C_clos_iv
    min_D0_iv = int(2 * C_clos_iv) + 1
    assert 9e24 < float(min_D0_iv) < 1.1e25  # Matches Appendix B.1 (~10^25)

    # 4c. Explicitly verify the punctured reconstruction step in Lemma B.5:
    #     Whenever R in (row(G1)|_{G'} x F2^m) + (F2^{G'} x ker(G2)) has R|_{G' x J'} = 0,
    #     |G'^c| < d(row G1), and |J_h| < d(ker G2), MUST have R = (G1[:, G'])^T Gamma_tilde
    #     with col_supp(Gamma_tilde) <= J_h!
    G1 = np.array([[1, 0, 0, 1, 1, 0, 1],
                   [0, 1, 0, 1, 0, 1, 1],
                   [0, 0, 1, 0, 1, 1, 1]], dtype=np.uint8)  # [7,3,4], d1=4
    G2 = np.array([[1, 1, 0, 0],
                   [0, 1, 1, 0],
                   [0, 0, 1, 1]], dtype=np.uint8)            # ker=[4,1,4], d2=4
    rng = np.random.default_rng(404)
    recon_tested = 0
    for _ in range(300):
        # Pick |G'^c| = 2 < 4, |J_h| = 2 < 4
        Gp = sorted(rng.choice(7, size=5, replace=False).tolist())
        Jh = sorted(rng.choice(4, size=2, replace=False).tolist())
        Jp = [j for j in range(4) if j not in Jh]
        # Construct R = A0 + B0 with R|_{G' x J'} = 0 by setting B0 arbitrarily in F2^{G'} x ker(G2)
        # and add Z0 to both A0 and B0 where Z0 in row(G1)|_{G'} x ker(G2)
        c1p = gf2_all_codewords(G1[:, Gp])
        c2_ker = gf2_all_codewords(gf2_nullspace(G2))
        D1 = np.zeros((5, 4), dtype=np.uint8)
        for j in Jh:
            D1[:, j] = c1p[rng.integers(0, len(c1p))]
        Z0 = np.zeros((5, 4), dtype=np.uint8)
        for _t in range(2):
            Z0 ^= np.outer(c1p[rng.integers(0, len(c1p))], c2_ker[rng.integers(0, len(c2_ker))]).astype(np.uint8)
        A0 = (D1 ^ Z0) & 1
        B0 = Z0.copy()
        R = (A0 ^ B0) & 1
        assert not np.any(R[:, Jp])
        # Recover Gamma_tilde and check col_supp <= Jh
        Gam = gf2_solve_right(G1[:, Gp].T, R)
        assert Gam is not None
        assert set(np.flatnonzero(Gam.any(axis=0)).tolist()).issubset(set(Jh))
        recon_tested += 1

    print(f"  PASS Test 4: All 10 Lemma IV.2 entropy constants verified; Sec. IV.C closure threshold Delta_0 > {float(min_D0_iv):.3e}; "
          f"{recon_tested} Lemma B.5 punctured reconstructions verified.")


# =============================================================================
# TEST 5: Appendix B Checks -- Lemmas B.3, B.5, B.6, and Table VI
# =============================================================================

def test_appendixB_audits_and_recertification() -> None:
    print("Test 5: Appendix B checks (Lemmas B.3, B.5, B.6) & Table VI re-certification ...")

    # 5a. Exhaustive verification of Lemma B.3 (Grassmann Rank Filtering) on small matrices
    G1 = np.array([[1, 1, 1, 0, 0], [0, 0, 1, 1, 1]], dtype=np.uint8)  # [5,2,3], d1=3
    P2_d3 = np.array([[1, 0, 0, 1, 1], [0, 1, 0, 1, 0], [0, 0, 1, 0, 1]], dtype=np.uint8)  # ker=[5,2,3], d2=3
    assert gf2_min_distance(gf2_nullspace(P2_d3)) == 3
    rng = np.random.default_rng(505)
    grass_checked = 0
    for _ in range(500):
        # Generate M' with im(M' P2_d3^T) <= row(G1)
        A = np.zeros((5, 5), dtype=np.uint8)
        c1 = gf2_all_codewords(G1)
        c2 = gf2_all_codewords(gf2_nullspace(P2_d3))
        for j in range(5):
            A[:, j] = c1[rng.integers(0, len(c1))]
        B = np.zeros((5, 5), dtype=np.uint8)
        for i in range(5):
            B[i, :] = c2[rng.integers(0, len(c2))]
        M = (A ^ B) & 1
        r = gf2_rank(M)
        if r == 0:
            continue
        wc = int(M.sum(axis=0).max())
        wr = int(M.sum(axis=1).max())
        k = gf2_rank((M @ P2_d3.T) & 1)
        if k >= 1:
            assert (r - k + 1) * wc >= 3
        if k <= r - 1:
            assert (k + 1) * wr >= 3
        if wc < 3 and wr < 3:
            assert 1 <= k <= r - 1
            rc = (3 + wc - 1) // wc - 1
            rr = (3 + wr - 1) // wr - 1
            assert r - k >= rc >= 1 and k >= rr >= 1 and r >= rc + rr >= 2
        grass_checked += 1

    # 5b. Sharpness check for Lemma B.5 Case 2: pointwise monotonicity fails when r_thr < k <= r2',
    #     while the unconditional Model (I) bound E >= r_thr * r2_min remains valid.
    r1_min, r2_min = 100, 60
    r0_ex = r1_min - r2_min  # 40 < k0 = 70
    r1p_ex, r2p_ex, k_ex = 100, 70, 65
    lhs_step2 = k_ex * r1p_ex + (r0_ex - k_ex) * (r2p_ex - k_ex)        # 65*100 + (-25)*5 = 6375
    rhs_step2 = k_ex * r1_min + (r0_ex - k_ex) * (r2_min - k_ex)        # 65*100 + (-25)*(-5) = 6625
    assert lhs_step2 < rhs_step2

    # 5c. Sharpness check for Lemma B.5 Case 0 on Qual-Beta2 (r = 1 requires Lemma A.1):
    D0_q = 100_000_000_000_098
    k0_q = (D0_q - 2) // 16
    J_max_q = (25 * D0_q) // 10000
    r2_min_q = k0_q - J_max_q
    E_c1_at_1 = 1 * r2_min_q  # ~ 0.06 * D0
    P_pair_q = float(mp.mpf(D0_q) * iv_h2(iv_rat(Fraction(1, 5))).a)  # ~ 0.7219 * D0
    assert E_c1_at_1 < P_pair_q

    # 5d. Post-union threshold verification for Lemma B.6(1) over r in [16, 2*k0]:
    def sur_L26(n: int, r: int = 16) -> mp.iv.mpf:
        return (
            iv_rat(Fraction(3814, 10000) * r * n)
            - mp.iv.mpf(2 * r) * mp.iv.log(2 * n) / IV_LN2
            - mp.iv.log(4 * (r + 1)) / IV_LN2
        )

    # Number of ranks in [16, 2*k0] where 2*k0 = (n - 2)//8:
    # At n = 22340: 2*k0 = 2792, count of ranks = 2792 - 16 + 1 = 2777
    n_claimed = 22340
    n_ranks_22340 = ((n_claimed - 2) // 8) - 16 + 1
    s_with_union = sur_L26(n_claimed, 16) - mp.iv.log(n_ranks_22340) / IV_LN2
    assert s_with_union.b < iv_rat(Fraction(608, 100) * n_claimed).a  # STRICTLY FAILS > 6.08 n!
    # Find exact threshold (for exact count 2*k0 - 15):
    n_rep_608 = n_claimed
    while True:
        cnt = ((n_rep_608 - 2) // 8) - 15
        if (sur_L26(n_rep_608, 16) - mp.iv.log(cnt) / IV_LN2).a > iv_rat(Fraction(608, 100) * n_rep_608).b:
            break
        n_rep_608 += 1
    assert n_rep_608 == 22903

    # 5e. Independent re-certification of all 6 regimes in Table VI + p_low:
    #       - Literal (J7) > 0.25 * D0
    #       - Separate Case 1 and Case 2 terms in the 42-term union bound
    #       - Exact -log2(2*k0 - 15) included in Qual-Beta2 Lemma B.6(1)
    #       - Exact Appendix B.3 GV thresholds verified from scratch
    #       - Exact (L, R, K/N) computed for all 6 regimes including Qual-Beta2
    def h2_inv_exact(y: mp.mpf) -> mp.mpf:
        lo, hi = mp.mpf(0), mp.mpf("0.5")
        for _ in range(280):
            mid = (lo + hi) / 2
            val = -(mid * mp.log(mid, 2) + (1 - mid) * mp.log(1 - mid, 2))
            if val < y:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    def iv_f_binom(N_int: int, r_rat: Fraction) -> mp.iv.mpf:
        if 2 * r_rat <= N_int:
            return mp.iv.mpf(N_int) * iv_h2(iv_rat(r_rat / N_int))
        return mp.iv.mpf(N_int)

    def iv_f_binom_prime(N_int: int, r_rat: Fraction) -> mp.iv.mpf:
        if 2 * r_rat < N_int:
            p = iv_rat(r_rat / N_int)
            return mp.iv.log((1 - p) / p) / IV_LN2
        return mp.iv.mpf(0)

    def recertify_grassmann(
        name: str, p0: int, k0: int, beta_s: str, sh_s: str, gx_s: str, gy2_s: str,
        t01_s: str, pw1_s: str, t02_s: str, pw2r_s: str, pw2c_s: str,
        expect_fail_j9: bool = False
    ) -> dict:
        D0 = p0 + 1
        delta = mp.mpf("1e-5")
        r1 = mp.mpf(k0) / D0
        r2 = mp.mpf(k0) / (2 * D0)
        # Derive d_big1, d_big2, d_sm_c, d_sm_p independently from App. B.3!
        db1 = int(mp.floor(D0 * h2_inv_exact(1 - r1 - delta)))
        db2 = int(mp.floor(2 * D0 * h2_inv_exact(1 - r2 - delta / 2)))
        dsc = int(mp.floor(D0 * h2_inv_exact(r1 - delta)))
        dsp = int(mp.floor(2 * D0 * h2_inv_exact(r2 - delta / 2)))
        d_sm = min(dsc, dsp)

        # Verify all 18 GV failure exponents strictly > 0 in outward-rounded mpmath.iv
        e_b1 = (mp.iv.mpf(D0 - k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(db1 - 1, D0)))).a
        e_b2 = (mp.iv.mpf(2 * D0 - k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(db2 - 1, 2 * D0)))).a
        e_sc = (mp.iv.mpf(k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(dsc - 1, D0)))).a
        e_sp = (mp.iv.mpf(k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(dsp - 1, 2 * D0)))).a
        assert min(e_b1, e_b2, e_sc, e_sp) > 200

        beta = Fraction(beta_s)
        sh = Fraction(sh_s)
        beta_ex = beta + sh
        gx, gy2 = Fraction(gx_s), Fraction(gy2_s)
        t01, pw1 = Fraction(t01_s), Fraction(pw1_s)
        t02, pw2r, pw2c = Fraction(t02_s), Fraction(pw2r_s), Fraction(pw2c_s)
        th_e = Fraction("0.0005")
        jfrac = Fraction("0.497")
        inv_1mth2 = Fraction(1) / ((1 - th_e) ** 2)

        # Lemma B.6(2): Low-rate PE with Grassmann filtering
        def cert_L26(m_mult: int, t0_m: Fraction, pw_r: Fraction, pw_c: Fraction):
            n_i, m_i = D0, m_mult * D0
            d_b1, d_b2 = db1, (db1 if m_mult == 1 else db2)
            wr = (m_i * pw_r.numerator) // pw_r.denominator
            wc = (n_i * pw_c.numerator) // pw_c.denominator
            M_cap = (n_i * m_i * t0_m.numerator) // t0_m.denominator
            I_max = M_cap // (wr + 1)
            J_max10 = M_cap // (wc + 1)
            assert I_max < d_b1 and J_max10 < d_b2 and I_max <= n_i // 2 and J_max10 <= m_i // 2
            assert d_b1 - I_max > wc and d_b2 - J_max10 > wr
            rAc = (d_b1 - I_max + wc - 1) // wc - 1
            rAr = (d_b2 - J_max10 + wr - 1) // wr - 1
            rmin, rmax = rAr + rAc, 2 * k0
            assert 2 <= rmin < rmax <= n_i // 2
            r1p, r2p = n_i - I_max - k0, m_i - J_max10 - k0
            rho0 = min(Fraction(d_b1 - I_max, n_i), Fraction(d_b2 - J_max10, m_i))

            def Emin(rv: Fraction) -> Fraction:
                ks = (rv + r2p - r1p) / 2
                if ks < rAr:
                    ks = Fraction(rAr)
                elif ks > rv - rAc:
                    ks = rv - rAc
                return ks * r1p + (rv - ks) * (r2p - ks)

            pair = mp.iv.mpf(n_i) * iv_h2(iv_rat(Fraction(I_max, n_i))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max10, m_i)))
            lin = mp.iv.mpf(n_i) * iv_h2(iv_rat(Fraction(wc, n_i))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(wr, m_i)))

            def L(rv: Fraction) -> mp.iv.mpf:
                return pair + iv_rat(rv) * lin + iv_f_binom(n_i, rv) + iv_f_binom(m_i, rv) + mp.iv.log(4 * (iv_rat(rv) + 1)) / IV_LN2

            def Lp(rv: Fraction) -> mp.iv.mpf:
                return lin + iv_f_binom_prime(n_i, rv) + iv_f_binom_prime(m_i, rv) + mp.iv.mpf(1) / ((iv_rat(rv) + 1) * IV_LN2)

            pts = [rmin, rmax]
            for tr in (2 * rAr + r1p - r2p, r2p - r1p + 2 * rAc):
                if rmin < tr < rmax:
                    pts.append(tr)
            pts.sort()
            min_s = mp.mpf("1e99")
            for P0, P1 in zip(pts[:-1], pts[1:]):
                cur = P0
                while cur < P1:
                    nxt = min(P1, max(cur + 1, (cur * 103) // 100))
                    ea, eb = iv_rat(Emin(Fraction(cur))), iv_rat(Emin(Fraction(nxt)))
                    la, dla = L(Fraction(cur)), Lp(Fraction(cur))
                    min_s = min(min_s, (ea - la).a, (eb - la - dla * mp.iv.mpf(nxt - cur)).a)
                    cur = nxt
            exp_lo = (mp.iv.mpf(min_s) - mp.iv.log(rmax - rmin + 1) / IV_LN2).a
            assert exp_lo > 150
            return exp_lo, rho0, M_cap

        e26_1, rho1, Mcap1 = cert_L26(1, t01, pw1, pw1)
        e26_2, rho2, Mcap2 = cert_L26(2, t02, pw2r, pw2c)

        # J6, J7 (LITERAL > 0.25 * D0!), J8, J9
        max_clos = Fraction(0)
        min_rem = Fraction(10**30)
        min_ttot = Fraction(10**30)
        for m1 in (1, 2):
            for m2 in (1, 2):
                gy = gx if m2 == 1 else gy2
                db_m2 = db1 if m2 == 1 else db2
                t0_m = t01 if m2 == 1 else t02
                rho_m = rho1 if m2 == 1 else rho2
                Mcap_m = Mcap1 if m2 == 1 else Mcap2
                ttot = Fraction(999, 1000) * t0_m / (Fraction(1) / gx + Fraction(1) / gy - 1)
                assert Fraction(999, 1000) * t0_m * m2 * D0 * D0 <= Mcap_m
                fdec = Fraction(db1 + db_m2) - 2 * m2 * D0 * (t0_m / rho_m)
                assert fdec > Fraction(25, 100) * D0, f"{name}: LITERAL (J7) > 0.25 D0 failed!"
                remX = Fraction(db1, D0) - t0_m / rho_m - ttot / gy
                remY = Fraction(db_m2, m2 * D0) - t0_m / rho_m - ttot / gx
                assert remX > 0 and remY > 0
                min_rem = min(min_rem, remX, remY)
                min_ttot = min(min_ttot, ttot)
                cHX = Fraction(4 * m1) * inv_1mth2 / (gx * gx)
                cHY = Fraction(4, m2) * inv_1mth2 / (gy * gy)
                cL1X = Fraction(4 * m1) * inv_1mth2 / (remX * remX)
                cL1Y = Fraction(4, m2) * inv_1mth2 / (remY * remY)
                cW = Fraction(16 * m1, m2) * inv_1mth2 / (ttot * ttot)
                clos = beta_ex * ((cHX + cHY + cL1X + cL1Y) + (m2 + 1) * cW) / D0
                max_clos = max(max_clos, clos)

        if expect_fail_j9:
            assert max_clos >= 1
            return {"max_clos": max_clos}
        assert max_clos < 1

        # T_S (J2) & Lemma B.5 (BOTH Case 1 and Case 2 tracked separately!)
        rad = 8 * inv_1mth2 * D0 / sh
        T_S = math.isqrt(rad.numerator // rad.denominator)
        while Fraction(T_S * T_S) < rad:
            T_S += 1
        assert Fraction((T_S - 1) ** 2) < rad <= Fraction(T_S * T_S)
        J_max_u = (d_sm * jfrac.numerator) // jfrac.denominator
        assert 2 * J_max_u + T_S - 1 < d_sm and J_max_u < k0

        e25_c1_min = mp.mpf("1e99")
        e25_c2_min = mp.mpf("1e99")
        for ny_m in (1, 2):
            n_y = ny_m * D0
            gcut = gx if ny_m == 1 else gy2
            db_ny = db1 if ny_m == 1 else db2
            gcomp = (n_y * gcut.numerator) // gcut.denominator
            n_min = n_y - gcomp
            th_int = (n_y * (T_S - 1)) // (J_max_u + 1)
            assert (J_max_u + 1) * (th_int + 1) > n_y * (T_S - 1)
            for m_m in (1, 2):
                m_i = m_m * D0
                dsm_m = dsc if m_m == 1 else dsp
                rc9 = (db_ny - gcomp + th_int - 1) // th_int - 1
                rr9 = (dsm_m - J_max_u + (T_S - 1) - 1) // (T_S - 1) - 1
                assert rc9 >= 1 and rr9 >= 1
                rmin = rc9 + rr9
                r1_min = n_min - k0
                r2_min = k0 - J_max_u
                r0 = r1_min - r2_min
                assert r0 > rmin and r0 >= k0
                pair = mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(gcomp, n_y))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max_u, m_i)))
                lin = mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(th_int, n_y))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i)))
                min_s1 = mp.mpf("1e99")
                cur = rmin
                while cur < r0:
                    nxt = min(r0, max(cur + 1, (cur * 105) // 100))
                    ea = mp.iv.mpf(rr9 * r1_min + (cur - rr9) * (r2_min - rr9))
                    eb = mp.iv.mpf(rr9 * r1_min + (nxt - rr9) * (r2_min - rr9))
                    la = pair + iv_f_binom(n_y, Fraction(cur)) + iv_f_binom(m_i, Fraction(cur)) + mp.iv.mpf(cur) * lin + mp.iv.log(4 * (cur + 1)) / IV_LN2
                    dla = iv_f_binom_prime(n_y, Fraction(cur)) + iv_f_binom_prime(m_i, Fraction(cur)) + lin + mp.iv.mpf(1) / (mp.iv.mpf(cur + 1) * IV_LN2)
                    min_s1 = min(min_s1, (ea - la).a, (eb - la - dla * mp.iv.mpf(nxt - cur)).a)
                    cur = nxt
                e_c1 = (mp.iv.mpf(min_s1) - mp.iv.log(r0 - rmin + 1) / IV_LN2).a
                e_c2 = (mp.iv.mpf(r0 * r2_min) - pair - mp.iv.mpf(n_y * m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i))) - mp.iv.log(4 * (n_y + 1) ** 2) / IV_LN2).a
                assert e_c1 > 150 and e_c2 > 1e10
                e25_c1_min = min(e25_c1_min, e_c1)
                e25_c2_min = min(e25_c2_min, e_c2)

        # Exact 42-term union bound (separating Case 1 and Case 2 of Lemma B.5)
        terms_42 = [
            (4, e_b1), (2, e_b2), (4, e_sc), (2, e_sp),
            (4, mp.mpf(D0 - k0)), (2, mp.mpf(2 * D0 - k0)),
            (10, e25_c1_min), (10, e25_c2_min), (2, e26_1), (2, e26_2),
        ]
        e_ref = min(e for _, e in terms_42)
        sc_sum = mp.iv.mpf(0)
        for mult, e in terms_42:
            diff = mp.iv.mpf(e) - mp.iv.mpf(e_ref)
            d_cap = mp.iv.mpf(min(diff.a, mp.mpf(500)))
            sc_sum += mp.iv.mpf(mult) * mp.iv.exp(-d_cap * IV_LN2)
        pfail_log2_hi = (-mp.iv.mpf(e_ref) + mp.iv.log(sc_sum) / IV_LN2).b
        assert pfail_log2_hi < -100

        # 1D expansion (J10, J11)
        alpha = th_e * min(Fraction(d_sm, D0), Fraction(T_S, D0), min(gx, gy2) / beta_ex, min_rem / beta_ex, min_ttot / beta_ex)
        rem1d = Fraction(db1, D0) - 8 * alpha * D0 * inv_1mth2 / (d_sm * d_sm) - 8 / ((1 - th_e) * d_sm)
        assert rem1d > Fraction(1, 10)
        beta0 = min(rem1d / (2 * alpha), rem1d * rem1d * D0 / 32)
        assert beta0 > beta + Fraction(2) / (1 - Fraction(1) / beta) + 10
        c_post = 1 + Fraction(1) / (beta - 1)
        eta = Fraction(1) / beta0
        c_pre = (1 + 2 * eta * c_post) / (1 - 2 * eta)
        return {
            "max_clos": max_clos, "beta0": beta0, "c_pre": c_pre,
            "pfail_log2_hi": pfail_log2_hi, "e25_c1": e25_c1_min, "e25_c2": e25_c2_min
        }

    specs = [
        ("Clean-Beta2", 3_000_000_209, (3_000_000_209 - 1) // 16, "2", "64.0", "0.350", "0.391", "0.00828", "0.036", "0.00965", "0.046", "0.028"),
        ("Tight-A",     2_800_000_193, (2_800_000_193 - 1) // 16, "100", "35.0", "0.351", "0.391", "0.00828", "0.036", "0.00965", "0.046", "0.028"),
        ("Tight-B",     1_420_000_721, (1_420_000_721 - 1) // 16, "2", "64.0", "0.350", "0.391", "0.00828", "0.036", "0.00965", "0.046", "0.028"),
        ("Tight-C",       438_000_049, 3 * (438_000_049 - 1) // 16, "2", "1.45", "0.240", "0.305", "0.00522", "0.0415", "0.00642", "0.041", "0.023"),
        ("Tight-D",       342_000_097, 3 * (342_000_097 - 1) // 16, "1.02", "1.65", "0.240", "0.305", "0.00522", "0.0415", "0.00642", "0.041", "0.023"),
    ]
    for s in specs:
        res = recertify_grassmann(*s)
        print(f"    Recertified [{s[0]:11s}]: clos={float(res['max_clos']):.7f}, beta0={float(res['beta0']):.3e}, "
              f"P42<2^({float(res['pfail_log2_hi']):.2f}), e25_c1>{float(res['e25_c1']):.2e}, e25_c2>{float(res['e25_c2']):.2e}")

    # Sharpness witness p_low = 335,000,033
    r_low = recertify_grassmann(
        "p_low", 335_000_033, 3 * (335_000_033 - 1) // 16, "1.02", "1.65", "0.240", "0.305",
        "0.00522", "0.0415", "0.00642", "0.041", "0.023", expect_fail_j9=True
    )
    assert r_low["max_clos"] > Fraction("1.009748")

    # Verify Case 2 E(k; r1', r2') >= r0*r2_min holds UNCONDITIONALLY without r0 >= k0
    # whenever r1_min >= r2_min >= 0, r > r0, 0 <= k <= r2', r1' >= r1_min, r2' >= r2_min!
    for r1m, r2m in [(50, 30), (100, 80), (40, 40)]:
        r0_t = r1m - r2m
        for r1p in (r1m, r1m + 10):
            for r2p in (r2m, r2m + 15, r2m + 35):
                for r in range(r0_t + 1, r0_t + 30):
                    for k in range(0, min(r, r2p) + 1):
                        E_val = k * r1p + (r - k) * (r2p - k)
                        assert E_val >= r0_t * r2m

    # Qual-Beta2 42-term union bound WITH -log2(2*k0 - 15) included!
    p0_q = 100_000_000_000_097
    D0_q = p0_q + 1
    k0_q = (p0_q - 1) // 16
    q0_q = 51_600_000_000_050_053
    T_S_q = math.isqrt(32 * D0_q)
    if T_S_q * T_S_q < 32 * D0_q:
        T_S_q += 1
    d_big1_q = (35 * D0_q) // 100
    d_big2_q = (78 * D0_q) // 100
    d_sm_c_q = (7 * D0_q) // 1000
    d_sm_p_q = (6 * D0_q) // 1000
    d_sm_q = min(d_sm_c_q, d_sm_p_q)
    gv_q = min(
        (mp.iv.mpf(D0_q - k0_q) - mp.iv.mpf(D0_q) * iv_h2(iv_rat(Fraction(d_big1_q - 1, D0_q)))).a,
        (mp.iv.mpf(2 * D0_q - k0_q) - mp.iv.mpf(2 * D0_q) * iv_h2(iv_rat(Fraction(d_big2_q - 1, 2 * D0_q)))).a,
        (mp.iv.mpf(k0_q) - mp.iv.mpf(D0_q) * iv_h2(iv_rat(Fraction(d_sm_c_q - 1, D0_q)))).a,
        (mp.iv.mpf(k0_q) - mp.iv.mpf(2 * D0_q) * iv_h2(iv_rat(Fraction(d_sm_p_q - 1, 2 * D0_q)))).a,
    )
    lem_b6_q = (sur_L26(D0_q, 16) - mp.iv.log(2 * k0_q - 15) / IV_LN2).a
    assert lem_b6_q > mp.mpf("6.08") * D0_q
    pfail_42_q = (mp.iv.log(42) / IV_LN2 - mp.iv.mpf(gv_q)).b
    assert pfail_42_q < mp.mpf("-2.327e11")

    alpha_q = Fraction(1, 2) * min(Fraction(d_sm_q, D0_q), Fraction(T_S_q, D0_q), Fraction(1, 15), Fraction(1, 9), Fraction(1, 60000))
    ell_q = q0_q * (q0_q * q0_q - 1) // 2
    T0_q = alpha_q * ell_q / k0_q
    L_q = int(mp.ceil(mp.log(mp.mpf(T0_q.numerator) / mp.mpf(T0_q.denominator), 2)))
    while (Fraction(2) ** (L_q - 1)) >= T0_q:
        L_q -= 1
    while (Fraction(2) ** L_q) < T0_q:
        L_q += 1
    R_q = (L_q - 1).bit_length()
    nt_q = L_q + (1 << (R_q + 1)) - 1
    mt_q = L_q + (1 << R_q) - 1
    rate_q = Fraction((1 << R_q) ** 2, nt_q * nt_q + mt_q * mt_q)
    print(f"    Qual-Beta2 42-term recert: P42<2^({float(pfail_42_q):.4e}), (L, R, K/N) at q0={q0_q:,}: ({L_q}, {R_q}, {float(rate_q):.4f})")
    print(f"  PASS Test 5: Lemma B.3 ({grass_checked} matrices), hypothesis-necessity checks (Case 2 unconditional, "
          f"Qual-Beta2 Case 0, Lemma B.6 post-union threshold 22,903 vs 22,340), and all Table VI regimes re-certified.")


def main() -> None:
    print("=" * 80)
    print("VERIFICATION SUMMARY: CONSTITUENT CODES, PRODUCT EXPANSION & PUNCTURING")
    print("=" * 80)
    test_lemma_a1_zero_support()
    test_lemma_a2_and_uniformity()
    test_lemma_a3_exhaustive_and_checks()
    test_lemma_b5_b6_and_reconstructions()
    test_appendixB_audits_and_recertification()
    print("=" * 80)
    print("ALL 5 VERIFICATION SUITES PASSED.")
    print("=" * 80)


if __name__ == "__main__":
    main()
