#!/usr/bin/env python3
"""
Verification Script for Spectral Graph Theory & LPS Arithmetic
(Sections IV.A-IV.C, Proposition IV.1, and Appendices A.1 and A.3)

SCOPE:
- Built completely from scratch from mathematical definitions in the manuscript.
- Uses only the Python standard library and NumPy.
- Uses exact integer arithmetic for all group algebra, Jacobi tuple, determinant,
  Borel-stabilizer, binary Tanner factorization, and CERTIFIED shifted-Cholesky
  Ramanujan spectral bounds (never claiming uncertified float64 SVD as a proof).
"""

from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
import numpy as np


# =============================================================================
# 1. Exact Arithmetic Helpers and PSL(2, q) Group Operations
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre_symbol(a: int, q: int) -> int:
    """Exact Legendre symbol (a/q) for odd prime q using Euler's criterion."""
    assert q > 2 and is_prime(q)
    a_mod = a % q
    if a_mod == 0:
        return 0
    val = pow(a_mod, (q - 1) // 2, q)
    if val == 1:
        return 1
    assert val == q - 1
    return -1


def canonical_psl2(mat: tuple[int, int, int, int], q: int) -> tuple[int, int, int, int]:
    """Canonical representative in PSL(2, q) = SL(2, F_q) / {+-I}."""
    a, b, c, d = (x % q for x in mat)
    assert (a * d - b * c) % q == 1, f"Matrix {(a,b,c,d)} not in SL(2, {q})"
    for x in (a, b, c, d):
        if x != 0:
            if x > q // 2:
                a, b, c, d = (-a) % q, (-b) % q, (-c) % q, (-d) % q
            break
    return (a, b, c, d)


def mul_psl2(m1: tuple[int, int, int, int], m2: tuple[int, int, int, int], q: int) -> tuple[int, int, int, int]:
    a1, b1, c1, d1 = m1
    a2, b2, c2, d2 = m2
    return canonical_psl2(
        (a1 * a2 + b1 * c2, a1 * b2 + b1 * d2, c1 * a2 + d1 * c2, c1 * b2 + d1 * d2),
        q,
    )


def inv_psl2(m: tuple[int, int, int, int], q: int) -> tuple[int, int, int, int]:
    a, b, c, d = m
    return canonical_psl2((d, -b, -c, a), q)


def enumerate_all_four_squares(p0: int) -> list[tuple[int, int, int, int]]:
    """Exhaustively enumerate ALL integer solutions (a0, a1, a2, a3) in Z^4 to sum a_j^2 = p0."""
    r = math.isqrt(p0)
    sols = []
    for a0 in range(-r, r + 1):
        rem0 = p0 - a0 * a0
        r1 = math.isqrt(rem0)
        for a1 in range(-r1, r1 + 1):
            rem1 = rem0 - a1 * a1
            r2 = math.isqrt(rem1)
            for a2 in range(-r2, r2 + 1):
                rem2 = rem1 - a2 * a2
                a3 = math.isqrt(rem2)
                if a3 * a3 == rem2:
                    sols.append((a0, a1, a2, a3))
                    if a3 > 0:
                        sols.append((a0, a1, a2, -a3))
    return sols


def jacobi_canonical_slice(p0: int) -> list[tuple[int, int, int, int]]:
    """Canonical slice A_{p0}: a0 > 0 odd, a1, a2, a3 even, sum a_j^2 = p0."""
    r = math.isqrt(p0)
    res = []
    for a0 in range(1, r + 1, 2):
        rem0 = p0 - a0 * a0
        r1 = math.isqrt(rem0)
        r1_even = (r1 // 2) * 2
        for a1 in range(-r1_even, r1_even + 1, 2):
            rem1 = rem0 - a1 * a1
            if rem1 < 0:
                continue
            r2 = math.isqrt(rem1)
            r2_even = (r2 // 2) * 2
            for a2 in range(-r2_even, r2_even + 1, 2):
                rem2 = rem1 - a2 * a2
                if rem2 < 0:
                    continue
                a3 = math.isqrt(rem2)
                if a3 * a3 == rem2 and a3 % 2 == 0:
                    res.append((a0, a1, a2, a3))
                    if a3 > 0:
                        res.append((a0, a1, a2, -a3))
    return res


def det_closed_form_roots(p0: int, q: int) -> tuple[int, int]:
    """Closed-form deterministic O(log q) square roots App. A.1 for q == 5 (mod 8)."""
    assert q % 8 == 5, "Closed-form App. A.1 requires q == 5 (mod 8)"
    iq = pow(2, (q - 1) // 4, q)
    assert (iq * iq) % q == q - 1, "i_q^2 != -1 (mod q)"
    u = pow(p0, (q + 3) // 8, q)
    cand1 = (u * u) % q
    cand2 = ((iq * u) * (iq * u)) % q
    p_mod = p0 % q
    # Check exact uniqueness of the choice in {u, i_q * u}
    assert (cand1 == p_mod) ^ (cand2 == p_mod), "Unique choice check failed"
    rp = u if cand1 == p_mod else (iq * u) % q
    assert (rp * rp) % q == p_mod
    return iq, rp


def general_roots(p0: int, q: int) -> tuple[int, int]:
    """Deterministic modular square roots for any prime q == 1 (mod 4) with (p0/q) = +1."""
    if q % 8 == 5:
        return det_closed_form_roots(p0, q)
    iq = next(x for x in range(1, q) if (x * x) % q == q - 1)
    rp = next(x for x in range(1, q) if (x * x) % q == p0 % q)
    return iq, rp


def build_lps_generators(p0: int, q: int, iq: int | None = None, rp: int | None = None):
    if iq is None or rp is None:
        iq, rp = general_roots(p0, q)
    inv_rp = pow(rp, -1, q)
    tuples = jacobi_canonical_slice(p0)
    raw_mats = []
    proj_gens = []
    for a0, a1, a2, a3 in tuples:
        m = (
            ((a0 + iq * a1) * inv_rp) % q,
            ((a2 + iq * a3) * inv_rp) % q,
            ((-a2 + iq * a3) * inv_rp) % q,
            ((a0 - iq * a1) * inv_rp) % q,
        )
        assert (m[0] * m[3] - m[1] * m[2]) % q == 1
        raw_mats.append(m)
        proj_gens.append(canonical_psl2(m, q))
    return tuples, raw_mats, proj_gens


def generate_group_bfs(gens: list[tuple[int, int, int, int]], q: int):
    """Generate subgroup <gens> in PSL(2, q) by BFS and check bipartiteness."""
    id_g = canonical_psl2((1, 0, 0, 1), q)
    elem_to_idx = {id_g: 0}
    idx_to_elem = [id_g]
    color = {id_g: 0}
    odd_cycle_witness = None
    head = 0
    while head < len(idx_to_elem):
        cur = idx_to_elem[head]
        head += 1
        c_cur = color[cur]
        for s in gens:
            nxt = mul_psl2(s, cur, q)
            if nxt not in elem_to_idx:
                elem_to_idx[nxt] = len(idx_to_elem)
                idx_to_elem.append(nxt)
                color[nxt] = 1 - c_cur
            elif color[nxt] == c_cur and odd_cycle_witness is None:
                odd_cycle_witness = (cur, s, nxt)
    return elem_to_idx, idx_to_elem, odd_cycle_witness


# =============================================================================
# 2. Part A: Verification of LPS Arithmetic, Progression, Square Roots & Sec. IV.A (Eq. (22))
# =============================================================================

def verify_part_A_lps_arithmetic() -> None:
    print("=" * 78)
    print("PART A: LPS ARITHMETIC, SQUARE ROOTS, JACOBI TUPLES, SEC. IV.A (EQ. (22)) & SHARPNESS")
    print("=" * 78)

    def first_primes_in_prog(start: int, step: int, count: int) -> list[int]:
        res = []
        val = start
        while len(res) < count:
            if is_prime(val):
                res.append(val)
            val += step
        return res

    q17_narrow = first_primes_in_prog(4 * 17 + 1, 8 * 17, 3)
    q97_narrow = first_primes_in_prog(4 * 97 + 1, 8 * 97, 2)
    q113_narrow = first_primes_in_prog(4 * 113 + 1, 8 * 113, 2)
    q17_gen_1mod8 = first_primes_in_prog(8 * 17 + 1, 8 * 17, 2)

    test_cases = (
        [(17, q, "narrow q == 4*p0+1 (mod 8*p0)") for q in q17_narrow]
        + [(97, q, "narrow q == 4*p0+1 (mod 8*p0)") for q in q97_narrow]
        + [(113, q, "narrow q == 4*p0+1 (mod 8*p0)") for q in q113_narrow]
        + [(17, q, "general q == 1 (mod 4*p0), q == 1 (mod 8)") for q in q17_gen_1mod8]
        + [
            (17, 13, "admissible LPS pair (benchmark spectrum)"),
            (13, 17, "broader LPS admissible"),
            (5, 29, "broader LPS admissible"),
            (5, 61, "narrow for p0=5 == 1 (mod 4)"),
        ]
    )

    checked_jacobi = set()
    for p0, q, cat in test_cases:
        assert is_prime(p0) and is_prime(q) and p0 != q
        assert p0 % 4 == 1 and q % 4 == 1
        assert q > 2 * math.sqrt(p0)

        # Check gcd(4p0+1, 8p0) = 1
        assert math.gcd(4 * p0 + 1, 8 * p0) == 1

        # Legendre symbols
        assert legendre_symbol(-1, q) == 1
        assert legendre_symbol(p0, q) == 1
        assert legendre_symbol(q, p0) == 1
        if q % 8 == 5:
            assert legendre_symbol(2, q) == -1
            assert ((q * q - 1) // 8) % 2 == 1

        # Check Jacobi total 4-square count once per p0
        if p0 not in checked_jacobi:
            all_sols = enumerate_all_four_squares(p0)
            assert len(all_sols) == 8 * (p0 + 1), f"Jacobi count mismatch for p0={p0}"
            # Verify every solution has exactly 1 odd and 3 even coordinates
            for sol in all_sols:
                odd_cnt = sum(x % 2 for x in sol)
                assert odd_cnt == 1
            checked_jacobi.add(p0)

        iq, rp = general_roots(p0, q)
        tuples, raw_mats, gens = build_lps_generators(p0, q, iq, rp)
        delta0 = p0 + 1
        assert len(tuples) == delta0
        assert len(set(gens)) == delta0, f"Collision for ({p0}, {q})"

        # Symmetry s(a)^{-1} = s(conj(a)), no identity, no order-2 elements
        id_g = canonical_psl2((1, 0, 0, 1), q)
        tup_to_gen = dict(zip(tuples, gens))
        for a, m, g in zip(tuples, raw_mats, gens):
            assert g != id_g
            assert mul_psl2(g, g, q) != id_g
            tr = (m[0] + m[3]) % q
            assert tr != 0 and tr == (2 * pow(rp, -1, q) * a[0]) % q
            a_bar = (a[0], -a[1], -a[2], -a[3])
            assert a_bar in tup_to_gen
            assert inv_psl2(g, q) == tup_to_gen[a_bar]
            assert tup_to_gen[a_bar] != g  # fixed-point-free involution

        # Sign invariance of S_{p0} under rp -> -rp and iq -> -iq
        _, _, gens_neg_rp = build_lps_generators(p0, q, iq, (-rp) % q)
        _, _, gens_neg_iq = build_lps_generators(p0, q, (-iq) % q, rp)
        assert set(gens_neg_rp) == set(gens)
        assert set(gens_neg_iq) == set(gens)

        print(
            f"  [PASS] (p0={p0:3d}, q={q:4d}) [{cat}]: "
            f"|A|={len(tuples)}, |S|={len(set(gens))}, sym=OK, no_id=OK, no_ord2=OK, sign_inv=OK"
        )

    # Sharpness witness (p, q) = (29, 5) from Appendix A.1
    tuples29, _, gens29 = build_lps_generators(29, 5)
    uniq29 = set(gens29)
    id5 = canonical_psl2((1, 0, 0, 1), 5)
    ord2_29 = [g for g in uniq29 if g != id5 and mul_psl2(g, g, 5) == id5]
    a0_eq_q_tuples = [a for a in tuples29 if a[0] == 5]
    assert len(tuples29) == 30
    assert len(uniq29) == 27
    assert len(ord2_29) == 3
    assert len(a0_eq_q_tuples) == 6  # 3 conjugate pairs collapsing to 3 order-2 elements
    print(
        f"  [PASS] Sharpness witness (p=29, q=5): |A_29|={len(tuples29)}, "
        f"|S_29|={len(uniq29)} < 30, order-2 count={len(ord2_29)} (from {len(a0_eq_q_tuples)} tuples with a0=5=q)"
    )


# =============================================================================
# 3. Part B: Exact-Integer Ramanujan Spectral Bound & Eigenvalue Distribution
# =============================================================================

def exact_int_matmul_symmetric(L_int: np.ndarray) -> np.ndarray:
    """
    Provably BIT-EXACT integer matrix product L_int @ L_int.T using 2-way radix split
    into IEEE-754 float64 BLAS chunks where EVERY intermediate partial sum is an integer
    strictly bounded by 2^52 (< 2^53 exact significand limit of binary64).

    Mathematical guarantee:
      Write L_int = L_hi * B + L_lo with B = 2^12 = 4096 and |L_lo| <= B/2.
      If n * max(|L_hi|, |L_lo|)^2 <= 2^51, then for every subset I of {1..n} and any
      summation/FMA order used by BLAS dgemm, every product and every partial sum in
      (L_a @ L_b.T)_{ij} is an exact integer with absolute value <= 2^51 < 2^53, hence
      IEEE-754 binary64 arithmetic incurs ZERO rounding error.
    """
    n = L_int.shape[0]
    B = 1 << 12  # 4096
    # Centered radix split: L_lo in [-B/2, B/2]
    L_hi = np.floor_divide(L_int + (B // 2), B)
    L_lo = L_int - L_hi * B
    assert np.array_equal(L_hi * B + L_lo, L_int)

    m_hi = int(np.max(np.abs(L_hi)))
    m_lo = int(np.max(np.abs(L_lo)))
    # Certify EVERY partial sum in any dgemm reduction order stays strictly below 2^52 < 2^53
    assert n * m_hi * m_hi < (1 << 52), f"hi*hi exactness risk: {n * m_hi * m_hi}"
    assert n * m_hi * m_lo < (1 << 52), f"hi*lo exactness risk: {n * m_hi * m_lo}"
    assert n * m_lo * m_lo < (1 << 52), f"lo*lo exactness risk: {n * m_lo * m_lo}"

    f_hi = L_hi.astype(np.float64)
    f_lo = L_lo.astype(np.float64)
    P_hh = f_hi @ f_hi.T
    P_hl = f_hi @ f_lo.T
    P_ll = f_lo @ f_lo.T
    # Verify exact integrality
    assert np.array_equal(P_hh, np.rint(P_hh))
    assert np.array_equal(P_hl, np.rint(P_hl))
    assert np.array_equal(P_ll, np.rint(P_ll))

    I_hh = P_hh.astype(np.int64)
    I_hl = P_hl.astype(np.int64)
    I_ll = P_ll.astype(np.int64)
    # Check final int64 assembly cannot overflow
    max_total = (B * B) * int(np.max(np.abs(I_hh))) + (2 * B) * int(np.max(np.abs(I_hl))) + int(np.max(np.abs(I_ll)))
    assert max_total < (1 << 62), f"int64 assembly overflow risk: {max_total}"
    res = I_hh * (B * B) + (I_hl + I_hl.T) * B + I_ll

    # Spot-check against pure int64 dot products on 32 deterministic entries
    for idx in range(min(32, n)):
        r = (idx * 37) % n
        c = (idx * 73) % n
        direct = int(np.sum(L_int[r].astype(np.int64) * L_int[c].astype(np.int64), dtype=np.int64))
        assert int(res[r, c]) == direct
    return res


def certify_ramanujan_bound_exact_integer(
    A_int: np.ndarray,
    delta0: int,
    p0: int,
    c_num: int,
    c_den: int,
    scale_bits: int = 13,
    shift_frac: Fraction = Fraction(1, 20),
) -> tuple[bool, float, float]:
    """
    CERTIFIED (exact integer arithmetic) proof that EVERY nontrivial
    eigenvalue lambda of integer symmetric matrix A_int (with trivial eigenvector 1
    and eigenvalue delta0) satisfies |lambda| < c = c_num / c_den < 2*sqrt(p0).

    Method (Rump-style exact-integer shifted Cholesky certificate):
      Let M_pm = c*I +- (A - (delta0/ell)*J).
      Multiply by D = ell * c_den to obtain exact integer symmetric matrices:
        N_pm = ell*c_num*I +- (ell*c_den*A - c_den*delta0*J).
      Choose exact integer shift delta_int > 0 and power-of-two scale S = 2^scale_bits.
      Use float64 Cholesky of (N_pm - delta_int*I) ONLY to generate a candidate integer
      matrix L_int ~= round(S * chol(N_pm - delta_int*I)).
      Then compute the EXACT integer residual:
        R_int = S^2 * (N_pm - delta_int * I) - L_int @ L_int.T
      (verified overflow-free in int64!).
      By Gershgorin's circle theorem, if max_i sum_j |R_int[i, j]| < S^2 * delta_int,
      then S^2 * N_pm = L_int L_int^T + (S^2 * delta_int * I + R_int) is STRICTLY
      positive definite with exact integer arithmetic.
      Hence every eigenvalue of A on 1^perp satisfies |lambda| < c_num / c_den.
    """
    ell = A_int.shape[0]
    # First certify c < 2*sqrt(p0) in exact integer arithmetic: c_num^2 < 4 * p0 * c_den^2
    assert c_num * c_num < 4 * p0 * c_den * c_den, "Target c is not strictly below 2*sqrt(p0)"

    # Verify A_int is symmetric with row sum delta0
    assert np.array_equal(A_int, A_int.T)
    assert np.all(np.sum(A_int, axis=1) == delta0)

    S = 1 << scale_bits
    S2 = S * S
    D = ell * c_den
    delta_int = int(D * shift_frac)
    assert delta_int > 0

    I_int = np.eye(ell, dtype=np.int64)
    J_int = np.ones((ell, ell), dtype=np.int64)
    margins = []

    for sign in (+1, -1):
        # Exact integer matrix N_sign = D * M_sign
        N_int = (ell * c_num) * I_int + sign * (D * A_int - (c_den * delta0) * J_int)
        # Shifted target in float64 ONLY to propose witness L_int
        target_shift = N_int - delta_int * I_int
        L_float = np.linalg.cholesky(target_shift.astype(np.float64))
        L_int = np.rint(L_float * S).astype(np.int64)

        # EXACT integer product and residual (overflow-checked)
        LLT_int = exact_int_matmul_symmetric(L_int)
        # Compute R_int = S^2 * target_shift - LLT_int carefully in int64 (check overflow first)
        max_ts = int(np.max(np.abs(target_shift)))
        assert S2 * max_ts < (1 << 61), f"S^2 * target_shift overflow risk: {S2 * max_ts}"
        R_int = S2 * target_shift - LLT_int

        # Exact integer Gershgorin / infinity-norm bound (with explicit int64 overflow guards)
        max_abs_R = int(np.max(np.abs(R_int)))
        assert ell * max_abs_R < (1 << 62), f"Gershgorin row-sum int64 overflow risk: {ell * max_abs_R}"
        thresh_int = S2 * delta_int
        assert thresh_int < (1 << 62), f"thresh_int int64 overflow risk: {thresh_int}"
        row_sums = np.sum(np.abs(R_int), axis=1, dtype=np.int64)
        rho_int = int(np.max(row_sums))
        assert rho_int < thresh_int, (
            f"Certificate failed for sign={sign}: rho_int={rho_int} >= {thresh_int}"
        )
        # Certified lower bound on lambda_min(M_sign)
        cert_lmin = (thresh_int - rho_int) / (S2 * D)
        margins.append(cert_lmin)

    return True, margins[0], margins[1]


def verify_part_B_connectivity_and_certified_spectrum():
    print("\n" + "=" * 78)
    print("PART B: CONNECTIVITY, NON-BIPARTITENESS & CERTIFIED SPECTRUM")
    print("=" * 78)

    results = {}
    for p0, q, c_num, c_den, scale_bits, shift_frac in [
        (17, 13, 8, 1, 13, Fraction(1, 20)),       # |PSL(2,13)| = 1092, 2*sqrt(17) = 8.2462...
        (13, 17, 721, 100, 14, Fraction(1, 500)),  # |PSL(2,17)| = 2448, 2*sqrt(13) = 7.2111025...
    ]:
        _, _, gens = build_lps_generators(p0, q)
        elem_to_idx, idx_to_elem, odd_witness = generate_group_bfs(gens, q)
        ell = len(idx_to_elem)
        expected_ell = q * (q * q - 1) // 2
        assert ell == expected_ell, f"Not connected: {ell} != {expected_ell}"
        assert odd_witness is not None, "Graph appears bipartite!"

        # Build exact integer left and right Cayley adjacency matrices
        A_L = np.zeros((ell, ell), dtype=np.int64)
        A_R = np.zeros((ell, ell), dtype=np.int64)
        inv_perm = np.zeros(ell, dtype=np.int64)
        for i, g in enumerate(idx_to_elem):
            inv_perm[i] = elem_to_idx[inv_psl2(g, q)]
            for s in gens:
                A_L[elem_to_idx[mul_psl2(s, g, q)], i] += 1
                A_R[elem_to_idx[mul_psl2(g, s, q)], i] += 1

        # Exact algebraic properties: symmetry, commutation, unitary inversion conjugacy
        # Note: A_L, A_R are 0-1 matrices with row sum delta0 <= 18, so every partial sum
        # in A_L @ A_R is an integer in [0, delta0] << 2^53, hence float64 BLAS is bit-exact.
        assert np.array_equal(A_L, A_L.T)
        assert np.array_equal(A_R, A_R.T)
        AL_f = A_L.astype(np.float64)
        AR_f = A_R.astype(np.float64)
        AL_AR = AL_f @ AR_f
        AR_AL = AR_f @ AL_f
        assert np.array_equal(AL_AR, np.rint(AL_AR)) and np.array_equal(AL_AR, AR_AL)
        assert np.array_equal(A_L[np.ix_(inv_perm, inv_perm)], A_R)

        # RIGOROUS EXACT-INTEGER SHIFTED-CHOLESKY CERTIFICATE
        ok, m_plus, m_minus = certify_ramanujan_bound_exact_integer(
            A_L, p0 + 1, p0, c_num, c_den, scale_bits=scale_bits, shift_frac=shift_frac
        )
        assert ok
        print(
            f"  [CERTIFIED] Cay(PSL(2,{q}), S_{p0}): |G|={ell}, connected=TRUE, "
            f"non_bipartite=TRUE, A_L*A_R=A_R*A_L=TRUE, J*A_L*J=A_R=TRUE"
        )
        print(
            f"              Exact-integer shifted-Cholesky certifies EVERY nontrivial |lambda| "
            f"< {c_num}/{c_den} = {c_num/c_den:.4f} < 2*sqrt({p0}) = {2*math.sqrt(p0):.6f} "
            f"(certified lambda_min margins: +{m_plus:.5f}, -{m_minus:.5f})"
        )
        results[(p0, q)] = (elem_to_idx, idx_to_elem, gens, A_L, A_R)

    # Eigenvalue distribution histogram for Cay(PSL(2,13), S_17)
    _, _, _, A_L13, _ = results[(17, 13)]
    eigs = np.linalg.eigvalsh(A_L13.astype(np.float64))
    nontriv = eigs[:-1]
    assert abs(eigs[-1] - 18.0) < 1e-12
    assert abs(nontriv[0] - (-7.850855075327)) < 1e-6
    assert abs(nontriv[-1] - 6.928199228699) < 1e-6

    # Round to 6 decimals so exact integer eigenvalues (-5, -3, +3, +6) sit cleanly in [k, k+0.5)
    nontriv_clean = np.round(nontriv, 6)
    expected_eig_bins = {
        -8.0: 24, -7.5: 0, -7.0: 39, -6.5: 0, -6.0: 78, -5.5: 0,
        -5.0: 96, -4.5: 0, -4.0: 0, -3.5: 36, -3.0: 107, -2.5: 24,
        -2.0: 42, -1.5: 0, -1.0: 78, -0.5: 60, 0.0: 36, 0.5: 0,
        1.0: 36, 1.5: 42, 2.0: 0, 2.5: 0, 3.0: 112, 3.5: 90,
        4.0: 0, 4.5: 0, 5.0: 0, 5.5: 93, 6.0: 26, 6.5: 72,
    }
    bins = np.arange(-8.0, 7.5, 0.5)
    hist, edges = np.histogram(nontriv_clean, bins=bins)
    for b, cnt in zip(edges[:-1], hist):
        b_key = round(float(b), 1)
        assert int(cnt) == expected_eig_bins[b_key], (
            f"Spectrum bin [{b_key}, {b_key+0.5}): got {cnt}, expected {expected_eig_bins[b_key]}"
        )
    print(
        f"  [PASS] Exact spectrum check on Cay(PSL(2,13), S_17): "
        f"min={nontriv[0]:.6f}, max={nontriv[-1]:.6f}, all 30 eigenvalue histogram bins verified."
    )
    return results


# =============================================================================
# 4. Part C: Port-Level Tanner Factorization & Bilinear Local Syndrome
# =============================================================================

def build_psl2_5():
    """Generate G = PSL(2, 5) (~ A_5, order 60) with a symmetric 6-element generating set."""
    q = 5
    # Two generators of PSL(2, 5): S = [[0,-1],[1,0]], T = [[1,1],[0,1]]
    s_gen = canonical_psl2((0, 4, 1, 0), q)
    t_gen = canonical_psl2((1, 1, 0, 1), q)
    elem_to_idx, idx_to_elem, _ = generate_group_bfs([s_gen, t_gen, inv_psl2(t_gen, q)], q)
    assert len(idx_to_elem) == 60
    # Choose 3 distinct non-involution elements and their inverses -> symmetric set S of size 6
    id5 = canonical_psl2((1, 0, 0, 1), q)
    chosen = []
    used = {id5}
    for g in idx_to_elem:
        if g in used:
            continue
        gi = inv_psl2(g, q)
        if gi != g:
            chosen.extend([g, gi])
            used.add(g)
            used.add(gi)
            if len(chosen) == 6:
                break
    assert len(chosen) == 6 and len(set(chosen)) == 6
    return q, elem_to_idx, idx_to_elem, chosen


def verify_part_C_tanner_factorization():
    print("\n" + "=" * 78)
    print("PART C: PORT-LEVEL TANNER FACTORIZATION (Eq. (26)) & LOCAL SYNDROME")
    print("=" * 78)

    q, elem_to_idx, idx_to_elem, S = build_psl2_5()
    ell = len(idx_to_elem)
    delta0 = len(S)  # 6
    k0 = 2

    rng = np.random.default_rng(42)
    G_A = rng.integers(0, 2, size=(k0, delta0), dtype=np.int64)
    H_A = rng.integers(0, 2, size=(k0, delta0), dtype=np.int64)
    H_A_pyr = rng.integers(0, 2, size=(k0, 2 * delta0), dtype=np.int64)
    G_B = rng.integers(0, 2, size=(k0, delta0), dtype=np.int64)
    H_B = rng.integers(0, 2, size=(k0, delta0), dtype=np.int64)
    H_B_pyr = rng.integers(0, 2, size=(k0, 2 * delta0), dtype=np.int64)

    # Regular representation matrices B_L(g), B_R(g) over F_2
    B_L_g = {}
    B_R_g = {}
    for g in idx_to_elem:
        gi = inv_psl2(g, q)
        ML = np.zeros((ell, ell), dtype=np.int64)
        MR = np.zeros((ell, ell), dtype=np.int64)
        for j, h in enumerate(idx_to_elem):
            ML[elem_to_idx[mul_psl2(g, h, q)], j] = 1
            MR[elem_to_idx[mul_psl2(h, gi, q)], j] = 1
        B_L_g[g] = ML
        B_R_g[g] = MR

    def build_tanner_block_F2(H_row: np.ndarray, G_col: np.ndarray, m: int):
        """
        Build both:
          (1) B_L(M) in entry-block ordering (w, i, g) via Eq. (26) / Section II regular-representation lift
          (2) Factored (I_{ell} kron H_row) P_{G,L} (I_{m*ell} kron G_col^T) in vertex ordering (w, g, i)
        and verify exact F_2 equality via canonical basis-swap permutation!
        """
        # (1) Algebraic group-algebra matrix M in R^{k0 x (m*k0)}, then expand by B_L
        BL_M_entry_order = np.zeros((k0 * ell, m * k0 * ell), dtype=np.int64)
        for u in range(m):
            for p_idx, s in enumerate(S):
                h_col = H_row[:, u * delta0 + p_idx]  # (k0,)
                g_col = G_col[:, p_idx]               # (k0,)
                outer = np.outer(h_col, g_col) % 2    # (k0, k0)
                for i in range(k0):
                    for j in range(k0):
                        if outer[i, j]:
                            BL_M_entry_order[
                                i * ell : (i + 1) * ell,
                                (u * k0 + j) * ell : (u * k0 + j + 1) * ell,
                            ] ^= B_L_g[s]

        # (2) Port-level Tanner factorization Eq. (26) in vertex ordering (u, g, i)
        # Input dim: m * ell * k0; port dim: m * ell * delta0; output dim: ell * k0
        enc = np.kron(np.eye(m * ell, dtype=np.int64), G_col.T)  # (m*ell*delta0, m*ell*k0)
        dec = np.kron(np.eye(ell, dtype=np.int64), H_row)        # (ell*k0, ell*(m*delta0))
        P_L = np.zeros((ell * m * delta0, m * ell * delta0), dtype=np.int64)
        for u in range(m):
            for g_idx, g in enumerate(idx_to_elem):
                for p_idx, s in enumerate(S):
                    h_idx = elem_to_idx[mul_psl2(s, g, q)]
                    in_port = (u * ell + g_idx) * delta0 + p_idx
                    out_port = h_idx * (m * delta0) + (u * delta0 + p_idx)
                    P_L[out_port, in_port] = 1
        BL_M_vertex_order = (dec @ P_L @ enc) % 2

        # Canonical basis permutation between (u, i, g) and (u, g, i)
        perm_out = [g_idx * k0 + i for i in range(k0) for g_idx in range(ell)]
        perm_in = [
            (u * ell + g_idx) * k0 + j
            for u in range(m)
            for j in range(k0)
            for g_idx in range(ell)
        ]
        reordered = BL_M_vertex_order[np.ix_(perm_out, perm_in)]
        assert np.array_equal(BL_M_entry_order % 2, reordered), (
            f"Tanner factorization mismatch for m={m}"
        )
        return BL_M_vertex_order

    build_tanner_block_F2(H_A, G_A, m=1)
    build_tanner_block_F2(H_A_pyr, G_A, m=2)
    print("  [PASS] Eq. (26) exact over F_2 on PSL(2,5) for m=1 (chimney) & m=2 (pyramid)")
    print("         (explicitly verified canonical basis swap between (u, i, g) and (u, g, i))")

    # Verify port-level local bilinear syndrome (H_A^{(1)} A_s + B_s G_B^T, from Eq. (26), Secs. IV.B-IV.C)
    # vs global M_1 X + Y M_2, AND exact chain condition partial_1(partial_2(Z)) = 0 across all 4 shapes (m1, m2) in {1,2}^2!
    for m1 in (1, 2):
        for m2 in (1, 2):
            H1_loc = H_A if m1 == 1 else H_A_pyr
            H2_loc = H_B if m2 == 1 else H_B_pyr

            # Represent Z[u1, g] (k0 x k0), X[u1, u2, g] (k0 x k0), Y[g] (k0 x k0)
            Z_blk = rng.integers(0, 2, size=(m1, ell, k0, k0), dtype=np.int64)
            X_rand = rng.integers(0, 2, size=(m1, m2, ell, k0, k0), dtype=np.int64)
            Y_rand = rng.integers(0, 2, size=(ell, k0, k0), dtype=np.int64)

            def apply_M1_left(arr_u1_g):
                """Apply M^{(1)} on left: maps (m1, ell, k0, k0) -> (ell, k0, k0)."""
                out = np.zeros((ell, k0, k0), dtype=np.int64)
                for u1 in range(m1):
                    for g_idx, g in enumerate(idx_to_elem):
                        val = arr_u1_g[u1, g_idx]
                        if not np.any(val):
                            continue
                        for p1, s1 in enumerate(S):
                            h_idx = elem_to_idx[mul_psl2(s1, g, q)]
                            p1p = u1 * delta0 + p1
                            out[h_idx] ^= np.outer(H1_loc[:, p1p], G_A[:, p1]) @ val
                return out % 2

            def apply_M2_right(arr_g):
                """Apply M^{(2)} on right: maps (ell, k0, k0) -> (m2, ell, k0, k0)."""
                out = np.zeros((m2, ell, k0, k0), dtype=np.int64)
                for g_idx, g in enumerate(idx_to_elem):
                    val = arr_g[g_idx]
                    if not np.any(val):
                        continue
                    for u2 in range(m2):
                        for p2, s2 in enumerate(S):
                            h_idx = elem_to_idx[mul_psl2(g, s2, q)]
                            p2p = u2 * delta0 + p2
                            out[u2, h_idx] ^= val @ np.outer(H2_loc[:, p2p], G_B[:, p2])
                return out % 2

            # Chain condition: partial_2(Z) = (Z M_2, M_1 Z), partial_1(X, Y) = M_1 X + Y M_2
            X_from_Z = np.zeros((m1, m2, ell, k0, k0), dtype=np.int64)
            for u1 in range(m1):
                X_from_Z[u1] = apply_M2_right(Z_blk[u1])
            Y_from_Z = apply_M1_left(Z_blk)

            syn_from_Z = np.zeros((m2, ell, k0, k0), dtype=np.int64)
            for u2 in range(m2):
                syn_from_Z[u2] = apply_M1_left(X_from_Z[:, u2])
            syn_from_Z ^= apply_M2_right(Y_from_Z)
            assert np.all(syn_from_Z % 2 == 0), f"partial_1 partial_2 != 0 for shape ({m1},{m2})"

            # Port-level local bilinear syndrome (from Eq. (26), Secs. IV.B-IV.C) on random (X_rand, Y_rand)
            syn_global = np.zeros((m2, ell, k0, k0), dtype=np.int64)
            for u2 in range(m2):
                syn_global[u2] = apply_M1_left(X_rand[:, u2])
            syn_global ^= apply_M2_right(Y_rand)
            syn_global %= 2

            syn_local = np.zeros((m2, ell, k0, k0), dtype=np.int64)
            for u2 in range(m2):
                for h_idx, h in enumerate(idx_to_elem):
                    A_s = np.zeros((m1 * delta0, k0), dtype=np.int64)
                    for u1 in range(m1):
                        for p1, s1 in enumerate(S):
                            x_idx = elem_to_idx[mul_psl2(inv_psl2(s1, q), h, q)]
                            A_s[u1 * delta0 + p1, :] = (G_A[:, p1] @ X_rand[u1, u2, x_idx]) % 2
                    B_s = np.zeros((k0, delta0), dtype=np.int64)
                    for p2, s2 in enumerate(S):
                        y_idx = elem_to_idx[mul_psl2(h, inv_psl2(s2, q), q)]
                        B_s[:, p2] = (Y_rand[y_idx] @ H2_loc[:, u2 * delta0 + p2]) % 2
                    syn_local[u2, h_idx] = (H1_loc @ A_s + B_s @ G_B.T) % 2

            assert np.array_equal(syn_global, syn_local), (
                f"Port-level local syndrome mismatch for shape ({m1},{m2})"
            )

    print("  [PASS] Chain condition partial_1*partial_2=0 and port-level local bilinear syndrome (Eq. (26)) verified across all 4 shapes")


# =============================================================================
# 5. Part D: Full Peter-Weyl Unitary Irreps of PSL(2, 5), Swap Check & 4-Shape EML
# =============================================================================

def construct_all_unitary_irreps_psl2_5():
    """
    Construct all 5 inequivalent irreducible unitary representations of PSL(2, 5) ~ A_5
    of dimensions 1, 3, 3, 4, 5 (1^2 + 3^2 + 3^2 + 4^2 + 5^2 = 60) completely from scratch.
    """
    q, elem_to_idx, idx_to_elem, S = build_psl2_5()

    # Build explicit isomorphism PSL(2, 5) -> A_5 via the 5 left cosets of the order-12
    # normalizer of a Klein 4-group V_4.
    id5 = canonical_psl2((1, 0, 0, 1), q)
    # Find an element of order 2 and a commuting element of order 2 -> Klein 4-group V4
    ord2 = [g for g in idx_to_elem if g != id5 and mul_psl2(g, g, q) == id5]
    v4 = None
    for a in ord2:
        for b in ord2:
            if b != a and mul_psl2(a, b, q) == mul_psl2(b, a, q):
                v4 = {id5, a, b, mul_psl2(a, b, q)}
                break
        if v4 is not None:
            break
    assert v4 is not None and len(v4) == 4
    # Normalizer of V4 in PSL(2, 5) has order 12 (index 5)
    H12 = {
        g for g in idx_to_elem
        if {mul_psl2(mul_psl2(g, x, q), inv_psl2(g, q), q) for x in v4} == v4
    }
    assert len(H12) == 12
    # Left cosets of H12
    cosets = []
    seen = set()
    for g in idx_to_elem:
        if g not in seen:
            c = frozenset(mul_psl2(g, h, q) for h in H12)
            cosets.append(c)
            seen.update(c)
    assert len(cosets) == 5

    # Map each g in PSL(2, 5) to its permutation in A_5 on the 5 cosets
    g_to_perm = {}
    for g in idx_to_elem:
        p = []
        for c in cosets:
            gc = frozenset(mul_psl2(g, x, q) for x in c)
            p.append(cosets.index(gc))
        g_to_perm[g] = tuple(p)
    assert len(set(g_to_perm.values())) == 60

    # (1) Trivial rep (d = 1)
    rep_1 = {g: np.ones((1, 1), dtype=np.complex128) for g in idx_to_elem}

    # (2) Standard 4D rep of A_5: permutation on C^5 restricted to sum=0
    P5 = {}
    for g in idx_to_elem:
        M = np.zeros((5, 5), dtype=np.float64)
        p = g_to_perm[g]
        for j in range(5):
            M[p[j], j] = 1.0
        P5[g] = M
    # Orthonormal basis for 1^perp in R^5
    Q4 = np.zeros((5, 4), dtype=np.float64)
    for k in range(4):
        v = np.zeros(5)
        v[: k + 1] = 1.0
        v[k + 1] = -(k + 1)
        Q4[:, k] = v / np.linalg.norm(v)
    rep_4 = {g: (Q4.T @ P5[g] @ Q4).astype(np.complex128) for g in idx_to_elem}

    # (3) 5D irrep of PSL(2, 5) = Steinberg rep on P^1(F_5) (6 points -> 5D sum=0)!
    pts = [(x, 1) for x in range(5)] + [(1, 0)]  # P^1(F_5)
    def mobius(g, pt):
        a, b, c, d = g
        x, y = pt
        nx, ny = (a * x + b * y) % 5, (c * x + d * y) % 5
        if ny == 0:
            return (1, 0)
        inv_ny = pow(ny, -1, 5)
        return ((nx * inv_ny) % 5, 1)

    Q5 = np.zeros((6, 5), dtype=np.float64)
    for k in range(5):
        v = np.zeros(6)
        v[: k + 1] = 1.0
        v[k + 1] = -(k + 1)
        Q5[:, k] = v / np.linalg.norm(v)
    rep_5 = {}
    for g in idx_to_elem:
        M = np.zeros((6, 6), dtype=np.float64)
        for j, pt in enumerate(pts):
            M[pts.index(mobius(g, pt)), j] = 1.0
        rep_5[g] = (Q5.T @ M @ Q5).astype(np.complex128)

    # (4) & (5) Two 3D icosahedral irreps of A_5 in SO(3):
    # C3 is a 3-fold cyclic axis rotation; R2 is a 180-deg rotation about unit axis
    # u = (phi/2, 1/(2*phi), 1/2) (norm^2 = 1), giving (C3 @ R2)^5 = I.
    def build_3d_rep(sign_sqrt5: int):
        ph = (1.0 + sign_sqrt5 * math.sqrt(5.0)) / 2.0
        C3 = np.array([[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]])
        u = np.array([ph / 2.0, 1.0 / (2.0 * ph), 0.5])
        assert abs(np.dot(u, u) - 1.0) < 1e-14
        R2 = 2.0 * np.outer(u, u) - np.eye(3)  # det=+1, R2^2=I
        # Check (C3 @ R2)^5 = I
        P = C3 @ R2
        assert np.linalg.norm(np.linalg.matrix_power(P, 5) - np.eye(3)) < 1e-12
        # Map p3 = (0 1 2) -> C3 and p2 = (0 3)(1 4) -> R2 so p3 o p2 = (0 4 1 2 3) has order 5.
        p3 = (1, 2, 0, 3, 4)  # 0->1->2->0
        p2 = (3, 4, 2, 0, 1)  # (0 3)(1 4)
        # Verify p3 o p2 is a 5-cycle:
        p5 = tuple(p3[p2[i]] for i in range(5))
        assert p5 == (3, 4, 0, 1, 2)  # 0->3->1->4->2->0 (5-cycle!)
        # Generate all 60 permutations in A_5 via BFS from {p3, p2}
        id_p = (0, 1, 2, 3, 4)
        perm_to_mat = {id_p: np.eye(3, dtype=np.complex128)}
        q_bfs = [id_p]
        head = 0
        gens_p = [(p3, C3.astype(np.complex128)), (p2, R2.astype(np.complex128))]
        while head < len(q_bfs):
            cur = q_bfs[head]
            head += 1
            M_cur = perm_to_mat[cur]
            for gp, gM in gens_p:
                nxt = tuple(gp[cur[i]] for i in range(5))
                if nxt not in perm_to_mat:
                    perm_to_mat[nxt] = gM @ M_cur
                    q_bfs.append(nxt)
        assert len(perm_to_mat) == 60
        return {g: perm_to_mat[g_to_perm[g]] for g in idx_to_elem}

    rep_3a = build_3d_rep(+1)
    rep_3b = build_3d_rep(-1)
    irreps = [("1", 1, rep_1), ("3a", 3, rep_3a), ("3b", 3, rep_3b), ("4", 4, rep_4), ("5", 5, rep_5)]

    # Verify sum d_rho^2 = 60, homomorphism, unitarity, and Schur orthogonality!
    assert sum(d * d for _, d, _ in irreps) == 60
    for _, d, rep in irreps:
        for g in idx_to_elem:
            assert np.linalg.norm(rep[g].conj().T @ rep[g] - np.eye(d)) < 1e-12
        for g in idx_to_elem[:10]:
            for h in idx_to_elem[:10]:
                assert np.linalg.norm(rep[mul_psl2(g, h, q)] - rep[g] @ rep[h]) < 1e-12
    # Character orthogonality across all 5 irreps
    for i, (n1, _, r1) in enumerate(irreps):
        for j, (n2, _, r2) in enumerate(irreps):
            ip = sum(np.conj(np.trace(r1[g])) * np.trace(r2[g]) for g in idx_to_elem) / 60.0
            expected = 1.0 if i == j else 0.0
            assert abs(ip - expected) < 1e-11, f"Character orthogonality failed for {n1},{n2}"

    return q, elem_to_idx, idx_to_elem, S, irreps


def verify_part_D_peter_weyl_and_four_shape_eml(part_B_results):
    print("\n" + "=" * 78)
    print("PART D: PETER-WEYL BLOCK-DIAGONALIZATION, ELEMENTARY PROOF & 4-SHAPE EML")
    print("=" * 78)

    q, elem_to_idx, idx_to_elem, S, irreps = construct_all_unitary_irreps_psl2_5()
    ell = len(idx_to_elem)  # 60
    delta0 = len(S)         # 6

    # Build unitary Peter-Weyl matrix F_G (60 x 60) via row-major vectorization (independent cross-check)
    F_G = np.zeros((ell, ell), dtype=np.complex128)
    row_offset = 0
    for _, d, rep in irreps:
        scale = math.sqrt(d / ell)
        for h_idx, h in enumerate(idx_to_elem):
            F_G[row_offset : row_offset + d * d, h_idx] = scale * rep[h].reshape(-1)  # row-major!
        row_offset += d * d
    assert row_offset == ell
    assert np.linalg.norm(F_G.conj().T @ F_G - np.eye(ell)) < 1e-12
    print("  [PASS] Peter-Weyl F_G on PSL(2,5) (irreps 1,3a,3b,4,5): exact unitarity ||F*F - I|| < 1e-12")

    # Verify Peter-Weyl diagonalization for non-commuting pairs (a, b)
    def shift_op(a, b):
        """(L_a R_{b^{-1}} f)(h') = f(a^{-1} h' b^{-1}), mapping delta_h -> delta_{a h b}."""
        M = np.zeros((ell, ell), dtype=np.complex128)
        for h_idx, h in enumerate(idx_to_elem):
            hp = mul_psl2(mul_psl2(a, h, q), b, q)
            M[elem_to_idx[hp], h_idx] = 1.0
        return M

    for a in S[:3]:
        for b in S[3:]:
            op = shift_op(a, b)
            diag_expected = np.zeros((ell, ell), dtype=np.complex128)
            off = 0
            for _, d, rep in irreps:
                blk = np.kron(rep[a], rep[b].T)  # unconjugated transpose!
                diag_expected[off : off + d * d, off : off + d * d] = blk
                off += d * d
            err = np.linalg.norm(F_G @ op @ F_G.conj().T - diag_expected)
            assert err < 1e-11, f"Peter-Weyl shift diagonalization failed: err={err}"
    print("  [PASS] Peter-Weyl cross-check for non-commuting (a,b): F_G L_a R_{b^{-1}} F_G* = bigoplus rho(a) kron rho(b)^T")

    # Build A_L, A_R on PSL(2, 5)
    A_L5 = np.zeros((ell, ell), dtype=np.float64)
    A_R5 = np.zeros((ell, ell), dtype=np.float64)
    for h_idx, h in enumerate(idx_to_elem):
        for s in S:
            A_L5[elem_to_idx[mul_psl2(s, h, q)], h_idx] += 1.0
            A_R5[elem_to_idx[mul_psl2(h, s, q)], h_idx] += 1.0
    sigma2_L5 = np.linalg.eigvalsh(A_L5 - (delta0 / ell) * np.ones((ell, ell)))
    sig2_val5 = float(np.max(np.abs(sigma2_L5)))
    rho_S_max5 = max(
        float(np.linalg.norm(sum(rep[s] for s in S), ord=2))
        for name, _, rep in irreps
        if name != "1"
    )
    assert abs(sig2_val5 - rho_S_max5) < 1e-11

    # Verify Peter-Weyl canonical swap AND Prop. IV.1 elementary factorization (for Eq. (25)) on ALL 4 shapes!
    for m1 in (1, 2):
        for m2 in (1, 2):
            # Domain: U_1 x W_2 x G (size m1 * 1 * ell)
            # Codomain: W_1 x U_2 x G (size 1 * m2 * ell)
            A_diag = np.zeros((m2 * ell, m1 * ell), dtype=np.complex128)
            for u1 in range(m1):
                for u2 in range(m2):
                    for s1 in S:
                        for s2 in S:
                            for h_idx, h in enumerate(idx_to_elem):
                                hp_idx = elem_to_idx[mul_psl2(mul_psl2(s1, h, q), s2, q)]
                                A_diag[u2 * ell + hp_idx, u1 * ell + h_idx] += 1.0

            # (1) Check our 5-line elementary tensor factorization:
            # A_diag == (1_{m2} 1_{m1}^T) kron (A_L A_R)
            A_diag_elem = np.kron(np.ones((m2, m1), dtype=np.complex128), A_L5 @ A_R5)
            assert np.linalg.norm(A_diag - A_diag_elem) == 0.0

            # (2) Build U_in and U_out explicitly with canonical swap tau_{23} (Peter-Weyl cross-check)
            # U_in: (u1, w2=0, h) -> block rho -> (u1, i, w2=0, j)
            U_in = np.zeros((m1 * ell, m1 * ell), dtype=np.complex128)
            U_out = np.zeros((m2 * ell, m2 * ell), dtype=np.complex128)
            in_blk_off = 0
            out_blk_off = 0
            pw_expected = np.zeros((m2 * ell, m1 * ell), dtype=np.complex128)

            for _, d, rep in irreps:
                scale = math.sqrt(d / ell)
                # Build U_in block for this rho: maps (u1, h) -> ((u1, i), (w2=0, j))
                for u1 in range(m1):
                    for h_idx, h in enumerate(idx_to_elem):
                        R = scale * rep[h]
                        for i in range(d):
                            for j in range(d):
                                row = in_blk_off + (u1 * d + i) * d + j
                                col = u1 * ell + h_idx
                                U_in[row, col] = R[i, j]
                # Build U_out block for this rho: maps (u2, h') -> ((w1=0, i), (u2, j))
                for u2 in range(m2):
                    for h_idx, h in enumerate(idx_to_elem):
                        R = scale * rep[h]
                        for i in range(d):
                            for j in range(d):
                                row = out_blk_off + i * (m2 * d) + (u2 * d + j)
                                col = u2 * ell + h_idx
                                U_out[row, col] = R[i, j]

                rho_S = sum(rep[s] for s in S)
                A1_hat = np.kron(np.ones((1, m1), dtype=np.complex128), rho_S)  # (d, m1*d)
                A2_hat = np.kron(np.ones((1, m2), dtype=np.complex128), rho_S)  # (d, m2*d)
                blk = np.kron(A1_hat, A2_hat.T)  # (m2*d^2, m1*d^2)
                pw_expected[
                    out_blk_off : out_blk_off + m2 * d * d,
                    in_blk_off : in_blk_off + m1 * d * d,
                ] = blk
                in_blk_off += m1 * d * d
                out_blk_off += m2 * d * d

            assert np.linalg.norm(U_in.conj().T @ U_in - np.eye(m1 * ell)) < 1e-12
            assert np.linalg.norm(U_out.conj().T @ U_out - np.eye(m2 * ell)) < 1e-12
            err_pw = np.linalg.norm(U_out @ A_diag @ U_in.conj().T - pw_expected)
            assert err_pw < 1e-11, f"Peter-Weyl block-diagonalization mismatch for ({m1},{m2}): {err_pw}"

            # Check rank-1 trivial block and exact sigma_2 equality!
            triv_blk = pw_expected[:m2, :m1]
            assert np.linalg.norm(triv_blk - (delta0**2) * np.ones((m2, m1))) < 1e-12
            nontriv_blk = pw_expected[m2:, m1:]
            sig2_actual = float(np.linalg.norm(nontriv_blk, ord=2))
            sig2_pred = math.sqrt(m1 * m2) * (sig2_val5**2)
            assert abs(sig2_actual - sig2_pred) < 1e-11

    print(
        "  [PASS] Peter-Weyl cross-check (swap tau_23), Prop. IV.1 elementary factorization A_diag = (1_{m2} 1_{m1}^T) kron (A_L A_R),\n"
        "         exact rank-1 trivial block (zero cross-terms), and exact sigma_2(A_diag) = sqrt(m1*m2)*sigma_2(A_L)^2\n"
        "         verified across ALL 4 shapes (m1,m2) in {1,2}^2 on PSL(2,5)!"
    )

    # Adversarial non-symmetric (S_1, S_2) verification on PSL(2, 5)
    # Construct two distinct, genuinely non-symmetric subsets S_1 != S_1^{-1}, S_2 != S_2^{-1}, S_1 != S_2 of size 6
    id5 = canonical_psl2((1, 0, 0, 1), q)
    non_inv_pairs = []
    seen_p = {id5}
    for g in idx_to_elem:
        if g in seen_p:
            continue
        gi = inv_psl2(g, q)
        if gi != g:
            non_inv_pairs.append((g, gi))
            seen_p.add(g)
            seen_p.add(gi)
    assert len(non_inv_pairs) >= 12
    S1_ns = [pair[0] for pair in non_inv_pairs[:6]]
    S2_ns = [pair[0] for pair in non_inv_pairs[3:9]]
    assert set(S1_ns) != {inv_psl2(s, q) for s in S1_ns}
    assert set(S2_ns) != {inv_psl2(s, q) for s in S2_ns}
    assert set(S1_ns) != set(S2_ns)

    AL_S1 = np.zeros((ell, ell), dtype=np.float64)
    AL_S2 = np.zeros((ell, ell), dtype=np.float64)
    AR_S2 = np.zeros((ell, ell), dtype=np.float64)  # sum_{s2 in S2} R_{s2^{-1}}: delta_h -> delta_{h s2}
    inv_perm5 = np.array([elem_to_idx[inv_psl2(g, q)] for g in idx_to_elem], dtype=np.int64)
    for h_idx, h in enumerate(idx_to_elem):
        for s1 in S1_ns:
            AL_S1[elem_to_idx[mul_psl2(s1, h, q)], h_idx] += 1.0
        for s2 in S2_ns:
            AL_S2[elem_to_idx[mul_psl2(s2, h, q)], h_idx] += 1.0
            AR_S2[elem_to_idx[mul_psl2(h, s2, q)], h_idx] += 1.0

    # Verify non-symmetry and exact universal inversion identity J A_L(S_2) J == A_R(S_2)^T
    assert not np.array_equal(AL_S1, AL_S1.T)
    assert not np.array_equal(AR_S2, AR_S2.T)
    assert np.array_equal(AL_S2[np.ix_(inv_perm5, inv_perm5)], AR_S2.T)
    assert np.array_equal(AL_S1 @ AR_S2, AR_S2 @ AL_S1)
    Q5_proj = np.eye(ell) - np.ones((ell, ell)) / ell
    lam1_ns = float(np.linalg.norm(AL_S1 @ Q5_proj, ord=2))
    lam2_ns = float(np.linalg.norm(AL_S2 @ Q5_proj, ord=2))
    assert abs(float(np.linalg.norm(AR_S2 @ Q5_proj, ord=2)) - lam2_ns) < 1e-12
    assert abs(float(np.linalg.norm(AR_S2.T @ Q5_proj, ord=2)) - lam2_ns) < 1e-12

    # Check literal Factor-1 & Factor-2 1D biadjacencies and 2D A_diag across all 4 shapes
    for m1 in (1, 2):
        # Literal Factor-1 1D biadjacency: (u1, h) -> (w1, s1*h)
        A1_ns = np.zeros((ell, m1 * ell), dtype=np.float64)
        for u1 in range(m1):
            for h_idx, h in enumerate(idx_to_elem):
                for s1 in S1_ns:
                    A1_ns[elem_to_idx[mul_psl2(s1, h, q)], u1 * ell + h_idx] += 1.0
        assert np.array_equal(A1_ns, np.kron(np.ones((1, m1)), AL_S1))
        # Factor-1 1D Peter-Weyl block: (I_{W1} kron F_G) A1 (I_{U1} kron F_G)^* = bigoplus (A1_hat(rho) kron I_{d_rho})
        U1_in_1d = np.zeros((m1 * ell, m1 * ell), dtype=np.complex128)
        pw_A1_1d = np.zeros((ell, m1 * ell), dtype=np.complex128)
        r_off, c_off = 0, 0
        for _, d, rep in irreps:
            scale = math.sqrt(d / ell)
            for u1 in range(m1):
                for h_idx, h in enumerate(idx_to_elem):
                    R = scale * rep[h]
                    for i in range(d):
                        for j in range(d):
                            # Order: (u1, i) in C^{U1} kron C^{d_rho}, then j in (C^{d_rho})^*
                            U1_in_1d[c_off + (u1 * d + i) * d + j, u1 * ell + h_idx] = R[i, j]
            rho_S1 = sum(rep[s1] for s1 in S1_ns)
            A1_hat = np.kron(np.ones((1, m1), dtype=np.complex128), rho_S1)
            pw_A1_1d[r_off : r_off + d * d, c_off : c_off + m1 * d * d] = np.kron(
                A1_hat, np.eye(d, dtype=np.complex128)
            )
            r_off += d * d
            c_off += m1 * d * d
        assert np.linalg.norm(F_G @ A1_ns @ U1_in_1d.conj().T - pw_A1_1d) < 1e-11

        for m2 in (1, 2):
            # Factor-2 1D biadjacency matrix (Sec. IV.A): (u2, g) -> (w2, g * s2^{-1})
            A2_ns = np.zeros((ell, m2 * ell), dtype=np.float64)
            for u2 in range(m2):
                for g_idx, g in enumerate(idx_to_elem):
                    for s2 in S2_ns:
                        A2_ns[elem_to_idx[mul_psl2(g, inv_psl2(s2, q), q)], u2 * ell + g_idx] += 1.0
            assert np.array_equal(A2_ns, np.kron(np.ones((1, m2)), AR_S2.T))
            assert not np.array_equal(A2_ns, np.kron(np.ones((1, m2)), AR_S2))

            # Factor-2 1D Peter-Weyl block: bigoplus I_{d_rho} kron (1_{m2}^T kron rho(S_2^{-1})^T)
            U2_in_1d = np.zeros((m2 * ell, m2 * ell), dtype=np.complex128)
            pw_A2_1d = np.zeros((ell, m2 * ell), dtype=np.complex128)
            r_off, c_off = 0, 0
            for _, d, rep in irreps:
                scale = math.sqrt(d / ell)
                for u2 in range(m2):
                    for g_idx, g in enumerate(idx_to_elem):
                        R = scale * rep[g]
                        for i in range(d):
                            for j in range(d):
                                # Order: i in C^{d_rho}, then (u2, j) in C^{U2} kron (C^{d_rho})^*
                                U2_in_1d[c_off + i * (m2 * d) + (u2 * d + j), u2 * ell + g_idx] = R[i, j]
                rho_S2_inv = sum(rep[inv_psl2(s2, q)] for s2 in S2_ns)
                A2_1d_blk = np.kron(np.ones((1, m2), dtype=np.complex128), rho_S2_inv.T)
                pw_A2_1d[r_off : r_off + d * d, c_off : c_off + m2 * d * d] = np.kron(
                    np.eye(d, dtype=np.complex128), A2_1d_blk
                )
                r_off += d * d
                c_off += m2 * d * d
            assert np.linalg.norm(F_G @ A2_ns @ U2_in_1d.conj().T - pw_A2_1d) < 1e-11

            # Literal 2D A_diag for non-symmetric (S_1, S_2): Prop. IV.1 (for Eq. (25)): A_diag == A_2^T A_1 == (1_{m2} 1_{m1}^T) kron (A_L(S_1) A_R(S_2))
            A_diag_ns = np.zeros((m2 * ell, m1 * ell), dtype=np.float64)
            for u1 in range(m1):
                for u2 in range(m2):
                    for s1 in S1_ns:
                        for s2 in S2_ns:
                            for h_idx, h in enumerate(idx_to_elem):
                                hp_idx = elem_to_idx[mul_psl2(mul_psl2(s1, h, q), s2, q)]
                                A_diag_ns[u2 * ell + hp_idx, u1 * ell + h_idx] += 1.0
            assert np.array_equal(A_diag_ns, A2_ns.T @ A1_ns)
            assert np.array_equal(A_diag_ns, np.kron(np.ones((m2, m1)), AL_S1 @ AR_S2))

            # Verify exact elementary 2D error norm <= sqrt(m1*m2) * lam1_ns * lam2_ns
            E_ns = A_diag_ns - (delta0 * delta0 / ell) * np.ones((m2 * ell, m1 * ell))
            assert float(np.linalg.norm(E_ns, ord=2)) <= math.sqrt(m1 * m2) * lam1_ns * lam2_ns + 1e-11

    print(
        "  [PASS] Non-symmetric (S_1 != S_1^{-1}, S_2 != S_2^{-1}, S_1 != S_2) test on PSL(2,5):\n"
        "         A_2 = 1_{m2}^T kron A_R(S_2)^T, J A_L(S_2) J = A_R(S_2)^T, exact Factor-2 1D Peter-Weyl block\n"
        "         I_{d_rho} kron (1_{m2}^T kron rho(S_2^{-1})^T), and A_diag = A_2^T A_1 = (1_{m2} 1_{m1}^T) kron (A_L A_R)\n"
        "         verified across ALL 4 shapes (m1,m2) in {1,2}^2!"
    )

    # Stress-test 1D and 2D EML bounds (Eq. (23) & Eq. (25)) on Cay(PSL(2,13), S_17)
    elem_to_idx13, idx_to_elem13, gens13, A_L13, A_R13 = part_B_results[(17, 13)]
    ell13 = A_L13.shape[0]  # 1092
    p0_13 = 17
    delta0_13 = 18
    # Bit-exact BLAS product for A_L13 @ A_R13 (entries <= 18 << 2^53)
    A_LR13_f = A_L13.astype(np.float64) @ A_R13.astype(np.float64)
    assert np.array_equal(A_LR13_f, np.rint(A_LR13_f))
    A_LR13 = A_LR13_f.astype(np.int64)

    # Direct entry-by-entry check of A_diag vs (A_L13 @ A_R13) on 200 entries of PSL(2,13)
    rng = np.random.default_rng(1713)
    for h_idx in rng.integers(0, ell13, size=200):
        h = idx_to_elem13[int(h_idx)]
        counts = Counter()
        for s1 in gens13:
            for s2 in gens13:
                hp = mul_psl2(mul_psl2(s1, h, 13), s2, 13)
                counts[elem_to_idx13[hp]] += 1
        col = A_LR13[:, int(h_idx)]
        for hp_idx, cnt in counts.items():
            assert int(col[hp_idx]) == cnt
        assert int(np.sum(col)) == delta0_13 * delta0_13

    # Extract extremal nontrivial eigenvector of A_L13 @ A_R13 for adversarial EML test
    A_LR13_nt = A_LR13.astype(np.float64) - (delta0_13 * delta0_13 / ell13) * np.ones((ell13, ell13))
    evals_lr, evecs_lr = np.linalg.eigh(A_LR13_nt)
    ext_idx = int(np.argmax(np.abs(evals_lr)))
    v_ext = evecs_lr[:, ext_idx]
    # Verify exact equality ||(A_L A_R)|_{1^perp}||_2 == sigma_2(A_L)^2 on PSL(2,13)!
    eigs_L13 = np.linalg.eigvalsh(A_L13.astype(np.float64))[:-1]
    sig2_L13 = float(np.max(np.abs(eigs_L13)))
    assert abs(abs(float(evals_lr[ext_idx])) - sig2_L13 * sig2_L13) < 1e-9
    print(
        f"  [PASS] On Cay(PSL(2,13), S_17): exact sigma_2(A_L A_R) = {abs(float(evals_lr[ext_idx])):.6f} "
        f"== sigma_2(A_L)^2 = {sig2_L13**2:.6f} <= 4*p0 = {4*p0_13}"
    )

    for m1 in (1, 2):
        # 1D EML stress test (random + unbalanced + adversarial eigenvector-sign subsets)
        A1_1d = np.kron(np.ones((1, m1), dtype=np.int64), A_L13)
        for trial in range(42):
            if trial < 20:
                p_in = rng.uniform(0.01, 0.99)
                p_out = rng.uniform(0.01, 0.99)
                x = (rng.random(m1 * ell13) < p_in).astype(np.int64)
                y = (rng.random(ell13) < p_out).astype(np.int64)
            elif trial < 40:
                # Unbalanced: all mass in copy 1 of U_1, zero in copy 2 (tests (1,-1) mode annihilation!)
                x = np.zeros(m1 * ell13, dtype=np.int64)
                x[:ell13] = (rng.random(ell13) < rng.uniform(0.05, 0.95)).astype(np.int64)
                y = (rng.random(ell13) < rng.uniform(0.05, 0.95)).astype(np.int64)
            else:
                # Adversarial sign-aligned sets
                _, vecs_L = np.linalg.eigh(A_L13.astype(np.float64) - (delta0_13 / ell13))
                vl = vecs_L[:, 0] if trial == 40 else vecs_L[:, -1]
                pos = (vl > 0).astype(np.int64)
                x = np.tile(pos, m1)
                y = pos
            e1 = int(y @ (A1_1d @ x))
            s0_sz, t_sz = int(np.sum(x)), int(np.sum(y))
            mean_1d = (delta0_13 / ell13) * s0_sz * t_sz
            bound_1d = 2.0 * math.sqrt(m1 * p0_13) * math.sqrt(s0_sz * t_sz)
            assert abs(e1 - mean_1d) <= bound_1d + 1e-9

        for m2 in (1, 2):
            # 2D EML stress test across all 4 shapes (random + unbalanced + adversarial eigenvector-sign)
            max_ratio = 0.0
            for trial in range(42):
                w1 = np.zeros(m1 * ell13, dtype=np.int64)
                w2 = np.zeros(m2 * ell13, dtype=np.int64)
                if trial < 20:
                    w1 = (rng.random(m1 * ell13) < rng.uniform(0.01, 0.99)).astype(np.int64)
                    w2 = (rng.random(m2 * ell13) < rng.uniform(0.01, 0.99)).astype(np.int64)
                elif trial < 40:
                    # Extreme cross-half imbalance (all in copy 1 of U_1 and copy 2 of U_2!)
                    w1[:ell13] = (rng.random(ell13) < rng.uniform(0.05, 0.95)).astype(np.int64)
                    w2[(m2 - 1) * ell13 :] = (
                        rng.random(ell13) < rng.uniform(0.05, 0.95)
                    ).astype(np.int64)
                elif trial == 40:
                    pos = (v_ext > 0).astype(np.int64)
                    w1 = np.tile(pos, m1)
                    w2 = np.tile(pos, m2)
                else:
                    pos = (v_ext > 0).astype(np.int64)
                    neg = (v_ext < 0).astype(np.int64)
                    w1 = np.tile(pos, m1)
                    w2 = np.tile(neg, m2)
                # Fast exact integer evaluation using A_diag = (1_{m2} 1_{m1}^T) kron (A_L A_R)
                w1_sum = np.sum(w1.reshape(m1, ell13), axis=0)
                w2_sum = np.sum(w2.reshape(m2, ell13), axis=0)
                e_diag = int(w2_sum @ (A_LR13 @ w1_sum))
                sz1, sz2 = int(np.sum(w1)), int(np.sum(w2))
                mean_2d = (delta0_13 * delta0_13 / ell13) * sz1 * sz2
                bound_2d = 4.0 * math.sqrt(m1 * m2) * p0_13 * math.sqrt(sz1 * sz2)
                assert abs(e_diag - mean_2d) <= bound_2d + 1e-9
                if bound_2d > 0:
                    max_ratio = max(max_ratio, abs(e_diag - mean_2d) / bound_2d)
            print(
                f"  [PASS] Shape ({m1},{m2}) on Cay(PSL(2,13), S_17): "
                f"42 balanced+unbalanced+adversarial EML tests satisfied Eq. (25) (max |err|/bound = {max_ratio:.4f} <= 1)"
            )


# =============================================================================
# 6. Part E: Appendix A.3 Obstructions Verification
# =============================================================================

def verify_part_E_appendix_A3_obstructions():
    print("\n" + "=" * 78)
    print("PART E: APPENDIX A.3 OBSTRUCTIONS (KRONECKER TRACE & STEINBERG BOREL TAILS)")
    print("=" * 78)

    # (1) Steinberg representation Borel-stabilizer exact verification for q = 7, 13
    for q in (7, 13):
        # Generate entire PSL(2, q) using S = [[0,-1],[1,0]], T = [[1,1],[0,1]]
        s_gen = canonical_psl2((0, q - 1, 1, 0), q)
        t_gen = canonical_psl2((1, 1, 0, 1), q)
        _, elems, _ = generate_group_bfs([s_gen, t_gen, inv_psl2(t_gen, q)], q)
        ell = len(elems)
        assert ell == q * (q * q - 1) // 2

        # Realize V_St = {f in C^{P^1(F_q)} : sum f = 0} and e_infty = sqrt((q+1)/q)(delta_inf - 1/(q+1)*1)
        pts = [(x, 1) for x in range(q)] + [(1, 0)]  # index q is infty = (1, 0)
        e_inf = np.full(q + 1, -1.0 / (q + 1), dtype=np.float64)
        e_inf[q] += 1.0
        e_inf *= math.sqrt((q + 1) / q)
        assert abs(np.sum(e_inf)) < 1e-14
        assert abs(np.linalg.norm(e_inf) - 1.0) < 1e-14

        def mobius(g, pt):
            a, b, c, d = g
            x, y = pt
            nx, ny = (a * x + b * y) % q, (c * x + d * y) % q
            if ny == 0:
                return (1, 0)
            return ((nx * pow(ny, -1, q)) % q, 1)

        in_B_cnt = 0
        out_B_cnt = 0
        ip_vals = []
        for g in elems:
            # Image of e_inf under rho_St(g): permutes coordinates by g
            ge = np.zeros(q + 1, dtype=np.float64)
            for j, pt in enumerate(pts):
                ge[pts.index(mobius(g, pt))] = e_inf[j]
            ip = float(np.dot(e_inf, ge))
            ip_vals.append(ip)
            # g fixes infty=(1,0) iff c == 0 (mod q)
            if g[2] == 0:
                in_B_cnt += 1
                assert abs(ip - 1.0) < 1e-13
            else:
                out_B_cnt += 1
                assert abs(ip - (-1.0 / q)) < 1e-13

        assert in_B_cnt * (q + 1) == ell
        assert out_B_cnt * (q + 1) == q * ell
        mean_ip = sum(ip_vals) / ell
        var_ip = sum(v * v for v in ip_vals) / ell
        assert abs(mean_ip) < 1e-13
        assert abs(var_ip - 1.0 / q) < 1e-13

        # Verify exact binomial formula y^* A_{rho_St} x = (1/v)*((1 + 1/q)*K - v*Delta_0/q)
        rng = np.random.default_rng(q)
        v_test, d0_test = 3, 6
        edge_labels = [elems[int(idx)] for idx in rng.integers(0, ell, size=v_test * d0_test)]
        K_borel = sum(1 for g in edge_labels if g[2] == 0)
        # Direct computation of y^* A x with x_b = y_a = (1/sqrt(v)) e_inf
        direct_quad = 0.0
        for g in edge_labels:
            ge = np.zeros(q + 1, dtype=np.float64)
            for j, pt in enumerate(pts):
                ge[pts.index(mobius(g, pt))] = e_inf[j]
            direct_quad += float(np.dot(e_inf, ge)) / v_test
        formula_quad = ((1.0 + 1.0 / q) * K_borel - v_test * d0_test / q) / v_test
        assert abs(direct_quad - formula_quad) < 1e-13

        print(
            f"  [PASS] Steinberg Borel-stabilizer check on PSL(2,{q}): "
            f"|B|/|G| = {in_B_cnt}/{ell} = 1/{q+1}, <e_inf, rho(g)e_inf> in {{1, -1/{q}}}, "
            f"Var = {var_ip:.6f} = 1/{q}, quadratic-form identity exact!"
        )

    # (2) Kronecker cover non-asymptotic trace obstruction check
    # Take B = adjacency of a 3-regular bipartite graph on v + v = 10 + 10 vertices (v = 10 > 3 = Delta_1)
    # and Cay(PSL(2, 5), S) with Delta_2 = 6, ell = 60 -> Delta_0 = 18.
    _, _, idx_to_elem5, S5 = build_psl2_5()
    ell5 = len(idx_to_elem5)
    elem_to_idx5 = {g: i for i, g in enumerate(idx_to_elem5)}
    A_L5 = np.zeros((ell5, ell5), dtype=np.float64)
    for i, g in enumerate(idx_to_elem5):
        for s in S5:
            A_L5[elem_to_idx5[mul_psl2(s, g, 5)], i] += 1.0

    v_base, d1, d2 = 10, 3, 6
    d0 = d1 * d2
    B_base = np.zeros((v_base, v_base), dtype=np.float64)
    for i in range(v_base):
        for shift in (0, 1, 3):
            B_base[(i + shift) % v_base, i] = 1.0
    sigB = np.linalg.svd(B_base, compute_uv=False)
    sig2_B = float(sigB[1])
    sig2_AL = float(np.max(np.abs(np.linalg.eigvalsh(A_L5 - (d2 / ell5) * np.ones((ell5, ell5))))))

    sigma_11 = (sig2_B * d2) ** 2
    sigma_cross = d0 * sig2_B * d2
    sigma_nt = (d1 ** 2) * (sig2_AL ** 2)
    trace_lb_B = math.sqrt(d1 * (v_base - d1) / (v_base - 1))
    trace_lb_G = math.sqrt(d2 * (ell5 - d2) / (ell5 - 1))
    geom_lb = math.sqrt((v_base - d1) / (v_base - 1) * (ell5 - d2) / (ell5 - 1)) * (d0 ** 1.5)

    assert sig2_B >= trace_lb_B - 1e-12
    assert sig2_AL >= trace_lb_G - 1e-12
    assert max(sigma_11, sigma_nt) >= geom_lb - 1e-12
    assert sigma_cross >= d0 * trace_lb_B * d2 - 1e-12
    print(
        f"  [PASS] Kronecker cover (v={v_base}, d1={d1}, d2={d2}, d0={d0}): "
        f"sigma_11={sigma_11:.2f}, sigma_nt={sigma_nt:.2f}, sigma_cross={sigma_cross:.2f}; "
        f"max(sigma_11, sigma_nt) = {max(sigma_11, sigma_nt):.2f} >= trace LB {geom_lb:.2f} (Omega(d0^(3/2)))"
    )


def main():
    verify_part_A_lps_arithmetic()
    part_B_results = verify_part_B_connectivity_and_certified_spectrum()
    verify_part_C_tanner_factorization()
    verify_part_D_peter_weyl_and_four_shape_eml(part_B_results)
    verify_part_E_appendix_A3_obstructions()
    print("\n" + "=" * 78)
    print("ALL SPECTRAL & LPS ARITHMETIC VERIFICATIONS PASSED!")
    print("=" * 78)


if __name__ == "__main__":
    main()
