#!/usr/bin/env python3
"""
Independent Verification of Deterministic O(1)-Word-RAM PSL(2, q) Indexing,
Unsigned-Safe O(q) Modular Inverse Table, Turing-Machine Streaming Enumeration,
Exact Integer Cascade Depth L, Rem. II.3 Rate Interval (1/13, 2/17], and
Linear-Time Deterministic Cone_5 Overlap Pairing.

Companion verification script for Sections II.C, IV.D, and V.

Run with:
    python3 -W error python_verification/verify_psl2_indexing.py
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

Matrix2 = Tuple[int, int, int, int]  # (a, b, c, d) mod q


# ---------------------------------------------------------------------------
# 1. Unsigned-Safe O(q) Modular Inverse Recurrence
# ---------------------------------------------------------------------------

def build_inv_table_unsigned_safe(q: int) -> List[int]:
    """
    Deterministic O(q) word-RAM modular inverse table for odd prime q.

    Uses the unsigned-safe recurrence:
        inv[x] = (q - ((q // x) * inv[q % x]) % q) % q
    so EVERY intermediate value is non-negative and strictly < q^2 < 2*ell.
    """
    assert q >= 3 and q % 2 == 1, f"q must be an odd prime, got {q}"
    inv = [0] * q
    inv[1] = 1
    for x in range(2, q):
        quot = q // x
        rem = q % x
        assert 1 <= rem < x, f"q={q} is composite (divisible by {x})"
        prod_mod = (quot * inv[rem]) % q
        # Unsigned-safe subtraction: prod_mod in [1, q-1], so q - prod_mod in [1, q-1]
        diff = q - prod_mod
        assert 0 <= diff < q, f"Unsigned invariant violated at q={q}, x={x}: diff={diff}"
        inv[x] = diff % q
        assert 1 <= inv[x] < q
        assert (x * inv[x]) % q == 1, f"Inverse check failed at q={q}, x={x}"
    return inv


def verify_naive_underflow_counterexample() -> None:
    """
    Verify counterexample: naive unreduced `q - (q // x) * inv[q % x]`
    becomes deeply negative (e.g., -106 at q=29, x=3), confirming why the
    unsigned-safe reduction `(q - ((q // x) * inv[q % x]) % q) % q` is required.
    """
    q = 29
    inv = build_inv_table_unsigned_safe(q)
    naive_x3 = q - (q // 3) * inv[q % 3]
    assert naive_x3 == -106, f"Expected -106 at q=29, x=3; got {naive_x3}"
    safe_x3 = (q - ((q // 3) * inv[q % 3]) % q) % q
    assert safe_x3 == 10 and (3 * safe_x3) % q == 1


# ---------------------------------------------------------------------------
# 2. Canonical Bijection idx : PSL(2, q) <-> {0, ..., ell - 1} (Zero Divisions)
# ---------------------------------------------------------------------------

def canonicalize_psl2(mat: Matrix2, q: int) -> Matrix2:
    """
    Unique representative of {A, -A} in PSL(2, q) for odd prime q:
      - Type I:  1 <= a <= (q - 1) // 2, b, c, d in [0, q - 1]
      - Type II: a == 0, 1 <= b <= (q - 1) // 2, c, d in [0, q - 1]
    Uses O(1) additions/comparisons and ZERO modular divisions.
    """
    a, b, c, d = mat[0] % q, mat[1] % q, mat[2] % q, mat[3] % q
    assert (a * d - b * c) % q == 1, f"Not in SL(2, {q}): {mat}"
    half = (q - 1) // 2
    if a != 0:
        if a > half:
            a, b, c, d = (q - a) % q, (q - b) % q, (q - c) % q, (q - d) % q
    else:
        assert b != 0, "det == 1 forbids a == b == 0"
        if b > half:
            b, c, d = (q - b) % q, (q - c) % q, (q - d) % q
    return (a, b, c, d)


def psl2_idx(mat: Matrix2, q: int) -> int:
    """
    O(1)-word-RAM closed-form bijection idx : PSL(2, q) -> {0, ..., ell - 1}.
    Uses ZERO modular divisions and keeps all intermediates < ell = q(q^2 - 1)/2.
    """
    a, b, c, d = canonicalize_psl2(mat, q)
    half = (q - 1) // 2
    if a != 0:
        # Type I: (a - 1) in [0, half - 1], b in [0, q - 1], c in [0, q - 1]
        return ((a - 1) * q + b) * q + c
    # Type II: offset = half * q^2, (b - 1) in [0, half - 1], d in [0, q - 1]
    return half * q * q + (b - 1) * q + d


def psl2_idx_inv(index: int, q: int, inv: Sequence[int]) -> Matrix2:
    """
    O(1)-word-RAM inverse bijection idx^{-1} : {0, ..., ell - 1} -> PSL(2, q)
    using the precomputed O(q) modular-inverse table `inv`.
    """
    half = (q - 1) // 2
    ell = q * (q * q - 1) // 2
    assert 0 <= index < ell, f"Index {index} out of [0, {ell})"
    type1_count = half * q * q
    if index < type1_count:
        c = index % q
        tmp = index // q
        b = tmp % q
        a = (tmp // q) + 1
        d = (inv[a] * ((1 + b * c) % q)) % q
        return (a, b, c, d)
    rem = index - type1_count
    d = rem % q
    b = (rem // q) + 1
    c = (q - inv[b]) % q
    return (0, b, c, d)


def psl2_mul(x: Matrix2, y: Matrix2, q: int) -> Matrix2:
    """Exact 2x2 multiplication in SL(2, q), canonicalized to PSL(2, q)."""
    a = (x[0] * y[0] + x[1] * y[2]) % q
    b = (x[0] * y[1] + x[1] * y[3]) % q
    c = (x[2] * y[0] + x[3] * y[2]) % q
    d = (x[2] * y[1] + x[3] * y[3]) % q
    return canonicalize_psl2((a, b, c, d), q)


def psl2_inv(x: Matrix2, q: int) -> Matrix2:
    """Exact inverse in PSL(2, q): [[d, -b], [-c, a]] (zero divisions)."""
    return canonicalize_psl2((x[3] % q, (q - x[1]) % q, (q - x[2]) % q, x[0] % q), q)


# ---------------------------------------------------------------------------
# 3. Streaming Multi-Tape Turing-Machine Enumeration (Outer-Loop Extended GCD)
# ---------------------------------------------------------------------------

def ext_gcd_inv(x: int, q: int) -> int:
    """Deterministic extended Euclidean modular inverse in O(log^2 q) bit ops."""
    old_r, r = x, q
    old_s, s = 1, 0
    while r != 0:
        quot = old_r // r
        old_r, r = r, old_r - quot * r
        old_s, s = s, old_s - quot * s
    assert old_r == 1
    return old_s % q


def stream_psl2_turing_machine(q: int) -> List[Tuple[int, Matrix2]]:
    """
    Multi-tape TM streaming enumeration: computes ONE extended GCD per
    outer-loop value a (Type I) and b (Type II); total O(q log^2 q) = o(ell)
    bit operations, with ZERO random access into an inv[] array.
    """
    half = (q - 1) // 2
    out: List[Tuple[int, Matrix2]] = []
    idx = 0
    # Type I: outer loop over a in [1, half]
    for a in range(1, half + 1):
        a_inv = ext_gcd_inv(a, q)
        for b in range(q):
            for c in range(q):
                d = (a_inv * ((1 + b * c) % q)) % q
                out.append((idx, (a, b, c, d)))
                idx += 1
    # Type II: outer loop over b in [1, half]
    for b in range(1, half + 1):
        c = (q - ext_gcd_inv(b, q)) % q
        for d in range(q):
            out.append((idx, (0, b, c, d)))
            idx += 1
    return out


# ---------------------------------------------------------------------------
# 4. LPS Generator Construction (Both q == 5 mod 8 Closed Form & General q == 1 mod 4)
# ---------------------------------------------------------------------------

def det_sqrt_mod_q(val: int, q: int) -> int:
    """
    Deterministic square root mod q:
      - If q == 5 (mod 8): closed-form O(log q) formula from App. A.1.
      - If q == 1 (mod 8): deterministic O(q) scan (fallback for primes q == 1 (mod 8)).
    """
    val %= q
    if q % 8 == 5:
        i_q = pow(2, (q - 1) // 4, q)
        assert (i_q * i_q) % q == q - 1
        u = pow(val, (q + 3) // 8, q)
        if (u * u) % q == val:
            return u
        r = (i_q * u) % q
        assert (r * r) % q == val
        return r
    for r in range(1, q):
        if (r * r) % q == val:
            return r
    raise ValueError(f"{val} is not a quadratic residue mod {q}")


def build_lps_generators(p0: int, q: int) -> List[Matrix2]:
    """Build deterministic symmetric LPS generator set S_{p0} in PSL(2, q)."""
    i_q = det_sqrt_mod_q(q - 1, q)
    r_p0 = det_sqrt_mod_q(p0, q)
    r_inv = ext_gcd_inv(r_p0, q)
    bound = math.isqrt(p0)
    gens: List[Matrix2] = []
    # Parity-safe iteration: a0 > 0 odd; a1, a2, a3 even
    max_even = bound if bound % 2 == 0 else bound - 1
    for a0 in range(1, bound + 1, 2):
        rem0 = p0 - a0 * a0
        for a1 in range(-max_even, max_even + 1, 2):
            rem1 = rem0 - a1 * a1
            if rem1 < 0:
                continue
            for a2 in range(-max_even, max_even + 1, 2):
                rem2 = rem1 - a2 * a2
                if rem2 < 0:
                    continue
                a3_abs = math.isqrt(rem2)
                if a3_abs * a3_abs != rem2 or a3_abs % 2 != 0:
                    continue
                a3_vals = (0,) if a3_abs == 0 else (-a3_abs, a3_abs)
                for a3 in a3_vals:
                    m00 = (r_inv * (a0 + i_q * a1)) % q
                    m01 = (r_inv * (a2 + i_q * a3)) % q
                    m10 = (r_inv * (-a2 + i_q * a3)) % q
                    m11 = (r_inv * (a0 - i_q * a1)) % q
                    gens.append(canonicalize_psl2((m00, m01, m10, m11), q))
    assert len(gens) == p0 + 1, f"Expected {p0 + 1} LPS tuples, got {len(gens)}"
    return gens


# ---------------------------------------------------------------------------
# 5. Exact Integer Cascade Depth L, Rem. II.3 Rate Interval, and Cone_5 Pairing
# ---------------------------------------------------------------------------

def exact_integer_L(alpha_over_k0: Fraction, beta_2d: Fraction, ell: int) -> int:
    """
    Exact floating-point-free computation of L = max(1, ceil(log_{beta_2D}(T_0))),
    where T_0 = (alpha / k_0) * ell = (r / s) * ell and beta_2D = u / v > 1.
    Checks exact integer inequality u^L * s >= v^L * r * ell in O(L) steps.
    """
    assert beta_2d > 1 and alpha_over_k0 > 0 and ell >= 1
    r, s = alpha_over_k0.numerator, alpha_over_k0.denominator
    u, v = beta_2d.numerator, beta_2d.denominator
    # Smallest L >= 1 with (u/v)^L >= (r/s) * ell  <=>  u^L * s >= v^L * r * ell
    L = 1
    lhs = u * s
    rhs = v * r * ell
    while lhs < rhs:
        L += 1
        lhs *= u
        rhs *= v
    # Verify minimality
    assert Fraction(u, v) ** L >= alpha_over_k0 * ell
    if L > 1:
        assert Fraction(u, v) ** (L - 1) < alpha_over_k0 * ell
    return L


def verify_exact_rate_interval() -> None:
    """
    Verify for all L >= 2, x = (L - 1) / 2^R lies in [1/2, 1), and
    K / N = 1 / (2x^2 + 6x + 5) oscillates across the exact half-open interval
    (1/13, 2/17], attaining 2/17 identically at every L = 2^{R-1} + 1.
    """
    # L = 1 edge case
    n1 = 1 + 4 - 1  # (L + 2^{R+1} - 1) at L=1, R=1
    m1 = 1 + 2 - 1
    nd1 = 2
    assert Fraction(nd1 * nd1, n1 * n1 + m1 * m1) == Fraction(1, 5)

    attained_2_17 = 0
    for L in range(2, 513):
        R = (L - 1).bit_length()  # exact ceil(log2(L)) for L >= 2
        assert 2 ** (R - 1) < L <= 2 ** R
        n_tot = L + 2 ** (R + 1) - 1
        m_tot = L + 2 ** R - 1
        n_D = 2 ** R
        rate = Fraction(n_D * n_D, n_tot * n_tot + m_tot * m_tot)
        x = Fraction(L - 1, 2 ** R)
        assert Fraction(1, 2) <= x < 1
        assert rate == Fraction(1, 2 * x * x + 6 * x + 5)
        assert Fraction(1, 13) < rate <= Fraction(2, 17)
        if L == 2 ** (R - 1) + 1:
            assert rate == Fraction(2, 17)
            attained_2_17 += 1
        else:
            assert rate < Fraction(2, 17)
    assert attained_2_17 == 9  # R = 1..9 (L = 2, 3, 5, 9, 17, 33, 65, 129, 257)


def deterministic_cone5_overlap_pairing(
    x_checks: Sequence[Sequence[int]],
    z_checks: Sequence[Sequence[int]],
    n_qubits: int,
) -> List[Tuple[int, int, int, int]]:
    """
    Deterministic O_{w, q}(N_D) word-RAM Cone_5 overlap pairing:
    Given CSR incidence lists of X-checks and Z-checks, builds qubit-to-Z-check
    lists in O(sum |z|), then for each X-check x collects <= w_X * q_Z pairs
    (z, q), sorts them deterministically in O_{w, q}(1) time, and pairs
    consecutive equal-z entries into (x, q1, z, q2). Zero hashing, zero O(N^2).
    """
    z_of_q: List[List[int]] = [[] for _ in range(n_qubits)]
    for z_id, supp in enumerate(z_checks):
        for q in supp:
            z_of_q[q].append(z_id)

    pairings: List[Tuple[int, int, int, int]] = []
    for x_id, x_supp in enumerate(x_checks):
        local_pairs: List[Tuple[int, int]] = []
        for q in x_supp:
            for z_id in z_of_q[q]:
                local_pairs.append((z_id, q))
        local_pairs.sort()  # O_{w,q}(1) deterministic local sort
        i = 0
        m = len(local_pairs)
        while i < m:
            z_id = local_pairs[i][0]
            j = i
            while j < m and local_pairs[j][0] == z_id:
                j += 1
            run_len = j - i
            assert run_len % 2 == 0, f"CSS commutation violated on (x={x_id}, z={z_id})"
            for k in range(i, j, 2):
                pairings.append((x_id, local_pairs[k][1], z_id, local_pairs[k + 1][1]))
            i = j
    return pairings


# ---------------------------------------------------------------------------
# 6. Exhaustive Verification Driver Across Admissible Primes q == 1 (mod 4)
# ---------------------------------------------------------------------------

def verify_prime_psl2(q: int, full_group_mul: bool, lps_p0: int | None = None) -> Dict[str, int]:
    """Verify inv[], bijection idx/idx_inv, TM streaming, and group law on PSL(2, q)."""
    ell = q * (q * q - 1) // 2
    inv = build_inv_table_unsigned_safe(q)

    # 1. Exhaustive bijection & sign-quotient check over all ell indices
    seen_mats = set()
    id_idx = psl2_idx((1, 0, 0, 1), q)
    assert id_idx == 0, f"Identity must map to 0, got {id_idx}"
    assert psl2_idx((q - 1, 0, 0, q - 1), q) == 0, "-I must also map to 0"

    mats_by_idx: List[Matrix2] = []
    for i in range(ell):
        m = psl2_idx_inv(i, q, inv)
        assert (m[0] * m[3] - m[1] * m[2]) % q == 1
        assert psl2_idx(m, q) == i
        # Sign quotient invariance: -m mod q maps to exact same index i
        neg_m = ((q - m[0]) % q, (q - m[1]) % q, (q - m[2]) % q, (q - m[3]) % q)
        assert psl2_idx(neg_m, q) == i
        mats_by_idx.append(m)
        if full_group_mul:
            seen_mats.add(m)

    if full_group_mul:
        assert len(seen_mats) == ell
        # Verify against brute-force enumeration of all SL(2, q) (size 2*ell)
        sl2_count = 0
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    for d in range(q):
                        if (a * d - b * c) % q == 1:
                            sl2_count += 1
                            idx_val = psl2_idx((a, b, c, d), q)
                            assert mats_by_idx[idx_val] == canonicalize_psl2((a, b, c, d), q)
        assert sl2_count == 2 * ell

    # 2. Verify streaming Turing-machine outer-loop extended-GCD enumeration matches bit-for-bit
    tm_stream = stream_psl2_turing_machine(q)
    assert len(tm_stream) == ell
    for i, m in tm_stream:
        assert m == mats_by_idx[i]

    # 3. Verify O(1) left/right group multiplication & inverse law
    if lps_p0 is not None:
        gens = build_lps_generators(lps_p0, q)
        assert len(set(gens)) == lps_p0 + 1, f"Collision in S_{lps_p0} mod {q}"
        gen_set = set(gens)
        assert (1, 0, 0, 1) not in gen_set
        for g in gens:
            g_inv = psl2_inv(g, q)
            assert g_inv in gen_set, "LPS generator set not symmetric"
            assert g_inv != g, "LPS generator set contains involution"
        test_gens = gens
    else:
        # Standard generators of PSL(2, q): S = [[0, -1], [1, 0]], T = [[1, 1], [0, 1]],
        # plus diagonal/unipotent elements
        test_gens = [
            canonicalize_psl2((0, q - 1, 1, 0), q),
            canonicalize_psl2((1, 1, 0, 1), q),
            canonicalize_psl2((1, 0, 1, 1), q),
            canonicalize_psl2((2 % q, 1, 1, (inv[2] * 2) % q), q),
        ]

    # Test left & right permutation bijectivity + associativity + inverse recovery
    # across all ell group elements for every generator in test_gens
    for g in test_gens:
        g_inv = psl2_inv(g, q)
        left_seen = bytearray(ell)
        right_seen = bytearray(ell)
        for i, h in enumerate(mats_by_idx):
            lh = psl2_mul(g, h, q)
            rh = psl2_mul(h, g, q)
            li = psl2_idx(lh, q)
            ri = psl2_idx(rh, q)
            assert left_seen[li] == 0 and right_seen[ri] == 0
            left_seen[li] = 1
            right_seen[ri] = 1
            # Inverse recovery via idx_inv -> mul -> idx
            assert psl2_idx(psl2_mul(g_inv, mats_by_idx[li], q), q) == i
            assert psl2_idx(psl2_mul(mats_by_idx[ri], g_inv, q), q) == i
            # Left/right commutativity: (g * h) * g == g * (h * g)
            assert psl2_idx(psl2_mul(lh, g, q), q) == psl2_idx(psl2_mul(g, rh, q), q)

    return {"q": q, "ell": ell, "n_gens_tested": len(test_gens)}


def verify_cone5_pairing_on_steane() -> None:
    """Verify deterministic local-sort Cone_5 overlap pairing on [[7, 1, 3]] Steane code."""
    h_checks = [
        [0, 2, 4, 6],
        [1, 2, 5, 6],
        [3, 4, 5, 6],
    ]
    pairings = deterministic_cone5_overlap_pairing(h_checks, h_checks, 7)
    # 3 self-overlaps of size 4 (2 pairs each) + 6 cross-overlaps of size 2 (1 pair each) = 12 pairs
    assert len(pairings) == 12
    # Check each pairing (x, q1, z, q2) has distinct q1, q2 in x \cap z, covering every incidence once
    covered = set()
    for x, q1, z, q2 in pairings:
        assert q1 < q2
        assert q1 in h_checks[x] and q2 in h_checks[x]
        assert q1 in h_checks[z] and q2 in h_checks[z]
        assert (x, z, q1) not in covered and (x, z, q2) not in covered
        covered.add((x, z, q1))
        covered.add((x, z, q2))
    expected_incidences = sum(len(set(x) & set(z)) for x in h_checks for z in h_checks)
    assert len(covered) == expected_incidences == 24


def main() -> int:
    print("=== Independent Verification: PSL(2, q) Deterministic O(1) Indexing ===")

    # 1. naive underflow counterexample
    verify_naive_underflow_counterexample()
    print("[PASS] underflow check: naive q=29, x=3 yields -106; unsigned-safe yields 10 (3*10 == 1 mod 29)")

    # 2. Exact Rem. II.3 rate interval (1/13, 2/17]
    verify_exact_rate_interval()
    print("[PASS] Rem. II.3 rate check: K/N in (1/13, 2/17] for all L=2..512, attaining 2/17 at all L=2^{R-1}+1")

    # 3. Exact integer cascade depth L
    assert exact_integer_L(Fraction(1, 100), Fraction(2, 1), 1600) == 4  # T0 = 16 = 2^4 exact power
    assert exact_integer_L(Fraction(1, 100), Fraction(2, 1), 1601) == 5  # T0 = 16.01 -> 5
    assert exact_integer_L(Fraction(1, 1000), Fraction(51, 50), 10**9) == 698  # ceil(log_{1.02}(10^6)) = 698
    # Exact power boundary for rational beta_2D = 51/50 (floating-point log can misround here)
    p50_num = 51**50
    p50_den = 50**50
    assert exact_integer_L(Fraction(1, p50_den), Fraction(51, 50), p50_num) == 50
    assert exact_integer_L(Fraction(1, p50_den), Fraction(51, 50), p50_num + 1) == 51
    print("[PASS] Exact integer L: exact rational powering verified at exact powers & beta_2D=1.02")

    # 4. Deterministic Cone_5 local-sort overlap pairing
    verify_cone5_pairing_on_steane()
    print("[PASS] Deterministic Cone_5 overlap pairing verified on [[7,1,3]] Steane code (12 exact pairs)")

    # 5. Admissible primes q == 1 (mod 4): both q == 5 (mod 8) and q == 1 (mod 8),
    # including LPS progression pairs (p0=5, q=61) and (p0=17, q=13):
    # For (p0=5, q=29): (5/29)=+1 and 29 > 2*sqrt(5) = 4.47 (non-progression pair with valid LPS generators).
    # For (p0=5, q=61): 61 == 4*5+1 = 21 (mod 40) and q == 5 (mod 8), LPS progression.
    # For (p0=17, q=13): 13 > 2*sqrt(17) = 8.246 and (17/13) = (4/13) = +1, so non-collision check runs.
    # For (p0=5, q=41): 41 == 1 (mod 20) and 41 == 1 (mod 8), Appendix A.1 progression.
    prime_configs = [
        (5, True, None),     # q == 5 (mod 8), ell = 60, brute-force SL(2,5) checked
        (13, True, 17),      # q == 5 (mod 8), ell = 1092, full SL(2,13) + LPS S_17 (18 gens)
        (17, True, None),    # q == 1 (mod 8), ell = 2448, full SL(2,17) checked
        (29, False, 5),      # q == 5 (mod 8), ell = 12180, LPS S_5 (6 gens)
        (37, False, None),   # q == 5 (mod 8), ell = 25308
        (41, False, 5),      # q == 1 (mod 8), ell = 34440, Appendix A.1 progression q == 1 (mod 4p0) + LPS S_5
        (53, False, None),   # q == 5 (mod 8), ell = 74412
        (61, False, 5),      # q == 5 (mod 8), ell = 113460, exact progression q == 4p0+1 (mod 8p0) + LPS S_5
    ]

    for q, full_sl2, p0 in prime_configs:
        stats = verify_prime_psl2(q, full_group_mul=full_sl2, lps_p0=p0)
        tag = f"LPS S_{p0}" if p0 is not None else "SL2 gens"
        sl_tag = "+full SL2" if full_sl2 else ""
        print(
            f"[PASS] PSL(2, {stats['q']:2d}) (q mod 8 = {stats['q'] % 8}, ell = {stats['ell']:6d}): "
            f"100% bijective + unsigned-safe inv[] + TM stream + {stats['n_gens_tested']} {tag} {sl_tag}"
        )

    print("ALL CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
