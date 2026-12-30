#!/usr/bin/env python3
"""
Completely Independent Exact-Rational & 100-Digit Interval-Arithmetic Certifier
for the Parameterized Local Expansion Theorem and All Six Explicit-Prime Regimes
================================================================================
Companion certification script for Appendix B (Theorem B.1).

Zero raw float64 trust in any mathematical decision, threshold, or certificate:
  - Backend A (ExactRatIV): Pure Python `int` + `fractions.Fraction` outward-rounded
    interval arithmetic with certified Taylor + geometric remainder bounds for ln/log2/h2
    and exact integer-square-root brackets verified by squaring.
  - Backend B (mpmath.iv at 100 decimal digits): Outward-rounded arbitrary-precision
    interval arithmetic cross-verifying every transcendental bound, synchronized GV
    threshold (Appendix B.3), continuous secant-minus-tangent interval in Lemmas B.5 & B.6,
    and exact 42-term shape-resolved union bound.
  - Primality: Standalone recursive Pratt/Lucas primality certificates with explicit
    factorizations and primitive-root witnesses (no probabilistic tests or
    external CAS primality oracles).

Verifies:
  1. All 6 explicit-prime regimes (Qual-Beta2, Clean-Beta2, Tight-A, Tight-B, Tight-C,
     Tight-D) + sharpness witness p_low = 335,000,033 (all synchronized GV distances
     independently computed via 100-digit mpmath.iv bisection matching App. B.3).
  2. All conditions (J1)-(J19),
     including:
       - (J14) d_big2 >= d_big1
       - (J15) all <= N/2 binomial-tail caps & 2*k0 <= Delta_0/2
       - (J16) uniform d_sm >= 2 (absence of zero columns)
       - (J17) Lemma B.5 Case 0 + unconditional Case 2
       - (J18) exact post-union rank sums (-log2(2*k0-15) over 16 <= r <= 2*k0) +
               exact 42-term shape-resolved union bound (18 GV + 20 Lem. B.5 + 4 Lem. B.6) +
               integer M_cap safety for both m2=1 and m2=2
       - (J19) Pratt primality, p0 == 1 (mod 16), q0 == 1 (mod 4*p0), q0 mod 8,
               beta_2D > 1, R = max(1, ceil(log2(L))), Table V (J16) delta_min check
  3. Exact constrained quadratic minimization of E(k) in Lemma B.6(2) & 2-piece identity
     T1 + T2 = 2 * r_min.
  4. Both 5-term standard `clos(m1, m2)` and 3-term merged-set `clos_merged(m1, m2)` across
     all four cell shapes (m1, m2) in {1, 2}^2, plus exact Ramanujan p0-tightening and
     achieved beta_2D.
  5. End-to-end global code, distance (Prop. IV.4 Psi_beta + halved/
     directional spillover), Cone_5 applicability, and raw encoder resource bounds.
  6. Exports machine-readable JSON certificate to:
     `python_verification/certificates/explicit_prime_certificates.json`.

Must exit 0 under `python3 -W error -u certify_explicit_primes.py`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import time
import mpmath as mp


# =============================================================================
# BACKEND A: Pure Exact Rational Outward-Rounded Interval Arithmetic (ExactRatIV)
# =============================================================================

class ExactRatIV:
    """Closed exact rational interval [lo, hi] with zero floating-point arithmetic."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction | int, hi: Fraction | int | None = None):
        f_lo = lo if isinstance(lo, Fraction) else Fraction(lo)
        f_hi = f_lo if hi is None else (hi if isinstance(hi, Fraction) else Fraction(hi))
        if f_lo > f_hi:
            raise ValueError(f"Invalid interval [{f_lo}, {f_hi}]")
        self.lo = f_lo
        self.hi = f_hi

    @staticmethod
    def exact(x: Fraction | int | str) -> "ExactRatIV":
        f = x if isinstance(x, Fraction) else Fraction(x)
        return ExactRatIV(f, f)

    def __add__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        return ExactRatIV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        return self.__add__(other)

    def __sub__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        return ExactRatIV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        return ExactRatIV(o.lo - self.hi, o.hi - self.lo)

    def __neg__(self) -> "ExactRatIV":
        return ExactRatIV(-self.hi, -self.lo)

    def __mul__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return ExactRatIV(min(c), max(c))

    def __rmul__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        return self.__mul__(other)

    def __truediv__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Interval division across zero: {o}")
        inv = ExactRatIV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)
        return self * inv

    def __rtruediv__(self, other: "ExactRatIV | Fraction | int") -> "ExactRatIV":
        o = other if isinstance(other, ExactRatIV) else ExactRatIV(other)
        return o.__truediv__(self)


def rat_dec_down(x: Fraction, digits: int = 12) -> str:
    """Exact decimal string rounded strictly DOWN (toward -infinity) to `digits` places."""
    scale = 10 ** digits
    # Python // rounds toward -infinity!
    q = (x.numerator * scale) // x.denominator
    neg = q < 0
    q_abs = abs(q)
    whole, frac = divmod(q_abs, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def rat_dec_up(x: Fraction, digits: int = 12) -> str:
    """Exact decimal string rounded strictly UP (toward +infinity) to `digits` places."""
    scale = 10 ** digits
    q = -((-x.numerator * scale) // x.denominator)
    neg = q < 0
    q_abs = abs(q)
    whole, frac = divmod(q_abs, scale)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def rat_sqrt_ceil(x: Fraction) -> int:
    """Exact integer ceil(sqrt(x)) for nonnegative rational x, verified by exact squaring."""
    assert x >= 0
    if x == 0:
        return 0
    # ceil(sqrt(a/b)) = smallest integer t >= 1 with b * t^2 >= a
    a, b = x.numerator, x.denominator
    # floor(sqrt(a/b)) = isqrt(a // b)
    t = math.isqrt(a // b)
    while b * t * t < a:
        t += 1
    while t > 0 and b * (t - 1) * (t - 1) >= a:
        t -= 1
    assert b * t * t >= a
    assert t == 0 or b * (t - 1) * (t - 1) < a
    return t


def _rat_ln_near1(m: Fraction, terms: int = 24) -> ExactRatIV:
    """
    Certified rational interval for ln(m), m in [2/3, 3/2].
    Uses atanh series: ln(m) = 2 * sum_{j=0}^{N-1} u^{2j+1}/(2j+1) + R_N(u), u = (m-1)/(m+1).
    Since |u| <= 1/5, remainder satisfies:
      0 <= R_N(u) <= 2 u^{2N+1} / ((2N+1)(1 - u^2))   if u >= 0,
      2 u^{2N+1} / ((2N+1)(1 - u^2)) <= R_N(u) <= 0   if u < 0.
    """
    assert Fraction(2, 3) <= m <= Fraction(3, 2)
    u = (m - 1) / (m + 1)
    u2 = u * u
    s = Fraction(0)
    p = u
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= u2
    s *= 2
    rem = 2 * p / ((2 * terms + 1) * (1 - u2))
    if u >= 0:
        return ExactRatIV(s, s + rem)
    return ExactRatIV(s + rem, s)


# ln(2) = 3*ln(5/4) + ln(128/125) has u = 1/9 and u = 3/253 -> > 40 exact digits!
_RAT_LN2: ExactRatIV = (
    ExactRatIV(3) * _rat_ln_near1(Fraction(5, 4), terms=24)
    + _rat_ln_near1(Fraction(128, 125), terms=12)
)


def rat_ln(x: Fraction, terms: int = 22) -> ExactRatIV:
    """Certified rational interval for ln(x), any positive Fraction x."""
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / Fraction(1 << e) if e >= 0 else x * Fraction(1 << (-e))
    while m > Fraction(3, 2):
        m /= 2
        e += 1
    while m < Fraction(3, 4):
        m *= 2
        e -= 1
    assert Fraction(3, 4) <= m <= Fraction(3, 2)
    return ExactRatIV(e) * _RAT_LN2 + _rat_ln_near1(m, terms=terms)


def rat_log2(x: Fraction, terms: int = 22) -> ExactRatIV:
    return rat_ln(x, terms=terms) / _RAT_LN2


def rat_h2(p: Fraction, terms: int = 22) -> ExactRatIV:
    assert 0 < p < 1
    q = 1 - p
    return -(ExactRatIV(p) * rat_log2(p, terms=terms) + ExactRatIV(q) * rat_log2(q, terms=terms))


# =============================================================================
# BACKEND B: 100-Digit Outward-Rounded mpmath.iv Interval Arithmetic
# =============================================================================

mp.mp.dps = 110
mp.iv.dps = 100
_IV_LN2 = mp.iv.log(2)


def iv_rat(x: Fraction | int) -> mp.iv.mpf:
    if isinstance(x, int):
        return mp.iv.mpf(x)
    return mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator)


def iv_log2(x: mp.iv.mpf) -> mp.iv.mpf:
    return mp.iv.log(x) / _IV_LN2


def iv_h2(p: mp.iv.mpf) -> mp.iv.mpf:
    return (-p * mp.iv.log(p) - (1 - p) * mp.iv.log(1 - p)) / _IV_LN2


def iv_h2_prime(p: mp.iv.mpf) -> mp.iv.mpf:
    return mp.iv.log((1 - p) / p) / _IV_LN2


def iv_f_binom(N: int, r: Fraction) -> mp.iv.mpf:
    if 2 * r <= N:
        return mp.iv.mpf(N) * iv_h2(iv_rat(r / N))
    return mp.iv.mpf(N)


def iv_f_binom_prime(N: int, r: Fraction) -> mp.iv.mpf:
    if 2 * r < N:
        return iv_h2_prime(iv_rat(r / N))
    return mp.iv.mpf(0)


def assert_iv_consistent(rat_iv: ExactRatIV, mp_iv: mp.iv.mpf, label: str = "") -> None:
    """Cross-verify Backend A (ExactRatIV) and Backend B (100-digit mpmath.iv) overlap."""
    r_lo = iv_rat(rat_iv.lo).a
    r_hi = iv_rat(rat_iv.hi).b
    assert r_lo <= mp_iv.b and mp_iv.a <= r_hi, (
        f"Backend mismatch ({label}): rat=[{r_lo}, {r_hi}] vs mp=[{mp_iv.a}, {mp_iv.b}]"
    )


def iv_dec_down(x: mp.iv.mpf | mp.mpf, digits: int = 8) -> str:
    """Format an interval/mpf lower bound rounded strictly DOWNWARD via outward-rounded mp.iv."""
    scaled = mp.iv.mpf(x) * mp.iv.mpf(10 ** digits)
    v = int(mp.floor(mp.mpf(scaled.a)))
    neg = v < 0
    whole, frac = divmod(abs(v), 10 ** digits)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def iv_dec_up(x: mp.iv.mpf | mp.mpf, digits: int = 8) -> str:
    """Format an interval/mpf upper bound rounded strictly UPWARD via outward-rounded mp.iv."""
    scaled = mp.iv.mpf(x) * mp.iv.mpf(10 ** digits)
    v = int(mp.ceil(mp.mpf(scaled.b)))
    neg = v < 0
    whole, frac = divmod(abs(v), 10 ** digits)
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


# =============================================================================
# STANDALONE DETERMINISTIC PRATT / LUCAS PRIMALITY CERTIFICATES (self-contained)
# =============================================================================

def _miller_rabin_det64(n: int) -> bool:
    """Fast heuristic filter ONLY used to guide factorization; NEVER trusted as proof!"""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    for c in range(1, 200):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if 1 < d < n:
            return d
    # Fallback trial division
    r = math.isqrt(n)
    for d in range(3, r + 1, 2):
        if n % d == 0:
            return d
    return n


def _factor_int(n: int) -> dict[int, int]:
    """Factor positive integer n completely (verified afterwards by exact multiplication)."""
    factors: dict[int, int] = {}
    def rec(m: int) -> None:
        if m == 1:
            return
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
            while m % p == 0:
                factors[p] = factors.get(p, 0) + 1
                m //= p
        if m == 1:
            return
        if _miller_rabin_det64(m):
            factors[m] = factors.get(m, 0) + 1
            return
        d = _pollard_rho(m)
        if d == m:
            factors[m] = factors.get(m, 0) + 1
        else:
            rec(d)
            rec(m // d)
    rec(n)
    # Exact multiplication check
    prod = 1
    for p, e in factors.items():
        prod *= pow(p, e)
    assert prod == n
    return factors


_PRATT_CERTS: dict[int, dict] = {}


def pratt_certify(n: int) -> dict:
    """
    Construct AND independently verify a complete recursive Pratt/Lucas primality
    certificate for integer n >= 2.
    Theorem (Lucas 1876 / Pratt 1975): n >= 2 is prime iff either n is verified by
    exhaustive trial division up to isqrt(n), OR n - 1 = prod q_i^{e_i} with every q_i
    recursively certified prime and there exists witness g in [2, n-1] obeying:
      g^{n-1} == 1 (mod n)  AND  g^{(n-1)/q_i} != 1 (mod n) for every i.
    """
    assert isinstance(n, int) and n >= 2
    if n in _PRATT_CERTS:
        return _PRATT_CERTS[n]
    if n <= 10_000:
        r = math.isqrt(n)
        for d in range(2, r + 1):
            if n % d == 0:
                raise AssertionError(f"{n} is composite (divisible by {d})")
        cert = {"n": n, "method": "trial_division_up_to_isqrt"}
        _PRATT_CERTS[n] = cert
        return cert

    fac = _factor_int(n - 1)
    prod = 1
    for q, e in sorted(fac.items()):
        assert e >= 1
        pratt_certify(q)
        prod *= pow(q, e)
    assert prod == n - 1, f"Factorization failed for {n}-1"

    witness = None
    for g in range(2, min(n, 2000)):
        if pow(g, n - 1, n) != 1:
            continue
        if all(pow(g, (n - 1) // q, n) != 1 for q in fac):
            witness = g
            break
    assert witness is not None, f"No Pratt witness found for {n}"
    # Independent re-verification of Lucas conditions:
    assert pow(witness, n - 1, n) == 1
    for q in fac:
        assert pow(witness, (n - 1) // q, n) != 1

    cert = {
        "n": n,
        "method": "pratt_lucas",
        "witness": witness,
        "n_minus_1_factors": [[q, e] for q, e in sorted(fac.items())],
    }
    _PRATT_CERTS[n] = cert
    return cert


def find_smallest_certified_prime(start: int, mod: int, rem: int) -> tuple[int, int, dict]:
    """
    Find the EXACT smallest prime q >= start with q == rem (mod mod), proving BOTH:
      1. Every candidate k in [start_aligned, q) with k == rem (mod mod) has an explicit
         nontrivial divisor (proving minimality with zero oracle trust!), AND
      2. q itself passes recursive Pratt/Lucas primality certification.
    """
    k = start + ((rem - start) % mod)
    composites_checked = 0
    while True:
        # Check if k is prime via Miller-Rabin candidate test
        if _miller_rabin_det64(k):
            cert = pratt_certify(k)
            return k, composites_checked, cert
        # Prove k is genuinely composite by finding an explicit nontrivial divisor or Fermat witness!
        # Fermat witness a^{k-1} != 1 (mod k) is a deterministic proof of compositeness.
        witness_found = False
        for a in (2, 3, 5, 7, 11):
            if a >= k:
                continue
            g = math.gcd(a, k)
            if 1 < g < k or pow(a, k - 1, k) != 1:
                witness_found = True
                break
        if not witness_found:
            d = _pollard_rho(k)
            assert 1 < d < k and k % d == 0, f"Could not prove compositeness of {k}"
        composites_checked += 1
        k += mod


# =============================================================================
# INDEPENDENT COMPUTATION OF SYNCHRONIZED GV INTEGERS (App. B.3)
# =============================================================================

def compute_sync_gv_iv(D0: int, k0: int, delta_big: Fraction, delta_sm: Fraction) -> dict[str, int]:
    """
    Independently compute the exact integer GV thresholds in Appendix B.3
    by rigorous 100-digit mpmath.iv bisection, certifying BOTH:
      h2(d / N) <= target  AND  h2((d + 1) / N) > target
    so that d = floor(N * h2^{-1}(target)) is certified with full rigor.
    """
    def floor_inv_h2(N: int, target_rat: Fraction) -> int:
        assert Fraction(0) < target_rat < Fraction(1)
        t_iv = iv_rat(target_rat)
        lo, hi = 1, N // 2
        while lo < hi:
            mid = (lo + hi + 1) // 2
            val = iv_h2(iv_rat(Fraction(mid, N)))
            if val.b <= t_iv.a:
                lo = mid
            elif val.a > t_iv.b:
                hi = mid - 1
            else:
                raise AssertionError(f"Precision ambiguity in h2^{{-1}} at N={N}, mid={mid}")
        # Rigorous boundary verification:
        v_lo = iv_h2(iv_rat(Fraction(lo, N)))
        v_next = iv_h2(iv_rat(Fraction(lo + 1, N)))
        assert v_lo.b <= t_iv.a and v_next.a > t_iv.b, (
            f"Boundary check failed for floor_inv_h2(N={N}, target={target_rat})"
        )
        return lo

    r1 = Fraction(k0, D0)
    r2 = Fraction(k0, 2 * D0)
    return {
        "d_big1": floor_inv_h2(D0, Fraction(1) - r1 - delta_big),
        "d_big2": floor_inv_h2(2 * D0, Fraction(1) - r2 - delta_big / 2),
        "d_sm_c": floor_inv_h2(D0, r1 - delta_sm),
        "d_sm_p": floor_inv_h2(2 * D0, r2 - delta_sm / 2),
    }


# =============================================================================
# PART 1: VERIFY LEMMA B.6(1) POST-UNION THRESHOLDS
# =============================================================================

def verify_lemma_b6_part1_post_union() -> dict:
    """
    Independently verify Lemma B.6(1) (no-Grassmann low-rate PE baseline) WITH and WITHOUT
    the exact post-union rank sum -log2(2*k0 - 15) over r in [16, 2*k0].
    """
    c_slope = (
        ExactRatIV(Fraction(8375, 10000))
        - ExactRatIV(3) * rat_h2(Fraction(2, 100))
        - ExactRatIV(Fraction(3, 16)) * rat_h2(Fraction(25, 1000))
    )
    c_slope_iv = (
        mp.iv.mpf("0.8375")
        - 3 * iv_h2(iv_rat(Fraction(2, 100)))
        - iv_rat(Fraction(3, 16)) * iv_h2(iv_rat(Fraction(25, 1000)))
    )
    assert_iv_consistent(c_slope, c_slope_iv, "L26_slope")
    assert c_slope.lo > Fraction(3814, 10000)

    c = Fraction(3814, 10000)

    def single_r_surplus(n: int, r: int) -> ExactRatIV:
        return (
            ExactRatIV(c * r * n)
            - ExactRatIV(2 * r) * rat_log2(Fraction(2 * n))
            - rat_log2(Fraction(4 * (r + 1)))
        )

    def post_union_surplus(n: int) -> ExactRatIV:
        # Exact Case B rank count for 16 <= r <= 2*k0 where k0 = (n - 2)/16 is (n - 2)//8 - 15.
        num_ranks = (n - 2) // 8 - 15
        assert num_ranks >= 1
        return single_r_surplus(n, 16) - rat_log2(Fraction(num_ranks))

    def post_smooth_lb(n: int) -> ExactRatIV:
        # Smooth lower bound: (n - 2)//8 - 15 <= (n - 122)/8, so subtracting log2((n - 122)/8)
        # lower-bounds post_union_surplus(n) for EVERY integer n >= 130!
        assert n > 122
        return single_r_surplus(n, 16) - rat_log2(Fraction(n - 122, 8))

    # 0. Explicitly certify d/dr(single_r_surplus) > 0 for ALL n >= 96 and r >= 16!
    #    d/dr = c*n - 2*log2(2n) - 1/((r+1)*ln2) >= c*n - 2*log2(2n) - 1/(17*ln2),
    #    whose n-derivative c - 2/(n*ln2) is strictly positive for all n >= 96:
    deriv_r_96 = ExactRatIV(c * 96) - ExactRatIV(2) * rat_log2(Fraction(192)) - ExactRatIV(1) / (ExactRatIV(17) * _RAT_LN2)
    deriv_rn_96 = ExactRatIV(c) - ExactRatIV(2) / (ExactRatIV(96) * _RAT_LN2)
    assert deriv_r_96.lo > 0 and deriv_rn_96.lo > 0

    # 1. Confirm post-union: single-r passes at n = 22340, but post-union FAILS at n = 22340..22902
    #    and PASSES for all n >= 22903 (and for 6.00*n: fails at 4126..4223, passes for all n >= 4224)!
    s_22340_single = single_r_surplus(22340, 16)
    s_22340_post = post_union_surplus(22340)
    assert s_22340_single.lo > Fraction(608, 100) * 22340
    assert s_22340_post.hi < Fraction(608, 100) * 22340  # post-union confirmed!

    # 2. Rigorously certify ALL n >= n_exact via the smooth lower envelope g_smooth(n):
    #    g_smooth(n) = (16*c - target)*n - 32*log2(2n) - log2(68) - log2((n - 122)/8) <= post_union_surplus(n) - target*n.
    #    Its derivative g_smooth'(n) = (16*c - target) - 32/(n*ln2) - 1/((n - 122)*ln2) is strictly increasing in n,
    #    so g_smooth(n_exact) > 0 AND g_smooth'(n_exact) > 0 rigorously prove post_union_surplus(n) > target*n for ALL n >= n_exact!
    results = {}
    for label, target, n_exact in [("gt_6_00_n", Fraction(600, 100), 4224), ("gt_6_08_n", Fraction(608, 100), 22903)]:
        prev = post_union_surplus(n_exact - 1)
        curr = post_union_surplus(n_exact)
        curr_smooth = post_smooth_lb(n_exact)
        assert prev.hi < target * (n_exact - 1), f"Expected failure at {n_exact - 1}"
        assert curr.lo > target * n_exact, f"Expected pass at {n_exact}"
        assert curr_smooth.lo > target * n_exact, f"Smooth envelope failed at {n_exact}"
        slope_at_n = (
            ExactRatIV(16 * c - target)
            - ExactRatIV(32) / (ExactRatIV(n_exact) * _RAT_LN2)
            - ExactRatIV(1) / (ExactRatIV(n_exact - 122) * _RAT_LN2)
        )
        assert slope_at_n.lo > 0
        results[label] = {
            "post_union_exact_min_n": n_exact,
            "fails_at_n": n_exact - 1,
            "g_smooth_at_min_n_lo": rat_dec_down(curr_smooth.lo - target * n_exact, 6),
            "single_r_min_n": 4126 if label == "gt_6_00_n" else 22340,
        }

    # Confirm edge-case n: floor(0.35*n) - floor(0.025*n) < 0.32*n at n in {97, 122}, and holds for ALL n >= 123
    floor_edge_cases = [n for n in range(96, 500) if (35 * n) // 100 - (25 * n) // 1000 < Fraction(32, 100) * n]
    assert floor_edge_cases == [97, 122]

    return {
        "slope_exact_lo": rat_dec_down(c_slope.lo, 10),
        "slope_exact_hi": rat_dec_up(c_slope.hi, 10),
        "post_union_thresholds": results,
        "exact_failures_ge_96": floor_edge_cases,
    }


# =============================================================================
# PART 2: CLOSURE FUNCTION & GLOBAL PARAMETERS HELPER (Exact Rational)
# =============================================================================

def compute_closure_and_global(
    p0: int,
    k0: int,
    q0: int,
    beta: Fraction,
    s_heavy: Fraction,
    th_e: Fraction,
    gx: Fraction,
    gy1: Fraction,
    gy2: Fraction,
    t0_1: Fraction,
    rho0_1: Fraction,
    t0_2: Fraction,
    rho0_2: Fraction,
    tau_tot_1: Fraction,
    tau_tot_2: Fraction,
    d_big1: int,
    d_big2: int,
    d_sm: int,
    T_S: int,
    expect_fail_j9: bool = False,
) -> dict:
    """
    Compute EVERY shape-resolved (m1, m2) in {1, 2}^2 quantity in exact rational arithmetic:
      - Asymmetric rem_X^{(m2)}, rem_Y^{(m2)}
      - Exact Lyapunov decrement Delta_Lyap_min^{(m2)}
      - Standard 5-term clos(m1, m2)
      - Merged-set 3-term clos_merged(m1, m2) (merged bad sets B_X, B_Y)
      - Exact Ramanujan p0-tightened clos_p0(m1, m2)
      - Direct achieved beta_2D (both standard & merged)
      - Exact alpha, rem_1D, beta_0, eta, C_post, C_pre (standard, halved, directional)
      - Global sweep checks: (J11a), (J11b), beta_0 >= beta + 1, and Prop. IV.4 (Psi_beta)
      - Exact (L, R, D, N, K, K/N, d_raw_lb, d_raw_ub, raw weights/degrees, Cone_5 checks)
    """
    D0 = p0 + 1
    beta_ex = beta + s_heavy
    C_th = Fraction(1, 1) / ((1 - th_e) * (1 - th_e))

    # (J14) check:
    assert d_big2 >= d_big1, f"J14 FAILED: d_big2={d_big2} < d_big1={d_big1}"

    shapes_out = {}
    max_clos = Fraction(0)
    max_clos_merged = Fraction(0)
    max_clos_p0 = Fraction(0)
    max_clos_merged_p0 = Fraction(0)
    worst_shape = None
    min_flip_dec = Fraction(10 ** 30)
    min_rem = Fraction(10 ** 30)
    min_tau_tot = min(tau_tot_1, tau_tot_2)

    for m1 in (1, 2):
        for m2 in (1, 2):
            gy = gy1 if m2 == 1 else gy2
            d_b_m2 = d_big1 if m2 == 1 else d_big2
            t0_m = t0_1 if m2 == 1 else t0_2
            rho0_m = rho0_1 if m2 == 1 else rho0_2
            tau_tot = tau_tot_1 if m2 == 1 else tau_tot_2

            # (J6) check: tau_tot * (1/gx + 1/gy - 1) <= tau_0 (and integer M_cap safety)
            lhs_j6 = tau_tot * (Fraction(1, 1) / gx + Fraction(1, 1) / gy - 1)
            assert lhs_j6 <= t0_m, f"J6 failed at ({m1},{m2})"
            # Note: since e_ex < tau_tot * m2 * D0^2 strictly and ham is integer, lhs_j6 <= t0_m
            # ALREADY implies ham <= floor(t0_m * m2 * D0^2) = M_cap! Verify explicit cap too:
            M_cap_m = (m2 * D0 * D0 * t0_m.numerator) // t0_m.denominator
            assert lhs_j6 * m2 * D0 * D0 <= M_cap_m, f"J18 integer cap check failed at ({m1},{m2})"

            # (J7) Lyapunov decrement (exact integer/rational):
            flip_dec = Fraction(d_big1 + d_b_m2, 1) - 2 * m2 * D0 * (t0_m / rho0_m)
            min_flip_dec = min(min_flip_dec, flip_dec)

            # (J8) Asymmetric cross-coupled remaining fractions:
            rem_X = Fraction(d_big1, D0) - t0_m / rho0_m - tau_tot / gy
            rem_Y = Fraction(d_b_m2, m2 * D0) - t0_m / rho0_m - tau_tot / gx
            assert rem_X > 0 and rem_Y > 0, f"J8 failed at ({m1},{m2}): rem_X={rem_X}, rem_Y={rem_Y}"
            min_rem = min(min_rem, rem_X, rem_Y)

            # Standard 5-term closure (using spectral upper bound Delta_0):
            K_HX = Fraction(4 * m1, 1) / (gx * gx)
            K_HY = Fraction(4, m2) / (gy * gy)
            K_L1X = Fraction(4 * m1, 1) / (rem_X * rem_X)
            K_L1Y = Fraction(4, m2) / (rem_Y * rem_Y)
            K_W = Fraction(16 * m1 * (m2 + 1), m2) / (tau_tot * tau_tot)
            K_std = K_HX + K_HY + K_L1X + K_L1Y + K_W
            clos = beta_ex * C_th * K_std / D0

            # Merged-set 3-term closure (B_X = H_X u X'_light,1, B_Y = H_Y u Y'_light,1):
            gam_X = min(gx, rem_X)
            gam_Y = min(gy, rem_Y)
            K_BX = Fraction(4 * m1, 1) / (gam_X * gam_X)
            K_BY = Fraction(4, m2) / (gam_Y * gam_Y)
            K_merged = K_BX + K_BY + K_W
            clos_merged = beta_ex * C_th * K_merged / D0
            assert clos_merged < clos  # Strictly tighter!

            # Exact Ramanujan p0-tightened closure (1D terms scale by p0/D0, 2D term by (p0/D0)^2):
            r_p0 = Fraction(p0, D0)
            clos_p0 = beta_ex * C_th * (
                (K_HX + K_HY + K_L1X + K_L1Y) * r_p0 + K_W * r_p0 * r_p0
            ) / D0
            clos_merged_p0 = beta_ex * C_th * (
                (K_BX + K_BY) * r_p0 + K_W * r_p0 * r_p0
            ) / D0

            beta_ach_std = (D0 / (C_th * K_std)) - s_heavy
            beta_ach_merged = (D0 / (C_th * K_merged)) - s_heavy

            shapes_out[f"({m1},{m2})"] = {
                "rem_X_lo": rat_dec_down(rem_X, 9),
                "rem_Y_lo": rat_dec_down(rem_Y, 9),
                "tau_tot_exact": str(tau_tot),
                "flip_dec_over_D0_lo": rat_dec_down(flip_dec / D0, 9),
                "clos_hi": rat_dec_up(clos, 9),
                "clos_lo": rat_dec_down(clos, 9),
                "clos_merged_hi": rat_dec_up(clos_merged, 9),
                "clos_p0_hi": rat_dec_up(clos_p0, 9),
                "clos_merged_p0_hi": rat_dec_up(clos_merged_p0, 9),
                "beta_2D_max_std_lo": rat_dec_down(beta_ach_std, 6),
                "beta_2D_max_std_hi": rat_dec_up(beta_ach_std, 6),
                "beta_2D_max_merged_lo": rat_dec_down(beta_ach_merged, 6),
                "beta_2D_max_merged_hi": rat_dec_up(beta_ach_merged, 6),
                "W_bad_share_pct": rat_dec_down(Fraction(100) * K_W / K_std, 4),
            }
            if clos > max_clos:
                max_clos = clos
                worst_shape = f"({m1},{m2})"
                beta_max_worst_std = beta_ach_std
            max_clos_merged = max(max_clos_merged, clos_merged)
            max_clos_p0 = max(max_clos_p0, clos_p0)
            max_clos_merged_p0 = max(max_clos_merged_p0, clos_merged_p0)

    if expect_fail_j9:
        assert max_clos >= 1 and max_clos_merged >= 1 and max_clos_merged_p0 >= 1
        return {
            "failed_j9": True,
            "worst_shape": worst_shape,
            "max_clos_lo": rat_dec_down(max_clos, 9),
            "max_clos_merged_lo": rat_dec_down(max_clos_merged, 9),
            "max_clos_merged_p0_lo": rat_dec_down(max_clos_merged_p0, 9),
            "shapes": shapes_out,
        }

    # (J7) literal manuscript > 0.25*D0 and (J12) > 10:
    assert min_flip_dec > Fraction(25, 100) * D0, f"Literal J7 (>0.25*D0) failed: {min_flip_dec/D0}"
    assert min_flip_dec > 10, "J12 failed"
    # (J9) closure < 1:
    assert max_clos < 1, f"J9 FAILED: {max_clos}"
    assert max_clos_merged < max_clos < 1

    # (J3) alpha:
    alpha = th_e * min(
        Fraction(d_sm, D0),
        Fraction(T_S, D0),
        min(gx, gy1, gy2) / beta_ex,
        min_rem / beta_ex,
        min_tau_tot / beta_ex,
    )
    assert alpha > 0

    # (J10) rem_1D & beta_0:
    rem_1d = (
        Fraction(d_big1, D0)
        - Fraction(8, 1) * alpha * C_th * D0 / Fraction(d_sm * d_sm, 1)
        - Fraction(8, 1) / ((1 - th_e) * d_sm)
    )
    assert rem_1d > Fraction(1, 10), f"J10 failed: {rem_1d}"
    beta_0 = min(rem_1d / (2 * alpha), rem_1d * rem_1d * D0 / 32)
    eta = Fraction(1, 1) / beta_0

    # (J11) checks:
    # (a) Stronger sufficient bound beta_0 > beta + 2/(1 - 1/beta) + 10 (implies (b)-(d)):
    j11a_rhs = beta + Fraction(2, 1) / (1 - Fraction(1, 1) / beta) + 10
    assert beta_0 > j11a_rhs, "J11a failed"
    # (b) Intermediate spillover inequality (implied by (a)):
    j11b_lhs = eta + (Fraction(1, 1) / beta) / ((1 - Fraction(1, 1) / beta) * (beta_0 - beta))
    assert j11b_lhs < Fraction(1, 1) / beta, "J11b failed"
    # (c) Standard global-sweep condition: beta_0 >= beta + 1 (automatically > 2 since beta > 1)
    assert beta_0 >= beta + 1
    # (d) Final Prop. IV.4 (Psi_beta) condition (Table V (J11)): beta_0 >= beta > 1
    assert beta_0 >= beta > 1
    # Record whether original alpha already satisfies (W5) at worst-shape beta_2D_max.
    w5_cap_at_beta_max = th_e * min(min(gx, gy1, gy2), min_rem, min_tau_tot) / (beta_max_worst_std + s_heavy)
    alpha_over_w5_cap_at_beta_max = alpha / w5_cap_at_beta_max

    # Spillover & C_pre variants (all exact rationals!):
    c_post = 1 + Fraction(1, 1) / (beta - 1)
    c_pre_std = (1 + 2 * eta * c_post) / (1 - 2 * eta)
    c_pre_halved = (1 + eta * c_post) / (1 - eta)  # halved spillover
    c_pre_dir = 1 + eta * max(Fraction(1, 1), Fraction(1, 1) / (beta - 1)) / (1 - eta)
    c_pre_half_eq29 = 1 + eta * max(Fraction(1, 1), Fraction(1, 1) / (beta - 1)) / (2 * (1 - eta))  # Eq. (29) / Table VI

    # Global parameters at minimal prime q0:
    ell_q0 = q0 * (q0 * q0 - 1) // 2
    T0_over_ell = alpha / k0
    T0_q0 = T0_over_ell * ell_q0

    # Exact integer L = max(1, ceil(log_{beta}(T0_q0))) certified by exact rational powers!
    L_iv = mp.iv.log(iv_rat(T0_q0)) / mp.iv.log(iv_rat(beta))
    L_est = max(1, int(mp.ceil(mp.mpf(L_iv.b))))
    L_q0 = L_est
    while L_q0 > 1 and (beta ** (L_q0 - 1)) >= T0_q0:
        L_q0 -= 1
    while (beta ** L_q0) < T0_q0:
        L_q0 += 1
    assert (beta ** L_q0) >= T0_q0
    if L_q0 > 1:
        assert (beta ** (L_q0 - 1)) < T0_q0

    # Exact R = max(1, ceil(log2(L))) (handles L=1 cleanly):
    R_q0 = max(1, (L_q0 - 1).bit_length())
    D_q0 = L_q0 + R_q0
    assert (1 << R_q0) >= L_q0
    if R_q0 > 1:
        assert (1 << (R_q0 - 1)) < L_q0

    n_tot_blocks = L_q0 + (1 << (R_q0 + 1)) - 1
    m_tot_blocks = L_q0 + (1 << R_q0) - 1
    n_D_blocks = 1 << R_q0
    n_tot = n_tot_blocks * k0
    m_tot = m_tot_blocks * k0
    n_D = n_D_blocks * k0
    N_raw = (n_tot * n_tot + m_tot * m_tot) * ell_q0
    K_raw = n_D * n_D * ell_q0
    rate_raw = Fraction(K_raw, N_raw)
    assert rate_raw > Fraction(1, 13)

    # Raw locality & Cone_5 properness preconditions (Sec. V.A & Theorem 2):
    w_raw_min = d_big1 + 2
    w_raw_max = 3 * k0 * D0 + 2
    q_raw_max = 2 * k0 * D0 + 1
    q_tot_raw_max = 4 * k0 * D0 + 2
    assert w_raw_min >= 2 and d_sm >= 2  # Non-degeneracy + zero-column absence!

    # Raw distance bounds at q0:
    d_raw_lb = T0_q0 / c_pre_std
    d_raw_ub = k0 * ell_q0 + 1
    assert d_raw_lb < d_raw_ub
    # Cone_5 distance lower bound at q0: d_red >= d_raw_lb / w_raw_max
    d_cone5_lb_q0 = d_raw_lb / w_raw_max
    # Exact minimal prime q == 4*p0 + 1 (mod 8*p0) where d_cone5_lb >= 2 (exact minimality scan):
    # Start strictly at/below (2 * ell_need_d2)^{1/3} and step forward until exact rational check passes:
    ell_need_d2 = (Fraction(2, 1) * k0 * c_pre_std * w_raw_max) / alpha
    q_thresh_d2_iv = (mp.iv.mpf(2) * iv_rat(ell_need_d2)) ** (mp.iv.mpf(1) / mp.iv.mpf(3))
    q_scan_start = max(4 * p0 + 1, int(mp.floor(mp.mpf(q_thresh_d2_iv.a))))
    # Certify NO integer q < q_scan_start can satisfy ell(q) >= ell_need_d2:
    if q_scan_start > 4 * p0 + 1:
        q_below = q_scan_start - 1
        ell_below = q_below * (q_below * q_below - 1) // 2
        assert ell_below < ell_need_d2, f"q_scan_start={q_scan_start} skipped valid integer {q_below}!"
    q_scan = q_scan_start
    prev_prime_below_d2 = None
    while True:
        q_cand, _, _ = find_smallest_certified_prime(q_scan, 8 * p0, 4 * p0 + 1)
        ell_cand = q_cand * (q_cand * q_cand - 1) // 2
        if (alpha * ell_cand) / (k0 * c_pre_std * w_raw_max) >= 2:
            q_cone5_d2_mod8_5 = q_cand
            break
        prev_prime_below_d2 = q_cand
        q_scan = q_cand + 8 * p0
    # Exact minimality verified: every integer < q_scan_start fails, and every prime == 4*p0+1 (mod 8*p0)
    # in [q_scan_start, q_cone5_d2_mod8_5) was explicitly tested and strictly failed (< 2).
    ell_c5 = q_cone5_d2_mod8_5 * (q_cone5_d2_mod8_5 * q_cone5_d2_mod8_5 - 1) // 2
    assert (alpha * ell_c5) / (k0 * c_pre_std * w_raw_max) >= 2
    if prev_prime_below_d2 is not None:
        ell_prev = prev_prime_below_d2 * (prev_prime_below_d2 * prev_prime_below_d2 - 1) // 2
        assert (alpha * ell_prev) / (k0 * c_pre_std * w_raw_max) < 2

    # Raw encoder resource bounds at q0 (Theorem II.4):
    T2_raw_ub = 1 + 2 * k0 * D0 * (L_q0 + 2 * R_q0)
    TCl_raw_ub = T2_raw_ub + 1
    G1_raw = n_tot * m_tot * ell_q0
    assert 2 * G1_raw < N_raw

    return {
        "failed_j9": False,
        "worst_shape": worst_shape,
        "max_clos_rat": max_clos,
        "max_clos_hi": rat_dec_up(max_clos, 9),
        "max_clos_lo": rat_dec_down(max_clos, 9),
        "max_clos_merged_hi": rat_dec_up(max_clos_merged, 9),
        "max_clos_p0_hi": rat_dec_up(max_clos_p0, 9),
        "max_clos_merged_p0_hi": rat_dec_up(max_clos_merged_p0, 9),
        "min_flip_dec_over_D0_lo": rat_dec_down(min_flip_dec / D0, 9),
        "alpha_lo": rat_dec_down(alpha, 15),
        "alpha_hi": rat_dec_up(alpha, 15),
        "alpha_rat": alpha,
        "alpha_over_w5_cap_at_beta_max_hi": rat_dec_up(alpha_over_w5_cap_at_beta_max, 6),
        "alpha_rescaling_needed_at_beta_max": bool(alpha_over_w5_cap_at_beta_max > 1),
        "rem_1d_lo": rat_dec_down(rem_1d, 9),
        "beta_0_rat": beta_0,
        "beta_0_lo": rat_dec_down(beta_0, 4),
        "c_post_hi": rat_dec_up(c_post, 9),
        "c_pre_std_rat": c_pre_std,
        "c_pre_std_hi": rat_dec_up(c_pre_std, 9),
        "c_pre_halved_hi": rat_dec_up(c_pre_halved, 9),
        "c_pre_dir_hi": rat_dec_up(c_pre_dir, 9),
        "c_pre_half_eq29_hi": rat_dec_up(c_pre_half_eq29, 9),
        "j11a_rhs_hi": rat_dec_up(j11a_rhs, 6),
        "L_q0": L_q0,
        "R_q0": R_q0,
        "D_q0": D_q0,
        "ell_q0": ell_q0,
        "N_raw_q0_log10": iv_dec_down(mp.iv.log(mp.iv.mpf(N_raw)) / mp.iv.log(10), 4),
        "K_over_N_q0_lo": rat_dec_down(rate_raw, 6),
        "K_over_N_q0_hi": rat_dec_up(rate_raw, 6),
        "d_raw_lb_q0_log10": iv_dec_down(mp.iv.log(iv_rat(d_raw_lb)) / mp.iv.log(10), 4),
        "d_raw_ub_q0_log10": iv_dec_up(mp.iv.log(mp.iv.mpf(d_raw_ub)) / mp.iv.log(10), 4),
        "d_cone5_lb_q0_gt_1": bool(d_cone5_lb_q0 >= 1),
        "d_cone5_lb_q0_log10": iv_dec_down(mp.iv.log(iv_rat(d_cone5_lb_q0)) / mp.iv.log(10), 4),
        "q_min_mod8_5_for_d_cone5_ge_2": q_cone5_d2_mod8_5,
        "w_raw_min": w_raw_min,
        "w_raw_max": w_raw_max,
        "q_raw_max": q_raw_max,
        "q_tot_raw_max": q_tot_raw_max,
        "TCl_raw_ub_q0": TCl_raw_ub,
        "shapes": shapes_out,
    }


# =============================================================================
# PART 3: EXACT 42-TERM & 36-TERM UNION BOUND AGGREGATOR (100-Digit mpmath.iv)
# =============================================================================

def aggregate_union_bound_iv(terms: list[tuple[int, mp.mpf]]) -> tuple[mp.mpf, mp.mpf]:
    """
    Given list of (multiplicity, exponent_lower_bound) pairs, rigorously compute:
      1. Exact shape-resolved log2(sum mult_i * 2^{-exp_i}) upper bound
      2. Conservative log2((sum mult_i) * 2^{-min_exp}) upper bound
    in 100-digit outward-rounded mpmath.iv.
    """
    total_mult = sum(m for m, _ in terms)
    min_exp = min(e for _, e in terms)
    cons_hi = (iv_log2(mp.iv.mpf(total_mult)) - mp.iv.mpf(min_exp)).b

    e_ref = mp.iv.mpf(min_exp)
    scaled = mp.iv.mpf(0)
    for mult, e_lo in terms:
        diff = mp.iv.mpf(e_lo) - e_ref
        if diff.a > 1000:
            scaled += mp.iv.mpf(mult) * mp.iv.exp(-mp.iv.mpf(1000) * _IV_LN2)
        else:
            scaled += mp.iv.mpf(mult) * mp.iv.exp(-diff * _IV_LN2)
    exact_hi = (-e_ref + iv_log2(scaled)).b
    return exact_hi, cons_hi


# =============================================================================
# PART 4: INDEPENDENT CERTIFICATION OF QUAL-BETA2 (No Grassmann, No Mesh)
# =============================================================================

def certify_qual_beta2() -> dict:
    p0 = 100_000_000_000_097
    p0_cert = pratt_certify(p0)
    assert p0 % 16 == 1
    D0 = p0 + 1
    k0 = (p0 - 1) // 16
    assert 16 * k0 == p0 - 1 and 2 * k0 <= D0 // 2

    # Find exact smallest q0 == 4*p0 + 1 (mod 8*p0) (so q0 == 5 mod 8) AND smallest q0 == 1 (mod 4*p0)
    q0_mod8_5, _, q0_5_cert = find_smallest_certified_prime(4 * p0 + 1, 8 * p0, 4 * p0 + 1)
    assert q0_mod8_5 == 51_600_000_000_050_053
    assert q0_mod8_5 % (4 * p0) == 1 and q0_mod8_5 % 8 == 5 and q0_mod8_5 * q0_mod8_5 > 4 * p0
    assert pow(p0, (q0_mod8_5 - 1) // 2, q0_mod8_5) == 1

    # Also find smallest prime q0 == 1 (mod 4*p0) regardless of mod 8:
    q0_any, _, _ = find_smallest_certified_prime(4 * p0 + 1, 4 * p0, 1)

    beta = Fraction(2, 1)
    s_heavy = Fraction(1, 1)
    th_e = Fraction(1, 2)
    g_cut = Fraction(1, 5)
    tau_0 = Fraction(1, 2000)
    p_w = Fraction(1, 50)
    d_big1 = (35 * D0) // 100
    d_big2 = (78 * D0) // 100
    d_sm_c = (7 * D0) // 1000
    d_sm_p = (6 * D0) // 1000
    d_sm = min(d_sm_c, d_sm_p)
    assert d_sm >= 2 and d_big2 >= d_big1

    # Check Table V (J16) delta_min bounds explicitly:
    dmin_ge_035 = (d_big1 >= Fraction(35, 100) * D0)
    dmin_ge_024 = (d_big1 >= Fraction(24, 100) * D0)
    assert not dmin_ge_035  # floor(0.35*D0) < 0.35*D0 since 4 does not divide D0!
    assert dmin_ge_024

    # 1. GV failure exponents (Backend A + Backend B cross-check):
    e_big1 = ExactRatIV(D0 - k0) - ExactRatIV(D0) * rat_h2(Fraction(d_big1 - 1, D0))
    e_big2 = ExactRatIV(2 * D0 - k0) - ExactRatIV(2 * D0) * rat_h2(Fraction(d_big2 - 1, 2 * D0))
    e_smc = ExactRatIV(k0) - ExactRatIV(D0) * rat_h2(Fraction(d_sm_c - 1, D0))
    e_smp = ExactRatIV(k0) - ExactRatIV(2 * D0) * rat_h2(Fraction(d_sm_p - 1, 2 * D0))

    e_big1_iv = mp.iv.mpf(D0 - k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(d_big1 - 1, D0)))
    e_big2_iv = mp.iv.mpf(2 * D0 - k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(d_big2 - 1, 2 * D0)))
    e_smc_iv = mp.iv.mpf(k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(d_sm_c - 1, D0)))
    e_smp_iv = mp.iv.mpf(k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(d_sm_p - 1, 2 * D0)))
    for rv, ivv, lbl in [(e_big1, e_big1_iv, "big1"), (e_big2, e_big2_iv, "big2"),
                         (e_smc, e_smc_iv, "smc"), (e_smp, e_smp_iv, "smp")]:
        assert_iv_consistent(rv, ivv, f"Qual_{lbl}")

    # 2. Lemma B.6(1) (Low-rate PE, NO Grassmann) WITH exact post-union -log2(2*k0 - 15)!
    c_l26 = Fraction(3814, 10000)
    num_ranks_26 = 2 * k0 - 15
    exp26_post_rat = (
        ExactRatIV(c_l26 * 16 * D0)
        - ExactRatIV(32) * rat_log2(Fraction(2 * D0))
        - rat_log2(Fraction(68))
        - rat_log2(Fraction(num_ranks_26))
    )
    exp26_post_iv = (
        iv_rat(c_l26 * 16 * D0)
        - 32 * iv_log2(mp.iv.mpf(2 * D0))
        - iv_log2(mp.iv.mpf(68))
        - iv_log2(mp.iv.mpf(num_ranks_26))
    )
    assert_iv_consistent(exp26_post_rat, exp26_post_iv, "Qual_L26")
    assert exp26_post_rat.lo > Fraction(608, 100) * D0

    for m_mult in (1, 2):
        n_i, m_i = D0, m_mult * D0
        d_b2 = d_big1 if m_mult == 1 else d_big2
        wr = (m_i * p_w.numerator) // p_w.denominator
        wc = (n_i * p_w.numerator) // p_w.denominator
        M_cap = (n_i * m_i * tau_0.numerator) // tau_0.denominator
        I_max = M_cap // (wr + 1)
        J_max10 = M_cap // (wc + 1)
        # (J1), (J15) half-length caps, Case A (1 <= r <= 15 via Lemma A.1):
        assert 1 <= wr <= m_i // 2 and 1 <= wc <= n_i // 2
        assert 1 <= I_max <= n_i // 2 and 1 <= J_max10 <= m_i // 2
        assert I_max < d_big1 and J_max10 < d_b2
        assert 15 * wc < d_big1 - I_max and 15 * wr < d_b2 - J_max10
        assert Fraction(d_big1 - I_max, n_i) >= Fraction(32, 100)
        assert Fraction(d_b2 - J_max10, m_i) >= Fraction(32, 100)

    # 3. Lemma B.5 (Punctured PE, no Grassmann, with Case 0 r_min=200 for Qual-Beta2):
    T_S = rat_sqrt_ceil(Fraction(32 * D0, 1))
    assert Fraction(32 * D0, T_S * T_S) <= s_heavy
    J_max = (25 * D0) // 10000
    assert 2 * J_max + T_S - 1 < d_sm and J_max <= k0 - 1
    r_min = 200

    l25_shape_exps = {}
    r1_surplus_11 = None
    for ny_m in (1, 2):
        n_y = ny_m * D0
        d_b_ny = d_big1 if ny_m == 1 else d_big2
        g_comp = (n_y * g_cut.numerator) // g_cut.denominator
        n_min = n_y - g_comp
        th_int = (n_y * (T_S - 1)) // (J_max + 1)
        assert (J_max + 1) * (th_int + 1) > n_y * (T_S - 1)
        assert 1 <= g_comp <= n_y // 2 and g_comp < d_b_ny
        assert 1 <= th_int <= n_y // 2
        for m_m in (1, 2):
            m_i = m_m * D0
            d_sm_m = d_sm_c if m_m == 1 else d_sm_p
            assert 1 <= J_max <= m_i // 2 and 1 <= T_S - 1 <= m_i // 2
            assert J_max < d_sm_m
            # Case 0: Lemma A.1 kills 1 <= r <= 199 deterministically on E_GV!
            d1 = d_b_ny - g_comp
            d2 = d_sm_m - J_max
            assert (r_min - 1) * th_int < d1 and (r_min - 1) * (T_S - 1) < d2

            r1_min = n_min - k0
            r2_min = k0 - J_max
            assert r1_min >= r2_min >= 1
            r0 = r1_min - r2_min
            assert r0 > r_min and r0 >= k0

            pair_rat = ExactRatIV(n_y) * rat_h2(Fraction(g_comp, n_y)) + ExactRatIV(m_i) * rat_h2(Fraction(J_max, m_i))
            lin_rat = ExactRatIV(n_y) * rat_h2(Fraction(th_int, n_y)) + ExactRatIV(m_i) * rat_h2(Fraction(T_S - 1, m_i))
            slope_c1 = ExactRatIV(r2_min) - lin_rat
            assert slope_c1.lo > 0

            # Confirm Case 0: at r = 1 without Case 0, surplus is strictly negative
            if (ny_m, m_m) == (1, 1):
                s_r1 = ExactRatIV(r2_min) - pair_rat - lin_rat
                assert s_r1.hi < 0
                r1_surplus_11 = rat_dec_up(s_r1.hi / D0, 6)

            # Closed-form linear Case 1 (exact union bound over r0 - r_min + 1 ranks <= r0):
            exp_c1 = (
                ExactRatIV(r_min) * slope_c1
                - pair_rat
                - ExactRatIV(n_y + m_i)
                - rat_log2(Fraction(4 * (r0 + 1) * (r0 - r_min + 1)))
            )
            exp_c1_iv = (
                r_min * (mp.iv.mpf(r2_min) - mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(th_int, n_y))) - mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i))))
                - mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(g_comp, n_y)))
                - mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max, m_i)))
                - mp.iv.mpf(n_y + m_i)
                - iv_log2(mp.iv.mpf(4 * (r0 + 1) * (r0 - r_min + 1)))
            )
            assert_iv_consistent(exp_c1, exp_c1_iv, f"Qual_L25_c1_{ny_m}_{m_m}")
            assert exp_c1.lo > Fraction(10 ** 12)

            # Exact Case 2:
            exp_c2 = (
                ExactRatIV(r0 * r2_min)
                - pair_rat
                - ExactRatIV(n_y * m_i) * rat_h2(Fraction(T_S - 1, m_i))
                - rat_log2(Fraction(4 * (n_y + 1) * (n_y + 1)))
            )
            exp_c2_iv = (
                mp.iv.mpf(r0 * r2_min)
                - mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(g_comp, n_y)))
                - mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max, m_i)))
                - mp.iv.mpf(n_y * m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i)))
                - iv_log2(mp.iv.mpf(4 * (n_y + 1) * (n_y + 1)))
            )
            assert_iv_consistent(exp_c2, exp_c2_iv, f"Qual_L25_c2_{ny_m}_{m_m}")
            assert exp_c2.lo > Fraction(10 ** 20)
            l25_shape_exps[(ny_m, m_m)] = (exp_c1_iv.a, exp_c2_iv.a)

    # 4. Closure & global parameters:
    rho_0 = Fraction(32, 100)
    tau_tot = tau_0 / 10  # 5e-5 (gives 9 * tau_tot = 0.900 * tau_0 < 0.999 * tau_0)
    clos_info = compute_closure_and_global(
        p0=p0, k0=k0, q0=q0_mod8_5,
        beta=beta, s_heavy=s_heavy, th_e=th_e,
        gx=g_cut, gy1=g_cut, gy2=g_cut,
        t0_1=tau_0, rho0_1=rho_0, t0_2=tau_0, rho0_2=rho_0,
        tau_tot_1=tau_tot, tau_tot_2=tau_tot,
        d_big1=d_big1, d_big2=d_big2, d_sm=d_sm, T_S=T_S,
    )

    # 5. Exact 42-term shape-resolved union bound (18 GV + 20 Lem. B.5 + 4 Lem. B.6):
    mult_25 = {(1, 1): 4, (1, 2): 2, (2, 1): 2, (2, 2): 2}
    terms_42 = [
        (4, e_big1_iv.a), (2, e_big2_iv.a),
        (4, e_smc_iv.a), (2, e_smp_iv.a),
        (4, mp.mpf(D0 - k0)), (2, mp.mpf(2 * D0 - k0)),
        (2, exp26_post_iv.a), (2, exp26_post_iv.a),
    ]
    for sh, mult in mult_25.items():
        c1_lo, c2_lo = l25_shape_exps[sh]
        terms_42.append((mult, c1_lo))
        terms_42.append((mult, c2_lo))
    assert sum(m for m, _ in terms_42) == 42
    exact42_hi, cons42_hi = aggregate_union_bound_iv(terms_42)
    assert exact42_hi < -100 and cons42_hi < -100

    # Non-redundant 36-term union bound (dropping 6 full-rank terms subsumed by big-code GV):
    terms_36 = [t for i, t in enumerate(terms_42) if i not in (4, 5)]
    assert sum(m for m, _ in terms_36) == 36
    exact36_hi, _ = aggregate_union_bound_iv(terms_36)

    # Check exact agreement with Table VI / lps_certified_regimes.json bounds:
    assert clos_info["max_clos_rat"] <= Fraction("0.003073")
    assert clos_info["beta_0_rat"] >= Fraction("618700")
    assert clos_info["c_pre_std_rat"] <= Fraction("1.0000097")
    assert exact42_hi <= mp.mpf("-2.327e11")

    return {
        "name": "Qual-Beta2",
        "p0": p0,
        "p0_pratt": p0_cert,
        "k0": k0,
        "k0_formula": "(p0-1)/16",
        "beta_2D": "2",
        "q0_listed": q0_mod8_5,
        "q0_listed_mod8": q0_mod8_5 % 8,
        "q0_listed_pratt": q0_5_cert,
        "q0_min_mod4p0_1": q0_any,
        "q0_min_mod4p0_1_mod8": q0_any % 8,
        "gv_distances": {"d_big1": d_big1, "d_big2": d_big2, "d_sm_c": d_sm_c, "d_sm_p": d_sm_p},
        "gv_min_exp_lo": iv_dec_down(min(e_big1_iv.a, e_big2_iv.a, e_smc_iv.a, e_smp_iv.a), 4),
        "T_S": T_S,
        "J_max_int": J_max,
        "r_min_case0": r_min,
        "r1_surplus_over_D0_hi": r1_surplus_11,
        "l25_min_c1_lo": iv_dec_down(min(v[0] for v in l25_shape_exps.values()), 2),
        "l25_min_c2_lo": iv_dec_down(min(v[1] for v in l25_shape_exps.values()), 2),
        "l26_post_union_exp_lo": iv_dec_down(exp26_post_iv.a, 2),
        "union_42_exact_log2_hi": iv_dec_up(exact42_hi, 4),
        "union_42_cons_log2_hi": iv_dec_up(cons42_hi, 4),
        "union_36_exact_log2_hi": iv_dec_up(exact36_hi, 4),
        "rate_ge_035_holds": dmin_ge_035,
        "rate_ge_024_holds": dmin_ge_024,
        "closure_and_global": {k: v for k, v in clos_info.items() if not k.endswith("_rat")},
        "status": "certified",
    }


# =============================================================================
# PART 5: INDEPENDENT CERTIFICATION OF GRASSMANN REGIMES (Clean-Beta2, Tight-A..D, p_low)
# =============================================================================

def certify_grassmann_regime(
    name: str,
    p0: int,
    k0_num: int,
    beta_str: str,
    s_heavy_str: str,
    gx_str: str,
    gy2_str: str,
    tau0_1_str: str,
    pw1_str: str,
    tau0_2_str: str,
    pw2r_str: str,
    pw2c_str: str,
    expected_gv: tuple[int, int, int, int] | None = None,
    th_e_str: str = "0.0005",
    jfrac_str: str = "0.497",
    expect_fail_j9: bool = False,
) -> dict:
    p0_cert = pratt_certify(p0)
    assert p0 % 16 == 1
    D0 = p0 + 1
    k0 = k0_num * (p0 - 1) // 16
    assert 16 * k0 == k0_num * (p0 - 1)
    assert 1 <= k0 < D0 and 2 * k0 <= D0 // 2

    # Independently find BOTH smallest q0 == 1 (mod 4*p0) AND smallest q0_5 == 4*p0+1 (mod 8*p0)!
    q0_any, _, q0_any_cert = find_smallest_certified_prime(4 * p0 + 1, 4 * p0, 1)
    assert q0_any % (4 * p0) == 1 and q0_any * q0_any > 4 * p0
    assert pow(p0, (q0_any - 1) // 2, q0_any) == 1
    if q0_any % 8 == 5:
        q0_mod8_5, q0_5_cert = q0_any, q0_any_cert
    else:
        q0_mod8_5, _, q0_5_cert = find_smallest_certified_prime(4 * p0 + 1, 8 * p0, 4 * p0 + 1)
        assert q0_mod8_5 % (4 * p0) == 1 and q0_mod8_5 % 8 == 5

    # Independently compute synchronized GV integers from App. B.3 (ZERO hardcoding!):
    delta_gv = Fraction(1, 100_000)
    gv = compute_sync_gv_iv(D0, k0, delta_gv, delta_gv)
    d_big1, d_big2, d_sm_c, d_sm_p = gv["d_big1"], gv["d_big2"], gv["d_sm_c"], gv["d_sm_p"]
    gv_diff = None
    if expected_gv is not None:
        gv_diff = [a - b for a, b in zip((d_big1, d_big2, d_sm_c, d_sm_p), expected_gv)]
        if not expect_fail_j9:
            assert gv_diff == [0, 0, 0, 0], (
                f"{name}: App. B.3 {(d_big1, d_big2, d_sm_c, d_sm_p)} != expected {expected_gv}"
            )
    d_sm = min(d_sm_c, d_sm_p)
    assert d_sm >= 2 and d_big2 >= d_big1
    assert 2 <= d_big1 <= D0 // 2 + 1 and 2 <= d_big2 <= D0 + 1
    assert 2 <= d_sm_c <= D0 // 2 + 1 and 2 <= d_sm_p <= D0 + 1

    # Table V (J16) delta_min check:
    dmin_ge_035 = d_big1 >= Fraction(35, 100) * D0
    dmin_ge_024 = d_big1 >= Fraction(24, 100) * D0
    assert dmin_ge_024

    # 1. GV failure exponents (Backend A + Backend B):
    e_big1 = ExactRatIV(D0 - k0) - ExactRatIV(D0) * rat_h2(Fraction(d_big1 - 1, D0))
    e_big2 = ExactRatIV(2 * D0 - k0) - ExactRatIV(2 * D0) * rat_h2(Fraction(d_big2 - 1, 2 * D0))
    e_smc = ExactRatIV(k0) - ExactRatIV(D0) * rat_h2(Fraction(d_sm_c - 1, D0))
    e_smp = ExactRatIV(k0) - ExactRatIV(2 * D0) * rat_h2(Fraction(d_sm_p - 1, 2 * D0))

    e_big1_iv = mp.iv.mpf(D0 - k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(d_big1 - 1, D0)))
    e_big2_iv = mp.iv.mpf(2 * D0 - k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(d_big2 - 1, 2 * D0)))
    e_smc_iv = mp.iv.mpf(k0) - mp.iv.mpf(D0) * iv_h2(iv_rat(Fraction(d_sm_c - 1, D0)))
    e_smp_iv = mp.iv.mpf(k0) - mp.iv.mpf(2 * D0) * iv_h2(iv_rat(Fraction(d_sm_p - 1, 2 * D0)))
    for rv, ivv, lbl in [(e_big1, e_big1_iv, "big1"), (e_big2, e_big2_iv, "big2"),
                         (e_smc, e_smc_iv, "smc"), (e_smp, e_smp_iv, "smp")]:
        assert_iv_consistent(rv, ivv, f"{name}_{lbl}")
        assert rv.lo > Fraction(1, 100_000) * D0

    beta = Fraction(beta_str)
    s_heavy = Fraction(s_heavy_str)
    gx = Fraction(gx_str)
    gy2 = Fraction(gy2_str)
    t0_1 = Fraction(tau0_1_str)
    pw1 = Fraction(pw1_str)
    t0_2 = Fraction(tau0_2_str)
    pw2r = Fraction(pw2r_str)
    pw2c = Fraction(pw2c_str)
    th_e = Fraction(th_e_str)
    jfrac = Fraction(jfrac_str)

    # 2. Lemma B.6(2) (Grassmann-filtered low-rate PE) with exact constrained quadratic E(k)
    #    minimization, exact 2-piece identity T1 + T2 = 2*r_min, and 100-digit secant-tangent!
    def certify_L26_part2(m_mult: int, t0_m: Fraction, pw_r: Fraction, pw_c: Fraction):
        n_i, m_i = D0, m_mult * D0
        d_b1, d_b2 = d_big1, (d_big1 if m_mult == 1 else d_big2)
        wr_int = (m_i * pw_r.numerator) // pw_r.denominator
        wc_int = (n_i * pw_c.numerator) // pw_c.denominator
        M_cap = (n_i * m_i * t0_m.numerator) // t0_m.denominator
        I_max = M_cap // (wr_int + 1)
        J_max10 = M_cap // (wc_int + 1)

        # (J1), (J4), (J15) checks:
        assert 1 <= wr_int <= m_i // 2 and 1 <= wc_int <= n_i // 2
        assert 1 <= I_max <= n_i // 2 and 1 <= J_max10 <= m_i // 2
        assert I_max < d_b1 and J_max10 < d_b2
        assert d_b1 - I_max > wc_int and d_b2 - J_max10 > wr_int
        rAc = (d_b1 - I_max + wc_int - 1) // wc_int - 1
        rAr = (d_b2 - J_max10 + wr_int - 1) // wr_int - 1
        assert rAc >= 1 and rAr >= 1

        rmin = rAr + rAc
        rmax = 2 * k0
        assert rmin < rmax <= n_i // 2
        r1p = n_i - I_max - k0
        r2p = m_i - J_max10 - k0
        assert r1p > 0 and r2p > 0
        rho0_rat = min(Fraction(d_b1 - I_max, n_i), Fraction(d_b2 - J_max10, m_i))

        # Exact 2-piece identity T1 + T2 = 2 * rmin:
        T1 = r1p - r2p + 2 * rAr
        T2 = r2p - r1p + 2 * rAc
        assert T1 + T2 == 2 * rmin
        # Determine exact active branch(es) on [rmin, rmax]:
        active_branches = []
        if T1 > rmin:
            active_branches.append("L(k=r_Ar)")
            if T1 < rmax:
                active_branches.append("M(interior_k*)")
        elif T2 > rmin:
            active_branches.append("R(k=r-r_Ac)")
            if T2 < rmax:
                active_branches.append("M(interior_k*)")
        else:
            active_branches.append("M(interior_k*)")
        assert len(active_branches) <= 2

        def E_min_rat(rv: Fraction) -> Fraction:
            ks = (rv + r2p - r1p) / 2
            if ks < rAr:
                ks = Fraction(rAr)
            elif ks > rv - rAc:
                ks = rv - rAc
            val = ks * r1p + (rv - ks) * (r2p - ks)
            # Cross-check: never exceeds either endpoint!
            e_left = Fraction(rAr) * r1p + (rv - rAr) * (r2p - rAr)
            e_right = (rv - rAc) * r1p + Fraction(rAc) * (r2p - rv + rAc)
            assert val <= e_left and val <= e_right
            return val

        pair_iv = mp.iv.mpf(n_i) * iv_h2(iv_rat(Fraction(I_max, n_i))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max10, m_i)))
        lin_iv = mp.iv.mpf(n_i) * iv_h2(iv_rat(Fraction(wc_int, n_i))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(wr_int, m_i)))

        def L_iv(rv: Fraction) -> mp.iv.mpf:
            return pair_iv + iv_rat(rv) * lin_iv + iv_f_binom(n_i, rv) + iv_f_binom(m_i, rv) + iv_log2(iv_rat(4 * (rv + 1)))

        def Lp_iv(rv: Fraction) -> mp.iv.mpf:
            return lin_iv + iv_f_binom_prime(n_i, rv) + iv_f_binom_prime(m_i, rv) + mp.iv.mpf(1) / (iv_rat(rv + 1) * _IV_LN2)

        pts = sorted({rmin, rmax} | {t for t in (T1, T2) if rmin < t < rmax})
        min_sur_lo = mp.mpf("1e99")
        seg_count = 0
        for P0, P1 in zip(pts[:-1], pts[1:]):
            cur = P0
            while cur < P1:
                nxt = min(P1, max(cur + 1, (cur * 103) // 100))
                ea = iv_rat(E_min_rat(Fraction(cur)))
                eb = iv_rat(E_min_rat(Fraction(nxt)))
                la = L_iv(Fraction(cur))
                dla = Lp_iv(Fraction(cur))
                s1 = (ea - la).a
                s2 = (eb - la - dla * mp.iv.mpf(nxt - cur)).a
                seg_lo = s1 if s1 < s2 else s2
                if seg_lo < min_sur_lo:
                    min_sur_lo = seg_lo
                seg_count += 1
                cur = nxt

        # Exact post-union over rmax - rmin + 1 ranks (and conservative rmax):
        exp_exact_lo = (mp.iv.mpf(min_sur_lo) - iv_log2(mp.iv.mpf(rmax - rmin + 1))).a
        exp_cons_lo = (mp.iv.mpf(min_sur_lo) - iv_log2(mp.iv.mpf(rmax))).a
        assert exp_cons_lo > 150
        return {
            "exp_lo": exp_cons_lo,
            "exp_exact_lo": exp_exact_lo,
            "rho0_rat": rho0_rat,
            "rAr": rAr, "rAc": rAc, "rmin": rmin, "rmax": rmax,
            "T1": T1, "T2": T2, "active_branches": active_branches,
            "I_max": I_max, "J_max10": J_max10, "wc_int": wc_int, "wr_int": wr_int,
            "segments": seg_count,
        }

    l26_1 = certify_L26_part2(1, t0_1, pw1, pw1)
    l26_2 = certify_L26_part2(2, t0_2, pw2r, pw2c)

    # 3. Step 1 T_S (J2) & Uniform J_max_int (J1 / J16):
    C_th = Fraction(1, 1) / ((1 - th_e) * (1 - th_e))
    T_S = rat_sqrt_ceil(8 * C_th * D0 / s_heavy)
    assert Fraction(8 * D0, T_S * T_S) * C_th <= s_heavy
    J_max_int = (d_sm * jfrac.numerator) // jfrac.denominator
    # Check BOTH manuscript (J1) AND weakest form max(2*J_max, J_max + T_S - 1) < d_sm:
    assert 2 * J_max_int + T_S - 1 < d_sm
    assert max(2 * J_max_int, J_max_int + T_S - 1) < d_sm
    assert 1 <= J_max_int <= k0 - 1

    # Confirm uniform d_sm: literal Lemma B.5 shape-dependent J_max(m_c=1) = floor(0.497*d_sm_c) fails (J1)!
    jmax_literal_mc1 = (d_sm_c * jfrac.numerator) // jfrac.denominator
    j1_failures = not (2 * jmax_literal_mc1 + T_S - 1 < d_sm)
    assert j1_failures

    # 4. Closure & global parameters:
    tau_tot_1 = Fraction(999, 1000) * t0_1 / (Fraction(2, 1) / gx - 1)
    tau_tot_2 = Fraction(999, 1000) * t0_2 / (Fraction(1, 1) / gx + Fraction(1, 1) / gy2 - 1)
    clos_info = compute_closure_and_global(
        p0=p0, k0=k0, q0=q0_any,
        beta=beta, s_heavy=s_heavy, th_e=th_e,
        gx=gx, gy1=gx, gy2=gy2,
        t0_1=t0_1, rho0_1=l26_1["rho0_rat"], t0_2=t0_2, rho0_2=l26_2["rho0_rat"],
        tau_tot_1=tau_tot_1, tau_tot_2=tau_tot_2,
        d_big1=d_big1, d_big2=d_big2, d_sm=d_sm, T_S=T_S,
        expect_fail_j9=expect_fail_j9,
    )
    if expect_fail_j9:
        return {
            "name": name, "p0": p0, "p0_pratt": p0_cert, "k0": k0,
            "gv_distances_exact_sync_gv": gv,
            "gv_round_diff": gv_diff,
            "expected_j9_failure": True,
            "closure_info": clos_info,
        }

    # 5. Lemma B.5 (Direct Grassmann-Filtered Punctured PE) across all 4 shapes (m_y, m_c):
    l25_shape_exps = {}
    l25_meta = {}
    for ny_m in (1, 2):
        n_y = ny_m * D0
        gcut_ny = gx if ny_m == 1 else gy2
        d_b_ny = d_big1 if ny_m == 1 else d_big2
        g_comp = (n_y * gcut_ny.numerator) // gcut_ny.denominator
        n_min = n_y - g_comp
        th_int = (n_y * (T_S - 1)) // (J_max_int + 1)
        assert (J_max_int + 1) * (th_int + 1) > n_y * (T_S - 1)
        assert 1 <= g_comp <= n_y // 2 and g_comp < d_b_ny
        assert 1 <= th_int <= n_y // 2

        for m_m in (1, 2):
            m_i = m_m * D0
            d_sm_m = d_sm_c if m_m == 1 else d_sm_p
            assert 1 <= J_max_int <= m_i // 2 and 1 <= T_S - 1 <= m_i // 2
            assert J_max_int < d_sm_m
            assert d_b_ny - g_comp > th_int and d_sm_m - J_max_int > T_S - 1
            rc9 = (d_b_ny - g_comp + th_int - 1) // th_int - 1
            rr9 = (d_sm_m - J_max_int + (T_S - 1) - 1) // (T_S - 1) - 1
            assert rc9 >= 1 and rr9 >= 1
            rmin = rc9 + rr9
            r1_min = n_min - k0
            r2_min = k0 - J_max_int
            assert r1_min >= r2_min >= 1
            r0 = r1_min - r2_min
            assert r0 > rmin and r0 >= k0  # Both (r1_min >= r2_min) and original (r0 >= k0) hold!

            pair_iv = mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(g_comp, n_y))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(J_max_int, m_i)))
            lin_iv = mp.iv.mpf(n_y) * iv_h2(iv_rat(Fraction(th_int, n_y))) + mp.iv.mpf(m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i)))

            def E_c1(rv: int) -> int:
                return rr9 * r1_min + (rv - rr9) * (r2_min - rr9)

            def L_c1(rv: Fraction) -> mp.iv.mpf:
                return pair_iv + iv_f_binom(n_y, rv) + iv_f_binom(m_i, rv) + iv_rat(rv) * lin_iv + iv_log2(iv_rat(4 * (rv + 1)))

            def Lp_c1(rv: Fraction) -> mp.iv.mpf:
                return iv_f_binom_prime(n_y, rv) + iv_f_binom_prime(m_i, rv) + lin_iv + mp.iv.mpf(1) / (iv_rat(rv + 1) * _IV_LN2)

            min_sur1 = mp.mpf("1e99")
            cur = rmin
            segs = 0
            while cur < r0:
                nxt = min(r0, max(cur + 1, (cur * 105) // 100))
                ea = mp.iv.mpf(E_c1(cur))
                eb = mp.iv.mpf(E_c1(nxt))
                la = L_c1(Fraction(cur))
                dla = Lp_c1(Fraction(cur))
                s1 = (ea - la).a
                s2 = (eb - la - dla * mp.iv.mpf(nxt - cur)).a
                seg_lo = s1 if s1 < s2 else s2
                if seg_lo < min_sur1:
                    min_sur1 = seg_lo
                segs += 1
                cur = nxt
            exp_c1_lo = (mp.iv.mpf(min_sur1) - iv_log2(mp.iv.mpf(r0))).a
            assert exp_c1_lo > 150

            # Case 2 certified in BOTH Backend A (ExactRatIV) and Backend B (100-digit mpmath.iv)!
            pair_rat = ExactRatIV(n_y) * rat_h2(Fraction(g_comp, n_y)) + ExactRatIV(m_i) * rat_h2(Fraction(J_max_int, m_i))
            exp_c2_rat = (
                ExactRatIV(r0 * r2_min)
                - pair_rat
                - ExactRatIV(n_y * m_i) * rat_h2(Fraction(T_S - 1, m_i))
                - rat_log2(Fraction(4 * (n_y + 1) * (n_y + 1)))
            )
            exp_c2_iv = (
                mp.iv.mpf(r0 * r2_min)
                - pair_iv
                - mp.iv.mpf(n_y * m_i) * iv_h2(iv_rat(Fraction(T_S - 1, m_i)))
                - iv_log2(mp.iv.mpf(4 * (n_y + 1) * (n_y + 1)))
            )
            assert_iv_consistent(exp_c2_rat, exp_c2_iv, f"{name}_L25_c2_{ny_m}_{m_m}")
            assert exp_c2_rat.lo > 150
            l25_shape_exps[(ny_m, m_m)] = (exp_c1_lo, exp_c2_iv.a)
            l25_meta[f"({ny_m},{m_m})"] = {
                "rc9": rc9, "rr9": rr9, "rmin": rmin, "r0": r0,
                "exp_c1_lo": iv_dec_down(exp_c1_lo, 2),
                "exp_c2_lo": iv_dec_down(exp_c2_iv.a, 2),
                "segments": segs,
            }

    # 6. Exact 42-term shape-resolved union bound (18 GV + 20 Lem. B.5 + 4 Lem. B.6):
    mult_25 = {(1, 1): 4, (1, 2): 2, (2, 1): 2, (2, 2): 2}
    terms_42 = [
        (4, e_big1_iv.a), (2, e_big2_iv.a),
        (4, e_smc_iv.a), (2, e_smp_iv.a),
        (4, mp.mpf(D0 - k0)), (2, mp.mpf(2 * D0 - k0)),
        (2, l26_1["exp_lo"]), (2, l26_2["exp_lo"]),
    ]
    for sh, mult in mult_25.items():
        c1_lo, c2_lo = l25_shape_exps[sh]
        terms_42.append((mult, c1_lo))
        terms_42.append((mult, c2_lo))
    assert sum(m for m, _ in terms_42) == 42
    exact42_hi, cons42_hi = aggregate_union_bound_iv(terms_42)
    assert exact42_hi < -100 and cons42_hi < -100

    terms_36 = [t for i, t in enumerate(terms_42) if i not in (4, 5)]
    assert sum(m for m, _ in terms_36) == 36
    exact36_hi, _ = aggregate_union_bound_iv(terms_36)

    return {
        "name": name,
        "p0": p0,
        "p0_pratt": p0_cert,
        "k0": k0,
        "k0_formula": f"{k0_num}*(p0-1)/16" if k0_num != 1 else "(p0-1)/16",
        "beta_2D": beta_str,
        "params": {
            "s_heavy": s_heavy_str, "theta_EML": th_e_str, "j_frac": jfrac_str,
            "g_X": gx_str, "g_Y1": gx_str, "g_Y2": gy2_str,
            "tau0_1": tau0_1_str, "pw1": pw1_str,
            "tau0_2": tau0_2_str, "pw2r": pw2r_str, "pw2c": pw2c_str,
        },
        "q0_listed": q0_any,
        "q0_listed_mod8": q0_any % 8,
        "q0_listed_pratt": q0_any_cert,
        "q0_min_mod8_5": q0_mod8_5,
        "q0_min_mod8_5_pratt": q0_5_cert if q0_mod8_5 != q0_any else "same_as_q0_listed",
        "gv_distances": gv,
        "gv_min_exp_lo": iv_dec_down(min(e_big1_iv.a, e_big2_iv.a, e_smc_iv.a, e_smp_iv.a), 4),
        "T_S": T_S,
        "J_max_int": J_max_int,
        "nonuniform_dsm_fails_j1": j1_failures,
        "l25_shapes": l25_meta,
        "l26_shapes": {
            "m2=1": {k: (iv_dec_down(v, 2) if isinstance(v, (mp.mpf, mp.iv.mpf)) else (rat_dec_down(v, 9) if isinstance(v, Fraction) else v)) for k, v in l26_1.items()},
            "m2=2": {k: (iv_dec_down(v, 2) if isinstance(v, (mp.mpf, mp.iv.mpf)) else (rat_dec_down(v, 9) if isinstance(v, Fraction) else v)) for k, v in l26_2.items()},
        },
        "union_42_exact_log2_hi": iv_dec_up(exact42_hi, 4),
        "union_42_cons_log2_hi": iv_dec_up(cons42_hi, 4),
        "union_36_exact_log2_hi": iv_dec_up(exact36_hi, 4),
        "rate_ge_035_holds": dmin_ge_035,
        "rate_ge_024_holds": dmin_ge_024,
        "closure_and_global": {k: v for k, v in clos_info.items() if not k.endswith("_rat")},
        "status": "certified",
    }


# =============================================================================
# PART 6: QUALITATIVE PROPOSITION IV.3 THRESHOLD (Appendix B.1: Delta0 >~ 1e25)
# =============================================================================

def verify_qualitative_prop_iv3_threshold() -> dict:
    """
    Compute the exact rational closure threshold for main-text Proposition IV.3
    (g = 5e-8, tau_0 = 5e-4, rho_0 = 0.32, theta_EML = 1/2, s_heavy = 1, beta_2D = 2,
     rem = 1/3) at worst shape (2, 1) -> clos(2, 1) < 1/2.
    """
    beta, s_heavy = Fraction(2), Fraction(1)
    g = Fraction(5, 10 ** 8)
    tau_0 = Fraction(5, 10 ** 4)
    tau_tot = Fraction(999, 1000) * tau_0 / (Fraction(2, 1) / g - 1)
    rem = Fraction(1, 3)
    C_th = Fraction(4, 1)
    m1, m2 = 2, 1
    K_std = (
        Fraction(4 * m1, 1) / (g * g)
        + Fraction(4, m2) / (g * g)
        + Fraction(4 * m1, 1) / (rem * rem)
        + Fraction(4, m2) / (rem * rem)
        + Fraction(16 * m1 * (m2 + 1), m2) / (tau_tot * tau_tot)
    )
    D0_for_half = 2 * (beta + s_heavy) * C_th * K_std
    D0_for_one = (beta + s_heavy) * C_th * K_std
    return {
        "D0_clos_lt_half_exact_ceil": int(D0_for_half) + 1,
        "D0_clos_lt_one_exact_ceil": int(D0_for_one) + 1,
        "D0_clos_lt_half_sci": f"{float(D0_for_half):.4e}",
        "D0_clos_lt_one_sci": f"{float(D0_for_one):.4e}",
    }


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 82)
    print("EXACT-RATIONAL AND 100-DIGIT INTERVAL-ARITHMETIC CERTIFICATION")
    print("=" * 82)

    l26_p1 = verify_lemma_b6_part1_post_union()
    print(
        f"[Lemma B.6(1) Post-Union] slope in [{l26_p1['slope_exact_lo']}, {l26_p1['slope_exact_hi']}], "
        f"post-union >6.00n: n>={l26_p1['post_union_thresholds']['gt_6_00_n']['post_union_exact_min_n']}, "
        f">6.08n: n>={l26_p1['post_union_thresholds']['gt_6_08_n']['post_union_exact_min_n']}, "
        f"failures={l26_p1['exact_failures_ge_96']}"
    )

    qual_thresh = verify_qualitative_prop_iv3_threshold()
    print(
        f"[Prop. IV.3 Qualitative Threshold] clos(2,1) < 1/2 for Delta_0 >= {qual_thresh['D0_clos_lt_half_sci']} "
        f"(< 1 for Delta_0 >= {qual_thresh['D0_clos_lt_one_sci']})"
    )

    qual = certify_qual_beta2()
    cg = qual["closure_and_global"]
    print(
        f"PASS [Qual-Beta2 ] p0={qual['p0']:,} (Pratt), clos<={cg['max_clos_hi']} "
        f"(merged<={cg['max_clos_merged_hi']}), beta0>={cg['beta_0_lo']}, "
        f"P42<2^({qual['union_42_exact_log2_hi']}), q0={qual['q0_listed']:,} (mod8={qual['q0_listed_mod8']}), "
        f"(L,R,K/N)=({cg['L_q0']},{cg['R_q0']},{cg['K_over_N_q0_lo']})"
    )

    grassmann_specs = [
        ("Clean-Beta2", 3_000_000_209, 1, "2", "64.0", "0.350", "0.391",
         "0.00828", "0.036", "0.00965", "0.046", "0.028",
         (1_061_655_372, 2_377_799_735, 21_977_186, 19_283_400)),
        ("Tight-A", 2_800_000_193, 1, "100", "35.0", "0.351", "0.391",
         "0.00828", "0.036", "0.00965", "0.046", "0.028",
         (990_878_346, 2_219_279_751, 20_512_040, 17_997_840)),
        ("Tight-B", 1_420_000_721, 1, "2", "64.0", "0.350", "0.391",
         "0.00828", "0.036", "0.00965", "0.046", "0.028",
         (502_517_096, 1_125_492_368, 10_402_539, 9_127_480)),
        ("Tight-C", 438_000_049, 3, "2", "1.45", "0.240", "0.305",
         "0.00522", "0.0415", "0.00642", "0.041", "0.023",
         (109_835_534, 281_829_116, 12_541_306, 10_507_470)),
        ("Tight-D", 342_000_097, 3, "1.02", "1.65", "0.240", "0.305",
         "0.00522", "0.0415", "0.00642", "0.041", "0.023",
         (85_762_007, 220_058_389, 9_792_529, 8_204_464)),
    ]

    regimes_out = [qual]
    for spec in grassmann_specs:
        r = certify_grassmann_regime(*spec)
        regimes_out.append(r)
        rc = r["closure_and_global"]
        print(
            f"PASS [{r['name']:11s}] p0={r['p0']:,} (Pratt), clos<={rc['max_clos_hi']} "
            f"(merged<={rc['max_clos_merged_hi']}), beta0>={rc['beta_0_lo']}, "
            f"P42<2^({r['union_42_exact_log2_hi']}), q0={r['q0_listed']:,} (mod8={r['q0_listed_mod8']}), "
            f"(L,R,K/N)=({rc['L_q0']},{rc['R_q0']},{rc['K_over_N_q0_lo']}), "
            f"J7>={rc['min_flip_dec_over_D0_lo']}*D0"
        )
        if r["q0_listed_mod8"] != 5:
            print(f"     NOTE [{r['name']}]: listed q0 == 1 (mod 8); smallest q0 == 5 (mod 8) is {r['q0_min_mod8_5']:,} (Pratt-certified)")

    # Sharpness witness p_low = 335,000,033:
    sharp = certify_grassmann_regime(
        "p_low_sharpness", 335_000_033, 3, "1.02", "1.65", "0.240", "0.305",
        "0.00522", "0.0415", "0.00642", "0.041", "0.023",
        (84_006_629, 215_554_230, 9_592_095, 8_036_535),
        expect_fail_j9=True,
    )
    print(
        f"PASS [Sharpness  ] p_low={sharp['p0']:,} (Pratt) strictly FAILS J9: "
        f"clos>={sharp['closure_info']['max_clos_lo']} >= 1 "
        f"(even merged>={sharp['closure_info']['max_clos_merged_lo']} >= 1)"
    )

    # Cross-check against conservative summary JSON bounds:
    summary_json_path = Path(__file__).resolve().parent / "supplementary/numerical_certificates/lps_certified_regimes.json"
    summary_data = json.loads(summary_json_path.read_text(encoding="utf-8"))
    name_map = {
        "Qual-Beta2 (No Grassmann, No Mesh)": regimes_out[0],
        "Clean-Beta2 (Large Margin Grassmann)": regimes_out[1],
        "Tight-A (Canonical beta_2D=100)": regimes_out[2],
        "Tight-B (Canonical beta_2D=2)": regimes_out[3],
        "Tight-C (Rate 3/16, beta_2D=2)": regimes_out[4],
        "Tight-D (Minimum Certified Prime, beta_2D=1.02)": regimes_out[5],
    }
    for entry in summary_data["regimes"]:
        r = name_map[entry["name"]]
        rc = r["closure_and_global"]
        assert r["p0"] == entry["p0"]
        assert Fraction(rc["max_clos_hi"]) <= Fraction(str(entry["max_closure_upper_bound"]))
        assert Fraction(rc["beta_0_lo"]) >= Fraction(str(entry["beta_0_lower_bound"]))
        assert Fraction(rc["c_pre_std_hi"]) <= Fraction(str(entry["C_pre_upper_bound"]))
        assert mp.mpf(r["union_42_exact_log2_hi"]) <= mp.mpf(str(entry["P_fail_log2_upper_bound"]))
    assert Fraction(sharp["closure_info"]["max_clos_lo"]) >= Fraction(str(summary_data["sharpness_witness_fail"]["max_closure_lower_bound"]))
    print("PASS [Summary JSON] Every outward-rounded bound in Table VI & summary JSON strictly holds under 42-term union bound.")

    # Write independent certificate JSON:
    out_path = Path(__file__).resolve().parent / "certificates/explicit_prime_certificates.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "generator": "python_verification/certify_explicit_primes.py",
        "backends": {
            "backend_A": "ExactRatIV (pure Python int + fractions.Fraction, zero float64)",
            "backend_B": "mpmath.iv at 100 decimal digits outward-rounded interval arithmetic",
            "primality": "Standalone recursive Pratt/Lucas certificates with explicit witnesses",
        },
        "lemma_b6_part1_post_union": l26_p1,
        "prop_iv3_qualitative_threshold": qual_thresh,
        "regimes": regimes_out,
        "sharpness_witness_fail": sharp,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    elapsed = time.perf_counter() - t0
    print("=" * 82)
    print(f"ALL CHECKS PASSED IN {elapsed:.2f}s. Certificate written to {out_path.name}.")
    print("=" * 82)


if __name__ == "__main__":
    main()
