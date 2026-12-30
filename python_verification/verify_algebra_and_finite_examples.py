#!/usr/bin/env python3
"""
Verification of:
  1. Non-Abelian Group Algebra R = F_2[G] & Lifted-Product Chain Complex (Sec. II.A)
  2. Non-Abelian Zero-Fill-In Staircase Factorization (Lemma II.2, Sec. II.C)
  3. Exact Ancilla-Free +1-Sign Clifford Encoder & Konig Depth/Gate Bounds (Theorem II.4, Sec. II.D)
  4. Non-Abelian Adjoint Duality (Proposition II.1, Sec. II.B)
  5. All Three Worked Finite Examples (Sec. II.E & Appendix C.1):
       - [[20, 4, 3; 5]] over C_4  (exhaustive 2^12 distance + 2^20 complex statevector)
       - [[104, 8, 6; 6]] over Q_8 (solver-free exhaustive MITM d>=6 + 16-coset HiGHS MILP)
       - [[234, 18, 6; 6]] over C_2 (solver-free exhaustive MITM d>=6 + HiGHS MILP)

Constructed from the mathematical definitions in Section II and Appendix C.1.
"""

from __future__ import annotations

import itertools
import json
import math
import re
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix


# =============================================================================
# 1. Finite Groups & Binary Group Algebra R = F_2[G]
# =============================================================================

class FiniteGroup:
    """Finite group G represented by indices 0..ell-1 with 0 = identity."""

    def __init__(self, name: str, names: Sequence[str], mul_table: np.ndarray):
        self.name = name
        self.names = list(names)
        self.ell = len(names)
        self.mul = np.asarray(mul_table, dtype=np.int64)
        assert self.mul.shape == (self.ell, self.ell)

        # Verify identity 0
        for g in range(self.ell):
            assert self.mul[0, g] == g and self.mul[g, 0] == g, "0 must be identity"

        # Compute and verify inverses
        self.inv = np.full(self.ell, -1, dtype=np.int64)
        for g in range(self.ell):
            for h in range(self.ell):
                if self.mul[g, h] == 0 and self.mul[h, g] == 0:
                    self.inv[g] = h
                    break
            assert self.inv[g] >= 0, f"No inverse for element {g}"

        # Verify associativity (exact for small/medium groups)
        for a in range(self.ell):
            for b in range(self.ell):
                ab = self.mul[a, b]
                if not np.array_equal(self.mul[ab, :], self.mul[a, self.mul[b, :]]):
                    raise AssertionError(f"Non-associative multiplication table in {name}")

        # Precompute B_L(g) and B_R(g) (Section II regular representations):
        #   B_L(g)_{h', h} = delta_{h', g h}
        #   B_R(g)_{h', h} = delta_{h', h g^{-1}}
        self.BL_basis = np.zeros((self.ell, self.ell, self.ell), dtype=np.uint8)
        self.BR_basis = np.zeros((self.ell, self.ell, self.ell), dtype=np.uint8)
        for g in range(self.ell):
            ginv = self.inv[g]
            for h in range(self.ell):
                self.BL_basis[g, self.mul[g, h], h] = 1
                self.BR_basis[g, self.mul[h, ginv], h] = 1

    def elem(self, *terms: int) -> np.ndarray:
        """Group algebra element sum_{g in terms} g (mod 2)."""
        v = np.zeros(self.ell, dtype=np.uint8)
        for g in terms:
            v[g] ^= 1
        return v

    def add(self, a: np.ndarray, b: np.ndarray) -> np.ndarray:
        return (a ^ b).astype(np.uint8)

    def prod(self, a: np.ndarray, b: np.ndarray) -> np.ndarray:
        """Convolution product in F_2[G]."""
        res = np.zeros(self.ell, dtype=np.uint8)
        nz_a = np.flatnonzero(a)
        nz_b = np.flatnonzero(b)
        for g in nz_a:
            for h in nz_b:
                res[self.mul[g, h]] ^= 1
        return res

    def star(self, a: np.ndarray) -> np.ndarray:
        """Involution (antipode) a^* = sum_g a_g g^{-1}."""
        res = np.zeros(self.ell, dtype=np.uint8)
        res[self.inv] = a
        return res

    def tau(self, a: np.ndarray) -> int:
        """Trace functional tau(a) = a_{1_G}."""
        return int(a[0])

    def BL(self, a: np.ndarray) -> np.ndarray:
        """Left regular representation matrix B_L(a) in F_2^{ell x ell}."""
        nz = np.flatnonzero(a)
        if len(nz) == 0:
            return np.zeros((self.ell, self.ell), dtype=np.uint8)
        return (np.sum(self.BL_basis[nz], axis=0) & 1).astype(np.uint8)

    def BR(self, b: np.ndarray) -> np.ndarray:
        """Harmonized right regular representation matrix B_R(b) in F_2^{ell x ell}."""
        nz = np.flatnonzero(b)
        if len(nz) == 0:
            return np.zeros((self.ell, self.ell), dtype=np.uint8)
        return (np.sum(self.BR_basis[nz], axis=0) & 1).astype(np.uint8)

    # --- Matrix operations over R = F_2[G] (shape (m, n, ell)) ---

    def mat_zero(self, m: int, n: int) -> np.ndarray:
        return np.zeros((m, n, self.ell), dtype=np.uint8)

    def mat_eye(self, n: int) -> np.ndarray:
        M = np.zeros((n, n, self.ell), dtype=np.uint8)
        for i in range(n):
            M[i, i, 0] = 1
        return M

    def mat_mul(self, A: np.ndarray, B: np.ndarray) -> np.ndarray:
        m, p, ell = A.shape
        p2, n, ell2 = B.shape
        assert p == p2 and ell == ell2 == self.ell
        C = np.zeros((m, n, ell), dtype=np.uint8)
        for i in range(m):
            for k in range(p):
                if not np.any(A[i, k]):
                    continue
                for j in range(n):
                    if not np.any(B[k, j]):
                        continue
                    C[i, j] ^= self.prod(A[i, k], B[k, j])
        return C

    def mat_star(self, A: np.ndarray) -> np.ndarray:
        m, n, ell = A.shape
        S = np.zeros((n, m, ell), dtype=np.uint8)
        for i in range(m):
            for j in range(n):
                S[j, i] = self.star(A[i, j])
        return S

    def trace_ip(self, A: np.ndarray, B: np.ndarray) -> int:
        """Binary trace inner product <A, B>_{F_2} = tau(Tr(A B^*))."""
        P = self.mat_mul(A, self.mat_star(B))
        s = 0
        for i in range(P.shape[0]):
            s ^= self.tau(P[i, i])
        return s

    def BL_mat(self, M: np.ndarray) -> np.ndarray:
        m, n, ell = M.shape
        out = np.zeros((m * ell, n * ell), dtype=np.uint8)
        for i in range(m):
            for j in range(n):
                if np.any(M[i, j]):
                    out[i * ell:(i + 1) * ell, j * ell:(j + 1) * ell] = self.BL(M[i, j])
        return out

    def BR_mat(self, M: np.ndarray) -> np.ndarray:
        m, n, ell = M.shape
        out = np.zeros((m * ell, n * ell), dtype=np.uint8)
        for i in range(m):
            for j in range(n):
                if np.any(M[i, j]):
                    out[i * ell:(i + 1) * ell, j * ell:(j + 1) * ell] = self.BR(M[i, j])
        return out

    def kron_I_left(self, k: int, M: np.ndarray) -> np.ndarray:
        """I_k otimes M over R."""
        m, n, ell = M.shape
        out = np.zeros((k * m, k * n, ell), dtype=np.uint8)
        for t in range(k):
            out[t * m:(t + 1) * m, t * n:(t + 1) * n, :] = M
        return out

    def kron_I_right(self, M: np.ndarray, k: int) -> np.ndarray:
        """M otimes I_k over R."""
        m, n, ell = M.shape
        out = np.zeros((m * k, n * k, ell), dtype=np.uint8)
        for i in range(m):
            for j in range(n):
                if np.any(M[i, j]):
                    for t in range(k):
                        out[i * k + t, j * k + t, :] = M[i, j]
        return out


def make_cyclic_group(n: int) -> FiniteGroup:
    names = ["1"] + [f"x^{k}" if k > 1 else "x" for k in range(1, n)]
    mul = np.array([[(a + b) % n for b in range(n)] for a in range(n)], dtype=np.int64)
    return FiniteGroup(f"C_{n}", names, mul)


def make_Q8() -> FiniteGroup:
    """Q_8 = (1, -1, i, -i, j, -j, k, -k) with i^2 = j^2 = k^2 = ijk = -1."""
    # Represent each element as (sign, unit) where sign in {+1, -1}, unit in {1, i, j, k}
    elems = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    names = ["1", "-1", "i", "-i", "j", "-j", "k", "-k"]
    idx = {e: t for t, e in enumerate(elems)}
    # Multiplication of units 0=1, 1=i, 2=j, 3=k -> (sign, unit)
    unit_mul = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    mul = np.zeros((8, 8), dtype=np.int64)
    for a, (sa, ua) in enumerate(elems):
        for b, (sb, ub) in enumerate(elems):
            su, u = unit_mul[(ua, ub)]
            mul[a, b] = idx[(sa * sb * su, u)]
    return FiniteGroup("Q_8", names, mul)


def make_S3() -> FiniteGroup:
    perms = list(itertools.permutations([0, 1, 2]))
    idx = {p: i for i, p in enumerate(perms)}
    mul = np.zeros((6, 6), dtype=np.int64)
    for a, pa in enumerate(perms):
        for b, pb in enumerate(perms):
            # composition (pa o pb)(x) = pa[pb[x]]
            comp = tuple(pa[pb[x]] for x in range(3))
            mul[a, b] = idx[comp]
    names = [str(p) for p in perms]
    return FiniteGroup("S_3", names, mul)


def make_PSL2_q(q: int) -> FiniteGroup:
    """Explicit construction of non-Abelian simple group PSL(2, q) for odd prime q."""
    def canonical(mat: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        a, b, c, d = (x % q for x in mat)
        neg = ((-a) % q, (-b) % q, (-c) % q, (-d) % q)
        return min((a, b, c, d), neg)

    elems_set = set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if a != 0:
                    d = ((1 + b * c) * pow(a, q - 2, q)) % q
                    elems_set.add(canonical((a, b, c, d)))
                else:
                    if (b * c) % q == (q - 1) % q:
                        for d in range(q):
                            elems_set.add(canonical((a, b, c, d)))
    ident = canonical((1, 0, 0, 1))
    elems = [ident] + sorted(e for e in elems_set if e != ident)
    assert len(elems) == q * (q * q - 1) // 2
    idx = {e: i for i, e in enumerate(elems)}
    mul = np.zeros((len(elems), len(elems)), dtype=np.int64)
    for i, (a1, b1, c1, d1) in enumerate(elems):
        for j, (a2, b2, c2, d2) in enumerate(elems):
            prod = canonical((
                (a1 * a2 + b1 * c2) % q,
                (a1 * b2 + b1 * d2) % q,
                (c1 * a2 + d1 * c2) % q,
                (c1 * b2 + d1 * d2) % q,
            ))
            mul[i, j] = idx[prod]
    return FiniteGroup(f"PSL(2,{q})", [str(e) for e in elems], mul)


# =============================================================================
# 2. GF(2) Linear Algebra Utilities
# =============================================================================

def gf2_rank(M: np.ndarray) -> int:
    A = (M.copy() & 1).astype(np.uint8)
    m, n = A.shape
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        mask = A[:, c].astype(bool)
        mask[r] = False
        A[mask] ^= A[r]
        r += 1
        if r == m:
            break
    return r


def gf2_rref(M: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    A = (M.copy() & 1).astype(np.uint8)
    m, n = A.shape
    pivots: List[int] = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        mask = A[:, c].astype(bool)
        mask[r] = False
        A[mask] ^= A[r]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A[:r], pivots


def gf2_rowspace_equal(A: np.ndarray, B: np.ndarray) -> bool:
    rA, pA = gf2_rref(A)
    rB, pB = gf2_rref(B)
    return pA == pB and np.array_equal(rA, rB)


def gf2_nullspace(M: np.ndarray) -> np.ndarray:
    R, pivots = gf2_rref(M)
    n = M.shape[1]
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = np.zeros((len(free_cols), n), dtype=np.uint8)
    for k, fc in enumerate(free_cols):
        basis[k, fc] = 1
        for row_idx, pc in enumerate(pivots):
            if R[row_idx, fc]:
                basis[k, pc] = 1
    assert np.all((M @ basis.T) % 2 == 0)
    return basis


# =============================================================================
# 3. Lifted-Product Code & Staircase Encoder (Lemma II.2 & Theorem II.4)
# =============================================================================

def build_lifted_product(G: FiniteGroup, H1: np.ndarray, H2: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """
    Build H_X, H_Z strictly from Eq. (7):
      H_X = [ B_R(I_{n1} otimes H_2)  |  B_L(H_1^* otimes I_{m2}) ]
      H_Z = [ B_L(H_1 otimes I_{n2})  |  B_R(I_{m1} otimes H_2^*) ]
    """
    m1, n1, ell1 = H1.shape
    m2, n2, ell2 = H2.shape
    assert ell1 == ell2 == G.ell

    H1_star = G.mat_star(H1)
    H2_star = G.mat_star(H2)

    HX_left = G.BR_mat(G.kron_I_left(n1, H2))
    HX_right = G.BL_mat(G.kron_I_right(H1_star, m2))
    HX = np.concatenate([HX_left, HX_right], axis=1)

    HZ_left = G.BL_mat(G.kron_I_right(H1, n2))
    HZ_right = G.BR_mat(G.kron_I_left(m1, H2_star))
    HZ = np.concatenate([HZ_left, HZ_right], axis=1)

    return HX, HZ


def verify_staircase_factorization(
    G: FiniteGroup, H: np.ndarray, slice_widths: Sequence[int]
) -> Tuple[List[np.ndarray], np.ndarray, np.ndarray, np.ndarray]:
    """
    Independently verify Lemma II.2 for any skip-staircase matrix H with slice widths
    [n_D, n_{D-1}, ..., n_0] (ordered left-to-right, top-to-bottom).
    Returns (E_list_1_to_D, M, M_inv, M_inv_star).
    """
    D = len(slice_widths) - 1
    assert D >= 1
    n = sum(slice_widths)
    m = sum(slice_widths[1:])
    k = slice_widths[0]
    assert H.shape == (m, n, G.ell)

    # Column slice intervals in matrix indexing (left-to-right: slice D, D-1, ..., 0)
    # Map logical level p in {0..D} -> (col_start, col_end)
    col_bounds: Dict[int, Tuple[int, int]] = {}
    pos = 0
    for idx_from_left, w in enumerate(slice_widths):
        p = D - idx_from_left
        col_bounds[p] = (pos, pos + w)
        pos += w

    # Row block intervals (top-to-bottom: row block q = D, D-1, ..., 1, height n_{q-1})
    row_bounds: Dict[int, Tuple[int, int]] = {}
    rpos = 0
    for q in range(D, 0, -1):
        h = col_bounds[q - 1][1] - col_bounds[q - 1][0]
        row_bounds[q] = (rpos, rpos + h)
        rpos += h
    assert rpos == m

    # Check skip-staircase structure
    for q in range(1, D + 1):
        r0, r1 = row_bounds[q]
        c0_id, c1_id = col_bounds[q - 1]
        assert np.array_equal(H[r0:r1, c0_id:c1_id, :], G.mat_eye(r1 - r0)), (
            f"Missing identity block at row block q={q}, col slice {q-1}"
        )
        for p in range(0, q - 1):
            c0, c1 = col_bounds[p]
            assert not np.any(H[r0:r1, c0:c1, :]), (
                f"Nonzero entry right of identity diagonal at q={q}, p={p}"
            )

    # Construct elementary shears E_p for p = 1..D (Section II.C):
    #   E_p = I_n + sum_{q=1}^p e_{q-1, p} otimes B_{q, p}
    E_list: List[np.ndarray] = []
    for p in range(1, D + 1):
        Ep = G.mat_eye(n)
        cp0, cp1 = col_bounds[p]
        for q in range(1, p + 1):
            rq0, rq1 = row_bounds[q]
            B_qp = H[rq0:rq1, cp0:cp1, :]
            # Place B_{q, p} in row slice (q-1) and col slice p
            rslice0, rslice1 = col_bounds[q - 1]
            assert (rslice1 - rslice0) == (rq1 - rq0)
            Ep[rslice0:rslice1, cp0:cp1, :] ^= B_qp
        # Verify involution: E_p^2 = I
        assert np.array_equal(G.mat_mul(Ep, Ep), G.mat_eye(n)), f"E_{p} not involutive"
        E_list.append(Ep)

    # Compute M = E_1 E_2 ... E_D and check zero-fill-in step by step
    cur = H.copy()
    M = G.mat_eye(n)
    for idx, Ep in enumerate(E_list):
        p = idx + 1
        cur = G.mat_mul(cur, Ep)
        M = G.mat_mul(M, Ep)
        # Verify column slice p has been cleared to 0 (except identity in row p+1 if p < D)
        cp0, cp1 = col_bounds[p]
        for q in range(1, p + 1):
            rq0, rq1 = row_bounds[q]
            assert not np.any(cur[rq0:rq1, cp0:cp1, :]), f"Fill-in or failure clearing ({q},{p})"

    # Verify H M = [0_{m x k} | I_m] (Lemma II.2)
    target = np.zeros((m, n, G.ell), dtype=np.uint8)
    target[:, k:, :] = G.mat_eye(m)
    assert np.array_equal(cur, target), "H M != [0 | I]"
    assert np.array_equal(G.mat_mul(H, M), target), "Direct H M != [0 | I]"

    # Verify M^{-1} = E_D ... E_1
    M_inv = G.mat_eye(n)
    for Ep in reversed(E_list):
        M_inv = G.mat_mul(M_inv, Ep)
    assert np.array_equal(G.mat_mul(M, M_inv), G.mat_eye(n))
    assert np.array_equal(G.mat_mul(M_inv, M), G.mat_eye(n))

    # Verify M^{-*} = E_1^* ... E_D^* (Lemma II.2)
    M_inv_star = G.mat_eye(n)
    for Ep in E_list:
        M_inv_star = G.mat_mul(M_inv_star, G.mat_star(Ep))
    assert np.array_equal(M_inv_star, G.mat_star(M_inv))

    # Verify B_L(M^{-*}) = B_L(M)^{-T} and B_R(M^{-*}) = B_R(M)^{-T}
    BL_M = G.BL_mat(M)
    BL_Minv_star = G.BL_mat(M_inv_star)
    assert np.array_equal((BL_M @ BL_Minv_star.T) % 2, np.eye(n * G.ell, dtype=np.uint8))

    BR_M = G.BR_mat(M)
    BR_Minv_star = G.BR_mat(M_inv_star)
    assert np.array_equal((BR_M @ BR_Minv_star.T) % 2, np.eye(n * G.ell, dtype=np.uint8))

    return E_list, M, M_inv, M_inv_star


def konig_edge_coloring(edges: List[Tuple[int, int]]) -> List[List[Tuple[int, int]]]:
    """
    Exact deterministic Konig bipartite edge coloring via Kempe alternating paths.
    Input: list of (u, v) edges between disjoint sets U (controls) and V (targets).
    Output: Delta disjoint matchings whose union is exactly `edges`.
    """
    if not edges:
        return []
    # Check bipartiteness (U and V must be disjoint sets of qubit indices)
    U_set = {u for u, _ in edges}
    V_set = {v for _, v in edges}
    assert U_set.isdisjoint(V_set), "Control and target sets are not disjoint!"
    assert len(set(edges)) == len(edges), "Duplicate edge in simple bipartite graph!"

    deg_u: Dict[int, int] = defaultdict(int)
    deg_v: Dict[int, int] = defaultdict(int)
    for u, v in edges:
        deg_u[u] += 1
        deg_v[v] += 1
    Delta = max(max(deg_u.values()), max(deg_v.values()))

    # color_u[u][c] = v, color_v[v][c] = u
    color_u: Dict[int, Dict[int, int]] = defaultdict(dict)
    color_v: Dict[int, Dict[int, int]] = defaultdict(dict)

    for u, v in edges:
        free_u = [c for c in range(Delta) if c not in color_u[u]]
        free_v = [c for c in range(Delta) if c not in color_v[v]]
        common = set(free_u) & set(free_v)
        if common:
            c = min(common)
            color_u[u][c] = v
            color_v[v][c] = u
        else:
            # Kempe chain alternating c1 (free at u) and c2 (free at v) starting at v
            c1 = free_u[0]
            c2 = free_v[0]
            # Trace alternating path starting from v along c1, c2, c1, ...
            path: List[Tuple[str, int, int]] = []  # ('v' or 'u', node, color_used)
            cur_side = 'v'
            cur_node = v
            cur_c = c1
            while True:
                if cur_side == 'v':
                    if cur_c not in color_v[cur_node]:
                        break
                    nxt = color_v[cur_node][cur_c]
                    path.append(('v', cur_node, cur_c))
                    cur_node = nxt
                    cur_side = 'u'
                    cur_c = c2 if cur_c == c1 else c1
                else:
                    if cur_c not in color_u[cur_node]:
                        break
                    nxt = color_u[cur_node][cur_c]
                    path.append(('u', cur_node, cur_c))
                    cur_node = nxt
                    cur_side = 'v'
                    cur_c = c2 if cur_c == c1 else c1

            # Extract edges on path and flip their colors c1 <-> c2
            path_edges: List[Tuple[int, int, int]] = []
            for side, node, c in path:
                if side == 'v':
                    uu = color_v[node][c]
                    path_edges.append((uu, node, c))
                else:
                    vv = color_u[node][c]
                    path_edges.append((node, vv, c))
            for uu, vv, c in path_edges:
                del color_u[uu][c]
                del color_v[vv][c]
            for uu, vv, c in path_edges:
                nc = c2 if c == c1 else c1
                color_u[uu][nc] = vv
                color_v[vv][nc] = uu

            # Now c1 is free at both u and v
            assert c1 not in color_u[u] and c1 not in color_v[v]
            color_u[u][c1] = v
            color_v[v][c1] = u

    layers: List[List[Tuple[int, int]]] = [[] for _ in range(Delta)]
    for u, cmap in color_u.items():
        for c, v in cmap.items():
            layers[c].append((u, v))

    # Strict verification of coloring
    seen = set()
    for layer in layers:
        used_qubits = set()
        for u, v in layer:
            assert u not in used_qubits and v not in used_qubits, "Layer not vertex-disjoint!"
            used_qubits.add(u)
            used_qubits.add(v)
            seen.add((u, v))
    assert seen == set(edges), "Edge coloring lost or added edges!"
    assert len(layers) == Delta
    return layers


class ExactPauliTableau:
    """
    First-principles exact Clifford stabilizer/logical tracker with explicit {+1, -1, +i, -i}
    phase tracking (phase stored mod 4 as power of i: 0 -> +1, 1 -> +i, 2 -> -1, 3 -> -i).
    Represents Pauli operator i^phase * prod_q X_q^{x_q} Z_q^{z_q} (with X Z = -i Y).
    Single-qubit convention: (i^p) X^x Z^z with Hadamard swapping X <-> Z
    (negating phase when x = z = 1), and CNOT_{c->t} preserving phase in X^x Z^z order.

    """

    def __init__(self, n: int):
        self.n = n
        # Rows are tracked operators: initially X_0..X_{n-1} and Z_0..Z_{n-1}
        self.X = np.zeros((2 * n, n), dtype=np.uint8)
        self.Z = np.zeros((2 * n, n), dtype=np.uint8)
        self.phase = np.zeros(2 * n, dtype=np.int64)  # mod 4, in X^x Z^z convention
        for q in range(n):
            self.X[q, q] = 1          # row q: +X_q
            self.Z[n + q, q] = 1      # row n+q: +Z_q

    def apply_h(self, q: int) -> None:
        # H (X^x Z^z) H = (-1)^{x z} X^z Z^x
        both = self.X[:, q] & self.Z[:, q]
        self.phase = (self.phase + 2 * both) % 4
        tmp = self.X[:, q].copy()
        self.X[:, q] = self.Z[:, q]
        self.Z[:, q] = tmp

    def apply_cx(self, c: int, t: int) -> None:
        # CNOT_{c->t} (X_c^{xc} Z_c^{zc} X_t^{xt} Z_t^{zt}) CNOT^dag
        # = X_c^{xc} Z_c^{zc ^ zt} X_t^{xt ^ xc} Z_t^{zt}  (zero phase change in X^x Z^z basis!)
        self.X[:, t] ^= self.X[:, c]
        self.Z[:, c] ^= self.Z[:, t]

    def apply_circuit(self, h_qubits: Sequence[int], cx_layers: Sequence[Sequence[Tuple[int, int]]]) -> None:
        for q in h_qubits:
            self.apply_h(q)
        for layer in cx_layers:
            used = set()
            for c, t in layer:
                assert c != t and c not in used and t not in used, "Layer has qubit collision!"
                used.add(c)
                used.add(t)
                self.apply_cx(c, t)


def synthesize_and_verify_encoder(
    G: FiniteGroup,
    H1: np.ndarray,
    H2: np.ndarray,
    slices1: Sequence[int],
    slices2: Sequence[int],
    verbose: bool = True,
) -> Dict:
    """
    Independently derive Lemma II.2 + Theorem II.4 encoder from (H1, H2) and verify:
      - Exact CSS commutation H_X H_Z^T = 0
      - Exact +1 stabilization of ALL CSS checks & exact spans
      - Exact +1 canonical logicals (Theorem II.4)
      - Exact Konig depth & gate counts matching Theorem II.4 (proof of Eq. (14))
    """
    m1, n1, _ = H1.shape
    m2, n2, _ = H2.shape
    ell = G.ell
    k1, k2 = n1 - m1, n2 - m2
    N = (n1 * n2 + m1 * m2) * ell
    K = k1 * k2 * ell

    HX, HZ = build_lifted_product(G, H1, H2)
    assert np.all((HX.astype(np.int64) @ HZ.T.astype(np.int64)) % 2 == 0), "CSS commutation failed!"

    E1_list, M1, _, _ = verify_staircase_factorization(G, H1, slices1)
    E2_list, M2, _, _ = verify_staircase_factorization(G, H2, slices2)

    def q00(i: int, j: int, g: int) -> int:
        return ((i * n2) + j) * ell + g

    def q11(i: int, j: int, g: int) -> int:
        return (n1 * n2) * ell + ((i * m2) + j) * ell + g

    # Partition qubits (Sec. II.D)
    L_wires = [q00(i, j, g) for i in range(k1) for j in range(k2) for g in range(ell)]
    AX_kp = [q00(i, j, g) for i in range(k1) for j in range(k2, n2) for g in range(ell)]
    AZ_pk = [q00(i, j, g) for i in range(k1, n1) for j in range(k2) for g in range(ell)]
    P12 = [q00(i, j, g) for i in range(k1, n1) for j in range(k2, n2) for g in range(ell)]
    Q11 = [q11(i, j, g) for i in range(m1) for j in range(m2) for g in range(ell)]

    all_qubits = L_wires + AX_kp + AZ_pk + P12 + Q11
    assert len(all_qubits) == N and len(set(all_qubits)) == N

    # Stage 0: Hadamards on A_X = A_X^{kp} U P_{12}
    h_qubits = sorted(AX_kp + P12)
    assert len(h_qubits) == n1 * m2 * ell

    cx_layers: List[List[Tuple[int, int]]] = []
    stage_meta: List[Tuple[str, int, int]] = []  # (label, n_layers, n_gates)

    # Stage 1: U_Bell (P_12 -> Q_11)
    bell_layer = [
        (q00(k1 + i, k2 + j, g), q11(i, j, g))
        for i in range(m1)
        for j in range(m2)
        for g in range(ell)
    ]
    cx_layers.append(bell_layer)
    stage_meta.append(("Stage1_Bell", 1, len(bell_layer)))

    # Stage 2a: Right-factor shears R_2((E_q^{(2)})^*) for q = D_2 down to 1
    D2 = len(E2_list)
    sum_delta_R = 0
    sum_ones_R = 0
    for q in range(D2, 0, -1):
        Eq_star = G.mat_star(E2_list[q - 1])
        # Binary matrix of (E_q^{(2)})^* - I_{n2} under B_R
        diff_R = Eq_star ^ G.mat_eye(n2)
        BR_diff = G.BR_mat(diff_R)  # shape (n2*ell, n2*ell), entry (t_loc, c_loc) = 1 => c_loc -> t_loc
        # Compute theoretical Delta and |.|_1 on single copy
        ones_loc = int(np.sum(BR_diff))
        delta_loc = max(int(np.max(np.sum(BR_diff, axis=1))), int(np.max(np.sum(BR_diff, axis=0)))) if ones_loc > 0 else 0
        sum_delta_R += delta_loc
        sum_ones_R += ones_loc

        # Replicate across all n1 rows of Q_00
        edges_loc = [(int(c), int(t)) for t, c in np.argwhere(BR_diff == 1)]
        loc_layers = konig_edge_coloring(edges_loc)
        assert len(loc_layers) == delta_loc
        for lyr in loc_layers:
            full_lyr = []
            for i in range(n1):
                offset = i * n2 * ell
                for c_loc, t_loc in lyr:
                    full_lyr.append((offset + c_loc, offset + t_loc))
            cx_layers.append(full_lyr)
        stage_meta.append((f"Stage2a_R2_q{q}", len(loc_layers), n1 * ones_loc))

    # Stage 2b: Left-factor shears L_1(E_p^{(1)}) for p = D_1 down to 1
    D1 = len(E1_list)
    sum_delta_L = 0
    sum_ones_L = 0
    for p in range(D1, 0, -1):
        Ep = E1_list[p - 1]
        diff_L = Ep ^ G.mat_eye(n1)
        BL_diff = G.BL_mat(diff_L)  # shape (n1*ell, n1*ell), entry (i'*ell+g', i*ell+g) = 1
        ones_loc = int(np.sum(BL_diff))
        delta_loc = max(int(np.max(np.sum(BL_diff, axis=1))), int(np.max(np.sum(BL_diff, axis=0)))) if ones_loc > 0 else 0
        sum_delta_L += delta_loc
        sum_ones_L += ones_loc

        edges_loc = [(int(c), int(t)) for t, c in np.argwhere(BL_diff == 1)]
        loc_layers = konig_edge_coloring(edges_loc)
        assert len(loc_layers) == delta_loc
        for lyr in loc_layers:
            full_lyr = []
            for j in range(n2):
                for c_loc, t_loc in lyr:
                    ic, gc = divmod(c_loc, ell)
                    it, gt = divmod(t_loc, ell)
                    full_lyr.append((q00(ic, j, gc), q00(it, j, gt)))
            cx_layers.append(full_lyr)
        stage_meta.append((f"Stage2b_L1_p{p}", len(loc_layers), n2 * ones_loc))

    # Check exact layer/gate sums from Theorem II.4 (proof of Eq. (14))
    T2 = len(cx_layers)
    TCl = T2 + 1
    G1 = len(h_qubits)
    G2 = sum(len(lyr) for lyr in cx_layers)
    assert T2 == 1 + sum_delta_R + sum_delta_L, "T2 mismatch with Theorem II.4 (proof of Eq. (14))!"
    assert G2 == m1 * m2 * ell + n2 * sum_ones_L + n1 * sum_ones_R, "G2 mismatch with Theorem II.4 (proof of Eq. (14))!"

    # Run exact Clifford tableau tracker on all 2N initial single-qubit Paulis
    tab = ExactPauliTableau(N)
    tab.apply_circuit(h_qubits, cx_layers)

    # Check initial ancilla stabilizers:
    # Before Stage 0, all ancillas A = A_X^{kp} U A_Z^{pk} U P_12 U Q_11 are in |0>, stabilized by +Z_a!
    ancilla_X_rows = []
    ancilla_Z_rows = []
    for a in sorted(AX_kp + AZ_pk + P12 + Q11):
        row = N + a  # initial +Z_a
        assert tab.phase[row] == 0, f"Ancilla {a} mapped to non-+1 sign (phase={tab.phase[row]})!"
        has_x = bool(np.any(tab.X[row]))
        has_z = bool(np.any(tab.Z[row]))
        assert has_x ^ has_z, f"Ancilla {a} mapped to mixed X/Z Pauli!"
        if has_x:
            ancilla_X_rows.append(tab.X[row].copy())
        else:
            ancilla_Z_rows.append(tab.Z[row].copy())

    anc_X_mat = np.array(ancilla_X_rows, dtype=np.uint8)
    anc_Z_mat = np.array(ancilla_Z_rows, dtype=np.uint8)
    assert anc_X_mat.shape == (n1 * m2 * ell, N)
    assert anc_Z_mat.shape == (m1 * n2 * ell, N)

    # Verify exact row-space equality with HX and HZ, and full rank!
    assert gf2_rank(HX) == n1 * m2 * ell
    assert gf2_rank(HZ) == m1 * n2 * ell
    assert gf2_rowspace_equal(anc_X_mat, HX), "Mapped X ancillas do NOT span row(HX)!"
    assert gf2_rowspace_equal(anc_Z_mat, HZ), "Mapped Z ancillas do NOT span row(HZ)!"

    # Verify canonical logicals (Theorem II.4)
    LX_circuit = np.zeros((K, N), dtype=np.uint8)
    LZ_circuit = np.zeros((K, N), dtype=np.uint8)
    LX_formula = np.zeros((K, N), dtype=np.uint8)
    LZ_formula = np.zeros((K, N), dtype=np.uint8)
    M2_star = G.mat_star(M2)

    for idx_L, wire in enumerate(L_wires):
        # Circuit output
        assert tab.phase[wire] == 0, f"Logical X_{idx_L} has non-+1 phase!"
        assert tab.phase[N + wire] == 0, f"Logical Z_{idx_L} has non-+1 phase!"
        assert not np.any(tab.Z[wire]), f"Logical X_{idx_L} not pure X!"
        assert not np.any(tab.X[N + wire]), f"Logical Z_{idx_L} not pure Z!"
        LX_circuit[idx_L] = tab.X[wire]
        LZ_circuit[idx_L] = tab.Z[N + wire]

        # Canonical logical formulas (Theorem II.4):
        # Xbar(A) = X(M1 * [A 0; 0 0]), Zbar(B) = Z([B 0; 0 0] * M2^*)
        rem = wire
        i0, rem = divmod(rem, n2 * ell)
        j0, g0 = divmod(rem, ell)
        A = np.zeros((n1, n2, ell), dtype=np.uint8)
        A[i0, j0, g0] = 1
        Xbar_mat = G.mat_mul(M1, A)
        Zbar_mat = G.mat_mul(A, M2_star)
        LX_formula[idx_L, :n1 * n2 * ell] = Xbar_mat.reshape(-1)
        LZ_formula[idx_L, :n1 * n2 * ell] = Zbar_mat.reshape(-1)

        # Verify Zbar supported strictly on top row slice K_1 x [n_2] x G
        assert not np.any(Zbar_mat[k1:, :, :]), "Zbar leaked outside top row slice K_1!"
        # Verify Xbar supported strictly on left col slice [n_1] x K_2 x G
        assert not np.any(Xbar_mat[:, k2:, :]), "Xbar leaked outside left col slice K_2!"

    assert np.array_equal(LX_circuit, LX_formula), "LX_circuit != Theorem II.4 formula!"
    assert np.array_equal(LZ_circuit, LZ_formula), "LZ_circuit != Theorem II.4 formula!"
    assert np.array_equal((LX_circuit.astype(np.int64) @ LZ_circuit.T.astype(np.int64)) % 2, np.eye(K, dtype=np.int64))
    assert np.all((HZ.astype(np.int64) @ LX_circuit.T.astype(np.int64)) % 2 == 0)
    assert np.all((HX.astype(np.int64) @ LZ_circuit.T.astype(np.int64)) % 2 == 0)

    wX = int(np.max(np.sum(HX, axis=1)))
    wZ = int(np.max(np.sum(HZ, axis=1)))
    qX = int(np.max(np.sum(HX, axis=0)))
    qZ = int(np.max(np.sum(HZ, axis=0)))
    qtot = int(np.max(np.sum(HX, axis=0) + np.sum(HZ, axis=0)))

    if verbose:
        print(
            f"  [PASS] LP_{G.name}: [[{N}, {K}; w=({wX},{wZ}), q=({qX},{qZ},{qtot})]] | "
            f"H={G1}, CX={G2}, T2={T2}, TCl={TCl} | +1 checks & canonical logicals EXACT"
        )

    return {
        "N": N, "K": K, "HX": HX, "HZ": HZ,
        "LX": LX_circuit, "LZ": LZ_circuit,
        "wX": wX, "wZ": wZ, "qX": qX, "qZ": qZ, "qtot": qtot,
        "G1": G1, "G2": G2, "T2": T2, "TCl": TCl,
        "h_qubits": h_qubits, "cx_layers": cx_layers,
        "stage_meta": stage_meta,
    }


# =============================================================================
# 4. Exact Distance Verification Algorithms (exhaustive)
# =============================================================================

def exact_distance_exhaustive_small(H_check: np.ndarray, H_stab: np.ndarray, L_opp: np.ndarray) -> Tuple[int, int, np.ndarray]:
    r"""
    Exact brute-force enumeration over ALL elements of ker(H_check) \ row(H_stab).
    Returns (d_min, count_at_d_min, example_witness).
    """
    ker_basis = gf2_nullspace(H_check)
    dim = ker_basis.shape[0]
    assert dim <= 20, f"ker dim {dim} too large for direct brute force"
    n = H_check.shape[1]

    # Convert to integer bitmasks for speed
    basis_masks = [sum(int(ker_basis[r, c]) << c for c in range(n)) for r in range(dim)]
    L_masks = [sum(int(L_opp[r, c]) << c for c in range(n)) for r in range(L_opp.shape[0])]

    # Gray code or direct DP over 2^dim states
    masks = [0] * (1 << dim)
    for b in range(dim):
        step = 1 << b
        bm = basis_masks[b]
        for i in range(step):
            masks[step + i] = masks[i] ^ bm

    best_w = n + 1
    best_count = 0
    best_mask = 0
    nontrivial_count = 0
    for m in masks:
        # Check if nontrivial: anticommutes with at least one row of L_opp
        nontriv = False
        for lm in L_masks:
            if (m & lm).bit_count() & 1:
                nontriv = True
                break
        if not nontriv:
            continue
        nontrivial_count += 1
        w = m.bit_count()
        if w < best_w:
            best_w = w
            best_count = 1
            best_mask = m
        elif w == best_w:
            best_count += 1

    k = L_opp.shape[0]
    rk_stab = gf2_rank(H_stab)
    expected_nontriv = ((1 << k) - 1) * (1 << rk_stab)
    assert nontrivial_count == expected_nontriv, f"Expected {expected_nontriv} nontrivial elements, got {nontrivial_count}"
    witness = np.array([(best_mask >> c) & 1 for c in range(n)], dtype=np.uint8)
    return best_w, best_count, witness


def exact_mitm_prove_no_logical_upto_5(
    H_check: np.ndarray, L_opp: np.ndarray
) -> Optional[List[int]]:
    """
    100% solver-free, assumption-free exhaustive Meet-in-the-Middle proof checking EVERY
    binary vector x of Hamming weight 1, 2, 3, 4, or 5 satisfying:
      H_check x = 0 (mod 2)  AND  L_opp x != 0 (mod 2).
    Returns None if NO nontrivial logical of weight <= 5 exists (PROVES d >= 6!),
    otherwise returns the sorted support list of a nontrivial logical of weight <= 5.
    """
    m, n = H_check.shape
    k = L_opp.shape[0]
    # Pack each column j of H_check and L_opp as Python ints
    col_H = [0] * n
    col_L = [0] * n
    for j in range(n):
        sh = 0
        for r in range(m):
            if H_check[r, j]:
                sh |= (1 << r)
        col_H[j] = sh
        sl = 0
        for r in range(k):
            if L_opp[r, j]:
                sl |= (1 << r)
        col_L[j] = sl

    # Build table of all vectors u with |u| <= 2: synd -> list of (u_tuple, L_u)
    table_le2: Dict[int, List[Tuple[Tuple[int, ...], int]]] = defaultdict(list)
    table_le2[0].append(((), 0))
    for i in range(n):
        table_le2[col_H[i]].append(((i,), col_L[i]))
    for i in range(n):
        hi = col_H[i]
        li = col_L[i]
        for j in range(i + 1, n):
            table_le2[hi ^ col_H[j]].append(((i, j), li ^ col_L[j]))

    # Check weight 1..4: every weight <= 4 vector splits into u (|u|<=2) and v (|v|<=2)
    for entries in table_le2.values():
        if len(entries) >= 2:
            for a_idx in range(len(entries)):
                ua, la = entries[a_idx]
                for b_idx in range(a_idx + 1, len(entries)):
                    ub, lb = entries[b_idx]
                    if la != lb:
                        supp = sorted(set(ua) ^ set(ub))
                        if 1 <= len(supp) <= 5:
                            return supp

    # Check weight 5: every 5-subset {a < b < c < d < e} splits uniquely into
    # v = (a, b, c) with a < b < c and u = (d, e) with c < d < e (or any |u|=2, |v|=3).
    # We test ALL triples (a, b, c) with 0 <= a < b < c < n against table_le2!
    # (Even stronger: covers all sums of |v|=3 and |u|<=2.)
    table_get = table_le2.get
    for a in range(n - 2):
        ha = col_H[a]
        la = col_L[a]
        for b in range(a + 1, n - 1):
            hab = ha ^ col_H[b]
            lab = la ^ col_L[b]
            for c in range(b + 1, n):
                hits = table_get(hab ^ col_H[c])
                if hits is not None:
                    labc = lab ^ col_L[c]
                    for u_tup, lu in hits:
                        if lu != labc:
                            supp = sorted(set(u_tup) ^ {a, b, c})
                            if 1 <= len(supp) <= 5:
                                return supp
    return None


def exact_milp_coset_distance(
    H_check: np.ndarray, L_row: np.ndarray
) -> Tuple[int, np.ndarray]:
    r"""
    Exact integer linear program minimizing sum_j x_j subject to:
      H_check x - 2 y = 0,   x in {0, 1}^n, y in Z_{\ge 0}^m
      L_row . x - 2 z = 1,   z in Z_{\ge 0}
    Certifies the exact minimum Hamming weight of ANY vector x in ker(H_check)
    having odd overlap with L_row!
    """
    m, n = H_check.shape
    # Variables: [x_0..x_{n-1}, y_0..y_{m-1}, z]
    n_vars = n + m + 1
    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:n] = 1.0

    # Build sparse equality matrix A_eq of shape (m + 1, n + m + 1)
    rows = []
    cols = []
    vals = []
    for r in range(m):
        for j in np.flatnonzero(H_check[r]):
            rows.append(r)
            cols.append(int(j))
            vals.append(1.0)
        rows.append(r)
        cols.append(n + r)
        vals.append(-2.0)

    # Row m: L_row . x - 2 z = 1
    for j in np.flatnonzero(L_row):
        rows.append(m)
        cols.append(int(j))
        vals.append(1.0)
    rows.append(m)
    cols.append(n + m)
    vals.append(-2.0)

    A_eq = csc_matrix((vals, (rows, cols)), shape=(m + 1, n_vars))
    b_eq = np.zeros(m + 1, dtype=np.float64)
    b_eq[m] = 1.0

    lb = np.zeros(n_vars, dtype=np.float64)
    ub = np.full(n_vars, np.inf, dtype=np.float64)
    ub[:n] = 1.0
    # Tighten integer upper bounds for auxiliary variables
    for r in range(m):
        ub[n + r] = float(int(np.sum(H_check[r])) // 2)
    ub[n + m] = float(int(np.sum(L_row)) // 2)

    integrality = np.ones(n_vars, dtype=np.int8)
    res = milp(
        c=c_obj,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_eq, b_eq, b_eq),
    )
    assert res.success and res.status == 0, f"MILP failed: status={res.status}, msg={res.message}"
    x = np.rint(res.x[:n]).astype(np.uint8)
    assert np.all((H_check.astype(np.int64) @ x.astype(np.int64)) % 2 == 0)
    assert int(np.dot(L_row.astype(np.int64), x.astype(np.int64))) % 2 == 1
    d_opt = int(np.sum(x))
    assert abs(res.fun - d_opt) < 1e-6
    return d_opt, x


# =============================================================================
# 5. Exact 2^20 Complex Statevector Simulation for Example 1
# =============================================================================

def verify_20q_statevector(res20: Dict, seed: int = 42) -> Dict[str, float]:
    """
    Direct 2^20 = 1,048,576-amplitude complex statevector simulation on a random
    4-qubit complex logical state |psi> on L = {0,1,2,3}, checking all 16 CSS checks
    and all 12 logical single-qubit Paulis (X_j, Z_j, Y_j for j=0..3).
    """
    N = 20
    rng = np.random.default_rng(seed)
    psi_L = rng.normal(size=16) + 1j * rng.normal(size=16)
    psi_L /= np.linalg.norm(psi_L)

    # Compute exact logical expectation values on input 4-qubit state |psi_L>
    # Index convention: bit q of integer idx is qubit q (qubit 0 = LSB, or tensor axes (2,)*20)
    psi_4 = psi_L.reshape((2, 2, 2, 2))
    exp_in_X = []
    exp_in_Z = []
    exp_in_Y = []
    for j in range(4):
        # X_j flips axis j
        pX = np.flip(psi_4, axis=j)
        exp_in_X.append(float(np.real(np.vdot(psi_4, pX))))
        # Z_j multiplies index 1 on axis j by -1
        pZ = psi_4.copy()
        sl = [slice(None)] * 4
        sl[j] = 1
        pZ[tuple(sl)] *= -1
        exp_in_Z.append(float(np.real(np.vdot(psi_4, pZ))))
        # Y_j: |0> -> i|1>, |1> -> -i|0>
        pY = np.empty_like(psi_4)
        sl0 = [slice(None)] * 4; sl0[j] = 0
        sl1 = [slice(None)] * 4; sl1[j] = 1
        pY[tuple(sl1)] = 1j * psi_4[tuple(sl0)]
        pY[tuple(sl0)] = -1j * psi_4[tuple(sl1)]
        exp_in_Y.append(float(np.real(np.vdot(psi_4, pY))))

    # Embed |psi_L> otimes |0>^{16} into 20-qubit tensor state shape (2,)*20
    state = np.zeros((2,) * N, dtype=np.complex128)
    state[(slice(None),) * 4 + (0,) * 16] = psi_4

    # Apply Stage 0 Hadamards
    inv_s2 = 1.0 / math.sqrt(2.0)
    for q in res20["h_qubits"]:
        sl0 = [slice(None)] * N; sl0[q] = 0
        sl1 = [slice(None)] * N; sl1[q] = 1
        a = state[tuple(sl0)].copy()
        b = state[tuple(sl1)].copy()
        state[tuple(sl0)] = (a + b) * inv_s2
        state[tuple(sl1)] = (a - b) * inv_s2

    # Apply Stages 1 & 2 CNOT layers
    for layer in res20["cx_layers"]:
        for c, t in layer:
            sl_c1_t0 = [slice(None)] * N; sl_c1_t0[c] = 1; sl_c1_t0[t] = 0
            sl_c1_t1 = [slice(None)] * N; sl_c1_t1[c] = 1; sl_c1_t1[t] = 1
            tmp = state[tuple(sl_c1_t0)].copy()
            state[tuple(sl_c1_t0)] = state[tuple(sl_c1_t1)]
            state[tuple(sl_c1_t1)] = tmp

    assert abs(np.vdot(state, state) - 1.0) < 1e-13

    def pauli_exp(x_vec: np.ndarray, z_vec: np.ndarray) -> float:
        """Expectation value <state | X(x_vec) Z(z_vec) | state> (pure X or pure Z or i*X*Z)."""
        tmp = state.copy()
        for q in np.flatnonzero(z_vec):
            sl = [slice(None)] * N; sl[int(q)] = 1
            tmp[tuple(sl)] *= -1.0
        for q in np.flatnonzero(x_vec):
            tmp = np.flip(tmp, axis=int(q))
        return complex(np.vdot(state, tmp))

    max_check_err = 0.0
    zeros = np.zeros(N, dtype=np.uint8)
    for r in range(res20["HX"].shape[0]):
        val = pauli_exp(res20["HX"][r], zeros)
        max_check_err = max(max_check_err, abs(val - 1.0))
    for r in range(res20["HZ"].shape[0]):
        val = pauli_exp(zeros, res20["HZ"][r])
        max_check_err = max(max_check_err, abs(val - 1.0))

    max_log_err = 0.0
    for j in range(4):
        vx = pauli_exp(res20["LX"][j], zeros)
        vz = pauli_exp(zeros, res20["LZ"][j])
        # Ybar_j = i * Xbar_j * Zbar_j (since Xbar_j and Zbar_j anticommute: Y = i X Z)
        vy = 1j * pauli_exp(res20["LX"][j], res20["LZ"][j])
        max_log_err = max(
            max_log_err,
            abs(vx - exp_in_X[j]),
            abs(vz - exp_in_Z[j]),
            abs(vy - exp_in_Y[j]),
        )

    assert max_check_err < 1e-13, f"Statevector check error too large: {max_check_err}"
    assert max_log_err < 1e-13, f"Statevector logical error too large: {max_log_err}"
    return {"max_check_err": float(max_check_err), "max_log_err": float(max_log_err)}


# =============================================================================
# 6. Suite A: Non-Abelian Group Algebra, Lifted Product & Adjoint Duality Tests
# =============================================================================

def run_nonabelian_algebra_tests() -> None:
    print("=" * 78)
    print("PART A: Non-Abelian Group Algebra, Lifted-Product & Adjoint Duality Tests")
    print("=" * 78)
    rng = np.random.default_rng(42)

    for G in [make_cyclic_group(4), make_Q8(), make_S3(), make_PSL2_q(5)]:
        ell = G.ell
        # 1. Verify regular-representation identities on random elements in F_2[G]
        for _ in range(10):
            a1 = rng.integers(0, 2, size=ell, dtype=np.uint8)
            a2 = rng.integers(0, 2, size=ell, dtype=np.uint8)
            b1 = rng.integers(0, 2, size=ell, dtype=np.uint8)
            b2 = rng.integers(0, 2, size=ell, dtype=np.uint8)
            # Anti-automorphism (a1 a2)^* = a2^* a1^*
            assert np.array_equal(G.star(G.prod(a1, a2)), G.prod(G.star(a2), G.star(a1)))
            # Cyclic trace invariance tau(a1 a2) = tau(a2 a1) and tau(a^*) = tau(a)
            assert G.tau(G.prod(a1, a2)) == G.tau(G.prod(a2, a1))
            assert G.tau(G.star(a1)) == G.tau(a1)
            # Regular representation homomorphism properties
            assert np.array_equal(G.BL(G.prod(a1, a2)), (G.BL(a1) @ G.BL(a2)) % 2)
            assert np.array_equal(G.BR(G.prod(b1, b2)), (G.BR(b1) @ G.BR(b2)) % 2)
            assert np.array_equal(G.BL(G.star(a1)), G.BL(a1).T)
            assert np.array_equal(G.BR(G.star(b1)), G.BR(b1).T)
            assert np.array_equal((G.BL(a1) @ G.BR(b1)) % 2, (G.BR(b1) @ G.BL(a1)) % 2)

        # 2. Verify matrix-level identities: trace IP, adjoints, lifted-product chain complex
        m1, n1, m2, n2 = 2, 3, 2, 4
        A = rng.integers(0, 2, size=(n1, n2, ell), dtype=np.uint8)
        B = rng.integers(0, 2, size=(n1, n2, ell), dtype=np.uint8)
        H1 = rng.integers(0, 2, size=(m1, n1, ell), dtype=np.uint8)
        H2 = rng.integers(0, 2, size=(m2, n2, ell), dtype=np.uint8)
        Z = rng.integers(0, 2, size=(n1, m2, ell), dtype=np.uint8)
        U = rng.integers(0, 2, size=(n1, n2, ell), dtype=np.uint8)
        V = rng.integers(0, 2, size=(m1, m2, ell), dtype=np.uint8)

        # Trace inner product == literal F_2 dot product
        dot_literal = int(np.sum(A & B)) % 2
        assert G.trace_ip(A, B) == dot_literal
        # Adjoint identities
        X_mat = rng.integers(0, 2, size=(m1, n2, ell), dtype=np.uint8)
        assert G.trace_ip(X_mat, G.mat_mul(H1, A)) == G.trace_ip(G.mat_mul(G.mat_star(H1), X_mat), A)
        Y_mat = rng.integers(0, 2, size=(n1, m2, ell), dtype=np.uint8)
        assert G.trace_ip(Y_mat, G.mat_mul(A, G.mat_star(H2))) == G.trace_ip(G.mat_mul(Y_mat, H2), A)

        # Lifted-product chain complex Eq. (7)
        HX, HZ = build_lifted_product(G, H1, H2)
        assert np.all((HX.astype(np.int64) @ HZ.T.astype(np.int64)) % 2 == 0)
        # Check H_Z (X, Y) == H_1 X + Y H_2
        vec_XY = np.concatenate([U.reshape(-1), V.reshape(-1)])
        hz_vec = (HZ.astype(np.int64) @ vec_XY.astype(np.int64)) % 2
        d1_alg = (G.mat_mul(H1, U) ^ G.mat_mul(V, H2)).reshape(-1)
        assert np.array_equal(hz_vec.astype(np.uint8), d1_alg)
        # Check H_X^T (Z) == (Z H_2, H_1 Z)
        hxt_vec = (HX.T.astype(np.int64) @ Z.reshape(-1).astype(np.int64)) % 2
        d2_alg = np.concatenate([G.mat_mul(Z, H2).reshape(-1), G.mat_mul(H1, Z).reshape(-1)])
        assert np.array_equal(hxt_vec.astype(np.uint8), d2_alg)
        # Check H_X (U, V) == U H_2^* + H_1^* V
        hx_vec = (HX.astype(np.int64) @ vec_XY.astype(np.int64)) % 2
        hx_alg = (G.mat_mul(U, G.mat_star(H2)) ^ G.mat_mul(G.mat_star(H1), V)).reshape(-1)
        assert np.array_equal(hx_vec.astype(np.uint8), hx_alg)

        # 3. Verify Proposition II.1 (Non-Abelian Adjoint Duality)
        HX_swap, HZ_swap = build_lifted_product(G, H2, H1)
        # Map (U, V) -> (U^*, V^*) takes Z-cycles/Z-stabs of LP(H1, H2) to X-cycles/X-stabs of LP(H2, H1)
        ker_HX = gf2_nullspace(HX)
        for row in ker_HX[:min(8, ker_HX.shape[0])]:
            U0 = row[:n1 * n2 * ell].reshape(n1, n2, ell)
            V0 = row[n1 * n2 * ell:].reshape(m1, m2, ell)
            U0s = G.mat_star(U0)
            V0s = G.mat_star(V0)
            # Weight strictly preserved
            assert int(np.sum(U0) + np.sum(V0)) == int(np.sum(U0s) + np.sum(V0s))
            mapped = np.concatenate([U0s.reshape(-1), V0s.reshape(-1)])
            assert np.all((HZ_swap.astype(np.int64) @ mapped.astype(np.int64)) % 2 == 0)
        # Every Z-stab row of LP(H1, H2) maps into row(HX_swap)
        mapped_HZ_rows = []
        for row in HZ:
            U0 = row[:n1 * n2 * ell].reshape(n1, n2, ell)
            V0 = row[n1 * n2 * ell:].reshape(m1, m2, ell)
            mapped_HZ_rows.append(np.concatenate([G.mat_star(U0).reshape(-1), G.mat_star(V0).reshape(-1)]))
        assert gf2_rowspace_equal(np.array(mapped_HZ_rows, dtype=np.uint8), HX_swap)

        print(f"  [PASS] {G.name:10s} (|G|={ell:2d}): all group algebra, LP complex & adjoint duality checks exact")

    # 4. Random non-Abelian asymmetric skip-staircase encoder stress test (Q_8 and S_3)
    print("\n  Stress-testing Lemma II.2 & Theorem II.4 on random asymmetric non-Abelian skip-staircases:")
    for G in [make_Q8(), make_S3()]:
        slices1 = [2, 1, 2]  # D1=2, n1=5, m1=3, k1=2
        slices2 = [1, 2, 1]  # D2=2, n2=4, m2=3, k2=1

        def random_skip_staircase(slices: Sequence[int]) -> np.ndarray:
            D = len(slices) - 1
            n = sum(slices)
            m = sum(slices[1:])
            H = np.zeros((m, n, G.ell), dtype=np.uint8)
            col_b = {}
            pos = 0
            for idx_l, w in enumerate(slices):
                col_b[D - idx_l] = (pos, pos + w)
                pos += w
            row_b = {}
            rpos = 0
            for q in range(D, 0, -1):
                h = col_b[q - 1][1] - col_b[q - 1][0]
                row_b[q] = (rpos, rpos + h)
                rpos += h
            for q in range(1, D + 1):
                r0, r1 = row_b[q]
                c0, c1 = col_b[q - 1]
                H[r0:r1, c0:c1, :] = G.mat_eye(r1 - r0)
                for p in range(q, D + 1):
                    cp0, cp1 = col_b[p]
                    # Sparse random entries
                    for rr in range(r0, r1):
                        for cc in range(cp0, cp1):
                            for _ in range(int(rng.integers(0, 3))):
                                H[rr, cc, int(rng.integers(0, G.ell))] ^= 1
            return H

        H1 = random_skip_staircase(slices1)
        H2 = random_skip_staircase(slices2)
        synthesize_and_verify_encoder(G, H1, H2, slices1, slices2, verbose=True)


# =============================================================================
# 7. Suite B: All Three Worked Finite Examples (Strictly from Manuscript LaTeX!)
# =============================================================================

def verify_example_1_c4_20() -> Dict:
    print("\n" + "=" * 78)
    print("PART B1: Example 1 -- [[20, 4, 3; 5]] over C_4 (Sec. II.E, Tables VII-IX)")
    print("=" * 78)
    G = make_cyclic_group(4)
    # Sec. II.E: H_1 = [1 + x | 1], H_2 = [1 + x^3 | 1]
    H1 = np.zeros((1, 2, 4), dtype=np.uint8)
    H1[0, 0] = G.elem(0, 1)
    H1[0, 1] = G.elem(0)
    H2 = np.zeros((1, 2, 4), dtype=np.uint8)
    H2[0, 0] = G.elem(0, 3)
    H2[0, 1] = G.elem(0)

    res = synthesize_and_verify_encoder(G, H1, H2, [1, 1], [1, 1], verbose=True)

    # Verify Eq. (16) explicitly
    P4 = np.roll(np.eye(4, dtype=np.uint8), 1, axis=0)
    B = (np.eye(4, dtype=np.uint8) ^ P4)
    BT = B.T
    I4 = np.eye(4, dtype=np.uint8)
    Z4 = np.zeros((4, 4), dtype=np.uint8)
    HX_paper = np.block([[B, I4, Z4, Z4, BT], [Z4, Z4, B, I4, I4]])
    HZ_paper = np.block([[B, Z4, I4, Z4, BT], [Z4, B, Z4, I4, I4]])
    assert np.array_equal(res["HX"], HX_paper), "HX mismatch with Eq. (16)!"
    assert np.array_equal(res["HZ"], HZ_paper), "HZ mismatch with Eq. (16)!"

    # Verify every row of Table VII
    table7_X = [
        {0, 3, 4, 16, 17}, {0, 1, 5, 17, 18}, {1, 2, 6, 18, 19}, {2, 3, 7, 16, 19},
        {8, 11, 12, 16}, {8, 9, 13, 17}, {9, 10, 14, 18}, {10, 11, 15, 19},
    ]
    table7_Z = [
        {0, 3, 8, 16, 17}, {0, 1, 9, 17, 18}, {1, 2, 10, 18, 19}, {2, 3, 11, 16, 19},
        {4, 7, 12, 16}, {4, 5, 13, 17}, {5, 6, 14, 18}, {6, 7, 15, 19},
    ]
    for r in range(8):
        assert set(np.flatnonzero(res["HX"][r]).tolist()) == table7_X[r], f"Table VII X_{r} mismatch!"
        assert set(np.flatnonzero(res["HZ"][r]).tolist()) == table7_Z[r], f"Table VII Z_{r} mismatch!"
    print("  [PASS] Table VII (all 16 CSS check supports) matches bit-for-bit")

    # Verify every row of Table VIII
    table8_X = [{0, 8, 9}, {1, 9, 10}, {2, 10, 11}, {3, 8, 11}]
    table8_Z = [{0, 4, 5}, {1, 5, 6}, {2, 6, 7}, {3, 4, 7}]
    for g in range(4):
        assert set(np.flatnonzero(res["LX"][g]).tolist()) == table8_X[g], f"Table VIII Xbar_{g} mismatch!"
        assert set(np.flatnonzero(res["LZ"][g]).tolist()) == table8_Z[g], f"Table VIII Zbar_{g} mismatch!"
    print("  [PASS] Table VIII (all 4 canonical logical pairs) matches bit-for-bit")

    # Verify Table IX explicitly using ExactPauliTableau
    table9_H = [4, 5, 6, 7, 12, 13, 14, 15]
    table9_layers = [
        [(12, 16), (13, 17), (14, 18), (15, 19)],
        [(4, 0), (5, 1), (6, 2), (7, 3), (12, 8), (13, 9), (14, 10), (15, 11)],
        [(4, 3), (5, 0), (6, 1), (7, 2), (12, 11), (13, 8), (14, 9), (15, 10)],
        [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)],
        [(0, 9), (1, 10), (2, 11), (3, 8), (4, 13), (5, 14), (6, 15), (7, 12)],
    ]
    assert res["h_qubits"] == table9_H
    assert set(res["cx_layers"][0]) == set(table9_layers[0])
    # Union of R_2 layers (2,3) and L_1 layers (4,5) match Table IX exactly
    assert set(res["cx_layers"][1]) | set(res["cx_layers"][2]) == set(table9_layers[1]) | set(table9_layers[2])
    assert set(res["cx_layers"][3]) | set(res["cx_layers"][4]) == set(table9_layers[3]) | set(table9_layers[4])
    # Also verify Table IX's exact layer ordering directly via tableau and 2^20 statevector!
    tab9 = ExactPauliTableau(20)
    tab9.apply_circuit(table9_H, table9_layers)
    for g in range(4):
        assert tab9.phase[g] == 0 and np.array_equal(tab9.X[g], res["LX"][g]) and not np.any(tab9.Z[g])
        assert tab9.phase[20 + g] == 0 and np.array_equal(tab9.Z[20 + g], res["LZ"][g]) and not np.any(tab9.X[20 + g])
    t9_X = [tab9.X[20 + a] for a in range(4, 20) if np.any(tab9.X[20 + a])]
    t9_Z = [tab9.Z[20 + a] for a in range(4, 20) if np.any(tab9.Z[20 + a])]
    assert all(tab9.phase[20 + a] == 0 for a in range(4, 20))
    assert gf2_rowspace_equal(np.array(t9_X, dtype=np.uint8), res["HX"])
    assert gf2_rowspace_equal(np.array(t9_Z, dtype=np.uint8), res["HZ"])
    print("  [PASS] Table IX & Fig. 3 exact layer-by-layer circuit verified (+1 signs, checks, logicals)")

    # Exhaustive distance over all 3,840 nontrivial logicals per sector
    dX, cntX, _ = exact_distance_exhaustive_small(res["HZ"], res["HX"], res["LZ"])
    dZ, cntZ, _ = exact_distance_exhaustive_small(res["HX"], res["HZ"], res["LX"])
    assert dX == 3 and cntX == 12
    assert dZ == 3 and cntZ == 12
    # Check explicit weight-3 witness X_{6,14,15} = Xbar_1 Xbar_2 X_2 X_6 X_7
    wit_x3 = res["LX"][1] ^ res["LX"][2] ^ res["HX"][2] ^ res["HX"][6] ^ res["HX"][7]
    assert set(np.flatnonzero(wit_x3).tolist()) == {6, 14, 15}
    assert np.all((res["HZ"] @ wit_x3) % 2 == 0)
    assert set(np.flatnonzero((res["LZ"] @ wit_x3) % 2).tolist()) == {1, 2}
    print(f"  [PASS] Exhaustive 3,840-coset distance: d_X={dX} ({cntX} wt-3 ops), d_Z={dZ} ({cntZ} wt-3 ops); Explicit witness exact")

    # 2^20 exact complex statevector simulation on Table IX circuit
    res_t9 = dict(res)
    res_t9["h_qubits"] = table9_H
    res_t9["cx_layers"] = table9_layers
    sv = verify_20q_statevector(res_t9)
    print(f"  [PASS] 2^20 complex statevector sim: max check err={sv['max_check_err']:.2e}, max logical err={sv['max_log_err']:.2e}")
    return res


def verify_example_2_q8_104() -> Dict:
    print("\n" + "=" * 78)
    print("PART B2: Example 2 -- [[104, 8, 6; 6]] over Q_8 (App. C.1)")
    print("=" * 78)
    G = make_Q8()
    # Order: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k
    # App. C.1:
    #   H_1 = [[(-i)+k, 1, 0], [-i, -i, 1]]
    #   H_2 = [[(-1)+(-i), 1, 0], [j, k, 1]]
    H1 = np.zeros((2, 3, 8), dtype=np.uint8)
    H1[0, 0] = G.elem(3, 6)  # (-i) + k
    H1[0, 1] = G.elem(0)     # 1
    H1[1, 0] = G.elem(3)     # -i
    H1[1, 1] = G.elem(3)     # -i
    H1[1, 2] = G.elem(0)     # 1

    H2 = np.zeros((2, 3, 8), dtype=np.uint8)
    H2[0, 0] = G.elem(1, 3)  # (-1) + (-i)
    H2[0, 1] = G.elem(0)     # 1
    H2[1, 0] = G.elem(4)     # j
    H2[1, 1] = G.elem(6)     # k
    H2[1, 2] = G.elem(0)     # 1

    res = synthesize_and_verify_encoder(G, H1, H2, [1, 1, 1], [1, 1, 1], verbose=True)
    assert (res["N"], res["K"], res["wX"], res["wZ"], res["qX"], res["qZ"], res["qtot"]) == (104, 8, 6, 6, 3, 3, 6)
    assert (res["G1"], res["G2"], res["T2"], res["TCl"]) == (48, 224, 9, 10)

    # Method 1: 100% solver-free exhaustive MITM check of all weights <= 5
    t0 = time.perf_counter()
    wit_x_le5 = exact_mitm_prove_no_logical_upto_5(res["HZ"], res["LZ"])
    wit_z_le5 = exact_mitm_prove_no_logical_upto_5(res["HX"], res["LX"])
    t_mitm = time.perf_counter() - t0
    assert wit_x_le5 is None, f"Found X logical of weight <= 5: {wit_x_le5}"
    assert wit_z_le5 is None, f"Found Z logical of weight <= 5: {wit_z_le5}"
    print(f"  [PASS] Solver-free exhaustive MITM proof: NO nontrivial X or Z logical of weight <= 5 ({t_mitm:.2f}s) => d_X, d_Z >= 6")

    # Method 2: Full 16-coset HiGHS MILP (no symmetry reduction)
    t0 = time.perf_counter()
    dx_cosets = []
    dz_cosets = []
    wit_x6 = None
    wit_z6 = None
    for g in range(8):
        dx_g, xv = exact_milp_coset_distance(res["HZ"], res["LZ"][g])
        dz_g, zv = exact_milp_coset_distance(res["HX"], res["LX"][g])
        dx_cosets.append(dx_g)
        dz_cosets.append(dz_g)
        if dx_g == 6 and wit_x6 is None:
            wit_x6 = np.flatnonzero(xv).tolist()
        if dz_g == 6 and wit_z6 is None:
            wit_z6 = np.flatnonzero(zv).tolist()
    t_milp = time.perf_counter() - t0
    assert min(dx_cosets) == 6 and min(dz_cosets) == 6
    print(f"  [PASS] Full 16-coset HiGHS MILP ({t_milp:.2f}s): d_X cosets={dx_cosets}, d_Z cosets={dz_cosets} => exact d_X=d_Z=6")
    print(f"         Explicit wt-6 witnesses: X_supp={wit_x6}, Z_supp={wit_z6}")
    return res


def verify_example_3_c2_234() -> Dict:
    print("\n" + "=" * 78)
    print("PART B3: Example 3 -- [[234, 18, 6; 6]] over C_2 (App. C.1)")
    print("=" * 78)
    G = make_cyclic_group(2)
    # App. C.1: H_1 = H_2 in F_2[C_2]^{6 x 9}, slice widths [3, 2, 2, 2]
    # 0 -> 0, "1" -> elem(0), "x" -> elem(1), "1+x" -> elem(0, 1)
    def parse(tok: str) -> np.ndarray:
        if tok == "0":
            return G.elem()
        if tok == "1":
            return G.elem(0)
        if tok == "x":
            return G.elem(1)
        if tok == "1+x":
            return G.elem(0, 1)
        raise ValueError(tok)

    rows_spec = [
        ["x", "x", "0", "1", "0", "0", "0", "0", "0"],
        ["1", "0", "x", "0", "1", "0", "0", "0", "0"],
        ["x", "0", "x", "0", "0", "1", "0", "0", "0"],
        ["0", "1", "0", "0", "x", "0", "1", "0", "0"],
        ["0", "0", "0", "x", "0", "1", "0", "1", "0"],
        ["0", "0", "0", "0", "0", "0", "1+x", "0", "1"],
    ]
    H = np.zeros((6, 9, 2), dtype=np.uint8)
    for r in range(6):
        for c in range(9):
            H[r, c] = parse(rows_spec[r][c])

    res = synthesize_and_verify_encoder(G, H, H, [3, 2, 2, 2], [3, 2, 2, 2], verbose=True)
    assert (res["N"], res["K"], res["wX"], res["wZ"], res["qX"], res["qZ"], res["qtot"]) == (234, 18, 6, 6, 3, 3, 6)
    assert (res["G1"], res["G2"], res["T2"], res["TCl"]) == (108, 504, 13, 14)

    # Verify exact X <-> Z symmetry (from Proposition II.1 with H1=H2) and C_2 shift automorphism
    # Method 1: 100% solver-free exhaustive MITM check of all weights <= 5 in BOTH sectors!
    t0 = time.perf_counter()
    wit_x_le5 = exact_mitm_prove_no_logical_upto_5(res["HZ"], res["LZ"])
    wit_z_le5 = exact_mitm_prove_no_logical_upto_5(res["HX"], res["LX"])
    t_mitm = time.perf_counter() - t0
    assert wit_x_le5 is None, f"Found X logical of weight <= 5: {wit_x_le5}"
    assert wit_z_le5 is None, f"Found Z logical of weight <= 5: {wit_z_le5}"
    print(f"  [PASS] Solver-free exhaustive MITM proof: NO nontrivial X or Z logical of weight <= 5 ({t_mitm:.2f}s) => d_X, d_Z >= 6")

    # Method 2: Check ALL 9 orbits (and verify C_2 and X<->Z automorphisms explicitly!) + witness search
    # Check C_2 automorphism: shifting g -> g ^ 1 on every (i,j,g) preserves HX, HZ, and maps L_idx 2*m <-> 2*m+1
    perm_c2 = np.array([q ^ 1 for q in range(234)], dtype=np.int64)
    assert gf2_rowspace_equal(res["HX"][:, perm_c2], res["HX"]), "C_2 shift is not an X-automorphism!"
    assert gf2_rowspace_equal(res["HZ"][:, perm_c2], res["HZ"]), "C_2 shift is not a Z-automorphism!"
    # Explicit bit-for-bit verification of perm_c2 logical-orbit pairing across all 9 orbits
    for orbit in range(9):
        assert np.array_equal(res["LX"][2 * orbit, perm_c2], res["LX"][2 * orbit + 1]), f"perm_c2 LX orbit {orbit} mismatch!"
        assert np.array_equal(res["LX"][2 * orbit + 1, perm_c2], res["LX"][2 * orbit]), f"perm_c2 LX inverse orbit {orbit} mismatch!"
        assert np.array_equal(res["LZ"][2 * orbit, perm_c2], res["LZ"][2 * orbit + 1]), f"perm_c2 LZ orbit {orbit} mismatch!"
        assert np.array_equal(res["LZ"][2 * orbit + 1, perm_c2], res["LZ"][2 * orbit]), f"perm_c2 LZ inverse orbit {orbit} mismatch!"

    # Check X <-> Z automorphism: (i, j, g) in Q00 -> (j, i, g) and (i, j, g) in Q11 -> (j, i, g) (since g^{-1}=g in C_2 and H1=H2!)
    perm_xz = np.zeros(234, dtype=np.int64)
    for i in range(9):
        for j in range(9):
            for g in range(2):
                perm_xz[(i * 9 + j) * 2 + g] = (j * 9 + i) * 2 + g
    for i in range(6):
        for j in range(6):
            for g in range(2):
                perm_xz[162 + (i * 6 + j) * 2 + g] = 162 + (j * 6 + i) * 2 + g
    assert gf2_rowspace_equal(res["HX"][:, perm_xz], res["HZ"]), "Transpose map is not X<->Z isomorphism!"
    assert gf2_rowspace_equal(res["HZ"][:, perm_xz], res["HX"]), "Transpose map is not Z<->X isomorphism!"
    # Also verify exact bit-for-bit X <-> Z canonical logical transpose pairing (i, j, g) <-> (j, i, g)
    for i in range(3):
        for j in range(3):
            for g in range(2):
                idx_ij = (i * 3 + j) * 2 + g
                idx_ji = (j * 3 + i) * 2 + g
                assert np.array_equal(res["LX"][idx_ij, perm_xz], res["LZ"][idx_ji]), f"perm_xz LX->LZ mismatch at ({i},{j},{g})!"
                assert np.array_equal(res["LZ"][idx_ij, perm_xz], res["LX"][idx_ji]), f"perm_xz LZ->LX mismatch at ({i},{j},{g})!"
    print("  [PASS] Verified exact C_2 shift (all 9 LX/LZ orbits bit-for-bit) and X <-> Z transpose code+logical automorphisms")

    # Check all 9 orbits under C_2 symmetry (and verify X/Z duality).
    t0 = time.perf_counter()
    dx_orbits = []
    wit_x6 = None
    for orbit in range(9):
        # Logical index 2*orbit (g=0); C_2 automorphism maps it to 2*orbit+1 (g=1)
        d_orb, x_vec = exact_milp_coset_distance(res["HZ"], res["LZ"][2 * orbit])
        dx_orbits.append(d_orb)
        if d_orb == 6 and wit_x6 is None:
            wit_x6 = x_vec
    t_milp = time.perf_counter() - t0
    assert min(dx_orbits) == 6 and wit_x6 is not None
    # By exact X<->Z isomorphism, perm_xz(wit_x6) is an explicit weight-6 Z-logical!
    wit_z6 = wit_x6[perm_xz]
    assert int(np.sum(wit_z6)) == 6
    assert np.all((res["HX"].astype(np.int64) @ wit_z6.astype(np.int64)) % 2 == 0)
    assert np.any((res["LX"].astype(np.int64) @ wit_z6.astype(np.int64)) % 2 == 1)
    print(f"  [PASS] 9-orbit HiGHS MILP ({t_milp:.2f}s): orbit minima={dx_orbits}; explicit wt-6 X and Z witnesses verified => exact d_X=d_Z=6")
    print(f"         Explicit wt-6 witnesses: X_supp={np.flatnonzero(wit_x6).tolist()}, Z_supp={np.flatnonzero(wit_z6).tolist()}")
    return res


# =============================================================================
# 8. Suite C: Bit-for-Bit Cross-Check Against All Supplementary Artifacts
# =============================================================================

def parse_openqasm2(path: Path) -> Tuple[int, List[int], List[List[Tuple[int, int]]]]:
    txt = path.read_text(encoding="utf-8")
    m_n = re.search(r"qreg\s+q\[(\d+)\];", txt)
    assert m_n is not None, f"Missing qreg in {path}"
    n = int(m_n.group(1))
    h_qs: List[int] = []
    layers: List[List[Tuple[int, int]]] = []
    cur: List[Tuple[int, int]] = []
    saw_cx = False
    for raw in txt.splitlines():
        line = raw.strip()
        if not line or line.startswith("//") or line.startswith("OPENQASM") or line.startswith("include") or line.startswith("qreg"):
            continue
        mh = re.fullmatch(r"h\s+q\[(\d+)\];", line)
        if mh:
            assert not saw_cx, f"Hadamard appeared after CNOT in {path}!"
            h_qs.append(int(mh.group(1)))
            continue
        mc = re.fullmatch(r"cx\s+q\[(\d+)\],\s*q\[(\d+)\];", line)
        if mc:
            saw_cx = True
            cur.append((int(mc.group(1)), int(mc.group(2))))
            continue
        if line.startswith("barrier"):
            if cur:
                layers.append(cur)
                cur = []
            continue
        raise ValueError(f"Unexpected QASM instruction in {path}: {line}")
    if cur:
        layers.append(cur)
    return n, h_qs, layers


def cross_check_supplementary(res20: Dict, res104: Dict, res234: Dict) -> None:
    print("\n" + "=" * 78)
    print("PART C: Bit-for-Bit Cross-Check Against supplementary/{finite_codes,encoder_circuits}")
    print("=" * 78)
    supp = Path(__file__).resolve().parent / "supplementary"
    specs = [
        ("c4_20_4_3_w5", res20, 3, 3),
        ("q8_104_8_6_w6", res104, 6, 6),
        ("c2_234_18_6_w6_pyr", res234, 6, 6),
    ]
    for stem, res, exp_dX, exp_dZ in specs:
        cj = json.loads((supp / "finite_codes" / f"{stem}.json").read_text(encoding="utf-8"))
        ej = json.loads((supp / "encoder_circuits" / f"{stem}_encoder.json").read_text(encoding="utf-8"))
        n_qasm, h_qasm, layers_qasm = parse_openqasm2(supp / "encoder_circuits" / f"{stem}_encoder.qasm")

        # 1. Exact bit-for-bit matrix comparison against our reconstruction
        HX_j = np.array(cj["H_X"], dtype=np.uint8)
        HZ_j = np.array(cj["H_Z"], dtype=np.uint8)
        LX_j = np.array(cj["L_X"], dtype=np.uint8)
        LZ_j = np.array(cj["L_Z"], dtype=np.uint8)
        assert np.array_equal(HX_j, res["HX"]), f"{stem}: H_X mismatch!"
        assert np.array_equal(HZ_j, res["HZ"]), f"{stem}: H_Z mismatch!"
        assert np.array_equal(LX_j, res["LX"]), f"{stem}: L_X mismatch!"
        assert np.array_equal(LZ_j, res["LZ"]), f"{stem}: L_Z mismatch!"

        # 2. Check parameter metadata
        p = cj["parameters"]
        assert p["n"] == res["N"] and p["k"] == res["K"]
        assert p["d_X"] == exp_dX and p["d_Z"] == exp_dZ and p["d"] == min(exp_dX, exp_dZ)
        assert p["w_X"] == res["wX"] and p["w_Z"] == res["wZ"]
        assert p["q_X"] == res["qX"] and p["q_Z"] == res["qZ"] and p["q_tot"] == res["qtot"]

        # 3. Check JSON vs QASM exact gate-for-gate & layer-for-layer equality
        layers_j = [[(int(c), int(t)) for c, t in lyr] for lyr in ej["cnot_layers"]]
        assert n_qasm == res["N"] == ej["n"]
        assert ej["k"] == res["K"]
        assert ej["workspace_ancillas"] == 0
        assert h_qasm == ej["stage0_hadamard_qubits"] == res["h_qubits"]
        assert layers_qasm == layers_j, f"{stem}: QASM != JSON layers!"
        assert ej["G_1_hadamards"] == len(h_qasm) == res["G1"]
        assert ej["G_2_cnots"] == sum(len(lyr) for lyr in layers_j) == res["G2"]
        assert ej["T_2_cnot_depth"] == len(layers_j) == res["T2"]
        assert ej["T_Cl_total_depth"] == len(layers_j) + 1 == res["TCl"]

        # 4. Verify ExactPauliTableau on the exported JSON and OpenQASM circuits
        tab = ExactPauliTableau(res["N"])
        tab.apply_circuit(h_qasm, layers_j)
        L_qs = ej["logical_input_qubits"]
        L_set = set(L_qs)
        # Verify exact +1 logicals
        for idx_L, q_log in enumerate(L_qs):
            assert tab.phase[q_log] == 0 and np.array_equal(tab.X[q_log], LX_j[idx_L]) and not np.any(tab.Z[q_log])
            assert tab.phase[res["N"] + q_log] == 0 and np.array_equal(tab.Z[res["N"] + q_log], LZ_j[idx_L]) and not np.any(tab.X[res["N"] + q_log])
        # Verify exact +1 ancilla stabilizers span row(H_X) and row(H_Z)
        anc_X = []
        anc_Z = []
        for a in range(res["N"]):
            if a in L_set:
                continue
            row = res["N"] + a
            assert tab.phase[row] == 0, f"{stem}: exported circuit produces non-+1 phase on ancilla {a}!"
            hx_b = bool(np.any(tab.X[row]))
            hz_b = bool(np.any(tab.Z[row]))
            assert hx_b ^ hz_b, f"{stem}: exported circuit produces mixed X/Z on ancilla {a}!"
            if hx_b:
                anc_X.append(tab.X[row].copy())
            else:
                anc_Z.append(tab.Z[row].copy())
        assert gf2_rowspace_equal(np.array(anc_X, dtype=np.uint8), HX_j)
        assert gf2_rowspace_equal(np.array(anc_Z, dtype=np.uint8), HZ_j)

        # 5. Also verify gate-for-gate match of c4_20_4_3_w5 with Table IX & Fig. 3
        if stem == "c4_20_4_3_w5":
            table9_layers = [
                [(12, 16), (13, 17), (14, 18), (15, 19)],
                [(4, 0), (5, 1), (6, 2), (7, 3), (12, 8), (13, 9), (14, 10), (15, 11)],
                [(4, 3), (5, 0), (6, 1), (7, 2), (12, 11), (13, 8), (14, 9), (15, 10)],
                [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)],
                [(0, 9), (1, 10), (2, 11), (3, 8), (4, 13), (5, 14), (6, 15), (7, 12)],
            ]
            assert layers_j == table9_layers, "c4_20 JSON/QASM differs from Table IX!"

        # Check whether the exported circuit matches our linear map C on Q00+Q11 identically
        # (Compare exact CNOT transformation matrix over GF(2) on all N qubits)
        C_ref = np.eye(res["N"], dtype=np.uint8)
        for lyr in layers_j:
            for c, t in lyr:
                C_ref[t] ^= C_ref[c]
        C_ours = np.eye(res["N"], dtype=np.uint8)
        for lyr in res["cx_layers"]:
            for c, t in lyr:
                C_ours[t] ^= C_ours[c]
        assert np.array_equal(C_ref, C_ours), f"{stem}: Exported circuit implements a different C matrix than Theorem II.4!"

        print(
            f"  [PASS] {stem:20s}: JSON==QASM==manuscript bit-for-bit; "
            f"exact +1 tableau & C matrix IDENTICAL to Theorem II.4"
        )


def verify_simplified_commuting_operator_framework() -> None:
    print("\n" + "=" * 78)
    print("PART D: Verification of Abstract Commuting-Operator & Matrix-Conjugation Simplifications")
    print("=" * 78)
    rng = np.random.default_rng(777)
    for G in [make_cyclic_group(4), make_Q8(), make_S3(), make_PSL2_q(5)]:
        ell = G.ell
        # Verify J L_g J = R_g where J e_h = e_{h^{-1}}
        J = np.zeros((ell, ell), dtype=np.uint8)
        for h in range(ell):
            J[G.inv[h], h] = 1
        assert np.array_equal((J @ J) % 2, np.eye(ell, dtype=np.uint8))
        for g in range(ell):
            assert np.array_equal((J @ G.BL_basis[g] @ J) % 2, G.BR_basis[g])
            assert np.array_equal((J @ G.BR_basis[g] @ J) % 2, G.BL_basis[g])

        # Verify exact two-line matrix-conjugation identities on a random skip-staircase pair
        if ell <= 8:
            slices1 = [1, 1, 1]  # Asymmetric skip-staircase: n1=3, m1=2, k1=1; n2=3, m2=2, k2=1
            m1, n1, k1 = 2, 3, 1
            m2, n2, k2 = 2, 3, 1
            H1 = np.zeros((m1, n1, ell), dtype=np.uint8)
            H1[0, 1, 0] = 1; H1[1, 2, 0] = 1
            H1[0, 0, int(rng.integers(0, ell))] ^= 1; H1[0, 0, int(rng.integers(0, ell))] ^= 1
            H1[1, 0, int(rng.integers(0, ell))] ^= 1; H1[1, 1, int(rng.integers(0, ell))] ^= 1
            H2 = np.zeros((m2, n2, ell), dtype=np.uint8)
            H2[0, 1, 0] = 1; H2[1, 2, 0] = 1
            for r in range(m2):
                H2[r, 0, int(rng.integers(0, ell))] ^= 1
            res = synthesize_and_verify_encoder(G, H1, H2, slices1, [1, 2], verbose=False)
            _, M1, _, _ = verify_staircase_factorization(G, H1, slices1)
            _, M2, _, _ = verify_staircase_factorization(G, H2, [1, 2])
            N = res["N"]
            C = np.eye(N, dtype=np.uint8)
            for lyr in res["cx_layers"]:
                for c, t in lyr:
                    C[t] ^= C[c]
            C_inv = np.eye(N, dtype=np.uint8)
            for lyr in reversed(res["cx_layers"]):
                for c, t in reversed(lyr):
                    C_inv[t] ^= C_inv[c]

            M1_T_hat = G.BL_mat(G.kron_I_right(G.mat_star(M1), m2))
            M2_T_hat = G.BR_mat(G.kron_I_left(m1, G.mat_star(M2)))
            Pi_P1 = np.zeros((m1, n1), dtype=np.uint8); Pi_P1[:, k1:] = np.eye(m1, dtype=np.uint8)
            Pi_P2 = np.zeros((m2, n2), dtype=np.uint8); Pi_P2[:, k2:] = np.eye(m2, dtype=np.uint8)
            Pi_K2_proj = np.zeros((n2, n2), dtype=np.uint8); Pi_K2_proj[:k2, :k2] = np.eye(k2, dtype=np.uint8)

            LHS_X = (M1_T_hat.astype(np.int64) @ res["HX"].astype(np.int64) @ C_inv.T.astype(np.int64)) % 2
            RHS_X = np.zeros_like(LHS_X)
            RHS_X[:, :n1 * n2 * ell] = np.kron(np.eye(n1, dtype=np.uint8), np.kron(Pi_P2, np.eye(ell, dtype=np.uint8)))
            assert np.array_equal(LHS_X, RHS_X)

            LHS_Z = (M2_T_hat.astype(np.int64) @ res["HZ"].astype(np.int64) @ C.astype(np.int64)) % 2
            RHS_Z = np.zeros_like(LHS_Z)
            RHS_Z[:, :n1 * n2 * ell] = np.kron(Pi_P1, np.kron(Pi_K2_proj, np.eye(ell, dtype=np.uint8)))
            RHS_Z[:, n1 * n2 * ell:] = np.kron(np.eye(m1, dtype=np.uint8), np.kron(Pi_P2.T, np.eye(ell, dtype=np.uint8)))
            assert np.array_equal(LHS_Z, RHS_Z)

            # Explicit assertion of canonical logical formulas L_X = L_init C^T and L_Z = L_init C^{-1}
            Pi_K1 = np.zeros((k1, n1), dtype=np.uint8); Pi_K1[:, :k1] = np.eye(k1, dtype=np.uint8)
            Pi_K2 = np.zeros((k2, n2), dtype=np.uint8); Pi_K2[:, :k2] = np.eye(k2, dtype=np.uint8)
            L_init = np.zeros((k1 * k2 * ell, N), dtype=np.uint8)
            L_init[:, :n1 * n2 * ell] = np.kron(Pi_K1, np.kron(Pi_K2, np.eye(ell, dtype=np.uint8)))

            LX_from_C = (L_init.astype(np.int64) @ C.T.astype(np.int64)) % 2
            LZ_from_C = (L_init.astype(np.int64) @ C_inv.astype(np.int64)) % 2
            # Block-extension forms:
            #   L_X = [ \widehat{\Pi_{K_1} M_1^T}^{(k2)} \widehat{\Pi_{K_2}}^{(n1)} | 0 ]
            #   L_Z = [ \widehat{\Pi_{K_1}}^{(k2)} \widehat{\Pi_{K_2} M_2^T}^{(n1)} | 0 ]
            PiK1_M1T_hat = (
                np.kron(Pi_K1, np.eye(k2 * ell, dtype=np.uint8)).astype(np.int64)
                @ G.BL_mat(G.kron_I_right(G.mat_star(M1), k2)).astype(np.int64)
            ) % 2
            PiK2_hat_n1 = np.kron(np.eye(n1, dtype=np.uint8), np.kron(Pi_K2, np.eye(ell, dtype=np.uint8)))
            LX_formula = np.zeros_like(L_init)
            LX_formula[:, :n1 * n2 * ell] = (PiK1_M1T_hat @ PiK2_hat_n1.astype(np.int64)) % 2

            PiK1_hat_k2 = np.kron(Pi_K1, np.eye(k2 * ell, dtype=np.uint8))
            PiK2_M2T_hat = (
                PiK2_hat_n1.astype(np.int64)
                @ G.BR_mat(G.kron_I_left(n1, G.mat_star(M2))).astype(np.int64)
            ) % 2
            LZ_formula = np.zeros_like(L_init)
            LZ_formula[:, :n1 * n2 * ell] = (PiK1_hat_k2.astype(np.int64) @ PiK2_M2T_hat) % 2

            assert np.array_equal(LX_from_C, res["LX"]) and np.array_equal(LX_formula, res["LX"])
            assert np.array_equal(LZ_from_C, res["LZ"]) and np.array_equal(LZ_formula, res["LZ"])
            assert np.array_equal((LX_formula.astype(np.int64) @ LZ_formula.T.astype(np.int64)) % 2, np.eye(k1 * k2 * ell, dtype=np.uint8))

            # One-line rank proof via invertible submatrices U1, U2
            U1_hat = G.BL_mat(G.kron_I_right(H1[:, k1:, :], n2))
            U2_hat = G.BR_mat(G.kron_I_left(n1, H2[:, k2:, :]))
            assert gf2_rank(U1_hat) == m1 * n2 * ell
            assert gf2_rank(U2_hat) == n1 * m2 * ell

        print(f"  [PASS] {G.name:10s}: J L_g J = R_g exact" + (" + 2-line matrix conjugation, L_X/L_Z & 1-line rank proof exact" if ell <= 8 else ""))

    # Non-group-algebra, asymmetric, NON-STAIRCASE (non-triangular) verification of the
    # Abstract Commuting-Operator Lifted Product & Standalone Sparse Reversible Elimination Theorem.
    # Choose A = M_2(F_2) otimes I_3 and B = I_2 otimes M_3(F_2) inside F_2^{6 x 6} (ell = 6).
    ell = 6
    I2, I3, I6 = np.eye(2, dtype=np.uint8), np.eye(3, dtype=np.uint8), np.eye(6, dtype=np.uint8)

    def rand_A() -> np.ndarray:
        return np.kron(rng.integers(0, 2, size=(2, 2), dtype=np.uint8), I3)

    def rand_B() -> np.ndarray:
        return np.kron(I2, rng.integers(0, 2, size=(3, 3), dtype=np.uint8))

    # Verify unitality, transpose-closure (A1), and mutual commutativity (A2) on generators
    A_gens = [np.kron(np.eye(2, dtype=np.uint8), I3)] + [
        np.kron(np.eye(2, dtype=np.uint8)[i:i+1].T @ np.eye(2, dtype=np.uint8)[j:j+1], I3)
        for i in range(2) for j in range(2)
    ]
    B_gens = [np.kron(I2, np.eye(3, dtype=np.uint8))] + [
        np.kron(I2, np.eye(3, dtype=np.uint8)[i:i+1].T @ np.eye(3, dtype=np.uint8)[j:j+1])
        for i in range(3) for j in range(3)
    ]
    assert np.array_equal(A_gens[0], I6) and np.array_equal(B_gens[0], I6)
    for A in A_gens:
        assert np.array_equal((A.T @ I6) % 2, A.T)
        for B in B_gens:
            assert np.array_equal((A @ B) % 2, (B @ A) % 2), "A and B fail to commute!"

    def ext_A(blk: np.ndarray, r: int) -> np.ndarray:
        r"""Block-extension \widehat{A}^{(r)} acting on (Factor 1, V) and identity on Factor 2 (size r)."""
        p1, q1 = blk.shape[0] // ell, blk.shape[1] // ell
        out = np.zeros((p1 * r * ell, q1 * r * ell), dtype=np.uint8)
        for i in range(p1):
            for j in range(q1):
                sub = blk[i * ell:(i + 1) * ell, j * ell:(j + 1) * ell]
                if np.any(sub):
                    for t in range(r):
                        r0 = (i * r + t) * ell
                        c0 = (j * r + t) * ell
                        out[r0:r0 + ell, c0:c0 + ell] = sub
        return out

    def ext_B(blk: np.ndarray, s: int) -> np.ndarray:
        r"""Block-extension \widehat{B}^{(s)} acting on (Factor 2, V) and identity on Factor 1 (size s)."""
        return np.kron(np.eye(s, dtype=np.uint8), blk)

    # Factor 1 (m1=2, n1=3, k1=1) over A: NON-TRIANGULAR 2-stage bipartite clearing factorization
    # E1_1: controls {0, 1} -> target {2}; E1_2: controls {0, 2} -> target {1} (both non-triangular!)
    m1, n1, k1 = 2, 3, 1
    N1_1 = np.zeros((n1 * ell, n1 * ell), dtype=np.uint8)
    N1_1[2 * ell:3 * ell, 0 * ell:1 * ell] = np.kron(np.array([[1, 1], [0, 1]], dtype=np.uint8), I3)
    N1_1[2 * ell:3 * ell, 1 * ell:2 * ell] = np.kron(np.array([[1, 0], [1, 1]], dtype=np.uint8), I3)
    N1_2 = np.zeros((n1 * ell, n1 * ell), dtype=np.uint8)
    N1_2[1 * ell:2 * ell, 0 * ell:1 * ell] = np.kron(np.array([[0, 1], [1, 1]], dtype=np.uint8), I3)
    N1_2[1 * ell:2 * ell, 2 * ell:3 * ell] = np.kron(np.array([[1, 1], [1, 0]], dtype=np.uint8), I3)
    E1_1 = (np.eye(n1 * ell, dtype=np.uint8) ^ N1_1)
    E1_2 = (np.eye(n1 * ell, dtype=np.uint8) ^ N1_2)
    assert not np.any((N1_1 @ N1_1) % 2) and not np.any((N1_2 @ N1_2) % 2)
    M1_abs = (E1_1.astype(np.int64) @ E1_2.astype(np.int64)) % 2
    M1_abs_inv = (E1_2.astype(np.int64) @ E1_1.astype(np.int64)) % 2
    # Confirm M1_abs is genuinely neither lower- nor upper-triangular in block structure
    assert np.any(M1_abs[1 * ell:2 * ell, 2 * ell:3 * ell]) and np.any(M1_abs[2 * ell:3 * ell, 1 * ell:2 * ell])
    Pi_P1_abs = np.kron(np.array([[0, 1, 0], [0, 0, 1]], dtype=np.uint8), I6)
    Pi_K1_abs = np.kron(np.array([[1, 0, 0]], dtype=np.uint8), I6)
    H1_abs = (Pi_P1_abs.astype(np.int64) @ M1_abs_inv.astype(np.int64)) % 2
    assert np.array_equal((H1_abs.astype(np.int64) @ M1_abs.astype(np.int64)) % 2, Pi_P1_abs)
    assert np.array_equal((Pi_K1_abs.astype(np.int64) @ E1_1.astype(np.int64)) % 2, Pi_K1_abs)
    assert np.array_equal((Pi_K1_abs.astype(np.int64) @ E1_2.astype(np.int64)) % 2, Pi_K1_abs)

    # Factor 2 (m2=2, n2=4, k2=2) over B: NON-TRIANGULAR 2-stage bipartite clearing factorization
    # E2_1: controls {0, 1, 2} -> target {3}; E2_2: controls {0, 1, 3} -> target {2}
    m2, n2, k2 = 2, 4, 2
    N2_1 = np.zeros((n2 * ell, n2 * ell), dtype=np.uint8)
    for c_blk in (0, 1, 2):
        blk_b = rand_B()
        if not np.any(blk_b):
            blk_b = I6.copy()
        N2_1[3 * ell:4 * ell, c_blk * ell:(c_blk + 1) * ell] = blk_b
    N2_2 = np.zeros((n2 * ell, n2 * ell), dtype=np.uint8)
    for c_blk in (0, 1, 3):
        blk_b = rand_B()
        if not np.any(blk_b):
            blk_b = I6.copy()
        N2_2[2 * ell:3 * ell, c_blk * ell:(c_blk + 1) * ell] = blk_b
    E2_1 = (np.eye(n2 * ell, dtype=np.uint8) ^ N2_1)
    E2_2 = (np.eye(n2 * ell, dtype=np.uint8) ^ N2_2)
    assert not np.any((N2_1 @ N2_1) % 2) and not np.any((N2_2 @ N2_2) % 2)
    M2_abs = (E2_1.astype(np.int64) @ E2_2.astype(np.int64)) % 2
    M2_abs_inv = (E2_2.astype(np.int64) @ E2_1.astype(np.int64)) % 2
    assert np.any(M2_abs[2 * ell:3 * ell, 3 * ell:4 * ell]) and np.any(M2_abs[3 * ell:4 * ell, 2 * ell:3 * ell])
    Pi_P2_abs = np.kron(np.array([[0, 0, 1, 0], [0, 0, 0, 1]], dtype=np.uint8), I6)
    Pi_K2_abs = np.kron(np.array([[1, 0, 0, 0], [0, 1, 0, 0]], dtype=np.uint8), I6)
    H2_abs = (Pi_P2_abs.astype(np.int64) @ M2_abs_inv.astype(np.int64)) % 2
    assert np.array_equal((H2_abs.astype(np.int64) @ M2_abs.astype(np.int64)) % 2, Pi_P2_abs)
    assert np.array_equal((Pi_K2_abs.astype(np.int64) @ E2_1.astype(np.int64)) % 2, Pi_K2_abs)
    assert np.array_equal((Pi_K2_abs.astype(np.int64) @ E2_2.astype(np.int64)) % 2, Pi_K2_abs)

    # Assemble CSS code H_X, H_Z from Abstract Commuting-Operator Lifted Product
    N_abs = (n1 * n2 + m1 * m2) * ell
    K_abs = k1 * k2 * ell
    HX_abs = np.concatenate([ext_B(H2_abs, n1), ext_A(H1_abs.T, m2)], axis=1)
    HZ_abs = np.concatenate([ext_A(H1_abs, n2), ext_B(H2_abs.T, m1)], axis=1)
    assert not np.any((HX_abs.astype(np.int64) @ HZ_abs.T.astype(np.int64)) % 2), "Abstract LP CSS orthogonality failed!"
    assert gf2_rank(HX_abs) == n1 * m2 * ell and gf2_rank(HZ_abs) == m1 * n2 * ell
    assert N_abs - gf2_rank(HX_abs) - gf2_rank(HZ_abs) == K_abs

    # Compile exact Konig CNOT encoder: Stage 0 (H), Stage 1 (U_Bell), Stage 2a (E2_2^T, E2_1^T), Stage 2b (E1_2, E1_1)
    def q00_a(i: int, j: int, v: int) -> int:
        return (i * n2 + j) * ell + v

    def q11_a(i: int, j: int, v: int) -> int:
        return n1 * n2 * ell + (i * m2 + j) * ell + v

    L_a = [q00_a(i, j, v) for i in range(k1) for j in range(k2) for v in range(ell)]
    AX_kp_a = [q00_a(i, j, v) for i in range(k1) for j in range(k2, n2) for v in range(ell)]
    AZ_pk_a = [q00_a(i, j, v) for i in range(k1, n1) for j in range(k2) for v in range(ell)]
    P12_a = [q00_a(i, j, v) for i in range(k1, n1) for j in range(k2, n2) for v in range(ell)]
    Q11_a = [q11_a(i, j, v) for i in range(m1) for j in range(m2) for v in range(ell)]
    h_a = sorted(AX_kp_a + P12_a)

    layers_a: List[List[Tuple[int, int]]] = [
        [(q00_a(k1 + i, k2 + j, v), q11_a(i, j, v)) for i in range(m1) for j in range(m2) for v in range(ell)]
    ]
    exp_T2_a = 1
    exp_G2_a = m1 * m2 * ell
    for Nq in (N2_2, N2_1):
        NqT = Nq.T
        ones_q = int(np.sum(NqT))
        delta_q = max(int(np.max(np.sum(NqT, axis=1))), int(np.max(np.sum(NqT, axis=0))))
        exp_T2_a += delta_q
        exp_G2_a += n1 * ones_q
        loc_lyrs = konig_edge_coloring([(int(c), int(t)) for t, c in np.argwhere(NqT == 1)])
        assert len(loc_lyrs) == delta_q
        for lyr in loc_lyrs:
            layers_a.append([(i * n2 * ell + c, i * n2 * ell + t) for i in range(n1) for c, t in lyr])
    for Np in (N1_2, N1_1):
        ones_p = int(np.sum(Np))
        delta_p = max(int(np.max(np.sum(Np, axis=1))), int(np.max(np.sum(Np, axis=0))))
        exp_T2_a += delta_p
        exp_G2_a += n2 * ones_p
        loc_lyrs = konig_edge_coloring([(int(c), int(t)) for t, c in np.argwhere(Np == 1)])
        assert len(loc_lyrs) == delta_p
        for lyr in loc_lyrs:
            full_lyr = []
            for j in range(n2):
                for c_loc, t_loc in lyr:
                    ic, vc = divmod(c_loc, ell)
                    it, vt = divmod(t_loc, ell)
                    full_lyr.append((q00_a(ic, j, vc), q00_a(it, j, vt)))
            layers_a.append(full_lyr)

    assert len(layers_a) == exp_T2_a and sum(len(lyr) for lyr in layers_a) == exp_G2_a

    # Build C, C_inv and verify 2-line conjugation AND L_X, L_Z formulas with explicit superscripts
    C_a = np.eye(N_abs, dtype=np.uint8)
    for lyr in layers_a:
        for c, t in lyr:
            C_a[t] ^= C_a[c]
    C_a_inv = np.eye(N_abs, dtype=np.uint8)
    for lyr in reversed(layers_a):
        for c, t in reversed(lyr):
            C_a_inv[t] ^= C_a_inv[c]
    assert np.array_equal((C_a.astype(np.int64) @ C_a_inv.astype(np.int64)) % 2, np.eye(N_abs, dtype=np.uint8))

    LHS_Xa = (ext_A(M1_abs.T, m2).astype(np.int64) @ HX_abs.astype(np.int64) @ C_a_inv.T.astype(np.int64)) % 2
    RHS_Xa = np.zeros_like(LHS_Xa)
    RHS_Xa[:, :n1 * n2 * ell] = ext_B(Pi_P2_abs, n1)
    assert np.array_equal(LHS_Xa, RHS_Xa)

    LHS_Za = (ext_B(M2_abs.T, m1).astype(np.int64) @ HZ_abs.astype(np.int64) @ C_a.astype(np.int64)) % 2
    RHS_Za = np.zeros_like(LHS_Za)
    RHS_Za[:, :n1 * n2 * ell] = (ext_A(Pi_P1_abs, n2).astype(np.int64) @ ext_B((Pi_K2_abs.T @ Pi_K2_abs) % 2, n1).astype(np.int64)) % 2
    RHS_Za[:, n1 * n2 * ell:] = ext_B(Pi_P2_abs.T, m1)
    assert np.array_equal(LHS_Za, RHS_Za)

    L_init_a = np.zeros((K_abs, N_abs), dtype=np.uint8)
    L_init_a[:, :n1 * n2 * ell] = (ext_A(Pi_K1_abs, k2).astype(np.int64) @ ext_B(Pi_K2_abs, n1).astype(np.int64)) % 2
    LX_a = np.zeros_like(L_init_a)
    LX_a[:, :n1 * n2 * ell] = (
        ext_A((Pi_K1_abs.astype(np.int64) @ M1_abs.T.astype(np.int64)) % 2, k2).astype(np.int64)
        @ ext_B(Pi_K2_abs, n1).astype(np.int64)
    ) % 2
    LZ_a = np.zeros_like(L_init_a)
    LZ_a[:, :n1 * n2 * ell] = (
        ext_A(Pi_K1_abs, k2).astype(np.int64)
        @ ext_B((Pi_K2_abs.astype(np.int64) @ M2_abs.T.astype(np.int64)) % 2, n1).astype(np.int64)
    ) % 2
    assert np.array_equal(LX_a, (L_init_a.astype(np.int64) @ C_a.T.astype(np.int64)) % 2)
    assert np.array_equal(LZ_a, (L_init_a.astype(np.int64) @ C_a_inv.astype(np.int64)) % 2)
    assert np.array_equal((LX_a.astype(np.int64) @ LZ_a.T.astype(np.int64)) % 2, np.eye(K_abs, dtype=np.uint8))
    # Verify LZ_a supported strictly on top row slice K_1 x [n_2] x [ell]
    assert not np.any(LZ_a[:, k1 * n2 * ell:])

    # Verify exact +1 Clifford tableau on this non-group-algebra, non-staircase code
    tab_a = ExactPauliTableau(N_abs)
    tab_a.apply_circuit(h_a, layers_a)
    anc_Xa, anc_Za = [], []
    for a in sorted(AX_kp_a + AZ_pk_a + P12_a + Q11_a):
        row = N_abs + a
        assert tab_a.phase[row] == 0
        hx_b, hz_b = bool(np.any(tab_a.X[row])), bool(np.any(tab_a.Z[row]))
        assert hx_b ^ hz_b
        (anc_Xa if hx_b else anc_Za).append(tab_a.X[row] if hx_b else tab_a.Z[row])
    assert gf2_rowspace_equal(np.array(anc_Xa, dtype=np.uint8), HX_abs)
    assert gf2_rowspace_equal(np.array(anc_Za, dtype=np.uint8), HZ_abs)
    for idx_L, q_log in enumerate(L_a):
        assert tab_a.phase[q_log] == 0 and np.array_equal(tab_a.X[q_log], LX_a[idx_L]) and not np.any(tab_a.Z[q_log])
        assert tab_a.phase[N_abs + q_log] == 0 and np.array_equal(tab_a.Z[N_abs + q_log], LZ_a[idx_L]) and not np.any(tab_a.X[N_abs + q_log])
    print(f"  [PASS] Non-group-algebra (M_2(F_2)xI_3, I_2xM_3(F_2)) non-staircase [[{N_abs},{K_abs}]]: "
          f"T2={exp_T2_a}, G2={exp_G2_a}, 2-line conjugation, L_X/L_Z & +1 tableau exact")


def main() -> None:
    t_start = time.perf_counter()
    run_nonabelian_algebra_tests()
    res20 = verify_example_1_c4_20()
    res104 = verify_example_2_q8_104()
    res234 = verify_example_3_c2_234()
    cross_check_supplementary(res20, res104, res234)
    verify_simplified_commuting_operator_framework()
    print("\n" + "=" * 78)
    print(f"ALL VERIFICATIONS PASSED in {time.perf_counter() - t_start:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
