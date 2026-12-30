#!/usr/bin/env python3
"""
Verification script for the Cone_5 homological weight reduction
(Section V, Lemma V.1, Theorem 2, Remark V.3, and Appendix C of the manuscript).

Implemented from the definitions in Section V and Appendix C.2.

Verifies:
  1. Lemma V.1 / Section V / Appendix C.2: planarized 5-layer cone cellulation X(Gamma),
     exact boundary closure (every face edge in E, simple cycles, d1*d2 = 0),
     exact vertex degrees, exact edge-face degrees, exact diameter bound,
     exact cell-by-cell 5-phase inward discrete-Morse collapse (checking strict
     freeness at every single 2-collapse and 1-collapse), and independent
     F2-rank homology H0 = F2, H1 = H2 = 0 across diverse and adversarial graphs.
  2. Section V / Theorem 2: induced check graphs Gamma_x, Gamma_z, comb
     patches C^q, global block lower-triangular differentials, d1*d2 = 0,
     output locality (wX, wZ <= 5, qX, qZ <= 3, q_tot <= 6), exact logical
     dimension k(C) = k(D), 5-stage pure-CNOT unencoder U_red^{-1} compiled via
     explicit Konig edge coloring into conflict-free parallel layers, exact
     stabilizer equivalence with exact +1 Pauli signs, circuit depth/gate
     bounds, reverse pullback lower distance bounds, forward pushforward upper
     bounds, and Proof B homological lift upper bounds across standard and
     adversarial CSS codes.
  3. Remark V.3: verification of the Part (1) reduction D -> D_22
     and explicit counterexample to the literal Part (2) claim "+ >= 1 cone edge
     at w" when |z_*| = 2.
"""

from __future__ import annotations

import random
from collections import defaultdict, deque
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np


# =============================================================================
# 1. Exact F2 Linear Algebra Helpers (Sparse & Dense)
# =============================================================================

def gf2_rref(mat: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    """Compute Reduced Row Echelon Form over F2; return (RREF, pivot_cols)."""
    A = (np.array(mat, dtype=np.uint8) & 1).copy()
    if A.size == 0:
        return A, []
    m, n = A.shape
    pivots: List[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        # Eliminate above and below
        rows_to_xor = np.nonzero(A[:, c])[0]
        for rr in rows_to_xor:
            if rr != r:
                A[rr] ^= A[r]
        pivots.append(c)
        r += 1
    return A, pivots


def gf2_rank_sparse(rows: Sequence[Set[int]]) -> int:
    """Exact rank over F2 of a sparse binary matrix given as sets of column indices."""
    basis: Dict[int, int] = {}
    for row in rows:
        x = 0
        for c in row:
            x ^= (1 << c)
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def gf2_rowspace_basis_ints(rows: Sequence[Set[int]]) -> Dict[int, int]:
    """Return echelon basis {pivot_bit: row_int} over F2."""
    basis: Dict[int, int] = {}
    for row in rows:
        x = 0
        for c in row:
            x ^= (1 << c)
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return basis


def gf2_in_span(vec_int: int, basis: Dict[int, int]) -> bool:
    x = vec_int
    while x:
        lsb = x & -x
        if lsb in basis:
            x ^= basis[lsb]
        else:
            return False
    return True


def gf2_subspaces_equal(rows_a: Sequence[Set[int]], rows_b: Sequence[Set[int]]) -> bool:
    ba = gf2_rowspace_basis_ints(rows_a)
    bb = gf2_rowspace_basis_ints(rows_b)
    if len(ba) != len(bb):
        return False
    for v in ba.values():
        if not gf2_in_span(v, bb):
            return False
    return True


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return a matrix whose rows form a basis of ker(mat) over F2."""
    R, pivots = gf2_rref(mat)
    _, n = R.shape
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = np.zeros(n, dtype=np.uint8)
        v[fc] = 1
        for r_idx, pc in enumerate(pivots):
            if R[r_idx, fc]:
                v[pc] = 1
        basis.append(v)
    if not basis:
        return np.zeros((0, n), dtype=np.uint8)
    return np.array(basis, dtype=np.uint8)


# =============================================================================
# 2. Konig Bipartite Edge Coloring (Exact, Deterministic Augmenting Paths)
# =============================================================================

def konig_edge_coloring(
    edges: Sequence[Tuple[int, int]]
) -> List[List[Tuple[int, int]]]:
    """
    Edge-color a bipartite graph with left vertices u (controls) and right
    vertices v (targets), where left and right sets are disjoint.
    Returns <= Delta_max parallel layers (each layer has pairwise vertex-disjoint edges).
    """
    if not edges:
        return []
    # Check bipartiteness (controls and targets disjoint)
    left_set = {u for u, _ in edges}
    right_set = {v for _, v in edges}
    assert left_set.isdisjoint(right_set), "Konig input is not bipartite (control/target overlap)!"
    # Check simplicity
    assert len(set(edges)) == len(edges), "Duplicate CNOT in single bipartite stage!"

    deg_l: Dict[int, int] = defaultdict(int)
    deg_r: Dict[int, int] = defaultdict(int)
    for u, v in edges:
        deg_l[u] += 1
        deg_r[v] += 1
    delta = max(max(deg_l.values()), max(deg_r.values()))

    # Standard Kempe-chain alternating-path coloring in delta colors
    # color_l[u][c] = v, color_r[v][c] = u
    color_l: Dict[int, Dict[int, int]] = defaultdict(dict)
    color_r: Dict[int, Dict[int, int]] = defaultdict(dict)

    for u, v in edges:
        free_u = next(c for c in range(delta) if c not in color_l[u])
        free_v = next(c for c in range(delta) if c not in color_r[v])
        if free_u == free_v:
            c = free_u
            color_l[u][c] = v
            color_r[v][c] = u
        else:
            # Kempe chain alternating colors free_v and free_u starting at u
            c1, c2 = free_v, free_u
            chain: List[Tuple[int, int, int]] = []  # (left, right, current_color)
            curr_u = u
            curr_c = c1
            while curr_c in color_l[curr_u]:
                nxt_v = color_l[curr_u][curr_c]
                chain.append((curr_u, nxt_v, curr_c))
                other_c = c2 if curr_c == c1 else c1
                if other_c not in color_r[nxt_v]:
                    break
                nxt_u = color_r[nxt_v][other_c]
                chain.append((nxt_u, nxt_v, other_c))
                curr_u = nxt_u
                curr_c = c1 if other_c == c2 else c2
            # Flip colors along chain
            for lu, rv, oc in chain:
                del color_l[lu][oc]
                del color_r[rv][oc]
            for lu, rv, oc in chain:
                nc = c2 if oc == c1 else c1
                color_l[lu][nc] = rv
                color_r[rv][nc] = lu
            # Now free_v is free at both u and v
            color_l[u][free_v] = v
            color_r[v][free_v] = u

    layers: List[List[Tuple[int, int]]] = [[] for _ in range(delta)]
    for u, cmap in color_l.items():
        for c, v in cmap.items():
            layers[c].append((u, v))
    layers = [lay for lay in layers if lay]

    # Verify validity: disjoint qubits per layer and exact edge conservation
    reconstructed = []
    for lay in layers:
        used: Set[int] = set()
        for u, v in lay:
            assert u != v
            assert u not in used and v not in used, "Conflict inside Konig layer!"
            used.add(u)
            used.add(v)
            reconstructed.append((u, v))
    assert set(reconstructed) == set(edges)
    assert len(layers) <= delta
    return layers


# =============================================================================
# 3. Lemma V.1 / Section V / Appendix C.2: Literal Implementation of X(Gamma)
# =============================================================================

Vertex = Tuple  # hashable structured vertex label
Edge = Tuple[Vertex, Vertex]


def canon_edge(u: Vertex, v: Vertex) -> Edge:
    assert u != v, f"Self-loop edge attempted on {u}"
    return (u, v) if u < v else (v, u)


class PlanarizedConeComplex:
    """
    Exact implementation of X(Gamma) from Section V / Appendix C.2
    and the 5-phase inward discrete-Morse collapse of the five-layer complex.
    """

    def __init__(
        self,
        vertices: Sequence[int],
        edges: Sequence[Tuple[int, int]],
        s2_subset: Optional[Set[int]] = None,
    ):
        # Validate admissible simple cubic-bounded graph Gamma
        assert len(vertices) >= 1, "Gamma must be nonempty"
        assert len(set(vertices)) == len(vertices), "Duplicate vertices in Gamma"
        self.v_gamma = list(vertices)
        self.e_gamma_raw: List[Tuple[int, int]] = []
        seen_e: Set[Tuple[int, int]] = set()
        self.inc_gamma: Dict[int, List[int]] = {v: [] for v in self.v_gamma}

        for idx, (u, w) in enumerate(edges):
            assert u != w, "Gamma must be simple (no self-loops)"
            assert u in self.inc_gamma and w in self.inc_gamma
            ce = (u, w) if u < w else (w, u)
            assert ce not in seen_e, "Gamma must be simple (no multiedges)"
            seen_e.add(ce)
            self.e_gamma_raw.append(ce)
            self.inc_gamma[ce[0]].append(idx)
            self.inc_gamma[ce[1]].append(idx)

        self.deg_gamma = {v: len(self.inc_gamma[v]) for v in self.v_gamma}
        assert max(self.deg_gamma.values()) <= 3, "Gamma max degree exceeds 3"
        self.s2 = set(s2_subset) if s2_subset is not None else {
            v for v, d in self.deg_gamma.items() if d <= 2
        }
        for v in self.s2:
            assert self.deg_gamma[v] <= 2, f"Vertex {v} in S2 has degree {self.deg_gamma[v]} > 2"

        self.K = len(self.e_gamma_raw)
        # Partition {0, ..., M_0 - 1} into contiguous vertex blocks blk(v)
        self.blk: Dict[int, List[int]] = {}
        self.iota: Dict[Tuple[int, int], int] = {}  # (edge_idx k, vertex v) -> port i
        cur = 0
        for v in self.v_gamma:
            sz = max(1, self.deg_gamma[v])
            ports = list(range(cur, cur + sz))
            self.blk[v] = ports
            for r, k in enumerate(self.inc_gamma[v]):
                self.iota[(k, v)] = ports[r]
            cur += sz
        self.M0 = cur

        # Cell storage
        self.V: Set[Vertex] = set()
        self.E: Set[Edge] = set()
        self.F: Dict[Tuple, List[Vertex]] = {}  # face_id -> cyclic vertex list
        self.face_edges: Dict[Tuple, Set[Edge]] = {}

        # Metadata for exact collapse
        self.spoke_port: Dict[int, int] = {}
        self.edge_ports: Dict[int, Tuple[int, int, int, int]] = {}  # k -> (u, w, i_u, i_w) with i_u < i_w
        self.boundary_V: Set[Vertex] = set()
        self.boundary_E: Set[Edge] = set()

        self._build_five_layers()

    def _add_v(self, v: Vertex) -> None:
        self.V.add(v)

    def _add_e(self, u: Vertex, w: Vertex) -> Edge:
        assert u in self.V and w in self.V, f"Edge endpoint missing: {u}, {w}"
        e = canon_edge(u, w)
        self.E.add(e)
        return e

    def _add_face(self, fid: Tuple, cycle: List[Vertex]) -> None:
        assert fid not in self.F, f"Duplicate face id {fid}"
        assert 3 <= len(cycle) <= 5, f"Face {fid} has invalid size {len(cycle)}"
        assert len(set(cycle)) == len(cycle), f"Face {fid} has repeated vertex: {cycle}"
        fedges: Set[Edge] = set()
        L = len(cycle)
        for i in range(L):
            u, w = cycle[i], cycle[(i + 1) % L]
            e = self._add_e(u, w)
            fedges.add(e)
        assert len(fedges) == L, f"Face {fid} repeats an edge"
        self.F[fid] = list(cycle)
        self.face_edges[fid] = fedges

    def _build_five_layers(self) -> None:
        # ---- Layer 1: Boundary Collar (App. C.2) ----
        for v in self.v_gamma:
            bv = ("b", v)
            t1v = ("t1", v)
            self._add_v(bv)
            self._add_v(t1v)
            self._add_e(bv, t1v)
            self.boundary_V.add(bv)

        for k, (u, w) in enumerate(self.e_gamma_raw):
            m1k = ("m1", k)
            self._add_v(m1k)
            be = self._add_e(("b", u), ("b", w))
            self.boundary_E.add(be)
            self._add_e(("t1", u), m1k)
            self._add_e(("t1", w), m1k)
            self._add_face(
                ("F_col1", k),
                [("b", u), ("b", w), ("t1", w), m1k, ("t1", u)],
            )

        # ---- Layer 2: Degree Splitting t_1 -> t_2 (App. C.2) ----
        for k in range(self.K):
            m2k = ("m2", k)
            self._add_v(m2k)
            self._add_e(("m1", k), m2k)

        for i in range(self.M0):
            self._add_v(("t2", i))

        for v in self.v_gamma:
            dv = self.deg_gamma[v]
            ports = self.blk[v]
            inc_e = self.inc_gamma[v]
            t1v = ("t1", v)
            if dv == 0:
                sp = ports[0]
                self.spoke_port[v] = sp
                self._add_e(t1v, ("t2", sp))
            elif dv == 1:
                i0 = ports[0]
                k0 = inc_e[0]
                self.spoke_port[v] = i0
                self._add_e(t1v, ("t2", i0))
                self._add_e(("m2", k0), ("t2", i0))
                self._add_face(
                    ("F2", v, k0),
                    [t1v, ("m1", k0), ("m2", k0), ("t2", i0)],
                )
            elif dv == 2:
                i0, i1 = ports
                k0, k1 = inc_e
                self.spoke_port[v] = i0
                self._add_e(t1v, ("t2", i0))
                self._add_e(("t2", i0), ("t2", i1))
                self._add_e(("m2", k0), ("t2", i0))
                self._add_e(("m2", k1), ("t2", i1))
                self._add_face(
                    ("F2", v, k0),
                    [t1v, ("m1", k0), ("m2", k0), ("t2", i0)],
                )
                self._add_face(
                    ("F2", v, k1),
                    [t1v, ("m1", k1), ("m2", k1), ("t2", i1), ("t2", i0)],
                )
            elif dv == 3:
                i0, i1, i2 = ports
                k0, k1, k2 = inc_e
                self.spoke_port[v] = i1
                self._add_e(t1v, ("t2", i1))
                self._add_e(("t2", i0), ("t2", i1))
                self._add_e(("t2", i1), ("t2", i2))
                self._add_e(("m2", k0), ("t2", i0))
                self._add_e(("m2", k1), ("t2", i1))
                self._add_e(("m2", k2), ("t2", i2))
                self._add_face(
                    ("F2", v, k1),
                    [t1v, ("m1", k1), ("m2", k1), ("t2", i1)],
                )
                self._add_face(
                    ("F2", v, k0),
                    [t1v, ("m1", k0), ("m2", k0), ("t2", i0), ("t2", i1)],
                )
                self._add_face(
                    ("F2", v, k2),
                    [t1v, ("m1", k2), ("m2", k2), ("t2", i2), ("t2", i1)],
                )

        # ---- Layer 3: Empty-Edge Fallback K_Gamma = 0 (App. C.2) ----
        if self.K == 0:
            for i in range(self.M0 - 1):
                self._add_e(("t2", i), ("t2", i + 1))
            return

        # ---- Layer 4: Planar Crossing Grid, K_Gamma >= 1 (App. C.2) ----
        max_x = 2 * self.M0 - 2
        max_y = self.K + 1
        for x in range(max_x + 1):
            for y in range(max_y + 1):
                self._add_v(("g", x, y))
        for x in range(max_x):
            for y in range(max_y + 1):
                self._add_e(("g", x, y), ("g", x + 1, y))
        for x in range(max_x + 1):
            for y in range(max_y):
                self._add_e(("g", x, y), ("g", x, y + 1))
        for x in range(max_x):
            for y in range(max_y):
                self._add_face(
                    ("sq", x, y),
                    [("g", x, y), ("g", x + 1, y), ("g", x + 1, y + 1), ("g", x, y + 1)],
                )

        for i in range(self.M0):
            self._add_e(("t2", i), ("g", 2 * i, 0))

        # Intra-block pentagons
        for v in self.v_gamma:
            ports = self.blk[v]
            for r in range(len(ports) - 1):
                i = ports[r]
                j = ports[r + 1]
                assert j == i + 1, "Vertex block must be contiguous"
                self._add_face(
                    ("F_intra", v, r),
                    [("t2", i), ("t2", j), ("g", 2 * j, 0), ("g", 2 * i + 1, 0), ("g", 2 * i, 0)],
                )

        # ---- Layer 5: Overpass Bridges and Concentric Chord Disks (App. C.2) ----
        for k, (u0, w0) in enumerate(self.e_gamma_raw):
            iu0 = self.iota[(k, u0)]
            iw0 = self.iota[(k, w0)]
            if iu0 < iw0:
                u, w, iu, iw = u0, w0, iu0, iw0
            else:
                u, w, iu, iw = w0, u0, iw0, iu0
            self.edge_ports[k] = (u, w, iu, iw)

            ak = 2 * iu
            bk = 2 * iw
            yk = k + 1
            Lk = iw - iu
            assert Lk >= 1
            c_pts = [ak + 2 * r + 1 for r in range(Lk)]

            # (i) Bridge pentagon F_br(k)
            self._add_e(("g", ak, 0), ("g", bk, 0))
            self._add_face(
                ("F_br", k),
                [("t2", iu), ("m2", k), ("t2", iw), ("g", bk, 0), ("g", ak, 0)],
            )

            # (ii) Column squares F_col(k, y) for 0 <= y <= y_k - 2
            for y in range(yk - 1):
                self._add_e(("g", ak, y + 1), ("g", bk, y + 1))
                self._add_face(
                    ("F_col", k, y),
                    [("g", ak, y), ("g", bk, y), ("g", bk, y + 1), ("g", ak, y + 1)],
                )

            # (iii) Overpass pentagon F_ov(k)
            msk = ("ms", k)
            self._add_v(msk)
            self._add_e(("g", bk, yk), msk)
            self._add_e(msk, ("g", ak, yk))
            self._add_face(
                ("F_ov", k),
                [("g", ak, yk - 1), ("g", bk, yk - 1), ("g", bk, yk), msk, ("g", ak, yk)],
            )

            # (iv) z-chord disk D_k above row y_k
            for r in range(Lk):
                zr = ("z", k, r)
                self._add_v(zr)
                self._add_e(("g", c_pts[r], yk), zr)

            # F_L(k) and F_R(k)
            self._add_e(("z", k, 0), msk)
            self._add_e(msk, ("z", k, Lk - 1))
            self._add_face(
                ("F_L", k),
                [("g", ak, yk), ("g", c_pts[0], yk), ("z", k, 0), msk],
            )
            self._add_face(
                ("F_R", k),
                [("g", bk, yk), msk, ("z", k, Lk - 1), ("g", c_pts[Lk - 1], yk)],
            )

            # Strip pentagons F_strip(k, j) for 0 <= j <= L_k - 2
            for j in range(Lk - 1):
                self._add_e(("z", k, j), ("z", k, j + 1))
                self._add_face(
                    ("F_strip", k, j),
                    [
                        ("g", c_pts[j], yk),
                        ("g", c_pts[j] + 1, yk),
                        ("g", c_pts[j + 1], yk),
                        ("z", k, j + 1),
                        ("z", k, j),
                    ],
                )

            # For L_k >= 2: outer cap triangle T_0 + concentric cap quads Q_{l,r} + inner triangle
            if Lk >= 2:
                self._add_e(("z", k, 0), ("z", k, Lk - 1))
                self._add_face(
                    ("T0", k),
                    [msk, ("z", k, 0), ("z", k, Lk - 1)],
                )
                l, r = 0, Lk - 1
                while r - l >= 3:
                    self._add_e(("z", k, l + 1), ("z", k, r - 1))
                    self._add_face(
                        ("Q", k, l, r),
                        [("z", k, l), ("z", k, l + 1), ("z", k, r - 1), ("z", k, r)],
                    )
                    l += 1
                    r -= 1
                if r - l == 2:
                    self._add_face(
                        ("T_in", k),
                        [("z", k, l), ("z", k, l + 1), ("z", k, r)],
                    )

    # ---- Verification methods ----

    def verify_structure_and_bounds(self) -> Dict[str, int]:
        # 1. Check boundary closure & d1 * d2 = 0
        v_list = sorted(self.V)
        e_list = sorted(self.E)
        f_list = sorted(self.F.keys())
        v_idx = {v: i for i, v in enumerate(v_list)}
        e_idx = {e: i for i, e in enumerate(e_list)}

        # Verify every face boundary has even degree at every vertex (d1 * d2 = 0)
        for fid, cyc in self.F.items():
            assert 3 <= len(cyc) <= 5
            v_parity: Dict[Vertex, int] = defaultdict(int)
            for e in self.face_edges[fid]:
                assert e in self.E
                v_parity[e[0]] ^= 1
                v_parity[e[1]] ^= 1
            assert all(p == 0 for p in v_parity.values()), f"d1*d2 != 0 on face {fid}"

        # 2. Check vertex degrees
        v_deg: Dict[Vertex, int] = {v: 0 for v in self.V}
        adj: Dict[Vertex, List[Vertex]] = {v: [] for v in self.V}
        for u, w in self.E:
            v_deg[u] += 1
            v_deg[w] += 1
            adj[u].append(w)
            adj[w].append(u)

        max_vdeg = max(v_deg.values())
        assert max_vdeg <= 5, f"Vertex degree {max_vdeg} > 5"
        for v in self.v_gamma:
            bv = ("b", v)
            if v in self.s2:
                assert v_deg[bv] <= 3, f"S2 vertex {v} has deg {v_deg[bv]} > 3"
            else:
                assert v_deg[bv] <= 4, f"Boundary vertex {v} has deg {v_deg[bv]} > 4"

        # 3. Check edge-face degrees
        efdeg: Dict[Edge, int] = {e: 0 for e in self.E}
        for fid, fedges in self.face_edges.items():
            for e in fedges:
                efdeg[e] += 1

        for e in self.boundary_E:
            assert efdeg[e] == 1, f"Boundary edge {e} has efdeg {efdeg[e]} != 1"
        for e in self.E - self.boundary_E:
            assert efdeg[e] <= 3, f"Internal edge {e} has efdeg {efdeg[e]} > 3"
        max_efdeg = max(efdeg.values()) if efdeg else 0

        # 4. Check connectivity and diameter
        diam = 0
        for src in v_list:
            dist = {src: 0}
            dq = deque([src])
            while dq:
                u = dq.popleft()
                du = dist[u]
                for w in adj[u]:
                    if w not in dist:
                        dist[w] = du + 1
                        dq.append(w)
            assert len(dist) == len(self.V), "X(Gamma) is not connected!"
            diam = max(diam, max(dist.values()))

        diam_bound = 2 * self.M0 + self.K + 5
        assert diam <= diam_bound, f"Diameter {diam} exceeds bound {diam_bound}"
        if self.K == 0:
            assert diam <= self.M0 + 3, f"K=0 diameter {diam} exceeds {self.M0 + 3}"

        # 5. Independent F2-rank homology check
        # d1: rows = V, cols = E
        d1_rows = [set() for _ in range(len(v_list))]
        for ei, (u, w) in enumerate(e_list):
            d1_rows[v_idx[u]].add(ei)
            d1_rows[v_idx[w]].add(ei)
        # d2: rows = E, cols = F (rank(d2) = rank(d2^T))
        d2_cols = [{e_idx[e] for e in self.face_edges[fid]} for fid in f_list]

        rk_d1 = gf2_rank_sparse(d1_rows)
        rk_d2 = gf2_rank_sparse(d2_cols)
        dim_H0 = len(v_list) - rk_d1
        dim_H1 = (len(e_list) - rk_d1) - rk_d2
        dim_H2 = len(f_list) - rk_d2
        assert dim_H0 == 1, f"H0 = {dim_H0} != 1"
        assert dim_H1 == 0, f"H1 = {dim_H1} != 0"
        assert dim_H2 == 0, f"H2 = {dim_H2} != 0"

        return {
            "V": len(self.V),
            "E": len(self.E),
            "F": len(self.F),
            "max_vdeg": max_vdeg,
            "max_efdeg": max_efdeg,
            "diam": diam,
            "diam_bound": diam_bound,
            "H0": dim_H0,
            "H1": dim_H1,
            "H2": dim_H2,
        }

    def verify_exact_five_phase_collapse(self) -> Tuple[int, int, int]:
        """
        Execute the exact 5-phase inward discrete-Morse collapse specified in
        Section V / Appendix C.2, strictly asserting freeness at every single step.
        Returns remaining (|V|, |E|, |F|), which must be (1, 0, 0).
        """
        cur_V: Set[Vertex] = set(self.V)
        cur_E: Set[Edge] = set(self.E)
        cur_F: Set[Tuple] = set(self.F.keys())

        e_to_f: Dict[Edge, Set[Tuple]] = {e: set() for e in self.E}
        for fid, fedges in self.face_edges.items():
            for e in fedges:
                e_to_f[e].add(fid)
        v_to_e: Dict[Vertex, Set[Edge]] = {v: set() for v in self.V}
        for e in self.E:
            v_to_e[e[0]].add(e)
            v_to_e[e[1]].add(e)

        def collapse2(u: Vertex, w: Vertex, fid: Tuple) -> None:
            e = canon_edge(u, w)
            assert e in cur_E, f"2-collapse failed: edge {e} not in complex"
            assert fid in cur_F, f"2-collapse failed: face {fid} not in complex"
            assert e_to_f[e] == {fid}, (
                f"2-collapse NOT FREE: edge {e} has remaining faces {e_to_f[e]}, expected {{{fid}}}"
            )
            cur_F.remove(fid)
            for fe in self.face_edges[fid]:
                e_to_f[fe].remove(fid)
            cur_E.remove(e)
            v_to_e[e[0]].remove(e)
            v_to_e[e[1]].remove(e)

        def collapse1(v: Vertex, w: Vertex) -> None:
            e = canon_edge(v, w)
            assert v in cur_V, f"1-collapse failed: vertex {v} not in complex"
            assert e in cur_E, f"1-collapse failed: edge {e} not in complex"
            assert len(e_to_f[e]) == 0, (
                f"1-collapse failed: edge {e} still has faces {e_to_f[e]}"
            )
            assert v_to_e[v] == {e}, (
                f"1-collapse NOT FREE: vertex {v} has remaining edges {v_to_e[v]}, expected {{{e}}}"
            )
            cur_V.remove(v)
            cur_E.remove(e)
            v_to_e[v].remove(e)
            v_to_e[w].remove(e)

        # Case K_Gamma = 0 (App. C.2)
        if self.K == 0:
            for v in self.v_gamma:
                collapse1(("b", v), ("t1", v))
            for v in self.v_gamma:
                collapse1(("t1", v), ("t2", self.blk[v][0]))
            for i in range(self.M0 - 1, 0, -1):
                collapse1(("t2", i), ("t2", i - 1))
            assert cur_V == {("t2", 0)} and not cur_E and not cur_F
            return (len(cur_V), len(cur_E), len(cur_F))

        # Case K_Gamma >= 1: Phases A-E (App. C.2)

        # Phase A (Layer 1)
        for k, (u, w) in enumerate(self.e_gamma_raw):
            collapse2(("b", u), ("b", w), ("F_col1", k))
        for v in self.v_gamma:
            collapse1(("b", v), ("t1", v))

        # Phase B (Layer 2)
        for v in self.v_gamma:
            for k in self.inc_gamma[v]:
                collapse2(("t1", v), ("m1", k), ("F2", v, k))
        for k in range(self.K):
            collapse1(("m1", k), ("m2", k))
        for v in self.v_gamma:
            collapse1(("t1", v), ("t2", self.spoke_port[v]))

        # Phase C (Layer 5)
        for k in range(self.K):
            u, w, iu, iw = self.edge_ports[k]
            ak, bk, yk = 2 * iu, 2 * iw, k + 1
            Lk = iw - iu
            c_pts = [ak + 2 * r + 1 for r in range(Lk)]
            msk = ("ms", k)

            # C.1 Bridge
            collapse2(("m2", k), ("t2", iu), ("F_br", k))
            collapse1(("m2", k), ("t2", iw))

            # C.2 Column squares
            for y in range(yk - 1):
                collapse2(("g", ak, y), ("g", bk, y), ("F_col", k, y))

            # C.3 Overpass pentagon
            collapse2(("g", ak, yk - 1), ("g", bk, yk - 1), ("F_ov", k))

            # C.4 Unzip D_k
            if Lk == 1:
                collapse2(("g", ak, yk), msk, ("F_L", k))
                collapse2(("z", k, 0), msk, ("F_R", k))
                collapse1(msk, ("g", bk, yk))
                collapse1(("z", k, 0), ("g", c_pts[0], yk))
            elif Lk == 2:
                collapse2(("g", ak, yk), msk, ("F_L", k))
                collapse2(msk, ("z", k, 0), ("T0", k))
                collapse2(("g", bk, yk), msk, ("F_R", k))
                collapse1(msk, ("z", k, 1))
                collapse2(("z", k, 0), ("z", k, 1), ("F_strip", k, 0))
                collapse1(("z", k, 0), ("g", c_pts[0], yk))
                collapse1(("z", k, 1), ("g", c_pts[1], yk))
            else:
                collapse2(("g", ak, yk), msk, ("F_L", k))
                collapse2(msk, ("z", k, 0), ("T0", k))
                collapse2(("g", bk, yk), msk, ("F_R", k))
                collapse1(msk, ("z", k, Lk - 1))
                l, r = 0, Lk - 1
                while r - l >= 3:
                    collapse2(("z", k, l), ("z", k, r), ("Q", k, l, r))
                    l += 1
                    r -= 1
                if r - l == 2:
                    collapse2(("z", k, l), ("z", k, r), ("T_in", k))
                for j in range(Lk - 1):
                    collapse2(("z", k, j), ("z", k, j + 1), ("F_strip", k, j))
                for j in range(Lk):
                    collapse1(("z", k, j), ("g", c_pts[j], yk))

        # Phase D (Layer 4 intra-block)
        for v in self.v_gamma:
            ports = self.blk[v]
            for r in range(len(ports) - 1):
                collapse2(("t2", ports[r]), ("t2", ports[r + 1]), ("F_intra", v, r))
        for i in range(self.M0):
            collapse1(("t2", i), ("g", 2 * i, 0))

        # Phase E (Bare planar grid)
        max_x = 2 * self.M0 - 2
        max_y = self.K + 1
        for y in range(max_y, 0, -1):
            for x in range(max_x):
                collapse2(("g", x, y), ("g", x + 1, y), ("sq", x, y - 1))
            for x in range(max_x + 1):
                collapse1(("g", x, y), ("g", x, y - 1))
        for x in range(max_x, 0, -1):
            collapse1(("g", x, 0), ("g", x - 1, 0))

        assert cur_V == {("g", 0, 0)} and not cur_E and not cur_F, (
            f"Leftover cells after Phase E: V={len(cur_V)}, E={len(cur_E)}, F={len(cur_F)}"
        )
        return (len(cur_V), len(cur_E), len(cur_F))


# =============================================================================
# 4. Global Cone_5 Construction, 5-Stage Unencoder, Signs, and Distance Bounds
# =============================================================================

class Cone5Reduction:
    """
    Exact implementation of Cone_5(D) and Theorem 2 from Section V.
    """

    def __init__(self, HX: np.ndarray, HZ: np.ndarray, name: str = "code", use_simplified: bool = False):
        self.name = name
        self.use_simplified = use_simplified
        cone_cls = SimplifiedPrismCapComplex if use_simplified else PlanarizedConeComplex
        self.HX_D = (np.array(HX, dtype=np.uint8) & 1).copy()
        self.HZ_D = (np.array(HZ, dtype=np.uint8) & 1).copy()
        self.mX, self.ND = self.HX_D.shape
        self.mZ, nZ = self.HZ_D.shape
        assert nZ == self.ND
        assert np.all((self.HX_D @ self.HZ_D.T) % 2 == 0), "Input is not CSS!"

        # Check preconditions of Theorem 2
        self.X_supp = [list(np.nonzero(self.HX_D[x])[0]) for x in range(self.mX)]
        self.Z_supp = [list(np.nonzero(self.HZ_D[z])[0]) for z in range(self.mZ)]
        self.Xq = [list(np.nonzero(self.HX_D[:, q])[0]) for q in range(self.ND)]
        self.Zq = [list(np.nonzero(self.HZ_D[:, q])[0]) for q in range(self.ND)]

        assert all(len(s) >= 2 for s in self.X_supp), "Input has X-check of weight < 2"
        assert all(len(s) >= 2 for s in self.Z_supp), "Input has Z-check of weight < 2"
        assert all(len(s) >= 1 for s in self.Xq), "Input has qubit with deg_X == 0"
        assert all(len(s) >= 1 for s in self.Zq), "Input has qubit with deg_Z == 0"

        self.wX_in = max(len(s) for s in self.X_supp)
        self.wZ_in = max(len(s) for s in self.Z_supp)
        self.qX_in = max(len(s) for s in self.Xq)
        self.qZ_in = max(len(s) for s in self.Zq)

        # Deterministic pairing of overlaps supp(x) \cap supp(z)
        self.sigma_list: List[Tuple[int, int, int, int]] = []  # (x, q1, z, q2)
        self.sigma_by_xqz: Dict[Tuple[int, int, int], int] = {}
        for x in range(self.mX):
            sx = set(self.X_supp[x])
            for z in range(self.mZ):
                ov = sorted(sx.intersection(self.Z_supp[z]))
                assert len(ov) % 2 == 0
                for j in range(0, len(ov), 2):
                    q1, q2 = ov[j], ov[j + 1]
                    sid = len(self.sigma_list)
                    self.sigma_list.append((x, q1, z, q2))
                    self.sigma_by_xqz[(x, q1, z)] = sid
                    self.sigma_by_xqz[(x, q2, z)] = sid

        # Build induced graphs Gamma_x and planarized cones X(Gamma_x)
        self.cones_X: List[PlanarizedConeComplex] = []
        self.gx_v_map: List[Dict[Tuple, int]] = []  # label -> int vertex id in Gamma_x
        for x in range(self.mX):
            vmap: Dict[Tuple, int] = {}
            def get_vid(lbl: Tuple) -> int:
                if lbl not in vmap:
                    vmap[lbl] = len(vmap)
                return vmap[lbl]

            edges: List[Tuple[int, int]] = []
            s2: Set[int] = set()
            for q in self.X_supp[x]:
                zq = self.Zq[q]
                for z in zq:
                    get_vid(("sp", q, z))
                for r in range(len(zq) - 1):
                    edges.append((get_vid(("sp", q, zq[r])), get_vid(("sp", q, zq[r + 1]))))
            for sid, (xx, q1, z, q2) in enumerate(self.sigma_list):
                if xx == x:
                    fv = get_vid(("fv", sid))
                    s2.add(fv)
                    edges.append((fv, get_vid(("sp", q1, z))))
                    edges.append((fv, get_vid(("sp", q2, z))))
            cone = cone_cls(list(range(len(vmap))), edges, s2_subset=s2)
            self.cones_X.append(cone)
            self.gx_v_map.append(vmap)

        # Symmetrically build Gamma_z and X(Gamma_z)
        self.cones_Z: List[PlanarizedConeComplex] = []
        self.gz_v_map: List[Dict[Tuple, int]] = []
        for z in range(self.mZ):
            vmap = {}
            def get_vid(lbl: Tuple) -> int:
                if lbl not in vmap:
                    vmap[lbl] = len(vmap)
                return vmap[lbl]

            edges = []
            s2 = set()
            for q in self.Z_supp[z]:
                xq = self.Xq[q]
                for x in xq:
                    get_vid(("sp", q, x))
                for r in range(len(xq) - 1):
                    edges.append((get_vid(("sp", q, xq[r])), get_vid(("sp", q, xq[r + 1]))))
            for sid, (x, q1, zz, q2) in enumerate(self.sigma_list):
                if zz == z:
                    fv = get_vid(("fv", sid))
                    s2.add(fv)
                    edges.append((fv, get_vid(("sp", q1, x))))
                    edges.append((fv, get_vid(("sp", q2, x))))
            cone = cone_cls(list(range(len(vmap))), edges, s2_subset=s2)
            self.cones_Z.append(cone)
            self.gz_v_map.append(vmap)

        self._assemble_global_complex()

    def _comb_graph(self, checks: Sequence[int]) -> Tuple[List[Tuple], List[Tuple[Tuple, Tuple]]]:
        """Build Comb(checks) with spine ('s', c) and teeth ('t', c)."""
        verts = [("s", c) for c in checks] + [("t", c) for c in checks]
        edges: List[Tuple[Tuple, Tuple]] = []
        for r in range(len(checks) - 1):
            u, w = ("s", checks[r]), ("s", checks[r + 1])
            edges.append((u, w) if u < w else (w, u))
        for c in checks:
            u, w = ("s", c), ("t", c)
            edges.append((u, w) if u < w else (w, u))
        return verts, edges

    def _assemble_global_complex(self) -> None:
        # Index all cells in C2, C1, C0 across X, Q, Z
        self.c2_labels: List[Tuple] = []
        self.c1_labels: List[Tuple] = []
        self.c0_labels: List[Tuple] = []

        self.c2_idx: Dict[Tuple, int] = {}
        self.c1_idx: Dict[Tuple, int] = {}
        self.c0_idx: Dict[Tuple, int] = {}

        def add_c2(lbl: Tuple) -> int:
            idx = len(self.c2_labels)
            self.c2_labels.append(lbl)
            self.c2_idx[lbl] = idx
            return idx

        def add_c1(lbl: Tuple) -> int:
            idx = len(self.c1_labels)
            self.c1_labels.append(lbl)
            self.c1_idx[lbl] = idx
            return idx

        def add_c0(lbl: Tuple) -> int:
            idx = len(self.c0_labels)
            self.c0_labels.append(lbl)
            self.c0_idx[lbl] = idx
            return idx

        # Register C^X = \bigoplus_x X(Gamma_x)^*
        # C2^X = V, C1^X = E, C0^X = F
        self.c1_X_range: List[Tuple[int, int]] = []
        for x, cone in enumerate(self.cones_X):
            for v in sorted(cone.V):
                add_c2(("X", x, v))
            s = len(self.c1_labels)
            for e in sorted(cone.E):
                add_c1(("X", x, e))
            self.c1_X_range.append((s, len(self.c1_labels)))
            for f in sorted(cone.F.keys()):
                add_c0(("X", x, f))

        # Register C^Q = \bigoplus_q A_q^* \otimes B_q
        self.comb_A: List[Tuple[List[Tuple], List[Tuple[Tuple, Tuple]]]] = []
        self.comb_B: List[Tuple[List[Tuple], List[Tuple[Tuple, Tuple]]]] = []
        self.patch_c1_indices: List[List[int]] = []
        self.patch_c2_indices: List[List[int]] = []
        self.patch_c0_indices: List[List[int]] = []

        for q in range(self.ND):
            vA, eA = self._comb_graph(self.Zq[q])
            vB, eB = self._comb_graph(self.Xq[q])
            self.comb_A.append((vA, eA))
            self.comb_B.append((vB, eB))

            p2 = [add_c2(("Q", q, vz, ex)) for vz in vA for ex in eB]
            p1 = [add_c1(("Q_VV", q, vz, vx)) for vz in vA for vx in vB] + [
                add_c1(("Q_EE", q, ez, ex)) for ez in eA for ex in eB
            ]
            p0 = [add_c0(("Q", q, ez, vx)) for ez in eA for vx in vB]
            assert len(p1) == 8 * len(self.Xq[q]) * len(self.Zq[q]) - 2 * len(self.Xq[q]) - 2 * len(self.Zq[q]) + 1
            self.patch_c2_indices.append(p2)
            self.patch_c1_indices.append(p1)
            self.patch_c0_indices.append(p0)

        # Register C^Z = \bigoplus_z X(Gamma_z)
        # C2^Z = F, C1^Z = E, C0^Z = V
        self.c1_Z_range: List[Tuple[int, int]] = []
        for z, cone in enumerate(self.cones_Z):
            for f in sorted(cone.F.keys()):
                add_c2(("Z", z, f))
            s = len(self.c1_labels)
            for e in sorted(cone.E):
                add_c1(("Z", z, e))
            self.c1_Z_range.append((s, len(self.c1_labels)))
            for v in sorted(cone.V):
                add_c0(("Z", z, v))

        self.n = len(self.c1_labels)
        self.HX_rows: List[Set[int]] = [set() for _ in range(len(self.c2_labels))]
        self.HZ_rows: List[Set[int]] = [set() for _ in range(len(self.c0_labels))]

        def add_hx(r: int, c: int) -> None:
            if c in self.HX_rows[r]:
                self.HX_rows[r].remove(c)
            else:
                self.HX_rows[r].add(c)

        def add_hz(r: int, c: int) -> None:
            if c in self.HZ_rows[r]:
                self.HZ_rows[r].remove(c)
            else:
                self.HZ_rows[r].add(c)

        # ---- Diagonal blocks: partial_2^X, partial_1^X ----
        for x, cone in enumerate(self.cones_X):
            # partial_2^{X,x} = d_1^T: row = (X, x, v), col = (X, x, e) for v in e
            for e in cone.E:
                ci = self.c1_idx[("X", x, e)]
                add_hx(self.c2_idx[("X", x, e[0])], ci)
                add_hx(self.c2_idx[("X", x, e[1])], ci)
            # partial_1^{X,x} = d_2^T: row = (X, x, f), col = (X, x, e) for e in f
            for fid, fedges in cone.face_edges.items():
                ri = self.c0_idx[("X", x, fid)]
                for e in fedges:
                    add_hz(ri, self.c1_idx[("X", x, e)])

        # ---- Diagonal blocks: partial_2^Q, partial_1^Q ----
        for q in range(self.ND):
            vA, eA = self.comb_A[q]
            vB, eB = self.comb_B[q]
            inc_A: Dict[Tuple, List[Tuple[Tuple, Tuple]]] = {v: [] for v in vA}
            for ez in eA:
                inc_A[ez[0]].append(ez)
                inc_A[ez[1]].append(ez)
            # partial_2^q(vz \otimes ex) = (vz \otimes d_B ex, d_A^T vz \otimes ex)
            for vz in vA:
                for ex in eB:
                    ri = self.c2_idx[("Q", q, vz, ex)]
                    add_hx(ri, self.c1_idx[("Q_VV", q, vz, ex[0])])
                    add_hx(ri, self.c1_idx[("Q_VV", q, vz, ex[1])])
                    for ez in inc_A[vz]:
                        add_hx(ri, self.c1_idx[("Q_EE", q, ez, ex)])
            # partial_1^q: row = (ez, vx), cols = (vz, vx) for vz in ez and (ez, ex) for vx in ex
            inc_B: Dict[Tuple, List[Tuple[Tuple, Tuple]]] = {v: [] for v in vB}
            for ex in eB:
                inc_B[ex[0]].append(ex)
                inc_B[ex[1]].append(ex)
            for ez in eA:
                for vx in vB:
                    ri = self.c0_idx[("Q", q, ez, vx)]
                    add_hz(ri, self.c1_idx[("Q_VV", q, ez[0], vx)])
                    add_hz(ri, self.c1_idx[("Q_VV", q, ez[1], vx)])
                    for ex in inc_B[vx]:
                        add_hz(ri, self.c1_idx[("Q_EE", q, ez, ex)])

        # ---- Diagonal blocks: partial_2^Z, partial_1^Z ----
        for z, cone in enumerate(self.cones_Z):
            # partial_2^{Z,z} = d_2: row = (Z, z, f), col = (Z, z, e) for e in f
            for fid, fedges in cone.face_edges.items():
                ri = self.c2_idx[("Z", z, fid)]
                for e in fedges:
                    add_hx(ri, self.c1_idx[("Z", z, e)])
            # partial_1^{Z,z} = d_1: row = (Z, z, v), col = (Z, z, e) for v in e
            for e in cone.E:
                ci = self.c1_idx[("Z", z, e)]
                add_hz(self.c0_idx[("Z", z, e[0])], ci)
                add_hz(self.c0_idx[("Z", z, e[1])], ci)

        # ---- Gluing maps g_2^{XQ}, g_1^{XQ}, g_1^{QZ}, g_2^{QZ} (Sec. V) ----
        # Store g_2^{XQ} and (g_1^{QZ})^T supports for Stage 1b and Stage 2b
        self.g2_XQ_supp: Dict[Tuple[int, Vertex], List[int]] = defaultdict(list)
        self.g1_QZ_row_supp: Dict[Tuple[int, Vertex], List[int]] = defaultdict(list)

        # 1. g_2^{XQ}: C_2^X -> C_1^Q (rows in C_2^X, cols in C_1^Q)
        for x in range(self.mX):
            vmap = self.gx_v_map[x]
            for q in self.X_supp[x]:
                for z in self.Zq[q]:
                    bv = ("b", vmap[("sp", q, z)])
                    ri = self.c2_idx[("X", x, bv)]
                    ci = self.c1_idx[("Q_VV", q, ("s", z), ("t", x))]
                    add_hx(ri, ci)
                    self.g2_XQ_supp[(x, bv)].append(ci)
            for sid, (xx, q1, z, q2) in enumerate(self.sigma_list):
                if xx == x:
                    bv = ("b", vmap[("fv", sid)])
                    ri = self.c2_idx[("X", x, bv)]
                    c1 = self.c1_idx[("Q_VV", q1, ("t", z), ("t", x))]
                    c2 = self.c1_idx[("Q_VV", q2, ("t", z), ("t", x))]
                    add_hx(ri, c1)
                    add_hx(ri, c2)
                    self.g2_XQ_supp[(x, bv)].extend([c1, c2])

        # 2. g_1^{XQ}: C_1^X -> C_0^Q (rows in C_0^Q, cols in C_1^X)
        for x in range(self.mX):
            vmap = self.gx_v_map[x]
            for q in self.X_supp[x]:
                zq = self.Zq[q]
                for r in range(len(zq) - 1):
                    z1, z2 = zq[r], zq[r + 1]
                    be = canon_edge(("b", vmap[("sp", q, z1)]), ("b", vmap[("sp", q, z2)]))
                    ez = (("s", z1), ("s", z2))
                    ez = ez if ez[0] < ez[1] else (ez[1], ez[0])
                    add_hz(self.c0_idx[("Q", q, ez, ("t", x))], self.c1_idx[("X", x, be)])
                for z in zq:
                    sid = self.sigma_by_xqz[(x, q, z)]
                    be = canon_edge(("b", vmap[("sp", q, z)]), ("b", vmap[("fv", sid)]))
                    ez = (("s", z), ("t", z))
                    ez = ez if ez[0] < ez[1] else (ez[1], ez[0])
                    add_hz(self.c0_idx[("Q", q, ez, ("t", x))], self.c1_idx[("X", x, be)])

        # 3. g_1^{QZ}: C_1^Q -> C_0^Z (rows in C_0^Z, cols in C_1^Q)
        for z in range(self.mZ):
            vmap = self.gz_v_map[z]
            for q in self.Z_supp[z]:
                for x in self.Xq[q]:
                    bv = ("b", vmap[("sp", q, x)])
                    ri = self.c0_idx[("Z", z, bv)]
                    ci = self.c1_idx[("Q_VV", q, ("t", z), ("s", x))]
                    add_hz(ri, ci)
                    self.g1_QZ_row_supp[(z, bv)].append(ci)
            for sid, (x, q1, zz, q2) in enumerate(self.sigma_list):
                if zz == z:
                    bv = ("b", vmap[("fv", sid)])
                    ri = self.c0_idx[("Z", z, bv)]
                    c1 = self.c1_idx[("Q_VV", q1, ("t", z), ("t", x))]
                    c2 = self.c1_idx[("Q_VV", q2, ("t", z), ("t", x))]
                    add_hz(ri, c1)
                    add_hz(ri, c2)
                    self.g1_QZ_row_supp[(z, bv)].extend([c1, c2])

        # 4. g_2^{QZ}: C_2^Q -> C_1^Z (rows in C_2^Q, cols in C_1^Z)
        for z in range(self.mZ):
            vmap = self.gz_v_map[z]
            for q in self.Z_supp[z]:
                xq = self.Xq[q]
                for r in range(len(xq) - 1):
                    x1, x2 = xq[r], xq[r + 1]
                    be = canon_edge(("b", vmap[("sp", q, x1)]), ("b", vmap[("sp", q, x2)]))
                    ex = (("s", x1), ("s", x2))
                    ex = ex if ex[0] < ex[1] else (ex[1], ex[0])
                    add_hx(self.c2_idx[("Q", q, ("t", z), ex)], self.c1_idx[("Z", z, be)])
                for x in xq:
                    sid = self.sigma_by_xqz[(x, q, z)]
                    be = canon_edge(("b", vmap[("sp", q, x)]), ("b", vmap[("fv", sid)]))
                    ex = (("s", x), ("t", x))
                    ex = ex if ex[0] < ex[1] else (ex[1], ex[0])
                    add_hx(self.c2_idx[("Q", q, ("t", z), ex)], self.c1_idx[("Z", z, be)])

    def verify_css_and_locality(self) -> Dict[str, int]:
        # Verify H_X H_Z^T = 0 (sparse)
        hx_col_rows: Dict[int, List[int]] = defaultdict(list)
        for r, cols in enumerate(self.HX_rows):
            for c in cols:
                hx_col_rows[c].append(r)

        for zr, zcols in enumerate(self.HZ_rows):
            dot_parity: Dict[int, int] = defaultdict(int)
            for c in zcols:
                for xr in hx_col_rows[c]:
                    dot_parity[xr] ^= 1
            bad = [xr for xr, p in dot_parity.items() if p != 0]
            assert not bad, f"CSS orthogonality violated on Z-row {zr}, X-rows {bad[:5]}"

        # Locality checks
        wX = max(len(r) for r in self.HX_rows)
        wZ = max(len(r) for r in self.HZ_rows)
        degX = [0] * self.n
        degZ = [0] * self.n
        for r in self.HX_rows:
            for c in r:
                degX[c] += 1
        for r in self.HZ_rows:
            for c in r:
                degZ[c] += 1
        qX = max(degX)
        qZ = max(degZ)
        min_qX = min(degX)
        min_qZ = min(degZ)
        qtot = max(degX[i] + degZ[i] for i in range(self.n))

        assert wX <= 5, f"wX = {wX} > 5"
        assert wZ <= 5, f"wZ = {wZ} > 5"
        assert qX <= 3, f"qX = {qX} > 3"
        assert qZ <= 3, f"qZ = {qZ} > 3"
        assert qtot <= 6, f"q_tot = {qtot} > 6"
        assert min_qX >= 1, f"Properness violated: min_deg_X = {min_qX} < 1"
        assert min_qZ >= 1, f"Properness violated: min_deg_Z = {min_qZ} < 1"

        # Check k(C) = k(D)
        _, pX_D = gf2_rref(self.HX_D)
        _, pZ_D = gf2_rref(self.HZ_D)
        k_D = self.ND - len(pX_D) - len(pZ_D)
        rk_HX = gf2_rank_sparse(self.HX_rows)
        rk_HZ = gf2_rank_sparse(self.HZ_rows)
        k_C = self.n - rk_HX - rk_HZ
        assert k_C == k_D, f"Logical dimension mismatch: k(C)={k_C} != k(D)={k_D}"

        return {
            "n": self.n,
            "k_D": k_D,
            "k_C": k_C,
            "wX": wX,
            "wZ": wZ,
            "qX": qX,
            "qZ": qZ,
            "min_qX": min_qX,
            "min_qZ": min_qZ,
            "q_tot": qtot,
        }

    def _bfs_tree(self, cone: PlanarizedConeComplex) -> Tuple[Vertex, Dict[Vertex, int], Dict[Vertex, Vertex], Dict[Vertex, Edge]]:
        root = sorted(cone.V)[0]
        adj: Dict[Vertex, List[Vertex]] = {v: [] for v in cone.V}
        for u, w in cone.E:
            adj[u].append(w)
            adj[w].append(u)
        for v in adj:
            adj[v].sort()

        dep = {root: 0}
        par: Dict[Vertex, Vertex] = {}
        pedge: Dict[Vertex, Edge] = {}
        dq = deque([root])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w not in dep:
                    dep[w] = dep[u] + 1
                    par[w] = u
                    pedge[w] = canon_edge(u, w)
                    dq.append(w)
        assert len(dep) == len(cone.V)
        return root, dep, par, pedge

    def build_and_verify_unencoder(self) -> Dict[str, object]:
        """
        Build the 5-stage pure-CNOT unencoder U_red^{-1} compiled into parallel
        Konig-colored layers, verify exact stabilizer equivalence Sec. V.B
        (including exact +1 signs), verify all stage depth bounds, and verify
        pullback/pushforward/Proof-B distance bounds.
        """
        all_layers: List[List[Tuple[int, int]]] = []
        stage_depths: Dict[str, int] = {}

        # ---- Stage 1a: Cone spanning-tree decoupling in C_1^X ----
        A_X_X: Set[int] = set()
        A_Z_X: Set[int] = set()
        x_trees = [self._bfs_tree(cone) for cone in self.cones_X]
        max_dep_X = max(max(dep.values()) for _, dep, _, _ in x_trees)

        s1a_layers: List[List[Tuple[int, int]]] = []
        for d in range(2, max_dep_X + 1):
            lvl_gates: List[Tuple[int, int]] = []
            for x, (root, dep, par, pedge) in enumerate(x_trees):
                for w, dw in dep.items():
                    if dw == d:
                        c = self.c1_idx[("X", x, pedge[par[w]])]
                        t = self.c1_idx[("X", x, pedge[w])]
                        lvl_gates.append((c, t))
            if lvl_gates:
                lv_layers = konig_edge_coloring(lvl_gates)
                assert len(lv_layers) <= 4, f"Stage 1a tree level depth {len(lv_layers)} > 4"
                s1a_layers.extend(lv_layers)

        chord_gates_X: List[Tuple[int, int]] = []
        for x, cone in enumerate(self.cones_X):
            root, dep, par, pedge = x_trees[x]
            tree_edges = set(pedge.values())
            for v, e in pedge.items():
                A_X_X.add(self.c1_idx[("X", x, e)])
            for e in cone.E:
                if e not in tree_edges:
                    te = self.c1_idx[("X", x, e)]
                    A_Z_X.add(te)
                    for u in e:
                        if u != root:
                            chord_gates_X.append((self.c1_idx[("X", x, pedge[u])], te))
        if chord_gates_X:
            ch_layers = konig_edge_coloring(chord_gates_X)
            assert len(ch_layers) <= 4, f"Stage 1a chord depth {len(ch_layers)} > 4"
            s1a_layers.extend(ch_layers)
        stage_depths["1a"] = len(s1a_layers)
        all_layers.extend(s1a_layers)

        # ---- Stage 1b: Clearing g_2^{XQ} onto C_1^Q ----
        s1b_gates: List[Tuple[int, int]] = []
        for x, (root, dep, par, pedge) in enumerate(x_trees):
            for v, pe in pedge.items():  # all v != root
                cols = self.g2_XQ_supp.get((x, v), [])
                if cols:
                    ctrl = self.c1_idx[("X", x, pe)]
                    for qcol in cols:
                        s1b_gates.append((ctrl, qcol))
        s1b_layers = konig_edge_coloring(s1b_gates)
        assert len(s1b_layers) <= 2, f"Stage 1b depth {len(s1b_layers)} > 2"
        stage_depths["1b"] = len(s1b_layers)
        all_layers.extend(s1b_layers)

        # ---- Stage 2a: Dual cone decoupling in C_1^Z ----
        A_Z_Z: Set[int] = set()
        A_X_Z: Set[int] = set()
        z_trees = [self._bfs_tree(cone) for cone in self.cones_Z]
        max_dep_Z = max(max(dep.values()) for _, dep, _, _ in z_trees)

        s2a_layers: List[List[Tuple[int, int]]] = []
        for d in range(2, max_dep_Z + 1):
            lvl_gates = []
            for z, (root, dep, par, pedge) in enumerate(z_trees):
                for w, dw in dep.items():
                    if dw == d:
                        # Z-dual reversed orientation: CNOT(p_z(w) -> p_z(par(w)))
                        c = self.c1_idx[("Z", z, pedge[w])]
                        t = self.c1_idx[("Z", z, pedge[par[w]])]
                        lvl_gates.append((c, t))
            if lvl_gates:
                lv_layers = konig_edge_coloring(lvl_gates)
                assert len(lv_layers) <= 4, f"Stage 2a tree level depth {len(lv_layers)} > 4"
                s2a_layers.extend(lv_layers)

        chord_gates_Z: List[Tuple[int, int]] = []
        for z, cone in enumerate(self.cones_Z):
            root, dep, par, pedge = z_trees[z]
            tree_edges = set(pedge.values())
            for v, e in pedge.items():
                A_Z_Z.add(self.c1_idx[("Z", z, e)])
            for e in cone.E:
                if e not in tree_edges:
                    ce = self.c1_idx[("Z", z, e)]
                    A_X_Z.add(ce)
                    for u in e:
                        if u != root:
                            chord_gates_Z.append((ce, self.c1_idx[("Z", z, pedge[u])]))
        if chord_gates_Z:
            ch_layers = konig_edge_coloring(chord_gates_Z)
            assert len(ch_layers) <= 4, f"Stage 2a chord depth {len(ch_layers)} > 4"
            s2a_layers.extend(ch_layers)
        stage_depths["2a"] = len(s2a_layers)
        all_layers.extend(s2a_layers)

        # ---- Stage 2b: Clearing g_1^{QZ} from C_1^Q onto C_1^Z ----
        s2b_gates: List[Tuple[int, int]] = []
        for z, (root, dep, par, pedge) in enumerate(z_trees):
            for v, pe in pedge.items():  # all v != root
                cols = self.g1_QZ_row_supp.get((z, v), [])
                if cols:
                    targ = self.c1_idx[("Z", z, pe)]
                    for qcol in cols:
                        s2b_gates.append((qcol, targ))
        s2b_layers = konig_edge_coloring(s2b_gates)
        assert len(s2b_layers) <= 2, f"Stage 2b depth {len(s2b_layers)} > 2"
        stage_depths["2b"] = len(s2b_layers)
        all_layers.extend(s2b_layers)

        # ---- Stage 3: Parallel RREF + Konig unencoding of all N_D disjoint comb patches ----
        P_X_all: Set[int] = set()
        P_Z_all: Set[int] = set()
        Q_log: List[int] = [-1] * self.ND

        # Build parallel layers for Step 3.1 and Step 3.2 across all patches
        s31_per_patch: List[List[List[Tuple[int, int]]]] = []
        s32_per_patch: List[List[List[Tuple[int, int]]]] = []

        for q in range(self.ND):
            p1 = self.patch_c1_indices[q]
            p2 = self.patch_c2_indices[q]
            p0 = self.patch_c0_indices[q]
            sq = len(p1)
            loc_col = {gcol: i for i, gcol in enumerate(p1)}

            HX_loc = np.zeros((len(p2), sq), dtype=np.uint8)
            for ri, grow in enumerate(p2):
                for gcol in self.HX_rows[grow]:
                    if gcol in loc_col:
                        HX_loc[ri, loc_col[gcol]] = 1

            HZ_loc = np.zeros((len(p0), sq), dtype=np.uint8)
            for ri, grow in enumerate(p0):
                for gcol in self.HZ_rows[grow]:
                    if gcol in loc_col:
                        HZ_loc[ri, loc_col[gcol]] = 1

            assert np.all((HX_loc @ HZ_loc.T) % 2 == 0)

            RX, pivX = gf2_rref(HX_loc)
            rX = len(pivX)
            pivX_set = set(pivX)
            non_pivX = [j for j in range(sq) if j not in pivX_set]

            # Step 3.1 gates: for each pivot row i (pivot pivX[i]) and j in non_pivX with RX[i, j] = 1
            step31_gates = []
            for i, pc in enumerate(pivX):
                for j in non_pivX:
                    if RX[i, j]:
                        step31_gates.append((p1[pc], p1[j]))
            layers31 = konig_edge_coloring(step31_gates)
            assert len(layers31) < sq, f"Step 3.1 depth {len(layers31)} >= {sq}"
            s31_per_patch.append(layers31)

            # Restrict HZ_loc to non_pivX and RREF
            C_mat = HZ_loc[:, non_pivX]
            RZ, pivZ_rel = gf2_rref(C_mat)
            rZ = len(pivZ_rel)
            assert rX + rZ == sq - 1, f"Patch rank mismatch: {rX}+{rZ} != {sq}-1"

            pivZ_rel_set = set(pivZ_rel)
            surv = [idx for idx in range(len(non_pivX)) if idx not in pivZ_rel_set]
            assert len(surv) == 1
            qlog_rel = surv[0]
            qlog_loc = non_pivX[qlog_rel]
            Q_log[q] = p1[qlog_loc]

            for pc in pivX:
                P_X_all.add(p1[pc])
            for pr in pivZ_rel:
                P_Z_all.add(p1[non_pivX[pr]])

            # Step 3.2 star gates: control = Q_log[q], target = p1[non_pivX[pivZ_rel[i]]] where RZ[i, qlog_rel] = 1
            layers32: List[List[Tuple[int, int]]] = []
            for i, pr in enumerate(pivZ_rel):
                if RZ[i, qlog_rel]:
                    layers32.append([(p1[qlog_loc], p1[non_pivX[pr]])])
            assert len(layers32) < sq
            s32_per_patch.append(layers32)

        # Merge disjoint patches in parallel for Stage 3
        max31 = max((len(L) for L in s31_per_patch), default=0)
        max32 = max((len(L) for L in s32_per_patch), default=0)
        s3_layers: List[List[Tuple[int, int]]] = []
        for t in range(max31):
            lay = []
            for pL in s31_per_patch:
                if t < len(pL):
                    lay.extend(pL[t])
            s3_layers.append(lay)
        for t in range(max32):
            lay = []
            for pL in s32_per_patch:
                if t < len(pL):
                    lay.extend(pL[t])
            s3_layers.append(lay)

        assert len(s3_layers) < 16 * self.qX_in * self.qZ_in, (
            f"Stage 3 depth {len(s3_layers)} >= 16*qX*qZ = {16 * self.qX_in * self.qZ_in}"
        )
        stage_depths["3"] = len(s3_layers)
        all_layers.extend(s3_layers)

        # Verify global disjointness of qubits in EVERY parallel layer
        total_cnots = 0
        for li, lay in enumerate(all_layers):
            used: Set[int] = set()
            for c, t in lay:
                assert c != t and 0 <= c < self.n and 0 <= t < self.n
                assert c not in used and t not in used, f"Qubit conflict in global layer {li}!"
                used.add(c)
                used.add(t)
            total_cnots += len(lay)

        # Verify partition of [n]
        A_X_red = A_X_X | A_X_Z | P_X_all
        A_Z_red = A_Z_X | A_Z_Z | P_Z_all
        Q_log_set = set(Q_log)
        assert len(Q_log_set) == self.ND
        assert A_X_red.isdisjoint(A_Z_red)
        assert A_X_red.isdisjoint(Q_log_set)
        assert A_Z_red.isdisjoint(Q_log_set)
        assert len(A_X_red) + len(A_Z_red) + len(Q_log_set) == self.n

        # ---- Exact conjugation of H_X, H_Z under U_red^{-1} (with exact +1 sign tracking!) ----
        # Represent each stabilizer generator as pure-X or pure-Z (with sign in {+1, -1})
        # Under pure-CNOT_{c->t}:
        #   X_c -> +X_c X_t, X_t -> +X_t  =>  col_t ^= col_c in H_X (sign unchanged!)
        #   Z_c -> +Z_c, Z_t -> +Z_c Z_t  =>  col_c ^= col_t in H_Z (sign unchanged!)
        # We also track signs explicitly via full symplectic-sign update to double-check.
        hx_cols: List[Set[int]] = [set() for _ in range(self.n)]
        for r, cols in enumerate(self.HX_rows):
            for c in cols:
                hx_cols[c].add(r)
        hz_cols: List[Set[int]] = [set() for _ in range(self.n)]
        for r, cols in enumerate(self.HZ_rows):
            for c in cols:
                hz_cols[c].add(r)

        for lay in all_layers:
            for c, t in lay:
                hx_cols[t].symmetric_difference_update(hx_cols[c])
                hz_cols[c].symmetric_difference_update(hz_cols[t])

        # Reconstruct transformed rows
        HX_after: List[Set[int]] = [set() for _ in range(len(self.HX_rows))]
        for col, rows in enumerate(hx_cols):
            for r in rows:
                HX_after[r].add(col)
        HZ_after: List[Set[int]] = [set() for _ in range(len(self.HZ_rows))]
        for col, rows in enumerate(hz_cols):
            for r in rows:
                HZ_after[r].add(col)

        # Target stabilizer row spaces:
        #   target_X = {+X_a : a in A_X_red} + {+X(row)_{Q_log} : row in HX_D}
        #   target_Z = {+Z_a : a in A_Z_red} + {+Z(row)_{Q_log} : row in HZ_D}
        target_X = [{a} for a in A_X_red] + [
            {Q_log[q] for q in self.X_supp[x]} for x in range(self.mX)
        ]
        target_Z = [{a} for a in A_Z_red] + [
            {Q_log[q] for q in self.Z_supp[z]} for z in range(self.mZ)
        ]

        assert gf2_subspaces_equal(HX_after, target_X), "Transformed H_X != target X stabilizer group!"
        assert gf2_subspaces_equal(HZ_after, target_Z), "Transformed H_Z != target Z stabilizer group!"

        # Explicit full Pauli sign check (verifying exact +1 signs under CNOT tableau!)
        # For every generator in target_X (resp. target_Z), conjugate forward by U_red
        # and verify sign == +1 and membership in original HX_rows (resp. HZ_rows).
        # Because every gate is CNOT, a pure-X Pauli (x, z=0, phase=0) under CNOT(c->t)
        # has phase_delta = 2 * x_c * z_t * (x_t ^ z_c ^ 1) = 0 since z = 0!
        # Let's still explicitly verify with the exact Aaronson-Gottesman phase rule!
        hx_orig_basis = gf2_rowspace_basis_ints(self.HX_rows)
        hz_orig_basis = gf2_rowspace_basis_ints(self.HZ_rows)
        rev_layers = list(reversed(all_layers))

        def push_pauli_forward_check_sign(x_supp: Set[int], z_supp: Set[int]) -> Tuple[Set[int], Set[int], int]:
            xs = set(x_supp)
            zs = set(z_supp)
            phase = 0  # mod 2 (0 => +1, 1 => -1)
            for lay in rev_layers:
                for c, t in lay:
                    xc = 1 if c in xs else 0
                    xt = 1 if t in xs else 0
                    zc = 1 if c in zs else 0
                    zt = 1 if t in zs else 0
                    # Aaronson-Gottesman CNOT phase update: r ^= x_c * z_t * (x_t ^ z_c ^ 1)
                    phase ^= (xc & zt & (xt ^ zc ^ 1))
                    if xc:
                        if t in xs:
                            xs.remove(t)
                        else:
                            xs.add(t)
                    if zt:
                        if c in zs:
                            zs.remove(c)
                        else:
                            zs.add(c)
            return xs, zs, phase

        # Spot-check ALL logical-image checks + sample of ancillas (or all if n <= 5000)
        check_X_list = target_X if self.n <= 4000 else target_X[-self.mX:] + target_X[:50]
        check_Z_list = target_Z if self.n <= 4000 else target_Z[-self.mZ:] + target_Z[:50]
        for s in check_X_list:
            xs, zs, ph = push_pauli_forward_check_sign(s, set())
            assert not zs and ph == 0, f"X stabilizer got Z part or -1 sign!"
            v_int = 0
            for c in xs:
                v_int ^= (1 << c)
            assert gf2_in_span(v_int, hx_orig_basis), "Pushed-forward X stabilizer not in row(H_X^C)!"
        for s in check_Z_list:
            xs, zs, ph = push_pauli_forward_check_sign(set(), s)
            assert not xs and ph == 0, f"Z stabilizer got X part or -1 sign!"
            v_int = 0
            for c in zs:
                v_int ^= (1 << c)
            assert gf2_in_span(v_int, hz_orig_basis), "Pushed-forward Z stabilizer not in row(H_Z^C)!"

        # ---- Distance Bounds Verification ----
        # 1. Exact reverse pullback ratios Lambda_X, Lambda_Z over ALL n physical qubits
        #    Track which Q_log wires each qubit i hits under U_red^{-1}
        #    For X: start with vector e_i, apply all_layers forward; count hits in Q_log_set.
        #    Instead of n runs, propagate backward from Q_log_set!
        #    Start with row vector r_q = e_{Q_log[q]} (for q in 0..ND-1) and apply C^T!
        #    If v' = C v, then v'_t = v_t ^ v_c, so (r^T C)_c = r_c ^ r_t!
        #    Applying layers in REVERSE order to r gives the exact row of C!
        pull_X_sets: List[Set[int]] = [set() for _ in range(self.n)]
        for q in range(self.ND):
            pull_X_sets[Q_log[q]].add(q)
        for lay in reversed(all_layers):
            for c, t in lay:
                pull_X_sets[c].symmetric_difference_update(pull_X_sets[t])
        Lambda_X = max(len(s) for s in pull_X_sets)
        assert Lambda_X <= self.wX_in, f"Pullback Lambda_X={Lambda_X} > wX_in={self.wX_in}"

        # Symmetrically for Z: under U_red^{-1}, Z_t -> Z_c Z_t, so Z_i hits Q_log[q]
        # iff column i of C^{-T} has 1 in row Q_log[q].
        # Since C^{-T} = (C^{-1})^T, row Q_log[q] of C^{-T} is column Q_log[q] of C^{-1}:
        # start with e_{Q_log[q]} and apply CNOT(c->t): s_t ^= s_c in reverse layer order!
        pull_Z_sets: List[Set[int]] = [set() for _ in range(self.n)]
        for q in range(self.ND):
            pull_Z_sets[Q_log[q]].add(q)
        for lay in reversed(all_layers):
            for c, t in lay:
                pull_Z_sets[t].symmetric_difference_update(pull_Z_sets[c])
        Lambda_Z = max(len(s) for s in pull_Z_sets)
        assert Lambda_Z <= self.wZ_in, f"Pullback Lambda_Z={Lambda_Z} > wZ_in={self.wZ_in}"

        # 2. Exact forward pushforward ratios Upsilon_X, Upsilon_Z over all Q_log[q]
        max_Ups_X = 0
        max_Ups_Z = 0
        for q in range(self.ND):
            xs, zs, ph = push_pauli_forward_check_sign({Q_log[q]}, set())
            assert not zs and ph == 0
            max_Ups_X = max(max_Ups_X, len(xs))
            xs2, zs2, ph2 = push_pauli_forward_check_sign(set(), {Q_log[q]})
            assert not xs2 and ph2 == 0
            max_Ups_Z = max(max_Ups_Z, len(zs2))

        # 3. Proof B homological lift check on a nontrivial logical pair (u, v) of D (if k_D > 0)
        hom_lift_info: Optional[Dict[str, float]] = None
        ker_HZ_D = gf2_nullspace(self.HZ_D)
        ker_HX_D = gf2_nullspace(self.HX_D)
        hxD_basis = gf2_rowspace_basis_ints([{c for c in s} for s in self.X_supp])

        def find_nontrivial(ker_mat: np.ndarray, stab_basis: Dict[int, int]) -> Optional[np.ndarray]:
            best = None
            for row in ker_mat:
                v_int = 0
                for c in np.nonzero(row)[0]:
                    v_int ^= (1 << int(c))
                if not gf2_in_span(v_int, stab_basis):
                    if best is None or int(row.sum()) < int(best.sum()):
                        best = row
            return best

        u_vec = find_nontrivial(ker_HZ_D, hxD_basis)
        if u_vec is not None:
            # Find v in ker(HX_D) with u . v = 1 mod 2
            v_vec = None
            for row in ker_HX_D:
                if int((u_vec & row).sum()) % 2 == 1:
                    v_vec = row
                    break
            assert v_vec is not None
            hom_lift_info = self._verify_proof_b_lift(u_vec, v_vec)

        return {
            "total_depth": len(all_layers),
            "stage_depths": stage_depths,
            "total_cnots": total_cnots,
            "Lambda_X": Lambda_X,
            "Lambda_Z": Lambda_Z,
            "Upsilon_X": max_Ups_X,
            "Upsilon_Z": max_Ups_Z,
            "hom_lift": hom_lift_info,
        }

    def _shortest_path_edges(self, cone: PlanarizedConeComplex, src: Vertex, dst: Vertex) -> List[Edge]:
        if src == dst:
            return []
        adj: Dict[Vertex, List[Vertex]] = {v: [] for v in cone.V}
        for u, w in cone.E:
            adj[u].append(w)
            adj[w].append(u)
        par: Dict[Vertex, Optional[Vertex]] = {src: None}
        dq = deque([src])
        while dq:
            u = dq.popleft()
            if u == dst:
                break
            for w in adj[u]:
                if w not in par:
                    par[w] = u
                    dq.append(w)
        assert dst in par
        path_e: List[Edge] = []
        cur = dst
        while cur != src:
            p = par[cur]
            assert p is not None
            path_e.append(canon_edge(p, cur))
            cur = p
        return path_e

    def _verify_proof_b_lift(self, u: np.ndarray, v: np.ndarray) -> Dict[str, float]:
        """Literally construct u_tilde and v_tilde from Proof B (Sec. V)."""
        u_supp = [int(q) for q in np.nonzero(u)[0]]
        v_supp = [int(q) for q in np.nonzero(v)[0]]
        assert len(set(u_supp).intersection(v_supp)) % 2 == 1

        # Build u_tilde in C1^Q + C1^Z
        u_tilde: Set[int] = set()
        for q in u_supp:
            x1 = self.Xq[q][0]
            vA, _ = self.comb_A[q]
            for vz in vA:
                u_tilde.add(self.c1_idx[("Q_VV", q, vz, ("s", x1))])
        for z, cone in enumerate(self.cones_Z):
            pts = [q for q in u_supp if q in self.Z_supp[z]]
            assert len(pts) % 2 == 0
            vmap = self.gz_v_map[z]
            for j in range(0, len(pts), 2):
                q1, q2 = pts[j], pts[j + 1]
                v1 = ("b", vmap[("sp", q1, self.Xq[q1][0])])
                v2 = ("b", vmap[("sp", q2, self.Xq[q2][0])])
                for e in self._shortest_path_edges(cone, v1, v2):
                    ci = self.c1_idx[("Z", z, e)]
                    u_tilde.symmetric_difference_update({ci})

        # Build v_tilde in C1^X + C1^Q
        v_tilde: Set[int] = set()
        for q in v_supp:
            z1 = self.Zq[q][0]
            vB, _ = self.comb_B[q]
            for vx in vB:
                v_tilde.add(self.c1_idx[("Q_VV", q, ("s", z1), vx)])
        for x, cone in enumerate(self.cones_X):
            pts = [q for q in v_supp if q in self.X_supp[x]]
            assert len(pts) % 2 == 0
            vmap = self.gx_v_map[x]
            for j in range(0, len(pts), 2):
                q1, q2 = pts[j], pts[j + 1]
                v1 = ("b", vmap[("sp", q1, self.Zq[q1][0])])
                v2 = ("b", vmap[("sp", q2, self.Zq[q2][0])])
                for e in self._shortest_path_edges(cone, v1, v2):
                    ci = self.c1_idx[("X", x, e)]
                    v_tilde.symmetric_difference_update({ci})

        # Verify H_Z^C u_tilde = 0, H_X^C v_tilde = 0, and exact single-qubit intersection!
        for r, cols in enumerate(self.HZ_rows):
            assert len(cols.intersection(u_tilde)) % 2 == 0, f"u_tilde violates Z-check {r}"
        for r, cols in enumerate(self.HX_rows):
            assert len(cols.intersection(v_tilde)) % 2 == 0, f"v_tilde violates X-check {r}"

        expected_inter = {
            self.c1_idx[("Q_VV", q, ("s", self.Zq[q][0]), ("s", self.Xq[q][0]))]
            for q in set(u_supp).intersection(v_supp)
        }
        actual_inter = u_tilde.intersection(v_tilde)
        assert actual_inter == expected_inter, "Proof B single-qubit intersection mismatch!"
        assert len(actual_inter) % 2 == 1

        max_diam_Z = max(
            (c.verify_all()["diam"] if self.use_simplified else c.verify_structure_and_bounds()["diam"])
            for c in self.cones_Z
        )
        max_diam_X = max(
            (c.verify_all()["diam"] if self.use_simplified else c.verify_structure_and_bounds()["diam"])
            for c in self.cones_X
        )
        bound_u = self.qZ_in * (2.0 + 0.5 * max_diam_Z) * len(u_supp)
        bound_v = self.qX_in * (2.0 + 0.5 * max_diam_X) * len(v_supp)
        assert len(u_tilde) <= bound_u + 1e-9
        assert len(v_tilde) <= bound_v + 1e-9

        return {
            "u_wt": len(u_supp),
            "u_tilde_wt": len(u_tilde),
            "u_bound": bound_u,
            "v_wt": len(v_supp),
            "v_tilde_wt": len(v_tilde),
            "v_bound": bound_v,
        }


# =============================================================================
# 5. Test Suites
# =============================================================================

def build_adversarial_graph_suite() -> List[Tuple[str, List[int], List[Tuple[int, int]]]]:
    suite: List[Tuple[str, List[int], List[Tuple[int, int]]]] = []
    # Empty-edge K = 0
    suite.append(("1_isolated", [0], []))
    suite.append(("2_isolated", [0, 1], []))
    suite.append(("5_isolated", list(range(5)), []))
    # Small edges + isolated vertices (both orderings)
    suite.append(("K2", [0, 1], [(0, 1)]))
    suite.append(("K2_plus_iso_after", [0, 1, 2, 3], [(0, 1)]))
    suite.append(("K2_plus_iso_before", [0, 1, 2, 3], [(2, 3)]))
    suite.append(("K2_plus_iso_middle", [0, 1, 2, 3], [(0, 3)]))
    # Paths, stars, cycles
    suite.append(("P3", [0, 1, 2], [(0, 1), (1, 2)]))
    suite.append(("P5", list(range(5)), [(i, i + 1) for i in range(4)]))
    suite.append(("K1_3", [0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]))
    for c_len in [3, 4, 5, 6, 7]:
        suite.append((f"C{c_len}", list(range(c_len)), [(i, (i + 1) % c_len) for i in range(c_len)]))
    # Dense cubic graphs
    suite.append(("K4", [0, 1, 2, 3], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]))
    suite.append(("K3_3", list(range(6)), [(i, j) for i in range(3) for j in range(3, 6)]))
    # Petersen graph
    pet_e = [(i, (i + 1) % 5) for i in range(5)] + [
        (5 + i, 5 + (i + 2) % 5) for i in range(5)
    ] + [(i, 5 + i) for i in range(5)]
    suite.append(("Petersen", list(range(10)), pet_e))
    # Adversarial long-span graph hitting ALL L_k in {1..15} (odd and even)
    # Place 16 vertices with edges spanning distances 1..15
    verts = list(range(18))
    span_edges = [
        (0, 1),   # small L_k
        (0, 17),  # huge L_k
        (1, 16),
        (2, 15),
        (3, 14),
        (4, 13),
        (5, 12),
        (6, 11),
        (7, 10),
        (8, 9),
        (0, 5),
        (2, 8),
        (3, 11),
        (4, 16),
        (6, 14),
    ]
    suite.append(("LongSpan_Lk_1_to_25", verts, span_edges))
    # Disconnected mix: isolated + K2 + C3 + K1,3 + K4
    mix_e = [
        (1, 2),
        (4, 5), (5, 6), (6, 4),
        (7, 8), (7, 9), (7, 10),
        (12, 13), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15),
    ]
    suite.append(("DisconnectedMix", list(range(17)), mix_e))

    # 15 random subcubic / cubic graphs (including random vertex/edge shuffles)
    rng = random.Random(42)
    for trial in range(15):
        n_v = rng.randint(4, 18)
        cand_edges = [(u, w) for u in range(n_v) for w in range(u + 1, n_v)]
        rng.shuffle(cand_edges)
        deg = [0] * n_v
        chosen = []
        for u, w in cand_edges:
            if deg[u] < 3 and deg[w] < 3 and rng.random() < 0.7:
                chosen.append((u, w))
                deg[u] += 1
                deg[w] += 1
        suite.append((f"RandomSubcubic_{trial}_n{n_v}_m{len(chosen)}", list(range(n_v)), chosen))

    return suite


def build_css_test_codes() -> List[Tuple[str, np.ndarray, np.ndarray]]:
    codes: List[Tuple[str, np.ndarray, np.ndarray]] = []

    # 1. [[4, 2, 2]] error-detecting code
    codes.append((
        "[[4,2,2]]_Det",
        np.array([[1, 1, 1, 1]], dtype=np.uint8),
        np.array([[1, 1, 1, 1]], dtype=np.uint8),
    ))

    # 2. [[7, 1, 3]] Steane code
    H_ham = np.array([
        [1, 0, 1, 0, 1, 0, 1],
        [0, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ], dtype=np.uint8)
    codes.append(("[[7,1,3]]_Steane", H_ham, H_ham))

    # 3. [[9, 1, 3]] Shor code (asymmetric weights (6, 2)!)
    HX_shor = np.array([
        [1, 1, 1, 1, 1, 1, 0, 0, 0],
        [0, 0, 0, 1, 1, 1, 1, 1, 1],
    ], dtype=np.uint8)
    HZ_shor = np.array([
        [1, 1, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 1],
    ], dtype=np.uint8)
    codes.append(("[[9,1,3]]_Shor", HX_shor, HZ_shor))

    # 4. [[18, 2, 3]] Toric code (L = 3, redundant checks!)
    L = 3
    def h_edge(r, c): return r * L + c
    def v_edge(r, c): return L * L + r * L + c
    HX_tor = np.zeros((L * L, 2 * L * L), dtype=np.uint8)
    HZ_tor = np.zeros((L * L, 2 * L * L), dtype=np.uint8)
    for r in range(L):
        for c in range(L):
            idx = r * L + c
            # Star (vertex) -> X-check
            HX_tor[idx, h_edge(r, c)] = 1
            HX_tor[idx, h_edge(r, (c - 1) % L)] = 1
            HX_tor[idx, v_edge(r, c)] = 1
            HX_tor[idx, v_edge((r - 1) % L, c)] = 1
            # Plaquette -> Z-check
            HZ_tor[idx, h_edge(r, c)] = 1
            HZ_tor[idx, h_edge((r + 1) % L, c)] = 1
            HZ_tor[idx, v_edge(r, c)] = 1
            HZ_tor[idx, v_edge(r, (c + 1) % L)] = 1
    codes.append(("[[18,2,3]]_Toric", HX_tor, HZ_tor))

    # 5. [[20, 4, 3; 5]] C_4 lifted-product worked example (Sec. II.E Eq. (16))
    B = np.array([
        [1, 0, 0, 1],
        [1, 1, 0, 0],
        [0, 1, 1, 0],
        [0, 0, 1, 1],
    ], dtype=np.uint8)
    I4 = np.eye(4, dtype=np.uint8)
    Z4 = np.zeros((4, 4), dtype=np.uint8)
    HX_20 = np.block([
        [B, I4, Z4, Z4, B.T],
        [Z4, Z4, B, I4, I4],
    ])
    HZ_20 = np.block([
        [B, Z4, I4, Z4, B.T],
        [Z4, B, Z4, I4, I4],
    ])
    codes.append(("[[20,4,3]]_C4_LP", HX_20, HZ_20))

    # 5b. [[14, 3, 2]] Asymmetric HGP from Table X (w=(6,3))
    H1_hgp = np.array([[1, 1, 1, 1]], dtype=np.uint8)
    H2_hgp = np.array([[1, 1, 0], [0, 1, 1]], dtype=np.uint8)
    HX_hgp = np.hstack([np.kron(H1_hgp, np.eye(3, dtype=np.uint8)), np.kron(np.eye(1, dtype=np.uint8), H2_hgp.T)])
    HZ_hgp = np.hstack([np.kron(np.eye(4, dtype=np.uint8), H2_hgp), np.kron(H1_hgp.T, np.eye(2, dtype=np.uint8))])
    codes.append(("[[14,3,2]]_HGP", HX_hgp, HZ_hgp))

    # 6. Adversarial: 6-overlap pair + redundant duplicate checks
    HX_ov6 = np.array([
        [1, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, 1, 1],  # literal duplicate row!
        [1, 1, 0, 0, 1, 1],
    ], dtype=np.uint8)
    HZ_ov6 = np.array([
        [1, 1, 1, 1, 1, 1],
        [0, 0, 1, 1, 1, 1],
    ], dtype=np.uint8)
    codes.append(("Adv_Overlap6_DupRow", HX_ov6, HZ_ov6))

    # 7. Adversarial: k = 0 code ([[2, 0, inf]])
    HX_k0 = np.array([[1, 1]], dtype=np.uint8)
    HZ_k0 = np.array([[1, 1]], dtype=np.uint8)
    codes.append(("Adv_k0_2q", HX_k0, HZ_k0))

    # 8. Adversarial: Disconnected Gamma_x (forest, c=2, beta1=0)
    HX_disc = np.array([
        [1, 1, 1, 1],
    ], dtype=np.uint8)
    HZ_disc = np.array([
        [1, 1, 0, 0],
        [0, 0, 1, 1],
    ], dtype=np.uint8)
    codes.append(("Adv_Disconnected_GammaX", HX_disc, HZ_disc))

    # 9. Adversarial: Disconnected CYCLIC Gamma_x (c=2, beta1=2; tests cyclic 2-wide ladder)
    HX_dc = np.array([
        [1, 1, 1, 1, 1, 1],
    ], dtype=np.uint8)
    HZ_dc = np.array([
        [1, 1, 1, 1, 0, 0],
        [1, 1, 0, 0, 0, 0],
        [0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 1, 1],
    ], dtype=np.uint8)
    codes.append(("Adv_DiscCyclic_GammaX", HX_dc, HZ_dc))

    # 10. Doubly-disconnected direct sum: 2x Steane ([[14, 2, 3]])
    z7 = np.zeros_like(H_ham)
    H_2steane = np.block([[H_ham, z7], [z7, H_ham]])
    codes.append(("2x_Steane_14q", H_2steane, H_2steane))

    return codes


class SimplifiedPrismCapComplex:
    """
    Three-layer prism-and-cap cone complex X_simp(Gamma) (Lemma V.1, Section V):
    Replaces the 5-layer crossing-grid/overpass-bridge/z-chord-disk cellulation
    and 5-phase collapse with a 3-layer Subdivided Prism + Fundamental-Cycle Cap
    complex with:
      - 2-wide square-ladder component connector for c >= 2, which
        guarantees efdeg >= 1 on EVERY internal edge whenever min deg_Gamma >= 1,
        eliminating zero-degree bridge qubits on disconnected Gamma_x, Gamma_z);
      - Explicit closed-form universal linear diameter bound;
      - Both a 4-line Mayer-Vietoris homology proof AND an explicit universal
        discrete-Morse elementary collapse to (1, 0, 0) (verified step-by-step).
    """

    def __init__(
        self,
        vertices: Sequence[int],
        edges: Sequence[Tuple[int, int]],
        s2_subset: Optional[Set[int]] = None,
    ):
        assert len(vertices) >= 1
        self.v_gamma = list(vertices)
        self.e_gamma_raw: List[Tuple[int, int]] = []
        self.adj: Dict[int, List[Tuple[int, int]]] = {v: [] for v in self.v_gamma}
        seen_e: Set[Tuple[int, int]] = set()
        for k, (u, w) in enumerate(edges):
            assert u != w
            ce = (u, w) if u < w else (w, u)
            assert ce not in seen_e
            seen_e.add(ce)
            self.e_gamma_raw.append(ce)
            self.adj[ce[0]].append((ce[1], k))
            self.adj[ce[1]].append((ce[0], k))
        self.deg_gamma = {v: len(self.adj[v]) for v in self.v_gamma}
        assert max(self.deg_gamma.values()) <= 3
        self.s2 = set(s2_subset) if s2_subset is not None else {
            v for v, d in self.deg_gamma.items() if d <= 2
        }
        self.K = len(self.e_gamma_raw)

        self.V: Set[Vertex] = set()
        self.E: Set[Edge] = set()
        self.F: Dict[Tuple, List[Vertex]] = {}
        self.face_edges: Dict[Tuple, Set[Edge]] = {}
        self.boundary_E: Set[Edge] = set()
        # Structural metadata saved for exact universal discrete-Morse collapse
        self.comp_info: List[Dict[str, object]] = []
        self.tree_edges: Set[int] = set()
        self.cycles: List[Tuple[List[int], List[int]]] = []
        self.beta1: int = 0
        self.n_comp: int = 0
        self.T: int = 0
        self._build()

    def _add_v(self, v: Vertex) -> None:
        self.V.add(v)

    def _add_e(self, u: Vertex, w: Vertex) -> Edge:
        assert u in self.V and w in self.V
        e = canon_edge(u, w)
        self.E.add(e)
        return e

    def _add_face(self, fid: Tuple, cycle: List[Vertex]) -> None:
        assert fid not in self.F
        assert 3 <= len(cycle) <= 5 and len(set(cycle)) == len(cycle)
        fe = {self._add_e(cycle[i], cycle[(i + 1) % len(cycle)]) for i in range(len(cycle))}
        assert len(fe) == len(cycle)
        self.F[fid] = list(cycle)
        self.face_edges[fid] = fe

    def _find_forest_and_cycles(
        self,
    ) -> Tuple[List[Dict[str, object]], Set[int], List[Tuple[List[int], List[int]]]]:
        """
        Compute a BFS spanning forest F_Gamma, per-component vertex/tree-edge info,
        and the fundamental cycle basis {C_1, ..., C_{beta_1}}.
        In each cycle (c_verts, c_edges), c_edges[-1] is the exclusive non-tree chord
        edge e*_k belonging to no other fundamental cycle.
        """
        visited: Set[int] = set()
        parent_v: Dict[int, Optional[int]] = {}
        parent_e: Dict[int, Optional[int]] = {}
        depth: Dict[int, int] = {}
        tree_edges: Set[int] = set()
        comp_info: List[Dict[str, object]] = []

        for root in self.v_gamma:
            if root in visited:
                continue
            comp_verts: List[int] = [root]
            comp_tree_edges: List[int] = []
            visited.add(root)
            parent_v[root] = None
            parent_e[root] = None
            depth[root] = 0
            dq = deque([root])
            while dq:
                u = dq.popleft()
                for w, k in self.adj[u]:
                    if w not in visited:
                        visited.add(w)
                        parent_v[w] = u
                        parent_e[w] = k
                        depth[w] = depth[u] + 1
                        tree_edges.add(k)
                        comp_verts.append(w)
                        comp_tree_edges.append(k)
                        dq.append(w)
            comp_info.append({
                "root": root,
                "verts": comp_verts,
                "tree_edges": comp_tree_edges,
                "attach_edge": comp_tree_edges[0] if comp_tree_edges else None,
            })

        cycles: List[Tuple[List[int], List[int]]] = []
        for k, (u, w) in enumerate(self.e_gamma_raw):
            if k in tree_edges:
                continue
            pu_v, pu_e = [u], []
            pw_v, pw_e = [w], []
            cu, cw = u, w
            while depth[cu] > depth[cw]:
                pu_e.append(parent_e[cu])  # type: ignore[arg-type]
                cu = parent_v[cu]  # type: ignore[assignment]
                pu_v.append(cu)
            while depth[cw] > depth[cu]:
                pw_e.append(parent_e[cw])  # type: ignore[arg-type]
                cw = parent_v[cw]  # type: ignore[assignment]
                pw_v.append(cw)
            while cu != cw:
                pu_e.append(parent_e[cu])  # type: ignore[arg-type]
                cu = parent_v[cu]  # type: ignore[assignment]
                pu_v.append(cu)
                pw_e.append(parent_e[cw])  # type: ignore[arg-type]
                cw = parent_v[cw]  # type: ignore[assignment]
                pw_v.append(cw)
            c_verts = pu_v + list(reversed(pw_v[:-1]))
            c_edges = pu_e + list(reversed(pw_e)) + [k]
            assert len(c_verts) == len(c_edges) >= 3
            cycles.append((c_verts, c_edges))

        return comp_info, tree_edges, cycles

    def _add_component_ladder(self, cyclic_top_y: Optional[int]) -> None:
        """
        Connect c >= 2 components via a 2-wide square ladder ("lad_a", i) -- ("lad_b", i)
        (0 <= i < c), attaching each edge-bearing component via an attachment square along
        one tree edge e_i in F_Gamma (guaranteeing efdeg in {1, 2, 3} on every ladder and
        attachment edge and avoiding all fundamental-cycle chords e*_k), and attaching any
        isolated-vertex component via a single spoke to ("lad_a", i).
        """
        c = self.n_comp
        assert c >= 2
        for i in range(c):
            la = ("lad_a", i)
            lb = ("lad_b", i)
            self._add_v(la)
            self._add_v(lb)
            self._add_e(la, lb)
            if i > 0:
                self._add_face(
                    ("lad_sq", i - 1),
                    [("lad_a", i - 1), ("lad_b", i - 1), lb, la],
                )
            info = self.comp_info[i]
            ek = info["attach_edge"]
            if ek is None:
                # Isolated vertex component (d_v = 0)
                v_iso = info["root"]
                anchor = ("b", v_iso) if cyclic_top_y is None else ("t", v_iso, cyclic_top_y)
                self._add_e(anchor, la)
            else:
                u, w = self.e_gamma_raw[ek]  # type: ignore[index]
                if cyclic_top_y is None:
                    # Forest mode: attach square directly to boundary tree edge {b_u, b_w}
                    self._add_face(
                        ("lad_att", i),
                        [("b", u), ("b", w), lb, la],
                    )
                else:
                    # Cyclic mode: attach square to top-level half-edge (t_{u}, T) -- (m_{ek}, T)
                    self._add_face(
                        ("lad_att", i),
                        [("t", u, cyclic_top_y), ("m", ek, cyclic_top_y), lb, la],
                    )

    def _build(self) -> None:
        comp_info, tree_edges, cycles = self._find_forest_and_cycles()
        self.comp_info = comp_info
        self.tree_edges = tree_edges
        self.cycles = cycles
        beta1 = len(cycles)
        n_comp = len(comp_info)
        self.beta1 = beta1
        self.n_comp = n_comp

        # Boundary vertices and edges always exist
        for v in self.v_gamma:
            self._add_v(("b", v))
        for u, w in self.e_gamma_raw:
            self.boundary_E.add(self._add_e(("b", u), ("b", w)))

        # Forest shortcut (beta1 == 0): zero faces if connected; 2-wide ladder if c >= 2
        if beta1 == 0:
            self.T = 0
            if n_comp >= 2:
                self._add_component_ladder(cyclic_top_y=None)
            return

        # Layer 1: Boundary collar (pentagons) -> subdivided graph Gamma_1 at y = 1
        T = beta1 if n_comp == 1 else beta1 + 1
        self.T = T
        for y in range(1, T + 1):
            for v in self.v_gamma:
                self._add_v(("t", v, y))
            for k in range(self.K):
                self._add_v(("m", k, y))
            for k, (u, w) in enumerate(self.e_gamma_raw):
                self._add_e(("t", u, y), ("m", k, y))
                self._add_e(("m", k, y), ("t", w, y))

        for v in self.v_gamma:
            self._add_e(("b", v), ("t", v, 1))
        for k, (u, w) in enumerate(self.e_gamma_raw):
            self._add_face(
                ("col", k),
                [("b", u), ("b", w), ("t", w, 1), ("m", k, 1), ("t", u, 1)],
            )

        # Layer 2: Subdivided prism Gamma_1 x P_T (all unit squares)
        for y in range(1, T):
            for v in self.v_gamma:
                self._add_e(("t", v, y), ("t", v, y + 1))
            for k in range(self.K):
                self._add_e(("m", k, y), ("m", k, y + 1))
            for k, (u, w) in enumerate(self.e_gamma_raw):
                self._add_face(
                    ("psq_u", k, y),
                    [("t", u, y), ("m", k, y), ("m", k, y + 1), ("t", u, y + 1)],
                )
                self._add_face(
                    ("psq_w", k, y),
                    [("m", k, y), ("t", w, y), ("t", w, y + 1), ("m", k, y + 1)],
                )

        # Layer 3: Cap each fundamental cycle C_ci at level y = ci + 1
        for ci, (c_verts, c_edges) in enumerate(cycles):
            y = ci + 1
            r = len(c_edges)
            for j in range(r):
                zj = ("z", ci, j)
                self._add_v(zj)
                self._add_e(("m", c_edges[j], y), zj)
            for j in range(r):
                jn = (j + 1) % r
                self._add_face(
                    ("ring", ci, j),
                    [
                        ("m", c_edges[j], y),
                        ("t", c_verts[jn], y),
                        ("m", c_edges[jn], y),
                        ("z", ci, jn),
                        ("z", ci, j),
                    ],
                )
            if r == 3:
                self._add_face(("cap", ci, 0), [("z", ci, 0), ("z", ci, 1), ("z", ci, 2)])
            elif r == 4:
                self._add_face(("cap", ci, 0), [("z", ci, 0), ("z", ci, 1), ("z", ci, 2), ("z", ci, 3)])
            elif r == 5:
                self._add_face(("cap", ci, 0), [("z", ci, 0), ("z", ci, 1), ("z", ci, 2), ("z", ci, 3), ("z", ci, 4)])
            else:
                l, s = 0, r - 1
                step = 0
                while s - l >= 4:
                    self._add_face(
                        ("cap_q", ci, step),
                        [("z", ci, l), ("z", ci, l + 1), ("z", ci, s - 1), ("z", ci, s)],
                    )
                    l += 1
                    s -= 1
                    step += 1
                if s - l == 2:
                    self._add_face(("cap_end", ci), [("z", ci, l), ("z", ci, l + 1), ("z", ci, s)])
                else:
                    assert s - l == 3
                    self._add_face(
                        ("cap_end", ci),
                        [("z", ci, l), ("z", ci, l + 1), ("z", ci, l + 2), ("z", ci, s)],
                    )

        # Component 2-wide square ladder at disk-free top level y = T
        if n_comp >= 2:
            self._add_component_ladder(cyclic_top_y=T)

    def diameter_bound(self) -> int:
        """Exact closed-form linear diameter upper bound."""
        nV = len(self.v_gamma)
        if self.beta1 == 0:
            return (nV - 1) if self.n_comp == 1 else (nV + 1)
        if self.n_comp == 1:
            return 2 * nV + self.beta1 + 1
        return 2 * nV + 2 * self.beta1 - self.n_comp + 5

    def verify_exact_discrete_morse_collapse(self) -> Tuple[int, int, int]:
        """
        Execute the universal explicit discrete-Morse elementary collapse of
        X_simp(Gamma) down to a single 0-cell (1, 0, 0), strictly asserting
        freeness at every single 2-collapse and 1-collapse:
          1. Exclusively-chords phase (beta1 >= 1): for each fundamental cycle C_ci
             with exclusive chord e* = c_edges[-1], 2-collapse collar col(e*), climb
             prism up to y=ci+1 and down from y=T to y=ci+1, 2-collapse both ring
             pentagons touching (m, e*, y), 1-collapse (m, e*, y) onto z(ci, r-1),
             unzip the inner cap disk from {z_0, z_{r-1}}, 1-collapse z_{r-1} onto
             z_{r-2}, 2-collapse all remaining r-2 ring pentagons, and 1-collapse
             all z(ci, j) onto their midpoints.
          2. Spanning-forest prism collapse (beta1 >= 1): 2-collapse all remaining
             collar pentagons col(e) (e in F_Gamma), 1-collapse all b_v onto (t, v, 1),
             and sweep prism levels y = 1..T-1 upward onto y = T.
          3. Forest + 2-wide square-ladder collapse: peel tree leaves down to
             attachment edges (or a single root if c == 1), 2-collapse all attachment
             squares, collapse the 2-wide square ladder right-to-left, and 1-collapse
             the final rung onto ("lad_a", 0).
        """
        cur_V: Set[Vertex] = set(self.V)
        cur_E: Set[Edge] = set(self.E)
        cur_F: Set[Tuple] = set(self.F.keys())

        e_to_f: Dict[Edge, Set[Tuple]] = {e: set() for e in self.E}
        for fid, fedges in self.face_edges.items():
            for e in fedges:
                e_to_f[e].add(fid)
        v_to_e: Dict[Vertex, Set[Edge]] = {v: set() for v in self.V}
        for e in self.E:
            v_to_e[e[0]].add(e)
            v_to_e[e[1]].add(e)

        def col2(u: Vertex, w: Vertex, fid: Tuple) -> None:
            e = canon_edge(u, w)
            assert e in cur_E and fid in cur_F, f"Missing cell for col2: {e}, {fid}"
            assert e_to_f[e] == {fid}, f"Not free col2: {e} faces={e_to_f[e]} != {{{fid}}}"
            cur_F.remove(fid)
            for fe in self.face_edges[fid]:
                e_to_f[fe].remove(fid)
            cur_E.remove(e)
            v_to_e[e[0]].remove(e)
            v_to_e[e[1]].remove(e)

        def col1(v: Vertex, w: Vertex) -> None:
            e = canon_edge(v, w)
            assert v in cur_V and e in cur_E, f"Missing cell for col1: {v}, {e}"
            assert not e_to_f[e], f"col1 edge {e} still has faces {e_to_f[e]}"
            assert v_to_e[v] == {e}, f"Not free col1: {v} edges={v_to_e[v]} != {{{e}}}"
            cur_V.remove(v)
            cur_E.remove(e)
            v_to_e[v].remove(e)
            v_to_e[w].remove(e)

        def peel_tree_leaves(protected: Set[Vertex]) -> None:
            """Repeatedly 1-collapse any degree-1 vertex (with efdeg=0) outside protected."""
            q = deque(
                v for v in list(cur_V)
                if v not in protected and len(v_to_e[v]) == 1 and not e_to_f[next(iter(v_to_e[v]))]
            )
            while q:
                v = q.popleft()
                if v not in cur_V or v in protected or len(v_to_e[v]) != 1:
                    continue
                e = next(iter(v_to_e[v]))
                if e_to_f[e]:
                    continue
                nbr = e[1] if e[0] == v else e[0]
                col1(v, nbr)
                if nbr in cur_V and nbr not in protected and len(v_to_e[nbr]) == 1:
                    e2 = next(iter(v_to_e[nbr]))
                    if not e_to_f[e2]:
                        q.append(nbr)

        if self.beta1 >= 1:
            # Phase 1: Independently remove every non-tree chord e*_ci and its cap disk D_ci
            for ci, (c_verts, c_edges) in enumerate(self.cycles):
                y = ci + 1
                r = len(c_edges)
                ek = c_edges[-1]
                u, w = self.e_gamma_raw[ek]

                # Collar pentagon for chord e*_ci
                col2(("b", u), ("b", w), ("col", ek))
                # Climb prism UP from 1 to y - 1
                for yy in range(1, y):
                    col2(("t", u, yy), ("m", ek, yy), ("psq_u", ek, yy))
                    col2(("m", ek, yy), ("t", w, yy), ("psq_w", ek, yy))
                    col1(("m", ek, yy), ("m", ek, yy + 1))
                # Descend prism DOWN from T to y + 1
                for yy in range(self.T, y, -1):
                    col2(("t", u, yy), ("m", ek, yy), ("psq_u", ek, yy - 1))
                    col2(("m", ek, yy), ("t", w, yy), ("psq_w", ek, yy - 1))
                    col1(("m", ek, yy), ("m", ek, yy - 1))
                # Enter cap D_ci through both ring pentagons meeting (m, ek, y)
                col2(("m", ek, y), ("t", c_verts[0], y), ("ring", ci, r - 1))
                col2(("t", c_verts[r - 1], y), ("m", ek, y), ("ring", ci, r - 2))
                col1(("m", ek, y), ("z", ci, r - 1))
                # Unzip inner cap disk starting from freed edge {z(ci, 0), z(ci, r - 1)}
                if r <= 5:
                    col2(("z", ci, 0), ("z", ci, r - 1), ("cap", ci, 0))
                else:
                    l, s = 0, r - 1
                    step = 0
                    while s - l >= 4:
                        col2(("z", ci, l), ("z", ci, s), ("cap_q", ci, step))
                        l += 1
                        s -= 1
                        step += 1
                    col2(("z", ci, l), ("z", ci, s), ("cap_end", ci))
                # 1-collapse z(ci, r - 1) onto z(ci, r - 2), then clear remaining rings & z's
                col1(("z", ci, r - 1), ("z", ci, r - 2))
                for j in range(r - 2):
                    col2(("z", ci, j), ("z", ci, j + 1), ("ring", ci, j))
                for j in range(r - 1):
                    col1(("z", ci, j), ("m", c_edges[j], y))

            # Phase 2: Collapse spanning-forest collar + prism bottom-up onto level y = T
            for ek in self.tree_edges:
                u, w = self.e_gamma_raw[ek]
                col2(("b", u), ("b", w), ("col", ek))
            for v in self.v_gamma:
                col1(("b", v), ("t", v, 1))
            for yy in range(1, self.T):
                for ek in self.tree_edges:
                    u, w = self.e_gamma_raw[ek]
                    col2(("t", u, yy), ("m", ek, yy), ("psq_u", ek, yy))
                    col2(("m", ek, yy), ("t", w, yy), ("psq_w", ek, yy))
                for v in self.v_gamma:
                    col1(("t", v, yy), ("t", v, yy + 1))
                for ek in self.tree_edges:
                    col1(("m", ek, yy), ("m", ek, yy + 1))

        # Phase 3: Collapse remaining forest (at y = 0 or y = T) and 2-wide ladder
        if self.n_comp == 1:
            root_cell = ("b", self.v_gamma[0]) if self.beta1 == 0 else ("t", self.v_gamma[0], self.T)
            peel_tree_leaves({root_cell})
            assert cur_V == {root_cell} and not cur_E and not cur_F
            return (len(cur_V), len(cur_E), len(cur_F))

        # Disconnected (c >= 2): protect ladder vertices & attachment endpoints while peeling trees
        protected: Set[Vertex] = set()
        for i in range(self.n_comp):
            protected.add(("lad_a", i))
            protected.add(("lad_b", i))
            ek = self.comp_info[i]["attach_edge"]
            if ek is not None:
                u, w = self.e_gamma_raw[ek]  # type: ignore[index]
                if self.beta1 == 0:
                    protected.add(("b", u))
                    protected.add(("b", w))
                else:
                    protected.add(("t", u, self.T))
                    protected.add(("m", ek, self.T))
        peel_tree_leaves(protected)

        # Collapse attachment squares (isolated vertices were already peeled onto lad_a!)
        for i in range(self.n_comp):
            ek = self.comp_info[i]["attach_edge"]
            if ek is not None:
                u, w = self.e_gamma_raw[ek]  # type: ignore[index]
                if self.beta1 == 0:
                    a0, a1 = ("b", u), ("b", w)
                else:
                    a0, a1 = ("t", u, self.T), ("m", ek, self.T)
                col2(a0, a1, ("lad_att", i))
                col1(a0, ("lad_a", i))
                col1(a1, ("lad_b", i))

        # Collapse bare 2-wide square ladder right-to-left onto ("lad_a", 0)
        for i in range(self.n_comp - 1, 0, -1):
            col2(("lad_a", i), ("lad_b", i), ("lad_sq", i - 1))
            col1(("lad_a", i), ("lad_a", i - 1))
            col1(("lad_b", i), ("lad_b", i - 1))
        col1(("lad_b", 0), ("lad_a", 0))

        assert cur_V == {("lad_a", 0)} and not cur_E and not cur_F, (
            f"Leftover after X_simp collapse: V={cur_V}, E={cur_E}, F={cur_F}"
        )
        return (len(cur_V), len(cur_E), len(cur_F))

    def verify_all(self) -> Dict[str, int]:
        v_list = sorted(self.V)
        e_list = sorted(self.E)
        f_list = sorted(self.F.keys())
        v_idx = {v: i for i, v in enumerate(v_list)}
        e_idx = {e: i for i, e in enumerate(e_list)}

        # Boundary closure & d1*d2 = 0
        for fid, cyc in self.F.items():
            assert 3 <= len(cyc) <= 5
            vp: Dict[Vertex, int] = defaultdict(int)
            for e in self.face_edges[fid]:
                assert e in self.E
                vp[e[0]] ^= 1
                vp[e[1]] ^= 1
            assert all(p == 0 for p in vp.values())

        v_deg: Dict[Vertex, int] = {v: 0 for v in self.V}
        adj: Dict[Vertex, List[Vertex]] = {v: [] for v in self.V}
        for u, w in self.E:
            v_deg[u] += 1
            v_deg[w] += 1
            adj[u].append(w)
            adj[w].append(u)

        max_vdeg = max(v_deg.values())
        assert max_vdeg <= 5, f"Simplified max_vdeg={max_vdeg} > 5"
        for v in self.v_gamma:
            bv = ("b", v)
            assert v_deg[bv] <= (3 if v in self.s2 else 4), f"Boundary deg violation on {v}"

        efdeg: Dict[Edge, int] = {e: 0 for e in self.E}
        for fedges in self.face_edges.values():
            for e in fedges:
                efdeg[e] += 1
        for e in self.boundary_E:
            if self.beta1 >= 1:
                assert efdeg[e] == 1, f"Cyclic boundary edge efdeg={efdeg[e]} != 1"
            else:
                assert efdeg[e] <= 1, f"Forest boundary edge efdeg={efdeg[e]} > 1"
        internal_E = self.E - self.boundary_E
        min_int_efdeg = min((efdeg[e] for e in internal_E), default=1)
        for e in internal_E:
            assert efdeg[e] <= 3, f"Internal edge efdeg={efdeg[e]} > 3"
        # Properness invariant: whenever Gamma has no isolated vertices (true for all Gamma_x, Gamma_z),
        # every internal edge must have efdeg >= 1.
        if min(self.deg_gamma.values()) >= 1:
            assert min_int_efdeg >= 1, "Invariant violated: internal edge with efdeg=0!"

        # Diameter & connectedness + closed-form bound
        diam = 0
        for src in v_list:
            dist = {src: 0}
            dq = deque([src])
            while dq:
                u = dq.popleft()
                for w in adj[u]:
                    if w not in dist:
                        dist[w] = dist[u] + 1
                        dq.append(w)
            assert len(dist) == len(self.V), "Simplified complex disconnected!"
            diam = max(diam, max(dist.values()))

        diam_bound = self.diameter_bound()
        uniform_bound = 2 * len(self.v_gamma) + 2 * self.beta1 + self.n_comp + 3
        assert diam <= diam_bound <= uniform_bound, (
            f"Diameter {diam} exceeded exact bound {diam_bound} / uniform {uniform_bound}"
        )

        # Exact F2 homology
        d1_rows = [set() for _ in range(len(v_list))]
        for ei, (u, w) in enumerate(e_list):
            d1_rows[v_idx[u]].add(ei)
            d1_rows[v_idx[w]].add(ei)
        d2_cols = [{e_idx[e] for e in self.face_edges[fid]} for fid in f_list]
        rk_d1 = gf2_rank_sparse(d1_rows)
        rk_d2 = gf2_rank_sparse(d2_cols)
        dim_H0 = len(v_list) - rk_d1
        dim_H1 = (len(e_list) - rk_d1) - rk_d2
        dim_H2 = len(f_list) - rk_d2
        assert (dim_H0, dim_H1, dim_H2) == (1, 0, 0), f"Bad homology {(dim_H0, dim_H1, dim_H2)}"

        # Universal discrete-Morse collapse check
        rem = self.verify_exact_discrete_morse_collapse()
        assert rem == (1, 0, 0)

        return {
            "V": len(self.V),
            "E": len(self.E),
            "F": len(self.F),
            "max_vdeg": max_vdeg,
            "max_efdeg": max(efdeg.values()) if efdeg else 0,
            "min_int_efdeg": min_int_efdeg,
            "diam": diam,
            "diam_bound": diam_bound,
            "H0": dim_H0,
            "H1": dim_H1,
            "H2": dim_H2,
        }


def verify_weight5_floor_counterexample_ce1() -> None:
    """
    Construct and explicitly verify the counterexample to the literal proof
    of Remark V.3 (CE-1):
      - Qubit q1 has n_z = deg_Z(q1) = 3 (Z_{q1} = {z1, z*, z2}) and
        n_x = deg_X(q1) = 2 (X_{q1} = {x1, x2}).
      - Check z* has weight 2: supp(z*) = {q1, q2}, where q2 has
        Z_{q2} = {z*} (deg_Z = 1) and X_{q2} = {x1, x2}.
      - Take A_{q1} = path (u1 - u* - u2) (max deg 2), B_{q1} = edge (v1 - v2),
        A_{q2} = single vertex (u*'), B_{q2} = edge (v1' - v2'),
        and X^{z*} = single vertex {w} (0 cone edges, H_0 = F2, H_1 = H_2 = 0).
      - Verify: d1*d2 = 0 locally across C^{q1} + C^{q2} + X^{z*},
        every X-check in C_2^{q1}, C_2^{q2} has weight <= 4,
        every Z-check in C_0^{q1}, C_0^{q2} has weight <= 4,
        AND Z-check w in X^{z*} has weight EXACTLY 4 (NOT >= 5)!
    """
    # Explicit local complex on C^{q1}, C^{q2}, X^{z*}, and the boundary of X^{x1}, X^{x2}
    # Check weights on C^{q1} (3x2 vertices = 6, 2x1 edge-pairs = 2 => 8 qubits):
    #   C_2^{q1}: (u1, e), (u*, e), (u2, e) where e = {v1, v2}
    #   Weights from partial_2^{q1}:
    #     (u1, e): deg_A(u1)=1 + 2 = 3; plus 1 from g_2^{QZ} into X^{z1} => 4
    #     (u2, e): deg_A(u2)=1 + 2 = 3; plus 1 from g_2^{QZ} into X^{z2} => 4
    #     (u*, e): deg_A(u*)=2 + 2 = 4; plus 0 from g_2^{QZ} into X^{z*} (since g1^{QZ}(u*,v1)=g1^{QZ}(u*,v2)=w => w+w=0!) => 4!
    #   C_0^{q1}: ({u1, u*}, v1), ({u1, u*}, v2), ({u*, u2}, v1), ({u*, u2}, v2)
    #   Weights from partial_1^{q1}: 2 + deg_B(v_i)=1 => 3; plus 1 from g_1^{XQ} => 4!
    #   Z-check w in X^{z*}: 0 cone edges + 4 patch qubits {(q1,u*,v1),(q1,u*,v2),(q2,u*',v1'),(q2,u*',v2')} => weight 4!
    #   X-check (x1, v*) in X^{x1} with g_2^{XQ}(x1, v*) = (q1, u*, v1) + (q2, u*', v1'):
    #     partial_1^Q(g_2^{XQ}(x1, v*)) = (q1, {u1, u*}, v1) + (q1, {u*, u2}, v1) (weight 2, since E(A_{q2}) = empty!)
    #     If v* has degree 2 in X^{x1} (just those 2 boundary edges, e.g. corner of a triangle/square),
    #     weight of X-check (x1, v*) = 2 + 2 = 4!

    # 6-qubit valid CSS gadget {q1=0, q2=1, a=2, b=3, c=4, d=5} with deg_X(q1)=2,
    # deg_Z(q1)=3, weight-2 check z*={q1, q2}, and deg_Z(q2)=1.
    HX_ce = np.array([
        [1, 1, 1, 1, 0, 0],  # x1
        [1, 1, 0, 0, 1, 1],  # x2
    ], dtype=np.uint8)
    HZ_ce = np.array([
        [1, 0, 1, 0, 1, 0],  # z1
        [1, 1, 0, 0, 0, 0],  # z* (weight 2!)
        [1, 0, 0, 1, 0, 1],  # z2
    ], dtype=np.uint8)
    assert np.all((HX_ce @ HZ_ce.T) % 2 == 0)

    # Now build a GLOBAL weight-4 block-lower-triangular tree-product cone reduction of this code!
    # Patches:
    #   q=0 (deg_X=2, deg_Z=3): A_0 = path (z1 - z* - z2), B_0 = edge (x1 - x2)
    #   q=1 (deg_X=2, deg_Z=1): A_1 = single vertex (z*), B_1 = edge (x1 - x2)
    #   q=2,3 (deg_X=1, deg_Z=1): A_q = single vertex, B_q = single vertex
    #   q=4,5 (deg_X=1, deg_Z=1): A_q = single vertex, B_q = single vertex
    # Cones:
    #   X^{z*}: single vertex w* (0 edges, 0 faces) -> contractible!
    #   X^{z1}: single edge e_z1 between v_{z1,x1} and v_{z1,x2} (2 vertices, 1 edge, 0 faces) -> contractible!
    #     Check weight of v_{z1,x1}: 1 cone edge + 2 patch qubits = 3 <= 4!
    #     Check weight of v_{z1,x2}: 1 cone edge + 2 patch qubits = 3 <= 4!
    #   X^{z2}: single edge e_z2 between v_{z2,x1} and v_{z2,x2} (2 vertices, 1 edge, 0 faces) -> contractible!
    #   X^{x1}: path of 2 edges: v_{x1,z1} -- v_{x1,z*} -- v_{x1,z2} (3 vertices, 2 edges, 0 faces) -> contractible!
    #     g_2^{XQ}:
    #       v_{x1,z1} -> (q=0, z1, x1) + (q=2, z1, x1)  (weight 1 cone edge + 2 patch = 3 <= 4!)
    #       v_{x1,z*} -> (q=0, z*, x1) + (q=1, z*, x1)  (weight 2 cone edges + 2 patch = 4 <= 4!!)
    #       v_{x1,z2} -> (q=0, z2, x1) + (q=3, z2, x1)  (weight 1 cone edge + 2 patch = 3 <= 4!)
    #     g_1^{XQ}:
    #       edge {v_{x1,z1}, v_{x1,z*}} -> (q=0, {z1, z*}, x1)
    #       edge {v_{x1,z*}, v_{x1,z2}} -> (q=0, {z*, z2}, x1)
    #   X^{x2}: path of 2 edges: v_{x2,z1} -- v_{x2,z*} -- v_{x2,z2} (3 vertices, 2 edges, 0 faces) -> contractible!
    #     g_2^{XQ}:
    #       v_{x2,z1} -> (q=0, z1, x2) + (q=4, z1, x2)  (weight 1 + 2 = 3 <= 4!)
    #       v_{x2,z*} -> (q=0, z*, x2) + (q=1, z*, x2)  (weight 2 + 2 = 4 <= 4!!)
    #       v_{x2,z2} -> (q=0, z2, x2) + (q=5, z2, x2)  (weight 1 + 2 = 3 <= 4!)

    # Explicitly assemble this global weight-4 complex and verify EVERYTHING!
    c2 = [
        # C2^X
        ("X", "x1", "z1"), ("X", "x1", "z*"), ("X", "x1", "z2"),
        ("X", "x2", "z1"), ("X", "x2", "z*"), ("X", "x2", "z2"),
        # C2^Q (only q=0 and q=1 have edges in B_q!)
        ("Q", 0, "z1", "eB"), ("Q", 0, "z*", "eB"), ("Q", 0, "z2", "eB"),
        ("Q", 1, "z*", "eB"),
        # C2^Z: empty (all Z-cones are trees!)
    ]
    c1 = [
        # C1^X
        ("X", "x1", "e1"), ("X", "x1", "e2"),
        ("X", "x2", "e1"), ("X", "x2", "e2"),
        # C1^Q: q=0 (6 VV + 2 EE = 8), q=1 (2 VV), q=2,3,4,5 (1 VV each)
        ("Q0", "z1", "x1"), ("Q0", "z1", "x2"),
        ("Q0", "z*", "x1"), ("Q0", "z*", "x2"),
        ("Q0", "z2", "x1"), ("Q0", "z2", "x2"),
        ("Q0", "eA1", "eB"), ("Q0", "eA2", "eB"),
        ("Q1", "z*", "x1"), ("Q1", "z*", "x2"),
        ("Q2", "z1", "x1"), ("Q3", "z2", "x1"),
        ("Q4", "z1", "x2"), ("Q5", "z2", "x2"),
        # C1^Z
        ("Z", "z1", "e"), ("Z", "z2", "e"),
    ]
    c0 = [
        # C0^X: empty (all X-cones are trees!)
        # C0^Q (only q=0 has edges in A_q!)
        ("Q", 0, "eA1", "x1"), ("Q", 0, "eA1", "x2"),
        ("Q", 0, "eA2", "x1"), ("Q", 0, "eA2", "x2"),
        # C0^Z
        ("Z", "z1", "x1"), ("Z", "z1", "x2"),
        ("Z", "z*", "w*"),
        ("Z", "z2", "x1"), ("Z", "z2", "x2"),
    ]
    i2 = {k: idx for idx, k in enumerate(c2)}
    i1 = {k: idx for idx, k in enumerate(c1)}
    i0 = {k: idx for idx, k in enumerate(c0)}

    HX = np.zeros((len(c2), len(c1)), dtype=np.uint8)
    HZ = np.zeros((len(c0), len(c1)), dtype=np.uint8)

    # C2^X (partial_2^X + g_2^{XQ})
    HX[i2[("X", "x1", "z1")], [i1[("X", "x1", "e1")], i1[("Q0", "z1", "x1")], i1[("Q2", "z1", "x1")]]] = 1
    HX[i2[("X", "x1", "z*")], [i1[("X", "x1", "e1")], i1[("X", "x1", "e2")], i1[("Q0", "z*", "x1")], i1[("Q1", "z*", "x1")]]] = 1
    HX[i2[("X", "x1", "z2")], [i1[("X", "x1", "e2")], i1[("Q0", "z2", "x1")], i1[("Q3", "z2", "x1")]]] = 1

    HX[i2[("X", "x2", "z1")], [i1[("X", "x2", "e1")], i1[("Q0", "z1", "x2")], i1[("Q4", "z1", "x2")]]] = 1
    HX[i2[("X", "x2", "z*")], [i1[("X", "x2", "e1")], i1[("X", "x2", "e2")], i1[("Q0", "z*", "x2")], i1[("Q1", "z*", "x2")]]] = 1
    HX[i2[("X", "x2", "z2")], [i1[("X", "x2", "e2")], i1[("Q0", "z2", "x2")], i1[("Q5", "z2", "x2")]]] = 1

    # C2^Q (partial_2^Q + g_2^{QZ})
    HX[i2[("Q", 0, "z1", "eB")], [i1[("Q0", "z1", "x1")], i1[("Q0", "z1", "x2")], i1[("Q0", "eA1", "eB")], i1[("Z", "z1", "e")]]] = 1
    HX[i2[("Q", 0, "z*", "eB")], [i1[("Q0", "z*", "x1")], i1[("Q0", "z*", "x2")], i1[("Q0", "eA1", "eB")], i1[("Q0", "eA2", "eB")]]] = 1
    HX[i2[("Q", 0, "z2", "eB")], [i1[("Q0", "z2", "x1")], i1[("Q0", "z2", "x2")], i1[("Q0", "eA2", "eB")], i1[("Z", "z2", "e")]]] = 1
    HX[i2[("Q", 1, "z*", "eB")], [i1[("Q1", "z*", "x1")], i1[("Q1", "z*", "x2")]]] = 1

    # C0^Q (g_1^{XQ} + partial_1^Q)
    HZ[i0[("Q", 0, "eA1", "x1")], [i1[("X", "x1", "e1")], i1[("Q0", "z1", "x1")], i1[("Q0", "z*", "x1")], i1[("Q0", "eA1", "eB")]]] = 1
    HZ[i0[("Q", 0, "eA1", "x2")], [i1[("X", "x2", "e1")], i1[("Q0", "z1", "x2")], i1[("Q0", "z*", "x2")], i1[("Q0", "eA1", "eB")]]] = 1
    HZ[i0[("Q", 0, "eA2", "x1")], [i1[("X", "x1", "e2")], i1[("Q0", "z*", "x1")], i1[("Q0", "z2", "x1")], i1[("Q0", "eA2", "eB")]]] = 1
    HZ[i0[("Q", 0, "eA2", "x2")], [i1[("X", "x2", "e2")], i1[("Q0", "z*", "x2")], i1[("Q0", "z2", "x2")], i1[("Q0", "eA2", "eB")]]] = 1

    # C0^Z (g_1^{QZ} + partial_1^Z)
    HZ[i0[("Z", "z1", "x1")], [i1[("Q0", "z1", "x1")], i1[("Q2", "z1", "x1")], i1[("Z", "z1", "e")]]] = 1
    HZ[i0[("Z", "z1", "x2")], [i1[("Q0", "z1", "x2")], i1[("Q4", "z1", "x2")], i1[("Z", "z1", "e")]]] = 1
    HZ[i0[("Z", "z*", "w*")], [i1[("Q0", "z*", "x1")], i1[("Q0", "z*", "x2")], i1[("Q1", "z*", "x1")], i1[("Q1", "z*", "x2")]]] = 1
    HZ[i0[("Z", "z2", "x1")], [i1[("Q0", "z2", "x1")], i1[("Q3", "z2", "x1")], i1[("Z", "z2", "e")]]] = 1
    HZ[i0[("Z", "z2", "x2")], [i1[("Q0", "z2", "x2")], i1[("Q5", "z2", "x2")], i1[("Z", "z2", "e")]]] = 1

    # Verify CSS orthogonality, exact logical dimension, and ALL weights <= 4!
    assert np.all((HX @ HZ.T) % 2 == 0), "Counterexample failed CSS orthogonality!"
    _, pX_ce = gf2_rref(HX_ce)
    _, pZ_ce = gf2_rref(HZ_ce)
    k_base = 6 - len(pX_ce) - len(pZ_ce)  # 6 - 2 - 3 = 1
    _, pX_red = gf2_rref(HX)
    _, pZ_red = gf2_rref(HZ)
    k_red = len(c1) - len(pX_red) - len(pZ_red)
    assert k_red == k_base == 1, f"k mismatch: {k_red} vs {k_base}"
    wX_max = int(HX.sum(axis=1).max())
    wZ_max = int(HZ.sum(axis=1).max())
    qX_max = int(HX.sum(axis=0).max())
    qZ_max = int(HZ.sum(axis=0).max())
    assert wX_max == 4 and wZ_max == 4, f"Expected weight 4, got ({wX_max}, {wZ_max})"
    print(
        f"[VERIFIED] Counterexample CE-1 (Remark V.3): naive weight-5 floor check on (3,2) qubit q0: "
        f"block-lower-triangular tree-product cone reduction has n={len(c1)}, k={k_red}={k_base}, "
        f"wX={wX_max}, wZ={wZ_max} (ALL checks <= 4!), qX={qX_max}, qZ={qZ_max}."
    )


def build_subcubic_312_benchmark_suite() -> List[Tuple[str, List[int], List[Tuple[int, int]], Set[int]]]:
    """
    312-graph subcubic benchmark suite (random and disconnected components)
    (12 fixed graphs + 300 random subcubic graphs on 1..14 vertices, seed=7),
    using pure Python stdlib (no networkx dependency).
    """
    rng = random.Random(7)
    petersen_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    k33_edges = [(i, 3 + j) for i in range(3) for j in range(3)]
    fixed: List[Tuple[str, List[int], List[Tuple[int, int]], Set[int]]] = [
        ("iso", [0], [], set()),
        ("K2", [0, 1], [(0, 1)], set()),
        ("P3", [0, 1, 2], [(0, 1), (1, 2)], set()),
        ("P5", list(range(5)), [(i, i + 1) for i in range(4)], set()),
        ("K13", [0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)], set()),
        ("C3", [0, 1, 2], [(0, 1), (1, 2), (2, 0)], set()),
        ("C4", list(range(4)), [(i, (i + 1) % 4) for i in range(4)], set()),
        ("C5", list(range(5)), [(i, (i + 1) % 5) for i in range(5)], set()),
        ("K4", [0, 1, 2, 3], [(i, j) for i in range(4) for j in range(i + 1, 4)], set()),
        ("Petersen", list(range(10)), petersen_edges, set()),
        ("K33", list(range(6)), k33_edges, set()),
        ("disc", [0, 1, 2, 3, 4], [(0, 1), (2, 3)], set()),
    ]
    cases = list(fixed)
    for t in range(300):
        n = rng.randint(1, 14)
        p = rng.choice([0.15, 0.3, 0.6, 0.9])
        V = list(range(n))
        deg = [0] * n
        E: List[Tuple[int, int]] = []
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            if rng.random() < p and deg[i] < 3 and deg[j] < 3:
                E.append((i, j) if rng.random() < 0.5 else (j, i))
                deg[i] += 1
                deg[j] += 1
        rng.shuffle(E)
        S2 = {v for v in V if deg[v] <= 2 and rng.random() < 0.5}
        cases.append((f"rand{t}", V, E, S2))
    return cases


def main() -> None:
    print("=== 1. Independent Lemma V.1 / Section V / Appendix C.2 Verification ===")
    g_suite = build_adversarial_graph_suite()
    for name, verts, edges in g_suite:
        cone = PlanarizedConeComplex(verts, edges)
        stats = cone.verify_structure_and_bounds()
        rem = cone.verify_exact_five_phase_collapse()
        assert rem == (1, 0, 0)
        print(
            f"  [PASS] {name:26s} |V_G|={len(verts):2d} K={len(edges):2d} -> "
            f"(V,E,F)=({stats['V']:4d},{stats['E']:4d},{stats['F']:4d}) "
            f"deg<={stats['max_vdeg']} efdeg<={stats['max_efdeg']} "
            f"diam={stats['diam']:2d}<={stats['diam_bound']:3d} "
            f"H=({stats['H0']},{stats['H1']},{stats['H2']}) collapse->(1,0,0)"
        )
    print(f"All {len(g_suite)} graphs PASSED exact construction, bounds, homology, and 5-phase collapse!\n")

    print("=== 2. Independent Section V / Theorem 2 Verification ===")
    c_suite = build_css_test_codes()
    for name, HX, HZ in c_suite:
        red = Cone5Reduction(HX, HZ, name=name)
        loc = red.verify_css_and_locality()
        unenc = red.build_and_verify_unencoder()
        hl = unenc["hom_lift"]
        hl_str = (
            f"u:{hl['u_tilde_wt']}/{hl['u_wt']}(<={hl['u_bound']:.0f}) "
            f"v:{hl['v_tilde_wt']}/{hl['v_wt']}(<={hl['v_bound']:.0f})"
            if hl is not None else "k=0"
        )
        print(
            f"  [PASS] {name:24s} n={loc['n']:5d} k={loc['k_C']} "
            f"w=({loc['wX']},{loc['wZ']}) q=({loc['qX']},{loc['qZ']},{loc['q_tot']}) "
            f"min_q=({loc['min_qX']},{loc['min_qZ']}) "
            f"T2={unenc['total_depth']:3d} {unenc['stage_depths']} G2={unenc['total_cnots']:5d} "
            f"Lam=({unenc['Lambda_X']},{unenc['Lambda_Z']}) Ups=({unenc['Upsilon_X']},{unenc['Upsilon_Z']}) "
            f"{hl_str}"
        )
    print(f"All {len(c_suite)} CSS codes PASSED Theorem 2 end-to-end!\n")

    print("=== 3. Simplified 3-Layer Prism-and-Cap Replacement Verification (35 graphs) ===")
    total_orig_E = 0
    total_simp_E = 0
    for name, verts, edges in g_suite:
        orig = PlanarizedConeComplex(verts, edges)
        simp = SimplifiedPrismCapComplex(verts, edges)
        s_stats = simp.verify_all()
        total_orig_E += len(orig.E)
        total_simp_E += s_stats["E"]
        ratio = len(orig.E) / max(1, s_stats["E"])
        print(
            f"  [PASS] {name:26s} orig_E={len(orig.E):4d} -> simp_E={s_stats['E']:4d} "
            f"({ratio:5.1f}x smaller) deg<={s_stats['max_vdeg']} efdeg<={s_stats['max_efdeg']} "
            f"min_int_ef={s_stats['min_int_efdeg']} diam={s_stats['diam']:2d}<={s_stats['diam_bound']:2d} "
            f"H=(1,0,0) collapse->(1,0,0)"
        )
    print(
        f"All {len(g_suite)} graphs PASSED SimplifiedPrismCapComplex (+ universal collapse)! "
        f"Aggregate edges: {total_orig_E} -> {total_simp_E} ({total_orig_E/total_simp_E:.2f}x reduction)!\n"
    )

    print("=== 4. End-to-End Cone_5 with SimplifiedPrismCapComplex (ALL CSS codes) ===")
    for name, HX, HZ in c_suite:
        red_s = Cone5Reduction(HX, HZ, name=name + "_simp", use_simplified=True)
        loc_s = red_s.verify_css_and_locality()
        unenc_s = red_s.build_and_verify_unencoder()
        print(
            f"  [PASS] {name:24s} n_simp={loc_s['n']:5d} k={loc_s['k_C']} "
            f"w=({loc_s['wX']},{loc_s['wZ']}) q=({loc_s['qX']},{loc_s['qZ']},{loc_s['q_tot']}) "
            f"min_q=({loc_s['min_qX']},{loc_s['min_qZ']}) "
            f"T2={unenc_s['total_depth']:3d} G2={unenc_s['total_cnots']:5d} "
            f"Lam=({unenc_s['Lambda_X']},{unenc_s['Lambda_Z']}) Ups=({unenc_s['Upsilon_X']},{unenc_s['Upsilon_Z']})"
        )
    print(f"All {len(c_suite)} CSS codes PASSED end-to-end with SimplifiedPrismCapComplex (min_q >= 1 everywhere)!\n")

    print("=== 5. 312-Graph Subcubic Benchmark Suite: 5-Layer vs. Simplified 3-Layer Complex ===")
    suite_312 = build_subcubic_312_benchmark_suite()
    orig_E_312 = 0
    simp_E_312 = 0
    orig_cells_max = 0
    simp_cells_max = 0
    min_deg_ge1_count = 0
    disc_312 = 0
    max_edge_ratio = 0.0
    for name, verts, edges, s2 in suite_312:
        orig = PlanarizedConeComplex(verts, edges, s2_subset=s2)
        o_cells = len(orig.V) + len(orig.E) + len(orig.F)
        orig_cells_max = max(orig_cells_max, o_cells)
        orig_E_312 += len(orig.E)
        assert orig.verify_exact_five_phase_collapse() == (1, 0, 0)

        simp = SimplifiedPrismCapComplex(verts, edges, s2_subset=s2)
        s_stats = simp.verify_all()
        simp_cells_max = max(simp_cells_max, s_stats["V"] + s_stats["E"] + s_stats["F"])
        simp_E_312 += s_stats["E"]
        if simp.n_comp >= 2:
            disc_312 += 1
        if min(simp.deg_gamma.values()) >= 1:
            min_deg_ge1_count += 1
        if s_stats["E"] > 0:
            max_edge_ratio = max(max_edge_ratio, len(orig.E) / s_stats["E"])
    print(
        f"  [PASS] 312/312 subcubic benchmark graphs: orig_E={orig_E_312} (max_cells={orig_cells_max}) -> "
        f"simp_E={simp_E_312} (max_cells={simp_cells_max}), "
        f"agg_reduction={orig_E_312/simp_E_312:.2f}x (max_single={max_edge_ratio:.2f}x), "
        f"disconnected={disc_312}, min_deg>=1_verified_efdeg>=1={min_deg_ge1_count}, "
        f"all 312 collapsed strictly to (1,0,0)!\n"
    )

    print("=== 6. Remark V.3 (CE-1) Counterexample Verification ===")
    verify_weight5_floor_counterexample_ce1()


if __name__ == "__main__":
    main()
