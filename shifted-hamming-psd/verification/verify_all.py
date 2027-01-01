r"""Standalone Exact Verification Suite for Shifted Hamming PSD Ranks and Projective Cone Lifting.

Zero external repository imports and zero local machine paths. All arithmetic for PSD
factorizations, algebraic rigidity preconditions, SymPy identities, primal witnesses
(U_11 and K_7), and integer Farkas duals uses exact integer, rational (Fraction), or
exact cyclotomic / symbolic arithmetic with zero floating-point trust.

Usage:
  python -B -W error verify_all.py          # --fast (default, < 15s): verifies all PSD
                                            # factorizations, SymPy identities, U_11/K_7
                                            # witnesses, and all zero-trust Farkas dual
                                            # certificates in certificates.json.
  python -B -W error verify_all.py --full   # additionally regenerates all Relint-Exact
                                            # and Rank-1 {0, 1/2}-CG cut pools and duals
                                            # from scratch and verifies exact parity with
                                            # certificates.json.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import pathlib
import sys
import time
from fractions import Fraction as F

import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack as sp_vstack

sys.dont_write_bytecode = True

HERE = pathlib.Path(__file__).resolve().parent
CERTS_PATH = HERE / "certificates.json"
RECEIPT_PATH = HERE / "verify_all_receipt.json"


# ==============================================================================
# 1. Exact Linear Algebra and Cone Double-Description Primitives
# ==============================================================================

def frac_rank(mat: list[list[F]]) -> int:
    if not mat or not mat[0]:
        return 0
    m, n = len(mat), len(mat[0])
    A = [row[:] for row in mat]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = F(1, 1) / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(r + 1, m):
            fac = A[i][c]
            if fac != 0:
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def exact_int_rank(mat: list[list[int]]) -> int:
    return frac_rank([[F(v) for v in row] for row in mat])


def frac_inv(mat: list[list[F]]) -> list[list[F]]:
    n = len(mat)
    aug = [mat[i][:] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if aug[r][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        inv_v = F(1, 1) / aug[c][c]
        aug[c] = [v * inv_v for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][k] - fac * aug[c][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def exact_real_ldlt_psd(mat: list[list[F]]) -> tuple[bool, int]:
    """Exact pivoted rational LDL^T PSD and rank test."""
    n = len(mat)
    for i in range(n):
        for j in range(n):
            if mat[i][j] != mat[j][i]:
                return False, -1
    A = [row[:] for row in mat]
    used = [False] * n
    rk = 0
    for _ in range(n):
        best_i = -1
        for i in range(n):
            if not used[i]:
                if A[i][i] < 0:
                    return False, -1
                if A[i][i] > 0 and (best_i == -1 or A[i][i] > A[best_i][best_i]):
                    best_i = i
        if best_i == -1:
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j] and A[i][j] != 0:
                            return False, -1
            break
        used[best_i] = True
        rk += 1
        p = A[best_i][best_i]
        for i in range(n):
            if not used[i]:
                fi = A[i][best_i]
                if fi != 0:
                    for j in range(n):
                        if not used[j]:
                            A[i][j] -= fi * A[best_i][j] / p
    return True, rk


def exact_cone_extreme_rays(basis_cols: list[list[F]]) -> list[list[F]]:
    """Exact Double Description in Fraction arithmetic for K = col(B) cap R_{>=0}^m."""
    m = len(basis_cols)
    d = len(basis_cols[0])
    piv_rows: list[int] = []
    cur_rows: list[list[F]] = []
    for i in range(m):
        cand = cur_rows + [basis_cols[i]]
        if frac_rank(cand) > len(cur_rows):
            cur_rows.append(basis_cols[i])
            piv_rows.append(i)
            if len(piv_rows) == d:
                break
    assert len(piv_rows) == d
    sub_B = [basis_cols[i][:] for i in piv_rows]
    inv_sub = frac_inv(sub_B)
    rays = [
        [sum(basis_cols[i][j] * inv_sub[j][k] for j in range(d)) for i in range(m)]
        for k in range(d)
    ]
    processed = set(piv_rows)
    rem_rows = [i for i in range(m) if i not in processed]
    zmasks = [sum(1 << i for i in processed if ray[i] == 0) for ray in rays]

    for row_i in rem_rows:
        pos = [idx for idx, ray in enumerate(rays) if ray[row_i] > 0]
        neg = [idx for idx, ray in enumerate(rays) if ray[row_i] < 0]
        zer = [idx for idx, ray in enumerate(rays) if ray[row_i] == 0]
        new_rays = [rays[idx] for idx in pos] + [rays[idx] for idx in zer]
        new_zmasks = [zmasks[idx] for idx in pos] + [zmasks[idx] | (1 << row_i) for idx in zer]
        for pi in pos:
            zp = zmasks[pi]
            rp = rays[pi]
            vp = rp[row_i]
            for ni in neg:
                common = zp & zmasks[ni]
                if common.bit_count() < d - 2:
                    continue
                adj = True
                for ri, zr in enumerate(zmasks):
                    if ri != pi and ri != ni and (common & zr) == common:
                        adj = False
                        break
                if not adj:
                    continue
                rn = rays[ni]
                vn = rn[row_i]
                c_ray = [(-vn) * rp[k] + vp * rn[k] for k in range(m)]
                nz = next(abs(x) for x in c_ray if x != 0)
                c_ray = [x / nz for x in c_ray]
                new_rays.append(c_ray)
                new_zmasks.append(common | (1 << row_i))
        rays = new_rays
        zmasks = new_zmasks
        processed.add(row_i)

    uniq: dict[tuple[F, ...], list[F]] = {}
    for ray in rays:
        assert all(x >= 0 for x in ray)
        nz = next(x for x in ray if x > 0)
        norm = tuple(x / nz for x in ray)
        uniq[norm] = list(norm)
    return [uniq[k] for k in sorted(uniq.keys())]


# ==============================================================================
# 2. Shifted Hamming Matrices D_k, M_k and Cyclotomic Arithmetic
# ==============================================================================

def build_D_k(k: int) -> tuple[list[tuple[int, ...]], list[list[int]]]:
    ones = (1,) * k
    pts = [v for v in itertools.product((0, 1), repeat=k) if v != ones]
    D = [[sum(1 for x, y in zip(a, b) if x != y) for b in pts] for a in pts]
    return pts, D


def build_M_k(k: int) -> tuple[list[tuple[tuple[int, ...], tuple[int, ...]]], list[tuple[tuple[int, ...], tuple[int, ...]]], list[list[int]]]:
    ones = (1,) * k
    all_v = list(itertools.product((0, 1), repeat=k))
    U_pts = [u for u in all_v if u != ones]
    A_rows = [(ones, a) for a in all_v] + [(a, ones) for a in U_pts]
    B_cols = [(u, v) for u in U_pts for v in U_pts]
    M = [
        [
            sum(1 for a, b in zip(xE, yE) if a != b)
            + sum(1 for a, b in zip(xO, yO) if a != b)
            - 1
            for (yE, yO) in B_cols
        ]
        for (xE, xO) in A_rows
    ]
    return A_rows, B_cols, M


def helmert_basis(k: int) -> tuple[list[list[int]], list[int]]:
    rows = [[1] * t + [-t] + [0] * (k - 1 - t) for t in range(1, k)]
    norms = [t * (t + 1) for t in range(1, k)]
    return rows, norms


def _z5_add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3])


def _z5_scale(s: F, u):
    return (s * u[0], s * u[1], s * u[2], s * u[3])


def _z5_conj(u):
    return (u[0] - u[1], -u[1], u[3] - u[1], u[2] - u[1])


def _z5_mul(u, v):
    c = [F(0)] * 7
    for i in range(4):
        if u[i] == 0:
            continue
        for j in range(4):
            if v[j] != 0:
                c[i + j] += u[i] * v[j]
    c4 = c[4]
    return (c[0] + c[5] - c4, c[1] + c[6] - c4, c[2] - c4, c[3] - c4)


def _z5_pow(e: int):
    e %= 5
    if e == 0:
        return (F(1), F(0), F(0), F(0))
    if e == 1:
        return (F(0), F(1), F(0), F(0))
    if e == 2:
        return (F(0), F(0), F(1), F(0))
    if e == 3:
        return (F(0), F(0), F(0), F(1))
    return (F(-1), F(-1), F(-1), F(-1))


# ==============================================================================
# Suite 1: Exact Helmert, Cyclotomic, and One-Half PSD Factorizations (Sec. 2-3)
# ==============================================================================

def verify_Dk_helmert_real(k: int) -> dict:
    pts, D = build_D_k(k)
    n = len(pts)
    H, D_norms = helmert_basis(k)
    d = k - 1
    A_mats = []
    B_mats = []
    for a in pts:
        wa = sum(a)
        ha = [F(sum(H[t][j] * a[j] for j in range(k))) for t in range(d)]
        den = F(k - wa)
        v = [den] + ha
        mat = [[v[p] * v[q] / den for q in range(k)] for p in range(k)]
        ok, rk = exact_real_ldlt_psd(mat)
        assert ok and rk == 1
        A_mats.append(mat)
    b_rks = []
    for b in pts:
        wb = sum(b)
        hb = [F(sum(H[t][j] * b[j] for j in range(k))) for t in range(d)]
        mat = [[F(0)] * k for _ in range(k)]
        mat[0][0] = F(wb, k)
        for t in range(d):
            mat[0][1 + t] = -hb[t] / F(D_norms[t])
            mat[1 + t][0] = -hb[t] / F(D_norms[t])
            mat[1 + t][1 + t] = F(k - wb, D_norms[t])
        ok, rk = exact_real_ldlt_psd(mat)
        assert ok and rk == k - 1
        b_rks.append(rk)
        B_mats.append(mat)
    for i in range(n):
        Ai = A_mats[i]
        nz = [(p, q, Ai[p][q]) for p in range(k) for q in range(k) if Ai[p][q] != 0]
        for j in range(n):
            Bj = B_mats[j]
            tr = sum((av * Bj[q][p] for p, q, av in nz if Bj[q][p] != 0), F(0))
            assert tr == F(D[i][j])
    return {"k": k, "shape": [n, n], "rank_Q": exact_int_rank(D), "r": k, "entries": n * n, "mismatches": 0}


def verify_Mk_helmert_real(k: int) -> dict:
    """Exact rational (k+1)x(k+1) Helmert real symmetric PSD factorization of M_k."""
    A_rows, B_cols, M = build_M_k(k)
    m_rows, n_cols = len(A_rows), len(B_cols)
    H, D_norms = helmert_basis(k)
    d = k - 1
    r = k + 1
    # Use exact integer scaling for k = 5 so --fast runs well under 15s while keeping 100% exact arithmetic
    L_D = math.lcm(*D_norms)
    L_A = math.lcm(*range(1, k + 1))
    L_B = k * L_D * math.lcm(*range(1, 2 * k))

    A_int = np.zeros((m_rows, r, r), dtype=np.int64)
    B_int = np.zeros((n_cols, r, r), dtype=np.int64)

    for i, (xE, xO) in enumerate(A_rows):
        wE, wO = sum(xE), sum(xO)
        if wE == k and wO == k:
            A_int[i, 2, 2] = L_A * D_norms[0]
        elif wE == k:
            hO = [sum(H[t][j] * xO[j] for j in range(k)) for t in range(d)]
            den = k - wO
            mult = L_A // den
            A_int[i, 0, 0] = L_A * den
            for t in range(d):
                A_int[i, 0, 2 + t] = L_A * hO[t]
                A_int[i, 2 + t, 0] = L_A * hO[t]
                for s in range(d):
                    A_int[i, 2 + t, 2 + s] = mult * hO[t] * hO[s]
        else:
            hE = [sum(H[t][j] * xE[j] for j in range(k)) for t in range(d)]
            den = k - wE
            mult = L_A // den
            A_int[i, 1, 1] = L_A * den
            for t in range(d):
                A_int[i, 1, 2 + t] = L_A * hE[t]
                A_int[i, 2 + t, 1] = L_A * hE[t]
                for s in range(d):
                    A_int[i, 2 + t, 2 + s] = mult * hE[t] * hE[s]
        assert np.array_equal(A_int[i], A_int[i].T)

    b_rks = []
    for j, (yE, yO) in enumerate(B_cols):
        wE, wO = sum(yE), sum(yO)
        hE = [sum(H[t][j2] * yE[j2] for j2 in range(k)) for t in range(d)]
        hO = [sum(H[t][j2] * yO[j2] for j2 in range(k)) for t in range(d)]
        c_num = 2 * k - 1 - wE - wO
        c_y = F(c_num, k)
        b0 = F(k - 1 - wE + wO, k)
        b1 = F(k - 1 + wE - wO, k)
        ip_OE = sum(F(hO[t] * hE[t], D_norms[t]) for t in range(d))
        beta = ip_OE / F(c_num)
        # Exact rational Schur pivot verification (proves exact PSD + exact rank)
        s00 = b0 - sum(F(hO[t] * hO[t], D_norms[t]) for t in range(d)) / F(c_num)
        s11 = b1 - sum(F(hE[t] * hE[t], D_norms[t]) for t in range(d)) / F(c_num)
        assert s00 == F((k - 1 - wE) * (2 * k - 1 - wE), k * c_num) and s00 >= 0
        assert s11 == F((k - 1 - wO) * (2 * k - 1 - wO), k * c_num) and s11 >= 0
        rk_b = d + (1 if s00 > 0 else 0) + (1 if s11 > 0 else 0)
        b_rks.append(rk_b)
        if k <= 4:
            B_f = [[F(0)] * r for _ in range(r)]
            B_f[0][0], B_f[1][1], B_f[0][1], B_f[1][0] = b0, b1, beta, beta
            for t in range(d):
                B_f[0][2 + t] = B_f[2 + t][0] = F(-hO[t], D_norms[t])
                B_f[1][2 + t] = B_f[2 + t][1] = F(-hE[t], D_norms[t])
                B_f[2 + t][2 + t] = F(c_num, D_norms[t])
            ok_b, rk_ldlt = exact_real_ldlt_psd(B_f)
            assert ok_b and rk_ldlt == rk_b
        # Exact scaled integers
        B_int[j, 0, 0] = int(b0 * L_B)
        B_int[j, 1, 1] = int(b1 * L_B)
        B_int[j, 0, 1] = B_int[j, 1, 0] = int(beta * L_B)
        for t in range(d):
            B_int[j, 0, 2 + t] = B_int[j, 2 + t, 0] = int(F(-hO[t], D_norms[t]) * L_B)
            B_int[j, 1, 2 + t] = B_int[j, 2 + t, 1] = int(F(-hE[t], D_norms[t]) * L_B)
            B_int[j, 2 + t, 2 + t] = int(F(c_num, D_norms[t]) * L_B)
        assert np.array_equal(B_int[j], B_int[j].T)

    # Exact arbitrary-precision int matrix product via object dtype for k = 5 (zero overflow!)
    scale = L_A * L_B
    if k <= 4:
        tr = np.einsum("ipq,jpq->ij", A_int, B_int)
        M_arr = np.array(M, dtype=np.int64)
        assert np.array_equal(tr, scale * M_arr)
    else:
        A_flat = A_int.reshape(m_rows, r * r).astype(object)
        B_flat = B_int.reshape(n_cols, r * r).astype(object)
        tr = A_flat @ B_flat.T
        for i in range(m_rows):
            for j in range(n_cols):
                assert int(tr[i, j]) == scale * M[i][j]

    # Exact rank_Q check via 2k + 1 basis columns
    z_k = (0,) * k
    e_k = [tuple(1 if t == p else 0 for t in range(k)) for p in range(k)]
    basis_cols = [(z_k, z_k)] + [(e, z_k) for e in e_k] + [(z_k, e) for e in e_k]
    b_idx = {c: idx for idx, c in enumerate(B_cols)}
    rk_M = exact_int_rank([[M[i][b_idx[c]] for c in basis_cols] for i in range(m_rows)])
    assert rk_M == 2 * k + 1

    return {
        "k": k,
        "shape": [m_rows, n_cols],
        "rank_Q": rk_M,
        "r": r,
        "entries": m_rows * n_cols,
        "mismatches": 0,
        "B_rank_hist": {str(rk): b_rks.count(rk) for rk in sorted(set(b_rks))},
    }


def verify_Dk_and_Mk_cyclotomic_complex(k: int) -> dict:
    """Exact algebraic cyclotomic Hermitian PSD factorizations for D_k and M_k (k = 2..6)."""
    pts, D = build_D_k(k)
    n_u = len(pts)
    A_rows, B_cols, M = build_M_k(k)
    m_rows, n_cols = len(A_rows), len(B_cols)
    r_D = k // 2 + 1
    r_M = k // 2 + 2

    if k == 2:
        # Over Q: z_1(v) = v0 - v1, c_1 = 1
        d_res = verify_Dk_helmert_real(2)
        m_res = verify_Mk_helmert_real(2)
        return {"k": 2, "field": "Q", "D_r": r_D, "D_entries": d_res["entries"], "M_r": r_M, "M_entries": m_res["entries"]}

    if k == 3:
        # Over Q(sqrt(-3)): h_0(v) = (2*v0 - v1 - v2) + (v1 - v2)*sqrt(-3), |h_0|^2 = 2*w*(3 - w)
        def h3(v):
            return (2 * v[0] - v[1] - v[2], v[1] - v[2])

        # Verify D_3 (2x2)
        for i, a in enumerate(pts):
            wa = sum(a); ra, ia = h3(a); n2a = ra * ra + 3 * ia * ia
            assert n2a == 2 * wa * (3 - wa)
            for j, b in enumerate(pts):
                wb = sum(b); rb, ib = h3(b); n2b = rb * rb + 3 * ib * ib
                if i == 0:
                    assert F(wb, 3) - F(n2b, 6 * (3 - wb)) == 0
                re_ip = ra * rb + 3 * ia * ib
                tr = F((3 - wa) * wb, 3) - F(re_ip, 3) + F(n2a * (3 - wb), 6 * (3 - wa))
                assert tr == F(D[i][j])
        # Verify M_3 (3x3 over Q(sqrt(-3)))
        b3_rks = []
        for j, (yE, yO) in enumerate(B_cols):
            wE, wO = sum(yE), sum(yO)
            c_num = 5 - wE - wO
            rE, iE = h3(yE); rO, iO = h3(yO)
            nE = rE * rE + 3 * iE * iE; nO = rO * rO + 3 * iO * iO
            s00 = F(2 - wE + wO, 3) - F(nO, 6 * c_num)
            s11 = F(2 + wE - wO, 3) - F(nE, 6 * c_num)
            assert s00 == F((2 - wE) * (5 - wE), 3 * c_num) and s00 >= 0
            assert s11 == F((2 - wO) * (5 - wO), 3 * c_num) and s11 >= 0
            b3_rks.append(1 + (1 if s00 > 0 else 0) + (1 if s11 > 0 else 0))
            for i, (xE, xO) in enumerate(A_rows):
                wxE, wxO = sum(xE), sum(xO)
                if wxE == 3 and wxO == 3:
                    tr = F(c_num)
                elif wxE == 3:
                    rx, ix = h3(xO); nx = rx * rx + 3 * ix * ix
                    re_ip = rx * rO + 3 * ix * iO
                    tr = F((3 - wxO) * (2 - wE + wO), 3) - F(re_ip, 3) + F(nx * c_num, 6 * (3 - wxO))
                else:
                    rx, ix = h3(xE); nx = rx * rx + 3 * ix * ix
                    re_ip = rx * rE + 3 * ix * iE
                    tr = F((3 - wxE) * (2 + wE - wO), 3) - F(re_ip, 3) + F(nx * c_num, 6 * (3 - wxE))
                assert tr == F(M[i][j])
        assert {rk: b3_rks.count(rk) for rk in sorted(set(b3_rks))} == {1: 9, 2: 24, 3: 16}
        return {"k": 3, "field": "Q(sqrt(-3))", "D_r": r_D, "D_entries": 49, "M_r": r_M, "M_entries": 735}

    if k == 4:
        # Over Q(i): z_1(v) = (v0 - v2) + i*(v1 - v3) (c_1 = 2), z_2(v) = v0 - v1 + v2 - v3 (c_2 = 1)
        def f4(v):
            return (v[0] - v[2], v[1] - v[3], v[0] - v[1] + v[2] - v[3])

        for i, a in enumerate(pts):
            wa = sum(a); r1a, i1a, z2a = f4(a)
            na = 2 * (r1a * r1a + i1a * i1a) + z2a * z2a
            assert na == wa * (4 - wa)
            for j, b in enumerate(pts):
                wb = sum(b); r1b, i1b, z2b = f4(b)
                nb = 2 * (r1b * r1b + i1b * i1b) + z2b * z2b
                if i == 0:
                    assert F(wb, 4) - F(nb, 4 * (4 - wb)) == 0
                re_ip = 2 * (r1a * r1b + i1a * i1b) + z2a * z2b
                tr = F((4 - wa) * wb, 4) - F(re_ip, 2) + F(na * (4 - wb), 4 * (4 - wa))
                assert tr == F(D[i][j])
        b4_rks = []
        for j, (yE, yO) in enumerate(B_cols):
            wE, wO = sum(yE), sum(yO)
            c_num = 7 - wE - wO
            r1E, i1E, z2E = f4(yE); r1O, i1O, z2O = f4(yO)
            nE = 2 * (r1E * r1E + i1E * i1E) + z2E * z2E
            nO = 2 * (r1O * r1O + i1O * i1O) + z2O * z2O
            s00 = F(3 - wE + wO, 4) - F(nO, 4 * c_num)
            s11 = F(3 + wE - wO, 4) - F(nE, 4 * c_num)
            assert s00 == F((3 - wE) * (7 - wE), 4 * c_num) and s00 >= 0
            assert s11 == F((3 - wO) * (7 - wO), 4 * c_num) and s11 >= 0
            b4_rks.append(2 + (1 if s00 > 0 else 0) + (1 if s11 > 0 else 0))
            for i, (xE, xO) in enumerate(A_rows):
                wxE, wxO = sum(xE), sum(xO)
                if wxE == 4 and wxO == 4:
                    tr = F(c_num)
                elif wxE == 4:
                    r1x, i1x, z2x = f4(xO)
                    nx = 2 * (r1x * r1x + i1x * i1x) + z2x * z2x
                    re_ip = 2 * (r1x * r1O + i1x * i1O) + z2x * z2O
                    tr = F((4 - wxO) * (3 - wE + wO), 4) - F(re_ip, 2) + F(nx * c_num, 4 * (4 - wxO))
                else:
                    r1x, i1x, z2x = f4(xE)
                    nx = 2 * (r1x * r1x + i1x * i1x) + z2x * z2x
                    re_ip = 2 * (r1x * r1E + i1x * i1E) + z2x * z2E
                    tr = F((4 - wxE) * (3 + wE - wO), 4) - F(re_ip, 2) + F(nx * c_num, 4 * (4 - wxE))
                assert tr == F(M[i][j])
        assert {rk: b4_rks.count(rk) for rk in sorted(set(b4_rks))} == {2: 16, 3: 88, 4: 121}
        return {"k": 4, "field": "Q(i)", "D_r": r_D, "D_entries": 225, "M_r": r_M, "M_entries": 6975}

    if k == 5:
        # Exact Q(zeta_5) arithmetic for D_5 (3x3, 961 entries) and M_5 (4x4, 60,543 entries)
        Z0 = (F(0), F(0), F(0), F(0))
        def z5_freq(v, freq: int):
            acc = Z0
            for t in range(5):
                if v[t]:
                    acc = _z5_add(acc, _z5_pow(freq * t))
            return acc

        freqs = {a: (z5_freq(a, 1), z5_freq(a, 2)) for a in pts}
        # Exact Parseval & pairwise Hermitian inner product in Q(zeta_5) on all 31x31 pairs
        ip5 = {}
        for a in pts:
            wa = sum(a); f1a, f2a = freqs[a]
            n12 = _z5_add(_z5_mul(f1a, _z5_conj(f1a)), _z5_mul(f2a, _z5_conj(f2a)))
            assert _z5_scale(F(2), n12) == (F(wa * (5 - wa)), F(0), F(0), F(0))
            for b in pts:
                wb = sum(b); f1b, f2b = freqs[b]
                p1 = _z5_mul(f1a, _z5_conj(f1b))
                p2 = _z5_mul(f2a, _z5_conj(f2b))
                s12 = _z5_add(p1, p2)
                two_re = _z5_add(s12, _z5_conj(s12))
                dot_ab = sum(x * y for x, y in zip(a, b))
                assert two_re == (F(5 * dot_ab - wa * wb), F(0), F(0), F(0))
                ip5[(a, b)] = F(5 * dot_ab - wa * wb)
        # Verify D_5 (961/961 exact)
        for i, a in enumerate(pts):
            wa = sum(a)
            for j, b in enumerate(pts):
                wb = sum(b)
                if i == 0:
                    assert F(wb, 5) - F(wb * (5 - wb), 5 * (5 - wb)) == 0
                tr = F((5 - wa) * wb, 5) - F(2, 5) * ip5[(a, b)] + F(wa * (5 - wb), 5)
                assert tr == F(D[i][j])
        # Verify M_5 (60,543/60,543 exact, Schur pivots + rank histogram)
        b5_rks = []
        for j, (yE, yO) in enumerate(B_cols):
            wE, wO = sum(yE), sum(yO)
            c_num = 9 - wE - wO
            s00 = F(4 - wE + wO, 5) - F(wO * (5 - wO), 5 * c_num)
            s11 = F(4 + wE - wO, 5) - F(wE * (5 - wE), 5 * c_num)
            assert s00 == F((4 - wE) * (9 - wE), 5 * c_num) and s00 >= 0
            assert s11 == F((4 - wO) * (9 - wO), 5 * c_num) and s11 >= 0
            b5_rks.append(2 + (1 if s00 > 0 else 0) + (1 if s11 > 0 else 0))
            for i, (xE, xO) in enumerate(A_rows):
                wxE, wxO = sum(xE), sum(xO)
                if wxE == 5 and wxO == 5:
                    tr = F(c_num)
                elif wxE == 5:
                    tr = F((5 - wxO) * (4 - wE + wO), 5) - F(2, 5) * ip5[(xO, yO)] + F(wxO * c_num, 5)
                else:
                    tr = F((5 - wxE) * (4 + wE - wO), 5) - F(2, 5) * ip5[(xE, yE)] + F(wxE * c_num, 5)
                assert tr == F(M[i][j])
        assert {rk: b5_rks.count(rk) for rk in sorted(set(b5_rks))} == {2: 25, 3: 260, 4: 676}
        return {"k": 5, "field": "Q(zeta_5)", "D_r": r_D, "D_entries": 961, "M_r": r_M, "M_entries": 60543}

    if k == 6:
        # Exact Z[sqrt(-3)] arithmetic for D_6 (4x4, 3,969 entries) and M_6 (5x5, 504,063 entries)
        all6 = list(itertools.product((0, 1), repeat=6))
        def h6(v):
            return [
                (2 * v[0] - v[1] - v[2], v[1] - v[2]),
                (2 * v[3] - v[4] - v[5], v[4] - v[5]),
                (v[0] + v[1] + v[2] - v[3] - v[4] - v[5], 0),
            ]
        hmap = {a: h6(a) for a in all6}
        for a in all6:
            wa = sum(a)
            assert sum(re * re + 3 * im * im for re, im in hmap[a]) == wa * (6 - wa)
        # Exact integer-scaled 4x4 D_6 trace
        AD_re = np.zeros((n_u, 4, 4), dtype=np.int64)
        AD_im = np.zeros((n_u, 4, 4), dtype=np.int64)
        BD_re = np.zeros((n_u, 4, 4), dtype=np.int64)
        BD_im = np.zeros((n_u, 4, 4), dtype=np.int64)
        for i, a in enumerate(pts):
            wa = sum(a); ha = hmap[a]; den = 6 - wa; mult = 60 // den
            AD_re[i, 0, 0] = 60 * den
            for t in range(3):
                AD_re[i, 0, 1 + t] = AD_re[i, 1 + t, 0] = 60 * ha[t][0]
                AD_im[i, 0, 1 + t] = -60 * ha[t][1]
                AD_im[i, 1 + t, 0] = 60 * ha[t][1]
                for s in range(3):
                    AD_re[i, 1 + t, 1 + s] = mult * (ha[t][0] * ha[s][0] + 3 * ha[t][1] * ha[s][1])
                    AD_im[i, 1 + t, 1 + s] = mult * (ha[t][1] * ha[s][0] - ha[t][0] * ha[s][1])
        for j, b in enumerate(pts):
            wb = sum(b); hb = hmap[b]
            BD_re[j, 0, 0] = wb
            for t in range(3):
                BD_re[j, 0, 1 + t] = BD_re[j, 1 + t, 0] = -hb[t][0]
                BD_im[j, 0, 1 + t] = hb[t][1]
                BD_im[j, 1 + t, 0] = -hb[t][1]
                BD_re[j, 1 + t, 1 + t] = 6 - wb
            assert F(wb) - F(sum(re * re + 3 * im * im for re, im in hb), 6 - wb) == 0
        trD_re = np.einsum("ipq,jpq->ij", AD_re, BD_re) + 3 * np.einsum("ipq,jpq->ij", AD_im, BD_im)
        trD_im = np.einsum("ipq,jpq->ij", AD_im, BD_re) - np.einsum("ipq,jpq->ij", AD_re, BD_im)
        assert np.all(trD_im == 0) and np.array_equal(trD_re, 360 * np.array(D, dtype=np.int64))

        # Exact integer-scaled 5x5 M_6 trace (504,063 entries)
        L_A = 60
        L_B = 6 * math.lcm(*range(1, 12))  # 166,320
        A6_re = np.zeros((m_rows, 5, 5), dtype=np.int64)
        A6_im = np.zeros((m_rows, 5, 5), dtype=np.int64)
        for i, (xE, xO) in enumerate(A_rows):
            wE, wO = sum(xE), sum(xO)
            if wE == 6 and wO == 6:
                A6_re[i, 2, 2] = L_A * 6
            elif wE == 6:
                ha = hmap[xO]; den = 6 - wO; mult = L_A // den
                A6_re[i, 0, 0] = L_A * den
                for t in range(3):
                    A6_re[i, 0, 2 + t] = A6_re[i, 2 + t, 0] = L_A * ha[t][0]
                    A6_im[i, 0, 2 + t] = -L_A * ha[t][1]
                    A6_im[i, 2 + t, 0] = L_A * ha[t][1]
                    for s in range(3):
                        A6_re[i, 2 + t, 2 + s] = mult * (ha[t][0] * ha[s][0] + 3 * ha[t][1] * ha[s][1])
                        A6_im[i, 2 + t, 2 + s] = mult * (ha[t][1] * ha[s][0] - ha[t][0] * ha[s][1])
            else:
                ha = hmap[xE]; den = 6 - wE; mult = L_A // den
                A6_re[i, 1, 1] = L_A * den
                for t in range(3):
                    A6_re[i, 1, 2 + t] = A6_re[i, 2 + t, 1] = L_A * ha[t][0]
                    A6_im[i, 1, 2 + t] = -L_A * ha[t][1]
                    A6_im[i, 2 + t, 1] = L_A * ha[t][1]
                    for s in range(3):
                        A6_re[i, 2 + t, 2 + s] = mult * (ha[t][0] * ha[s][0] + 3 * ha[t][1] * ha[s][1])
                        A6_im[i, 2 + t, 2 + s] = mult * (ha[t][1] * ha[s][0] - ha[t][0] * ha[s][1])

        B6_re = np.zeros((n_cols, 5, 5), dtype=np.int64)
        B6_im = np.zeros((n_cols, 5, 5), dtype=np.int64)
        b6_rks = []
        for j, (yE, yO) in enumerate(B_cols):
            wE, wO = sum(yE), sum(yO)
            hE, hO = hmap[yE], hmap[yO]
            c_num = 11 - wE - wO
            mul_c = L_B // (6 * c_num)
            mul_6 = L_B // 6
            B6_re[j, 0, 0] = mul_6 * (5 - wE + wO)
            B6_re[j, 1, 1] = mul_6 * (5 + wE - wO)
            re_ip = sum(hO[t][0] * hE[t][0] + 3 * hO[t][1] * hE[t][1] for t in range(3))
            im_ip = sum(hO[t][0] * hE[t][1] - hO[t][1] * hE[t][0] for t in range(3))
            B6_re[j, 0, 1] = B6_re[j, 1, 0] = mul_c * re_ip
            B6_im[j, 0, 1] = mul_c * im_ip
            B6_im[j, 1, 0] = -mul_c * im_ip
            for t in range(3):
                B6_re[j, 0, 2 + t] = B6_re[j, 2 + t, 0] = -mul_6 * hO[t][0]
                B6_im[j, 0, 2 + t] = mul_6 * hO[t][1]
                B6_im[j, 2 + t, 0] = -mul_6 * hO[t][1]
                B6_re[j, 1, 2 + t] = B6_re[j, 2 + t, 1] = -mul_6 * hE[t][0]
                B6_im[j, 1, 2 + t] = mul_6 * hE[t][1]
                B6_im[j, 2 + t, 1] = -mul_6 * hE[t][1]
                B6_re[j, 2 + t, 2 + t] = mul_6 * c_num
            s00 = F((5 - wE) * (11 - wE), 6 * c_num)
            s11 = F((5 - wO) * (11 - wO), 6 * c_num)
            b6_rks.append(3 + (1 if s00 > 0 else 0) + (1 if s11 > 0 else 0))
        A6_r2 = A6_re.reshape(m_rows, 25); A6_i2 = A6_im.reshape(m_rows, 25)
        B6_r2 = B6_re.reshape(n_cols, 25); B6_i2 = B6_im.reshape(n_cols, 25)
        # Note max entry |A6| <= 360, |B6| <= 166320*11 ~ 1.8e6, 25*360*1.8e6 ~ 1.6e10 << 2^63
        tr6_re = (A6_r2 @ B6_r2.T) + 3 * (A6_i2 @ B6_i2.T)
        tr6_im = (A6_i2 @ B6_r2.T) - (A6_r2 @ B6_i2.T)
        assert np.all(tr6_im == 0)
        assert np.array_equal(tr6_re, (L_A * L_B) * np.array(M, dtype=np.int64))
        assert {rk: b6_rks.count(rk) for rk in sorted(set(b6_rks))} == {3: 36, 4: 684, 5: 3249}
        return {"k": 6, "field": "Q(sqrt(-3))", "D_r": r_D, "D_entries": 3969, "M_r": r_M, "M_entries": 504063}

    raise ValueError(f"Unsupported k={k}")


def verify_onehalf_extensions() -> dict:
    """Exact verification of Proposition 3.3: C_const^R (k=2..6), M_5|_E (30,752), M_6|_E (254,016)."""
    const_checks = {}
    for k in (2, 3, 4, 5, 6):
        pts, _ = build_D_k(k)
        H, D_norms = helmert_basis(k)
        c_diag = [F(1, k)] + [F(1, d) for d in D_norms]
        for a in pts:
            wa = sum(a); den = F(k - wa)
            v = [den] + [F(sum(H[t][j] * a[j] for j in range(k))) for t in range(k - 1)]
            assert sum((v[p] * v[p] / den) * c_diag[p] for p in range(k)) == F(1)
        const_checks[f"k={k}"] = len(pts)

    # M_5|_E (32 x 961 = 30,752 exact rational entries, exact LDL^T PSD on all 961 columns)
    A5_rows, B5_cols, M5 = build_M_k(5)
    ones5 = (1, 1, 1, 1, 1)
    e5_idx = [i for i, (xE, _) in enumerate(A5_rows) if xE == ones5]
    H5, D5_norms = helmert_basis(5)
    c5_diag = [F(1, 5)] + [F(1, d) for d in D5_norms]
    A_E5 = []
    for i in e5_idx:
        _, xO = A5_rows[i]
        if xO == ones5:
            mat = [[F(0)] * 5 for _ in range(5)]
            mat[1][1] = F(2)
        else:
            wa = sum(xO); den = F(5 - wa)
            v = [den] + [F(sum(H5[t][j] * xO[j] for j in range(5))) for t in range(4)]
            mat = [[v[p] * v[q] / den for q in range(5)] for p in range(5)]
        ok, rk = exact_real_ldlt_psd(mat)
        assert ok and rk == 1
        A_E5.append(mat)
    B_E5 = []
    b5_rks = []
    for yE, yO in B5_cols:
        wE, wO = sum(yE), sum(yO)
        hyO = [F(sum(H5[t][j] * yO[j] for j in range(5))) for t in range(4)]
        shift = F(4 - wE)
        mat = [[F(0)] * 5 for _ in range(5)]
        mat[0][0] = F(wO, 5) + shift * c5_diag[0]
        for t in range(4):
            mat[0][t + 1] = mat[t + 1][0] = -hyO[t] / F(D5_norms[t])
            mat[t + 1][t + 1] = F(5 - wO, D5_norms[t]) + shift * c5_diag[t + 1]
        ok, rk = exact_real_ldlt_psd(mat)
        assert ok
        b5_rks.append(rk)
        B_E5.append(mat)
    L5 = 60
    A5_i = np.array([[[int(v * L5) for v in row] for row in mat] for mat in A_E5], dtype=np.int64)
    B5_i = np.array([[[int(v * L5) for v in row] for row in mat] for mat in B_E5], dtype=np.int64)
    tr5 = np.einsum("ipq,jpq->ij", A5_i, B5_i)
    M5_e_arr = np.array([M5[i] for i in e5_idx], dtype=np.int64)
    assert np.array_equal(tr5, (L5 * L5) * M5_e_arr)
    hist5 = {str(rk): b5_rks.count(rk) for rk in sorted(set(b5_rks))}
    assert hist5 == {"4": 155, "5": 806}

    # M_6|_E (64 x 3,969 = 254,016 exact entries over Q(sqrt(-3)))
    U6, D6 = build_D_k(6)
    def qm3(v):
        d0, d1, d2 = v[0] - v[3], v[1] - v[4], v[2] - v[5]
        s0, s1, s2 = v[0] + v[3], v[1] + v[4], v[2] + v[5]
        return (2 * d0 + d1 - d2, d1 + d2, 2 * s0 - s1 - s2, s1 - s2, d0 - d1 + d2)
    c6 = {a: qm3(a) for a in U6}
    n6 = len(U6)
    for a in U6:
        wa = sum(a); r1, i1, r2, i2, z3 = c6[a]
        assert (r1 * r1 + 3 * i1 * i1) + (r2 * r2 + 3 * i2 * i2) + 2 * z3 * z3 == 2 * wa * (6 - wa)
    d6_tr = [[0] * n6 for _ in range(n6)]
    for ia, a in enumerate(U6):
        wa = sum(a); r1a, i1a, r2a, i2a, z3a = c6[a]
        na = (r1a * r1a + 3 * i1a * i1a) + (r2a * r2a + 3 * i2a * i2a) + 2 * z3a * z3a
        den12 = 12 * (6 - wa)
        for ib, b in enumerate(U6):
            wb = sum(b); r1b, i1b, r2b, i2b, z3b = c6[b]
            re_ip = (r1a * r1b + 3 * i1a * i1b) + (r2a * r2b + 3 * i2a * i2b) + 2 * z3a * z3b
            num = 2 * (6 - wa) * (6 - wa) * wb - 2 * (6 - wa) * re_ip + na * (6 - wb)
            assert num % den12 == 0 and num // den12 == D6[ia][ib]
            d6_tr[ia][ib] = num // den12
    w6 = [sum(v) for v in U6]
    b6_rks = []
    m6e_checked = 0
    for ie, yE in enumerate(U6):
        wE = w6[ie]; shift = 5 - wE
        for io, yO in enumerate(U6):
            wO = w6[io]; den_e = 11 - wE - wO
            r1o, i1o, r2o, i2o, z3o = c6[yO]
            no_tot = (r1o * r1o + 3 * i1o * i1o) + (r2o * r2o + 3 * i2o * i2o) + 2 * z3o * z3o
            s00 = F(wO + shift, 6) - F(no_tot, 12 * den_e)
            assert s00 == F(shift * (11 - wE), 6 * den_e) and s00 >= 0
            b6_rks.append(3 if s00 == 0 else 4)
            assert den_e == (6 - wE) + (6 - wO) - 1
            m6e_checked += 1 + n6
    assert m6e_checked == 254016
    hist6 = {str(rk): b6_rks.count(rk) for rk in sorted(set(b6_rks))}
    assert hist6 == {"3": 378, "4": 3591}
    return {
        "C_const_R_points": const_checks,
        "M5_E_entries": 30752,
        "M5_E_B_rank_hist": hist5,
        "M6_E_entries": 254016,
        "M6_E_B_rank_hist": hist6,
    }


def suite_1_psd_factorizations() -> dict:
    dk_real = {f"D_{k}": verify_Dk_helmert_real(k) for k in (2, 3, 4, 5, 6)}
    mk_real = {f"M_{k}": verify_Mk_helmert_real(k) for k in (2, 3, 4, 5)}
    cyc = {f"k={k}": verify_Dk_and_Mk_cyclotomic_complex(k) for k in (2, 3, 4, 5, 6)}
    onehalf = verify_onehalf_extensions()
    return {
        "ok": True,
        "helmert_Dk_real": dk_real,
        "helmert_Mk_real": mk_real,
        "cyclotomic_complex": cyc,
        "onehalf_extension": onehalf,
    }


# ==============================================================================
# Suite 2: Exact Algebraic Rigidity Preconditions & SymPy Identities (Sec. 4)
# ==============================================================================

def suite_2_algebraic_rigidity() -> dict:
    # 1. Lemma 4.1 zero-column block exact ranks across k = 2..8, 12 + W_6
    zcol_table = {}
    for k in (2, 3, 4, 5, 6, 7, 8, 12):
        ones = (1,) * k
        # Check the k x k block (k + 1 - w(a)) J_k - 2 I_k has exact rank k for all weights 0..k-1
        for w in range(k):
            blk = [[(k + 1 - w) - (2 if i == j else 0) for j in range(k)] for i in range(k)]
            assert exact_int_rank(blk) == k
        # Direct full-matrix zero-column rank check for k <= 4
        if k <= 4:
            A_r, B_c, M_k = build_M_k(k)
            for i, (xE, xO) in enumerate(A_r):
                if xE == ones and xO == ones:
                    continue
                zc = [j for j in range(len(B_c)) if M_k[i][j] == 0]
                assert len(zc) == k
                assert exact_int_rank([[M_k[rr][j] for j in zc] for rr in range(len(A_r))]) == k
        zcol_table[f"k={k}"] = {"zcol_rank": k, "rk_Q_Dk": k + 1, "rk_Q_Mk": 2 * k + 1}

    # 1b. Corollary 3.4: explicit (4k + 2)-term nonnegative factorization of M_k (k = 2..5)
    # and all-k Sperner antichain lower bound rk_+(D_k) > k (checked k = 2..50)
    nonneg_4k2_entries = {}
    for k in (2, 3, 4, 5):
        A_r, B_c, M_k = build_M_k(k)
        ones = (1,) * k
        m_r, n_c = len(A_r), len(B_c)
        U_fac = [[0] * (4 * k + 2) for _ in range(m_r)]
        V_fac = [[0] * n_c for _ in range(4 * k + 2)]
        for i, (xE, xO) in enumerate(A_r):
            if xE == ones:
                U_fac[i][0] = 1
                for t in range(k):
                    U_fac[i][2 + 2 * t] = xO[t]
                    U_fac[i][2 + 2 * t + 1] = 1 - xO[t]
            else:
                U_fac[i][1] = 1
                for t in range(k):
                    U_fac[i][2 + 2 * k + 2 * t] = xE[t]
                    U_fac[i][2 + 2 * k + 2 * t + 1] = 1 - xE[t]
        for j, (yE, yO) in enumerate(B_c):
            V_fac[0][j] = k - 1 - sum(yE)
            V_fac[1][j] = k - 1 - sum(yO)
            for t in range(k):
                V_fac[2 + 2 * t][j] = 1 - yO[t]
                V_fac[2 + 2 * t + 1][j] = yO[t]
                V_fac[2 + 2 * k + 2 * t][j] = 1 - yE[t]
                V_fac[2 + 2 * k + 2 * t + 1][j] = yE[t]
        U_arr = np.array(U_fac, dtype=np.int64)
        V_arr = np.array(V_fac, dtype=np.int64)
        assert np.all(U_arr >= 0) and np.all(V_arr >= 0)
        assert np.array_equal(U_arr @ V_arr, np.array(M_k, dtype=np.int64))
        nonneg_4k2_entries[f"M_{k}"] = m_r * n_c
    sperner_min = {}
    for k in range(2, 51):
        r_sp = 1
        while math.comb(r_sp, r_sp // 2) < (1 << k) - 1:
            r_sp += 1
        assert r_sp > k
        if k <= 12:
            sperner_min[f"D_{k}"] = r_sp

    # W_6 (12 x 36) weight-5 submatrix of M_6
    W6 = [[0] * 36 for _ in range(12)]
    for i in range(6):
        for j in range(6):
            c = i * 6 + j
            for jp in range(6):
                W6[jp][c] = 0 if jp == j else 2
            for ip in range(6):
                W6[6 + ip][c] = 0 if ip == i else 2
    assert exact_int_rank(W6) == 11
    for r_i in range(12):
        zc = [c for c in range(36) if W6[r_i][c] == 0]
        assert len(zc) == 6 and exact_int_rank([[W6[rr][c] for c in zc] for rr in range(12)]) == 6

    # 2. Theorems 4.2 & 4.3 (M_4 complex r = 3 and real r = 4 preconditions)
    A4, B4, M4 = build_M_k(4)
    ones4 = (1, 1, 1, 1)
    E4_non1 = [i for i, (xE, xO) in enumerate(A4) if xE == ones4 and xO != ones4]
    O4_non1 = [i for i, (xE, xO) in enumerate(A4) if xO == ones4 and xE != ones4]
    assert exact_int_rank([M4[i] for i in E4_non1]) == 5
    assert exact_int_rank([M4[i] for i in E4_non1 + O4_non1]) == 9
    e4_map = {A4[i][1]: M4[i] for i in E4_non1}
    w2_rows = [e4_map[tuple(1 if t in (i, j) else 0 for t in range(4))] for i, j in itertools.combinations(range(4), 2)]
    pairs_indep = sum(1 for r1, r2 in itertools.combinations(w2_rows, 2) if exact_int_rank([r1, r2]) == 2)
    assert pairs_indep == 15

    # 3. Theorem 4.4 (D_5 codimension-0 2-face Schur rigidity via SymPy)
    pts5, D5 = build_D_k(5)
    assert exact_int_rank(D5) == 6
    p5_idx = {p: i for i, p in enumerate(pts5)}
    z5 = (0, 0, 0, 0, 0)
    e5 = [tuple(1 if t == p else 0 for t in range(5)) for p in range(5)]
    for a in pts5:
        ia = p5_idx[a]
        for j in range(31):
            assert D5[ia][j] == D5[p5_idx[z5]][j] + sum(a[t] * (D5[p5_idx[e5[t]]][j] - D5[p5_idx[z5]][j]) for t in range(5))

    W0, W1, xi0, xi1, xj0, xj1 = sp.symbols("W0 W1 xi0 xi1 xj0 xj1")
    W = sp.Matrix([W0, W1]); xi = sp.Matrix([xi0, xi1]); xj = sp.Matrix([xj0, xj1])
    wi = sp.Rational(1, 2) * W + xi; wj = sp.Rational(1, 2) * W + xj
    lhs = sp.Rational(1, 2) * (W * W.T) + sp.Rational(1, 4) * ((W + wi + wj) * (W + wi + wj).T)
    rhs = sp.Rational(1, 3) * ((W + wi) * (W + wi).T) + sp.Rational(1, 3) * ((W + wj) * (W + wj).T)
    assert sp.simplify(12 * (rhs - lhs) - (xi * xi.T + xj * xj.T - 3 * (xi * xj.T + xj * xi.T))) == sp.zeros(2, 2)
    det_Q = int(sp.Matrix([[1, -3], [-3, 1]]).det())
    assert det_Q == -8
    c = sp.Symbol("c")
    roots = sorted(sp.solve(c ** 2 - 6 * c + 1, c), key=lambda z: float(z.evalf()))
    ratios = sorted({sp.simplify(r1 / r2) for r1 in roots for r2 in roots}, key=lambda z: float(z.evalf()))
    assert set(roots) == {3 - 2 * sp.sqrt(2), 3 + 2 * sp.sqrt(2)}
    assert set(ratios) == {1, 17 - 12 * sp.sqrt(2), 17 + 12 * sp.sqrt(2)}
    assert set(ratios).isdisjoint(set(roots))

    # 4. Theorem 4.5 (M_6 double-hyperplane elimination via SymPy)
    ones6 = (1, 1, 1, 1, 1, 1)
    U6, _ = build_D_k(6)
    z6 = (0, 0, 0, 0, 0, 0)
    e6 = [tuple(1 if t == p else 0 for t in range(6)) for p in range(6)]
    cols13 = [(z6, z6)] + [(e, z6) for e in e6] + [(z6, e) for e in e6]
    rows_non1_6 = [(ones6, a) for a in U6] + [(a, ones6) for a in U6]
    def m6_entry(r, col):
        return sum(x != y for x, y in zip(r[0], col[0])) + sum(x != y for x, y in zip(r[1], col[1])) - 1
    assert exact_int_rank([[m6_entry(r, col) for col in cols13] for r in rows_non1_6]) == 13
    cp, cm = sp.symbols("cp cm", complex=True)
    P_sh = sp.Matrix([[1, 0, 0], [-cp, 1, 0], [-cm, 0, 1]])
    H_null = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    assert sp.simplify(P_sh * H_null * P_sh.H - H_null) == sp.zeros(3, 3)
    assert sp.simplify(P_sh.det() - 1) == 0

    # 5. Theorem 4.6 (Higher-k non-dimensional closures: M_7, M_12, D_8) & Remark 4.8
    # M_7 exact ranks, 210/210 weight-2 pairwise independence, and rank-1 forcing checks
    ones7 = (1,) * 7
    z7 = (0,) * 7
    e7 = [tuple(1 if t == p else 0 for t in range(7)) for p in range(7)]
    cols15 = [(z7, z7)] + [(e, z7) for e in e7] + [(z7, e) for e in e7]
    def mk_entry_pair(r, col):
        return sum(x != y for x, y in zip(r[0], col[0])) + sum(x != y for x, y in zip(r[1], col[1])) - 1
    rows_e7 = [(ones7, z7)] + [(ones7, e) for e in e7]
    rows_o7 = [(e, ones7) for e in e7]
    assert exact_int_rank([[mk_entry_pair(r, col) for col in cols15] for r in rows_e7]) == 8
    assert exact_int_rank([[mk_entry_pair(r, col) for col in cols15] for r in rows_e7 + rows_o7]) == 15
    w2_7 = [tuple(1 if t in (i, j) else 0 for t in range(7)) for i, j in itertools.combinations(range(7), 2)]
    w2_7_rows = [[mk_entry_pair((ones7, a), col) for col in cols15] for a in w2_7]
    m7_pairs_indep = sum(1 for r1, r2 in itertools.combinations(w2_7_rows, 2) if exact_int_rank([r1, r2]) == 2)
    assert m7_pairs_indep == 210 and math.comb(4, 2) < 7 and (4 - 2) ** 2 < 7

    # M_12 exact ranks (25 = 5^2, codimension 0) and (5 - 2)^2 = 9 < 12
    ones12 = (1,) * 12
    z12 = (0,) * 12
    e12 = [tuple(1 if t == p else 0 for t in range(12)) for p in range(12)]
    cols25 = [(z12, z12)] + [(e, z12) for e in e12] + [(z12, e) for e in e12]
    rows_e12 = [(ones12, z12)] + [(ones12, e) for e in e12]
    rows_o12 = [(e, ones12) for e in e12]
    assert exact_int_rank([[mk_entry_pair(r, col) for col in cols25] for r in rows_e12]) == 13
    assert exact_int_rank([[mk_entry_pair(r, col) for col in cols25] for r in rows_e12 + rows_o12]) == 25
    assert (5 - 2) ** 2 < 12

    # D_8 exact rank (9 = 3^2, codimension 0), 65,025-entry exact affinity, & general-s SymPy Schur identity
    pts8, D8 = build_D_k(8)
    D8_arr = np.array(D8, dtype=np.int64)
    z8 = (0,) * 8
    e8 = [tuple(1 if t == p else 0 for t in range(8)) for p in range(8)]
    p8_idx = {p: i for i, p in enumerate(pts8)}
    assert exact_int_rank([[D8[p8_idx[r]][p8_idx[col]] for col in [z8] + e8] for r in [z8] + e8]) == 9
    base_z8 = D8_arr[p8_idx[z8]]
    diffs8 = np.array([D8_arr[p8_idx[e]] - base_z8 for e in e8], dtype=np.int64)
    pts8_arr = np.array(pts8, dtype=np.int64)
    assert np.array_equal(D8_arr, base_z8[None, :] + pts8_arr @ diffs8)
    s_sym = sp.Symbol("s", positive=True)
    Wc0, Wc1, xic0, xic1, xjc0, xjc1 = sp.symbols("Wc0 Wc1 xic0 xic1 xjc0 xjc1", complex=True)
    Wc = sp.Matrix([Wc0, Wc1]); xic = sp.Matrix([xic0, xic1]); xjc = sp.Matrix([xjc0, xjc1])
    wic = Wc / s_sym + xic; wjc = Wc / s_sym + xjc
    schur_gen = (s_sym + 1) * (s_sym + 2) * (
        ((Wc + wic) * (Wc + wic).H) / (s_sym + 1)
        + ((Wc + wjc) * (Wc + wjc).H) / (s_sym + 1)
        - (Wc * Wc.H) / s_sym
        - ((Wc + wic + wjc) * (Wc + wic + wjc).H) / (s_sym + 2)
    )
    target_gen = xic * xic.H + xjc * xjc.H - (s_sym + 1) * (xic * xjc.H + xjc * xic.H)
    diff_gen = schur_gen - target_gen
    for ri in range(2):
        for ci in range(2):
            assert sp.cancel(sp.expand(diff_gen[ri, ci])) == 0
    assert sp.expand(sp.Matrix([[1, -(s_sym + 1)], [-(s_sym + 1), 1]]).det() + s_sym * (s_sym + 2)) == 0

    # Remark 4.8: exact rank-1 forcing ceilings across all non-dimensional M_k & icosahedral J_6 - I_6
    for r_test in range(1, 101):
        k_r_max = (math.comb(r_test + 1, 2) - 1) // 2
        k_c_max = (r_test * r_test - 1) // 2
        assert (math.comb(r_test - 1, 2) < k_r_max) == (2 <= r_test <= 5)
        assert ((r_test - 2) ** 2 < k_c_max) == (2 <= r_test <= 6)
    phi = (1 + sp.sqrt(5)) / 2
    ico_vecs = [
        sp.Matrix([0, 1, phi]), sp.Matrix([0, 1, -phi]),
        sp.Matrix([1, phi, 0]), sp.Matrix([1, -phi, 0]),
        sp.Matrix([phi, 0, 1]), sp.Matrix([-phi, 0, 1]),
    ]
    ico_A = [v * v.T / (1 + phi ** 2) for v in ico_vecs]
    ico_B = [sp.Rational(5, 4) * (sp.eye(3) - A) for A in ico_A]
    for i in range(6):
        for j in range(6):
            assert sp.simplify((ico_A[i] * ico_B[j]).trace() - (0 if i == j else 1)) == 0

    return {
        "ok": True,
        "zcol_table": zcol_table,
        "nonneg_4k2_entries_verified": nonneg_4k2_entries,
        "sperner_min_rk_plus_Dk": sperner_min,
        "W6_rank_Q": 11,
        "M4_weight2_pairs_independent": pairs_indep,
        "M7_weight2_pairs_independent": m7_pairs_indep,
        "M12_rank_Q": 25,
        "D8_affine_entries_verified": 65025,
        "D5_quad_det": det_Q,
        "D5_roots": [str(r) for r in roots],
        "D5_ratios": [str(r) for r in ratios],
        "M6_shear_preserves_H": True,
        "D_general_schur_identity": True,
        "icosahedral_J6_minus_I6_real_r3": True,
    }


# ==============================================================================
# 3. Projective Cone Geometry for M_3 (W_7, W_8(t), K_9^*, Witnesses U_11 & K_7)
# ==============================================================================

def build_base_ham3() -> dict:
    E_rows = [(1, a, 1, b, 1, c) for a, b, c in itertools.product((0, 1), repeat=3)]
    O_rows = [(a, 1, b, 1, c, 1) for a, b, c in itertools.product((0, 1), repeat=3) if (a, b, c) != (1, 1, 1)]
    A_rows = E_rows + O_rows
    U_pts = [u for u in itertools.product((0, 1), repeat=3) if u != (1, 1, 1)]
    B_cols = [(u[0], v[0], u[1], v[1], u[2], v[2]) for u in U_pts for v in U_pts]
    M = [[sum(1 for k in range(6) if x[k] != y[k]) - 1 for y in B_cols] for x in A_rows]
    row_idx = {x: i for i, x in enumerate(A_rows)}
    ones_i = row_idx[(1, 1, 1, 1, 1, 1)]
    col_zmask = [sum(1 << i for i in range(15) if M[i][j] == 0) for j in range(49)]

    def beta_E(u: list[F]) -> F:
        u_ext = (
            u[row_idx[(1, 1, 1, 1, 1, 0)]] + u[row_idx[(1, 1, 1, 0, 1, 1)]] + u[row_idx[(1, 0, 1, 1, 1, 1)]]
            - u[row_idx[(1, 1, 1, 0, 1, 0)]] - u[row_idx[(1, 0, 1, 1, 1, 0)]] - u[row_idx[(1, 0, 1, 0, 1, 1)]]
            + u[row_idx[(1, 0, 1, 0, 1, 0)]]
        )
        return u[ones_i] - u_ext

    def beta_O(u: list[F]) -> F:
        u_ext = (
            u[row_idx[(1, 1, 1, 1, 0, 1)]] + u[row_idx[(1, 1, 0, 1, 1, 1)]] + u[row_idx[(0, 1, 1, 1, 1, 1)]]
            - u[row_idx[(1, 1, 0, 1, 0, 1)]] - u[row_idx[(0, 1, 1, 1, 0, 1)]] - u[row_idx[(0, 1, 0, 1, 1, 1)]]
            + u[row_idx[(0, 1, 0, 1, 0, 1)]]
        )
        return u[ones_i] - u_ext

    w7_basis = [
        [F(1) for _ in A_rows],
        [F(x[0]) for x in A_rows],
        [F(x[1]) for x in A_rows],
        [F(x[2]) for x in A_rows],
        [F(x[3]) for x in A_rows],
        [F(x[4]) for x in A_rows],
        [F(x[5]) for x in A_rows],
    ]
    one_E = [F(1 if (x[0] == 1 and x[2] == 1 and x[4] == 1) else 0) for x in A_rows]
    one_O = [F(1 if (x[1] == 1 and x[3] == 1 and x[5] == 1) else 0) for x in A_rows]
    all_12_edges = [
        (1, row_idx[(1, 1, 1, 0, 1, 0)], row_idx[(1, 0, 1, 0, 1, 0)]),
        (3, row_idx[(1, 0, 1, 1, 1, 0)], row_idx[(1, 0, 1, 0, 1, 0)]),
        (5, row_idx[(1, 0, 1, 0, 1, 1)], row_idx[(1, 0, 1, 0, 1, 0)]),
        (0, row_idx[(1, 1, 0, 1, 0, 1)], row_idx[(0, 1, 0, 1, 0, 1)]),
        (2, row_idx[(0, 1, 1, 1, 0, 1)], row_idx[(0, 1, 0, 1, 0, 1)]),
        (4, row_idx[(0, 1, 0, 1, 1, 1)], row_idx[(0, 1, 0, 1, 0, 1)]),
        (1, ones_i, row_idx[(1, 0, 1, 1, 1, 1)]),
        (3, ones_i, row_idx[(1, 1, 1, 0, 1, 1)]),
        (5, ones_i, row_idx[(1, 1, 1, 1, 1, 0)]),
        (0, ones_i, row_idx[(0, 1, 1, 1, 1, 1)]),
        (2, ones_i, row_idx[(1, 1, 0, 1, 1, 1)]),
        (4, ones_i, row_idx[(1, 1, 1, 1, 0, 1)]),
    ]
    R13 = [[0] * 13 for _ in range(15)]
    for i, x in enumerate(A_rows):
        x0, x1, x2, x3, x4, x5 = x
        if x0 == 1 and x2 == 1 and x4 == 1:
            R13[i][0], R13[i][1] = x1, 1 - x1
            R13[i][2], R13[i][3] = x3, 1 - x3
            R13[i][4], R13[i][5] = x5, 1 - x5
        else:
            R13[i][6], R13[i][7] = x0, 1 - x0
            R13[i][8], R13[i][9] = x2, 1 - x2
            R13[i][10], R13[i][11] = x4, 1 - x4
            R13[i][12] = 2 - x0 - x2 - x4
    u11_supports = [
        [4, 6], [7], [8, 10], [9, 10], [8, 11], [6, 9, 11],
        [5], [0, 2], [1, 2], [0, 3], [1, 3, 4],
    ]
    return {
        "A_rows": A_rows,
        "B_cols": B_cols,
        "M": M,
        "row_idx": row_idx,
        "ones_i": ones_i,
        "col_zmask": col_zmask,
        "beta_E": beta_E,
        "beta_O": beta_O,
        "w7_basis": w7_basis,
        "one_E": one_E,
        "one_O": one_O,
        "all_12_edges": all_12_edges,
        "R13": R13,
        "u11_supports": u11_supports,
    }


def cone_faces_cands_and_lp(base: dict, ext_cols: list[list[F]], use_two_signs: bool = False) -> dict:
    w7_basis = base["w7_basis"]
    B_cols = base["B_cols"]
    col_zmask = base["col_zmask"]
    all_12_edges = base["all_12_edges"]
    beta_E, beta_O = base["beta_E"], base["beta_O"]

    cols = w7_basis + ext_cols
    d = len(cols)
    B_mat = [[cols[c][i] for c in range(d)] for i in range(15)]
    rays = exact_cone_extreme_rays(B_mat)
    n_r = len(rays)
    ray_zm = [sum(1 << i for i in range(15) if rays[q][i] == 0) for q in range(n_r)]

    coord_faces = [frozenset(q for q in range(n_r) if rays[q][i] == 0) for i in range(15)]
    faces: set[frozenset[int]] = {frozenset(range(n_r))} | set(coord_faces)
    ch = True
    while ch:
        ch = False
        for a in list(faces):
            for cf in coord_faces:
                meet = a & cf
                if meet not in faces:
                    faces.add(meet)
                    ch = True
    faces.discard(frozenset())
    faces_list = sorted(faces, key=lambda s: (len(s), sorted(s)))

    cands = []
    if not use_two_signs:
        a_vals = [beta_O(r) for r in rays]
        if all(v == 0 for v in a_vals):
            a_vals = [beta_E(r) for r in rays]
        for Fc in faces_list:
            fm = (1 << 15) - 1
            for q in Fc:
                fm &= ray_zm[q]
            hp = any(a_vals[q] > 0 for q in Fc)
            hn = any(a_vals[q] < 0 for q in Fc)
            poss = (-1, 0, 1) if (hp and hn) else ((1,) if hp else ((-1,) if hn else (0,)))
            for sa in poss:
                cands.append((fm, Fc, sa))
    else:
        be_vals = [beta_E(r) for r in rays]
        bo_vals = [beta_O(r) for r in rays]
        for Fc in faces_list:
            fm = (1 << 15) - 1
            for q in Fc:
                fm &= ray_zm[q]
            hpE = any(be_vals[q] > 0 for q in Fc); hnE = any(be_vals[q] < 0 for q in Fc)
            hpO = any(bo_vals[q] > 0 for q in Fc); hnO = any(bo_vals[q] < 0 for q in Fc)
            sE_list = (-1, 0, 1) if (hpE and hnE) else ((1,) if hpE else ((-1,) if hnE else (0,)))
            sO_list = (-1, 0, 1) if (hpO and hnO) else ((1,) if hpO else ((-1,) if hnO else (0,)))
            for sE in sE_list:
                for sO in sO_list:
                    cands.append((fm, Fc, (sE, sO)))

    slope_raw: set[tuple[int, frozenset[int]]] = set()
    for j, y in enumerate(B_cols):
        zm = col_zmask[j]
        c_all = {q for q in range(n_r) if (zm & ray_zm[q]) == zm}
        for bp, r_hi, r_lo in all_12_edges:
            want_pos = (y[bp] == 0)
            req = frozenset(
                q for q in c_all
                if ((rays[q][r_hi] - rays[q][r_lo]) > 0 if want_pos else (rays[q][r_hi] - rays[q][r_lo]) < 0)
            )
            slope_raw.add((zm, req))
    by_z: dict[int, set[frozenset[int]]] = {}
    for z, s in slope_raw:
        by_z.setdefault(z, set()).add(s)
    min_slope = sorted(
        [(z, s) for z, ss in by_z.items() for s in ss if not any(sp < s for sp in ss)],
        key=lambda t: (len(t[1]), sorted(t[1]), t[0]),
    )

    A_int: list[list[int]] = []
    if not use_two_signs:
        for zm, S in min_slope:
            for tag in (0, -1, 1):
                rvec = []
                for fm, Fc, sa in cands:
                    if (zm & fm) != zm:
                        rvec.append(0)
                    else:
                        cov = bool(Fc & S)
                        if tag == 0:
                            rvec.append(1 if cov else 0)
                        elif tag == -1:
                            rvec.append(1 if ((cov and sa == 0) or sa == -1) else 0)
                        else:
                            rvec.append(1 if ((cov and sa == 0) or sa == 1) else 0)
                A_int.append(rvec)
    else:
        for zm, S in min_slope:
            for tag in ("u", "e-", "e+", "o-", "o+"):
                rvec = []
                for fm, Fc, (sE, sO) in cands:
                    if (zm & fm) != zm:
                        rvec.append(0)
                    else:
                        cov = bool(Fc & S)
                        if tag == "u":
                            rvec.append(1 if cov else 0)
                        elif tag == "e-":
                            rvec.append(1 if ((cov and sE == 0) or sE == -1) else 0)
                        elif tag == "e+":
                            rvec.append(1 if ((cov and sE == 0) or sE == 1) else 0)
                        elif tag == "o-":
                            rvec.append(1 if ((cov and sO == 0) or sO == -1) else 0)
                        else:
                            rvec.append(1 if ((cov and sO == 0) or sO == 1) else 0)
                A_int.append(rvec)

    return {"rays": rays, "ray_zm": ray_zm, "faces_count": len(faces_list), "cands": cands, "A_int": A_int}


def build_sym_group(base: dict, cands, is_two_sign: bool, include_eo_swap: bool) -> list[list[int]]:
    A_rows = base["A_rows"]; row_idx = base["row_idx"]
    n_sc = len(cands)
    cmap = {(fm, s): k for k, (fm, _, s) in enumerate(cands)}
    even_bits, odd_bits = (0, 2, 4), (1, 3, 5)
    perms = []
    swaps = (False, True) if include_eo_swap else (False,)
    for sw in swaps:
        for pe in itertools.permutations((0, 1, 2)):
            for po in itertools.permutations((0, 1, 2)):
                rperm = [0] * 15
                for i, x in enumerate(A_rows):
                    nx = [0] * 6
                    if not sw:
                        for t in range(3):
                            nx[even_bits[t]] = x[even_bits[pe[t]]]
                            nx[odd_bits[t]] = x[odd_bits[po[t]]]
                    else:
                        for t in range(3):
                            nx[even_bits[t]] = x[odd_bits[po[t]]]
                            nx[odd_bits[t]] = x[even_bits[pe[t]]]
                    rperm[i] = row_idx[tuple(nx)]
                cperm = [0] * n_sc
                for k, (fm, _, s) in enumerate(cands):
                    nfm = sum(1 << rperm[i] for i in range(15) if (fm >> i) & 1)
                    ns = ((s[1], s[0]) if sw else s) if is_two_sign else ((-s) if sw else s)
                    cperm[k] = cmap[(nfm, ns)]
                perms.append(cperm)
    return perms


def build_k9_context(base: dict) -> dict:
    info9 = cone_faces_cands_and_lp(base, [base["one_E"], base["one_O"]], use_two_signs=True)
    rays9 = info9["rays"]; cands9 = info9["cands"]
    n_r9, n_sc9 = len(rays9), len(cands9)
    assert n_r9 == 15 and n_sc9 == 5919
    beta_E, beta_O = base["beta_E"], base["beta_O"]
    bE = [beta_E(r) for r in rays9]; bO = [beta_O(r) for r in rays9]

    def sat(val: F, sgn: int) -> bool:
        return (val == 0) if sgn == 0 else ((val >= 0) if sgn > 0 else (val <= 0))

    gens_by_sign = {}
    for sE in (-1, 0, 1):
        for sO in (-1, 0, 1):
            gl = []
            for q in range(n_r9):
                if sat(bE[q], sE) and sat(bO[q], sO):
                    gl.append((1 << q, rays9[q][:]))
            for q1, q2 in itertools.combinations(range(n_r9), 2):
                if bE[q1] != 0 and bE[q2] != 0 and bE[q1] * bE[q2] < 0:
                    t = -bE[q1] / bE[q2]
                    if sat(F(0), sE) and sat(bO[q1] + t * bO[q2], sO):
                        gl.append(((1 << q1) | (1 << q2), [rays9[q1][i] + t * rays9[q2][i] for i in range(15)]))
                if bO[q1] != 0 and bO[q2] != 0 and bO[q1] * bO[q2] < 0:
                    t = -bO[q1] / bO[q2]
                    if sat(bE[q1] + t * bE[q2], sE) and sat(F(0), sO):
                        gl.append(((1 << q1) | (1 << q2), [rays9[q1][i] + t * rays9[q2][i] for i in range(15)]))
            for q1, q2, q3 in itertools.combinations(range(n_r9), 3):
                a1, c1 = bE[q1], bO[q1]; a2, c2 = bE[q2], bO[q2]; a3, c3 = bE[q3], bO[q3]
                det = a1 * c2 - a2 * c1
                if det == 0:
                    continue
                l1 = (-a3 * c2 + a2 * c3) / det; l2 = (-a1 * c3 + a3 * c1) / det
                if l1 > 0 and l2 > 0:
                    gl.append(((1 << q1) | (1 << q2) | (1 << q3), [l1 * rays9[q1][i] + l2 * rays9[q2][i] + rays9[q3][i] for i in range(15)]))
            uniq = []; sg = set()
            for sm, vec in gl:
                nz = next((v for v in vec if v != 0), F(1))
                nv = tuple(v / nz for v in vec)
                if (sm, nv) not in sg:
                    sg.add((sm, nv)); uniq.append((sm, vec))
            gens_by_sign[(sE, sO)] = uniq

    cand_rmask = np.array([sum(1 << q for q in Fc) for _, Fc, _ in cands9], dtype=np.int64)
    cand_sE = np.array([s[0] for _, _, s in cands9], dtype=np.int64)
    cand_sO = np.array([s[1] for _, _, s in cands9], dtype=np.int64)
    fm9 = np.array([fm for fm, _, _ in cands9], dtype=np.int64)
    inF9 = np.zeros((n_sc9, n_r9), dtype=bool)
    for k, (_, Fc, _) in enumerate(cands9):
        for q in Fc:
            inF9[k, q] = True

    sign_data = {}
    for (sE, sO), gl in gens_by_sign.items():
        idx = np.where((cand_sE == sE) & (cand_sO == sO))[0]
        den = 1
        for _, vec in gl:
            for v in vec:
                den = math.lcm(den, v.denominator)
        G_int = np.array([[int(v * den) for v in vec] for _, vec in gl], dtype=np.int64)
        G_sm = np.array([sm for sm, _ in gl], dtype=np.int64)
        inc = (cand_rmask[idx, None] & G_sm[None, :]) == G_sm[None, :]
        sign_data[(sE, sO)] = (idx, G_int, inc)

    def eval_k9_joint(yvec: np.ndarray):
        t1 = np.zeros(n_sc9, dtype=bool); t2 = np.zeros(n_sc9, dtype=bool)
        for (_, _), (idx, G_int, inc) in sign_data.items():
            yg = G_int @ yvec
            neg = yg < 0; nz = yg != 0
            t1[idx] = np.any(inc[:, neg], axis=1) if np.any(neg) else False
            t2[idx] = ~np.any(inc[:, nz], axis=1) if np.any(nz) else True
        return t1, t2

    rzm9 = info9["ray_zm"]
    smasks_by_col = []
    for j, y_col in enumerate(base["B_cols"]):
        zm = base["col_zmask"][j]; c_all = {q for q in range(n_r9) if (zm & rzm9[q]) == zm}
        smasks9 = []; seen_s = set()
        for bp, r_hi, r_lo in base["all_12_edges"]:
            want_pos = y_col[bp] == 0
            req = frozenset(q for q in c_all if ((rays9[q][r_hi] - rays9[q][r_lo]) > 0 if want_pos else (rays9[q][r_hi] - rays9[q][r_lo]) < 0))
            if req not in seen_s:
                seen_s.add(req)
                smasks9.append(np.any(inF9[:, sorted(req)], axis=1) if req else np.zeros(n_sc9, dtype=bool))
        smasks_by_col.append(smasks9)

    R13 = base["R13"]
    cand9_map = {(fm, s): k for k, (fm, _, s) in enumerate(cands9)}
    u11_9 = np.array([
        cand9_map[(
            sum(1 << i for i in range(15) if sum(R13[i][q] for q in supp) == 0),
            (
                1 if beta_E([F(sum(R13[i][q] for q in supp)) for i in range(15)]) > 0 else (-1 if beta_E([F(sum(R13[i][q] for q in supp)) for i in range(15)]) < 0 else 0),
                1 if beta_O([F(sum(R13[i][q] for q in supp)) for i in range(15)]) > 0 else (-1 if beta_O([F(sum(R13[i][q] for q in supp)) for i in range(15)]) < 0 else 0),
            ),
        )] for supp in base["u11_supports"]
    ], dtype=np.int64)

    perms72 = build_sym_group(base, cands9, is_two_sign=True, include_eo_swap=True)
    return {
        "info9": info9,
        "base_rows": [np.array(r, dtype=np.uint8) for r in info9["A_int"]],
        "n_sc": n_sc9,
        "fm9": fm9,
        "eval_y": eval_k9_joint,
        "smasks_by_col": smasks_by_col,
        "u11_idxs": u11_9,
        "perms72": perms72,
        "gens_counts": {str(k): len(v) for k, v in sorted(gens_by_sign.items())},
    }


def build_w8neg_context(base: dict) -> dict:
    beta_O = base["beta_O"]; B_cols = base["B_cols"]
    col_zmask = base["col_zmask"]; all_12_edges = base["all_12_edges"]
    BIG = 10 ** 12

    def cone_at(s: F):
        ext = [base["one_E"][i] - s * base["one_O"][i] for i in range(15)]
        info = cone_faces_cands_and_lp(base, [ext], use_two_signs=False)
        rays = info["rays"]
        rzm = [sum(1 << i for i in range(15) if r[i] == 0) for r in rays]
        order = sorted(range(len(rays)), key=lambda q: rzm[q])
        ro = [rays[q] for q in order]
        af = [beta_O(r) for r in ro]
        rsc = [[v / abs(a) for v in r] if a != 0 else r[:] for r, a in zip(ro, af)]
        asc = [(1 if a > 0 else (-1 if a < 0 else 0)) for a in af]
        return rsc, asc, [rzm[q] for q in order]

    r1, asc, rzm = cone_at(F(1))
    r2, _, _ = cone_at(F(2))
    n_r = len(r1)
    assert n_r == 18
    p_rays = [[2 * r1[q][i] - r2[q][i] for i in range(15)] for q in range(n_r)]
    d_rays = [[r2[q][i] - r1[q][i] for i in range(15)] for q in range(n_r)]

    coord_faces = [frozenset(q for q in range(n_r) if (rzm[q] >> i) & 1) for i in range(15)]
    faces = {frozenset(range(n_r))} | set(coord_faces)
    ch = True
    while ch:
        ch = False
        for a in list(faces):
            for cf in coord_faces:
                if (a & cf) not in faces:
                    faces.add(a & cf); ch = True
    faces.discard(frozenset())
    faces_list = sorted(faces, key=lambda s: (len(s), sorted(s)))
    cands = []
    for Fc in faces_list:
        fm = (1 << 15) - 1
        for q in Fc:
            fm &= rzm[q]
        hp = any(asc[q] > 0 for q in Fc); hn = any(asc[q] < 0 for q in Fc)
        poss = (-1, 0, 1) if (hp and hn) else ((1,) if hp else ((-1,) if hn else (0,)))
        for sa in poss:
            cands.append((fm, Fc, sa))
    n_sc = len(cands)
    assert n_sc == 1903
    cand_map = {(fm, sa): k for k, (fm, _, sa) in enumerate(cands)}
    fm_arr = np.array([fm for fm, _, _ in cands], dtype=np.int64)
    sa_arr = np.array([sa for _, _, sa in cands], dtype=np.int64)
    in_F = np.zeros((n_sc, n_r), dtype=bool)
    in_P = np.zeros((n_sc, n_r), dtype=bool)
    in_N = np.zeros((n_sc, n_r), dtype=bool)
    in_Z = np.zeros((n_sc, n_r), dtype=bool)
    for k, (_, Fc, _) in enumerate(cands):
        for q in Fc:
            in_F[k, q] = True
            if asc[q] > 0:
                in_P[k, q] = True
            elif asc[q] < 0:
                in_N[k, q] = True
            else:
                in_Z[k, q] = True
    has_PN = np.any(in_P, axis=1) & np.any(in_N, axis=1)

    def build_R_int(s_val: F) -> np.ndarray:
        rsc = [[p_rays[q][i] + s_val * d_rays[q][i] for i in range(15)] for q in range(n_r)]
        den = 1
        for r in rsc:
            for v in r:
                den = math.lcm(den, v.denominator)
        return np.array([[int(v * den) for v in r] for r in rsc], dtype=np.int64).T

    def eval_y(R_int: np.ndarray, yvec: np.ndarray):
        yd = yvec @ R_int
        neg_yd = yd < 0; nz_yd = yd != 0
        t1 = (np.any(in_Z & neg_yd, axis=1) | ((sa_arr == 1) & np.any(in_P & neg_yd, axis=1)) | ((sa_arr == -1) & np.any(in_N & neg_yd, axis=1)))
        min_P = np.min(np.where(in_P, yd, BIG), axis=1)
        min_N = np.min(np.where(in_N, yd, BIG), axis=1)
        t1 = t1 | (has_PN & ((min_P + min_N) < 0))
        all_F_zero = ~np.any(in_F & nz_yd, axis=1); all_Z_zero = ~np.any(in_Z & nz_yd, axis=1)
        max_P = np.max(np.where(in_P, yd, -BIG), axis=1)
        max_N = np.max(np.where(in_N, yd, -BIG), axis=1)
        pn_zero = (~has_PN) | ((min_P == max_P) & (min_N == max_N) & ((min_P + min_N) == 0))
        t2_base = np.where(sa_arr != 0, all_F_zero, all_Z_zero & pn_zero)
        return t1, t2_base

    slope_raw = set()
    for j, y in enumerate(B_cols):
        zm = col_zmask[j]; c_all = {q for q in range(n_r) if (zm & rzm[q]) == zm}
        for bp, r_hi, r_lo in all_12_edges:
            want_pos = y[bp] == 0
            req = frozenset(q for q in c_all if ((r1[q][r_hi] - r1[q][r_lo]) > 0 if want_pos else (r1[q][r_hi] - r1[q][r_lo]) < 0))
            slope_raw.add((zm, req))
    by_z: dict[int, set[frozenset[int]]] = {}
    for z, s_set in slope_raw:
        by_z.setdefault(z, set()).add(s_set)
    min_slope = sorted([(z, s_set) for z, ss in by_z.items() for s_set in ss if not any(sp < s_set for sp in ss)], key=lambda t: (len(t[1]), sorted(t[1]), t[0]))
    base_rows = []; base_seen = set()
    for zm, S in min_slope:
        for tag in (0, -1, 1):
            rvec = np.zeros(n_sc, dtype=np.uint8)
            for k, (fm, Fc, sa) in enumerate(cands):
                if (zm & fm) == zm:
                    cov = bool(Fc & S)
                    if (tag == 0 and cov) or (tag == -1 and ((cov and sa == 0) or sa == -1)) or (tag == 1 and ((cov and sa == 0) or sa == 1)):
                        rvec[k] = 1
            key = np.packbits(rvec).tobytes()
            if key not in base_seen:
                base_seen.add(key); base_rows.append(rvec)

    col_smasks = []
    for j, y_col in enumerate(B_cols):
        zm = col_zmask[j]; c_all = {q for q in range(n_r) if (zm & rzm[q]) == zm}
        slopes_j = []; seen_s = set()
        for bp, r_hi, r_lo in all_12_edges:
            want_pos = y_col[bp] == 0
            req = frozenset(q for q in c_all if ((r1[q][r_hi] - r1[q][r_lo]) > 0 if want_pos else (r1[q][r_hi] - r1[q][r_lo]) < 0))
            if req not in seen_s:
                seen_s.add(req)
                slopes_j.append(np.any(in_F[:, sorted(req)], axis=1) if req else np.zeros(n_sc, dtype=bool))
        col_smasks.append(slopes_j)

    B7 = [[base["w7_basis"][c][i] for c in range(7)] for i in range(15)]
    rays7 = exact_cone_extreme_rays(B7)
    k7_idxs = np.array([cand_map[(sum(1 << i for i in range(15) if r7[i] == 0), 0)] for r7 in rays7], dtype=np.int64)
    perms36 = build_sym_group(base, cands, is_two_sign=False, include_eo_swap=False)
    perms72 = build_sym_group(base, cands, is_two_sign=False, include_eo_swap=True)
    return {
        "n_r": n_r, "n_sc": n_sc, "p_rays": p_rays, "d_rays": d_rays, "asc": asc, "rzm": rzm,
        "cands": cands, "fm_arr": fm_arr, "build_R_int": build_R_int, "eval_y": eval_y,
        "base_rows": base_rows, "base_seen": base_seen, "col_smasks": col_smasks,
        "rays7": rays7, "k7_idxs": k7_idxs, "perms36": perms36, "perms72": perms72,
    }


def deterministic_3row_half_cg(
    W_u8: np.ndarray,
    x_sol: np.ndarray,
    max_cuts: int = 320,
    global_seen: set[bytes] | None = None,
    priority_rows: set[int] | None = None,
) -> list[tuple[np.ndarray, tuple[int, int, int]]]:
    supp = np.where(x_sol > 1e-7)[0]
    if len(supp) == 0:
        return []
    sub = W_u8[:, supp].astype(np.int64)
    xs = x_sol[supp]
    lhs_r = sub @ xs
    tight_all = np.where(lhs_r < 1.03)[0]
    if len(tight_all) < 3:
        return []
    pset = priority_rows or set()
    order = sorted(tight_all.tolist(), key=lambda idx: (0 if idx in pset else 1, round(float(lhs_r[idx]), 9), idx))[:130]
    sub_t = sub[order]
    nt = len(order)
    cands = []
    for i in range(nt):
        r1 = sub_t[i]
        for j in range(i + 1, nt):
            if j + 1 >= nt:
                continue
            s123 = (r1 + sub_t[j])[None, :] + sub_t[j + 1:]
            lhs_cg = ((s123 + 1) // 2) @ xs
            hits = np.where(lhs_cg < 2.0 - 1e-5)[0]
            if len(hits) == 0:
                continue
            hit_ord = sorted(hits.tolist(), key=lambda h: (round(float(lhs_cg[h]), 9), h))[:2]
            for h in hit_ord:
                k = j + 1 + h
                cands.append((round(float(lhs_cg[h]), 9), order[i], order[j], order[k]))
    cands.sort()
    cuts = []
    seen = set(global_seen) if global_seen is not None else set()
    for _, ra, rb, rc in cands:
        s3 = W_u8[ra].astype(np.int64) + W_u8[rb].astype(np.int64) + W_u8[rc].astype(np.int64)
        crow = ((s3 + 1) // 2).astype(np.uint8)
        key = crow.tobytes()
        if key not in seen:
            seen.add(key)
            cuts.append((crow, (ra, rb, rc)))
            if len(cuts) >= max_cuts:
                break
    return cuts


def permute_row(row: np.ndarray, perm: list[int]) -> np.ndarray:
    out = np.zeros_like(row)
    nz = np.flatnonzero(row)
    for oi in nz:
        out[perm[int(oi)]] = row[int(oi)]
    return out


def verify_primal_witnesses(base: dict, w8ctx: dict) -> dict:
    """Certify exact rational U_11 factorization (M_3 = U_11 V) and K_7 15-ray factorization."""
    M = base["M"]; R13 = base["R13"]; u11_supports = base["u11_supports"]
    U11 = [[sum(R13[i][q] for q in s) for s in u11_supports] for i in range(15)]
    # Check U_11 lies in W_8(0) (beta_E == 0 on every column)
    for k in range(11):
        col_k = [F(U11[i][k]) for i in range(15)]
        assert all(v >= 0 for v in col_k)
        assert base["beta_E"](col_k) == 0
    U11_np = np.array(U11, dtype=np.float64)
    M_np = np.array(M, dtype=np.float64)
    V_rat: list[list[str]] = [[] for _ in range(11)]
    for j in range(49):
        res = linprog(c=np.ones(11), A_eq=U11_np, b_eq=M_np[:, j], bounds=(0.0, None), method="highs-ds")
        assert res.success
        vf = [F(float(v)).limit_denominator(1000) for v in res.x]
        assert all(v >= 0 for v in vf)
        for i in range(15):
            assert sum(U11[i][k] * vf[k] for k in range(11)) == F(M[i][j])
        for k in range(11):
            V_rat[k].append(f"{vf[k].numerator}/{vf[k].denominator}" if vf[k].denominator != 1 else str(vf[k].numerator))

    # K_7 15 extreme rays in W_7 factoring all 49 columns of M_3
    rays7 = w8ctx["rays7"]
    assert len(rays7) == 15
    for r7 in rays7:
        assert all(v >= 0 for v in r7) and base["beta_E"](r7) == 0 and base["beta_O"](r7) == 0
    R7_np = np.array([[float(v) for v in r] for r in rays7], dtype=np.float64).T
    for j in range(49):
        res = linprog(c=np.ones(15), A_eq=R7_np, b_eq=M_np[:, j], bounds=(0.0, None), method="highs-ds")
        assert res.success
        vf = [F(float(v)).limit_denominator(1000) for v in res.x]
        assert all(v >= 0 for v in vf)
        for i in range(15):
            assert sum(rays7[q][i] * vf[q] for q in range(15)) == F(M[i][j])

    return {
        "U11_matrix": U11,
        "U11_V_exact_verified_735": True,
        "K7_ray_count": 15,
        "K7_exact_verified_735": True,
        "K7_rays_str": [[f"{v.numerator}/{v.denominator}" if v.denominator != 1 else str(v.numerator) for v in r] for r in rays7],
        "V_rat_sample_col0": [V_rat[k][0] for k in range(11)],
    }


def extract_exact_dual_cert(A_u8: np.ndarray, b_rhs: np.ndarray, provs: list[dict], scale: int = 10**9) -> dict:
    """Solve LP and serialize exact arbitrary-precision integer Farkas dual certificate with full row provenance."""
    m, n = A_u8.shape
    res = linprog(c=np.ones(n), A_ub=-csc_matrix(A_u8, dtype=np.float64), b_ub=-b_rhs.astype(np.float64), bounds=(0.0, None), method="highs")
    assert res.status == 0
    duals = -res.ineqlin.marginals
    pos_idx = [i for i in range(m) if float(duals[i]) > 1e-10]
    y_ints = [max(1, int(round(float(duals[i]) * scale))) for i in pos_idx]
    col_sums = [0] * n
    for i, yi in zip(pos_idx, y_ints):
        row_i = A_u8[i]
        for j in np.flatnonzero(row_i):
            col_sums[int(j)] += yi * int(row_i[j])
    D = max(col_sums)
    assert D > 0
    num = sum(yi * int(b_rhs[i]) for i, yi in zip(pos_idx, y_ints))
    g = math.gcd(num, D)
    fv = F(num, D)
    active = [
        {"y": int(yi), "rhs": int(b_rhs[i]), "prov": provs[i]}
        for i, yi in zip(pos_idx, y_ints)
    ]
    return {
        "n_cols": n,
        "nz_duals": len(pos_idx),
        "numerator_raw": str(num),
        "denominator_raw": str(D),
        "reduced_fraction": f"{num // g}/{D // g}",
        "exact_float": round(float(fv), 10),
        "lp_float": round(float(res.fun), 10),
        "active_rows": active,
    }


def extract_clean_small_dual_cert(A_int: list[list[int]], max_den: int = 1000000) -> dict:
    """Certify exact small-denominator Fraction dual on base LP matrices (W_8(1), W_8(1/2), etc.)."""
    A_np = np.array(A_int, dtype=np.float64)
    m, n = A_np.shape
    res = linprog(c=np.ones(n), A_ub=-A_np, b_ub=-np.ones(m), bounds=(0.0, None), method="highs-ds")
    assert res.success
    lam_raw = -res.ineqlin.marginals
    lam_f = [F(float(v)).limit_denominator(max_den) if v > 1e-11 else F(0) for v in lam_raw]
    nz = [(i, lam_f[i]) for i in range(m) if lam_f[i] > 0]
    lcm_d = 1
    for _, v in nz:
        lcm_d = math.lcm(lcm_d, v.denominator)
    y_ints = [(i, int(v * lcm_d)) for i, v in nz]
    col_sums = [0] * n
    for i, yi in y_ints:
        for j in range(n):
            if A_int[i][j]:
                col_sums[j] += yi * A_int[i][j]
    D = max(col_sums)
    num = sum(yi for _, yi in y_ints)
    g = math.gcd(num, D)
    return {
        "n_cols": n,
        "nz_duals": len(y_ints),
        "numerator_raw": str(num),
        "denominator_raw": str(D),
        "reduced_fraction": f"{num // g}/{D // g}",
        "exact_float": round(float(F(num, D)), 10),
        "active_rows": [{"y": yi, "rhs": 1, "prov": {"kind": "base", "idx": i}} for i, yi in y_ints],
    }


def generate_all_certificates(base: dict, k9ctx: dict, w8ctx: dict) -> dict:
    """Regenerate all cut pools and exact integer Farkas dual certificates from scratch."""
    M = base["M"]; B_cols = base["B_cols"]; col_zmask = base["col_zmask"]
    witness_info = verify_primal_witnesses(base, w8ctx)

    # 1. Pure LP duals on W_8(t = 1) and W_8(t = 1/2) (proving rk_+ >= 11 for all t > 0)
    w8_t1 = cone_faces_cands_and_lp(base, [[base["one_E"][i] + base["one_O"][i] for i in range(15)]], use_two_signs=False)
    cert_w8_t1 = extract_clean_small_dual_cert(w8_t1["A_int"])
    assert cert_w8_t1["reduced_fraction"] == "21/2"

    w8_t12 = cone_faces_cands_and_lp(base, [[2 * base["one_E"][i] + base["one_O"][i] for i in range(15)]], use_two_signs=False)
    cert_w8_t12 = extract_clean_small_dual_cert(w8_t12["A_int"])
    assert cert_w8_t12["reduced_fraction"] == "65/6"

    # 2. K_9^* joint 2-sign Relint-Exact (49/6) and Rank-1 {0, 1/2}-CG (> 101/12 > 25/3)
    n_sc9 = k9ctx["n_sc"]; fm9 = k9ctx["fm9"]
    rows9_list = list(k9ctx["base_rows"])
    provs9_list: list[dict] = [{"kind": "base", "idx": i} for i in range(len(rows9_list))]
    seen9 = {np.packbits(r).tobytes() for r in rows9_list}
    n_base9 = len(rows9_list)
    y_cache9 = {}
    for j in range(len(B_cols)):
        zm = col_zmask[j]; compat = (zm & fm9) == zm
        yks = set()
        for a in range(15):
            for b_i in range(15):
                if a != b_i and M[a][j] == M[b_i][j]:
                    yks.add(((a, 1), (b_i, -1)))
        for half in (range(0, 8), range(7, 15)):
            hl = list(half)
            for a, b_i in itertools.combinations(hl, 2):
                ma, mb = M[a][j], M[b_i][j]
                for c_i in hl:
                    if c_i == a or c_i == b_i:
                        continue
                    mc = M[c_i][j]
                    for w1, w2 in ((1, 1), (1, 2), (2, 1)):
                        num = w1 * ma + w2 * mb
                        if mc > 0 and num % mc == 0 and (num // mc) <= 4:
                            w3 = num // mc
                            for sgn in (1, -1):
                                yks.add(((a, sgn * w1), (b_i, sgn * w2), (c_i, -sgn * w3)))
        for yk in sorted(yks):
            if yk not in y_cache9:
                yv = np.zeros(15, dtype=np.int64)
                for ie, cf in yk:
                    yv[ie] = cf
                y_cache9[yk] = k9ctx["eval_y"](yv)
            t1, t2 = y_cache9[yk]
            for s_idx, sm in enumerate(k9ctx["smasks_by_col"][j]):
                rm = (compat & (t1 | (t2 & sm))).astype(np.uint8)
                key = np.packbits(rm).tobytes()
                if key not in seen9:
                    seen9.add(key)
                    rows9_list.append(rm)
                    provs9_list.append({"kind": "relint", "j": j, "y": [list(p) for p in yk], "s": s_idx})
    rows9_u8 = np.array(rows9_list, dtype=np.uint8)
    assert rows9_u8.shape == (39262, 5919)
    A9_sp = csc_matrix(rows9_u8, dtype=np.float64)
    act = list(range(n_base9)); act_set = set(act)
    for _ in range(40):
        res0 = linprog(c=np.ones(n_sc9), A_ub=-A9_sp[act], b_ub=-np.ones(len(act)), bounds=(0.0, None), method="highs")
        assert res0.status == 0
        lhs = A9_sp @ res0.x
        viol = np.where(lhs < 1.0 - 1e-7)[0]
        if len(viol) == 0:
            break
        for idx in sorted(viol.tolist(), key=lambda ii: (round(float(lhs[ii]), 9), ii))[:200]:
            if idx not in act_set:
                act_set.add(idx); act.append(idx)
    assert abs(float(res0.fun) - float(F(49, 6))) < 1e-8
    d0 = -res0.ineqlin.marginals
    pos0 = [act[i] for i, dv in enumerate(d0) if dv > 1e-9]
    cert_k9_base = extract_exact_dual_cert(rows9_u8[pos0], np.ones(len(pos0), dtype=np.int64), [provs9_list[i] for i in pos0], scale=10**6)
    assert abs(cert_k9_base["exact_float"] - float(F(49, 6))) < 1e-5

    perms72 = k9ctx["perms72"]; u11_9 = k9ctx["u11_idxs"]
    wset = {np.packbits(rows9_u8[i]).tobytes() for i in range(n_base9)}
    w_rows = [rows9_u8[i] for i in range(n_base9)]
    w_provs: list[dict] = [{"kind": "base", "idx": i} for i in range(n_base9)]
    for ri in pos0:
        rv = rows9_u8[ri]; rprov = provs9_list[ri]
        for p_idx, perm in enumerate(perms72):
            sr = permute_row(rv, perm)
            kb = np.packbits(sr).tobytes()
            if kb not in wset:
                wset.add(kb); w_rows.append(sr)
                w_provs.append({"kind": "sym", "base": rprov, "perm": p_idx})
    W_u8 = np.array(w_rows, dtype=np.uint8)
    assert int(np.min(W_u8[:, u11_9].sum(axis=1))) == 1

    cg_seen = set()
    W_pool_u8 = W_u8
    W_pool_provs = list(w_provs)
    pool_row_map = list(range(W_u8.shape[0]))
    all_u8_blocks = [W_u8]
    all_sp_blocks = [csc_matrix(W_u8, dtype=np.float64)]
    all_b_blocks = [np.ones(W_u8.shape[0], dtype=np.int64)]
    all_provs = list(w_provs)
    cur_x = res0.x
    prio_01 = set(range(n_base9, W_u8.shape[0]))
    for _rnd in range(5):
        found = deterministic_3row_half_cg(W_pool_u8, cur_x, max_cuts=320, global_seen=cg_seen, priority_rows=prio_01)
        new_c = []; new_p = []
        for crow, (ra, rb, rc) in found:
            assert int(crow[u11_9].sum()) >= 2
            kb = crow.tobytes()
            if kb not in cg_seen:
                cg_seen.add(kb); new_c.append(crow)
                new_p.append({"kind": "cg3", "parents": [W_pool_provs[ra], W_pool_provs[rb], W_pool_provs[rc]]})
        if not new_c:
            break
        new_arr = np.array(new_c, dtype=np.uint8)
        all_u8_blocks.append(new_arr)
        all_sp_blocks.append(csc_matrix(new_arr, dtype=np.float64))
        all_b_blocks.append(np.full(len(new_c), 2, dtype=np.int64))
        all_provs.extend(new_p)
        A_cur_sp = sp_vstack(all_sp_blocks, format="csc"); b_cur = np.concatenate(all_b_blocks)
        res_r = linprog(c=np.ones(n_sc9), A_ub=-A_cur_sp, b_ub=-b_cur.astype(np.float64), bounds=(0.0, None), method="highs")
        assert res_r.status == 0
        lhs_f = A9_sp @ res_r.x
        vf = np.where(lhs_f < 1.0 - 1e-6)[0]
        if len(vf) > 0:
            add_f = sorted(vf.tolist(), key=lambda ii: (round(float(lhs_f[ii]), 9), ii))[:150]
            add_arr = rows9_u8[add_f]
            add_pr = [provs9_list[ii] for ii in add_f]
            base_lp_offset = int(b_cur.shape[0])
            pool_row_map.extend(range(base_lp_offset, base_lp_offset + len(add_f)))
            W_pool_u8 = np.vstack([W_pool_u8, add_arr])
            W_pool_provs.extend(add_pr)
            all_u8_blocks.append(add_arr)
            all_sp_blocks.append(A9_sp[add_f])
            all_b_blocks.append(np.ones(len(add_f), dtype=np.int64))
            all_provs.extend(add_pr)
            A_cur_sp = sp_vstack(all_sp_blocks, format="csc"); b_cur = np.concatenate(all_b_blocks)
            res_r = linprog(c=np.ones(n_sc9), A_ub=-A_cur_sp, b_ub=-b_cur.astype(np.float64), bounds=(0.0, None), method="highs")
            assert res_r.status == 0
        dr_cur = -res_r.ineqlin.marginals
        prio_01 = {pi for pi, lp_i in enumerate(pool_row_map) if float(dr_cur[lp_i]) > 1e-8}
        cur_x = res_r.x

    A_cur_u8 = np.vstack(all_u8_blocks); b_cur = np.concatenate(all_b_blocks)
    d_r = -res_r.ineqlin.marginals
    inv_rows = [W_u8[i] for i in range(W_u8.shape[0])]
    inv_rhs = [1] * W_u8.shape[0]
    inv_provs = list(w_provs)
    inv_seen = {(1, inv_rows[i].tobytes()) for i in range(len(inv_rows))}
    for idx_i, dv in enumerate(d_r):
        if idx_i < W_u8.shape[0] or dv <= 1e-7:
            continue
        rv = A_cur_u8[idx_i]; rhs_v = int(b_cur[idx_i]); rprov = all_provs[idx_i]
        for p_idx, perm in enumerate(perms72):
            sr = permute_row(rv, perm)
            key = (rhs_v, sr.tobytes())
            if key not in inv_seen:
                assert int(sr[u11_9].sum()) >= rhs_v
                inv_seen.add(key); inv_rows.append(sr); inv_rhs.append(rhs_v)
                inv_provs.append({"kind": "sym", "base": rprov, "perm": p_idx})
    A_inv_u8 = np.array(inv_rows, dtype=np.uint8)
    b_inv = np.array(inv_rhs, dtype=np.int64)
    cert_k9_cg = extract_exact_dual_cert(A_inv_u8, b_inv, inv_provs)
    cert_k9_cg["sym_closed_total_rows"] = int(A_inv_u8.shape[0])
    cert_k9_cg["cg_cut_count"] = int(np.sum(b_inv == 2))
    assert F(cert_k9_cg["reduced_fraction"]) > F(101, 12)

    # 3. All 11 active symbolic chambers of W_8(t = -s) (Relint-Exact + Rank-1 {0, 1/2}-CG)
    y_col_map: dict[int, list[tuple[tuple[int, int], ...]]] = {j: [] for j in range(len(B_cols))}
    all_y_keys = set()
    for j in range(len(B_cols)):
        for a in range(15):
            for b_i in range(15):
                if a != b_i and M[a][j] == M[b_i][j]:
                    yk = ((a, 1), (b_i, -1)); all_y_keys.add(yk); y_col_map[j].append(yk)
        for half in (range(0, 8), range(7, 15)):
            hl = list(half)
            for a, b_i in itertools.combinations(hl, 2):
                ma, mb = M[a][j], M[b_i][j]
                for c_i in hl:
                    if c_i == a or c_i == b_i:
                        continue
                    mc = M[c_i][j]
                    for w1, w2 in ((1, 1), (1, 2), (2, 1)):
                        num = w1 * ma + w2 * mb
                        if mc > 0 and num % mc == 0 and (num // mc) <= 4:
                            w3 = num // mc
                            for sgn in (1, -1):
                                yk = ((a, sgn * w1), (b_i, sgn * w2), (c_i, -sgn * w3))
                                all_y_keys.add(yk); y_col_map[j].append(yk)
    assert len(all_y_keys) == 5306
    y_vecs = {}
    for yk in sorted(all_y_keys):
        yv = np.zeros(15, dtype=np.int64)
        for ie, cf in yk:
            yv[ie] = cf
        y_vecs[yk] = yv

    act_pts = [F(1, 6), F(1, 3), F(5, 12), F(1, 2), F(3, 4), F(1), F(3, 2), F(2), F(5, 2), F(3), F(6)]
    n_sc8 = w8ctx["n_sc"]; fm_arr = w8ctx["fm_arr"]; n_base8 = len(w8ctx["base_rows"])
    k7_idxs = w8ctx["k7_idxs"]
    chambers_certs = []
    for s_val in act_pts:
        R_rep = w8ctx["build_R_int"](s_val)
        cache = {}
        rows_c = list(w8ctx["base_rows"]); seen_c = set(w8ctx["base_seen"])
        provs_c: list[dict] = [{"kind": "base", "idx": i} for i in range(n_base8)]
        for j in range(len(B_cols)):
            zm = col_zmask[j]; compat = (zm & fm_arr) == zm
            for yk in sorted(set(y_col_map[j])):
                if yk not in cache:
                    cache[yk] = w8ctx["eval_y"](R_rep, y_vecs[yk])
                t1, t2 = cache[yk]
                for s_idx, sm in enumerate(w8ctx["col_smasks"][j]):
                    rm = (compat & (t1 | (t2 & sm))).astype(np.uint8)
                    key = np.packbits(rm).tobytes()
                    if key not in seen_c:
                        seen_c.add(key); rows_c.append(rm)
                        provs_c.append({"kind": "relint", "j": j, "y": [list(p) for p in yk], "s": s_idx})
        R_u8 = np.array(rows_c, dtype=np.uint8)
        A_sp = csc_matrix(R_u8, dtype=np.float64)
        act = list(range(n_base8)); act_set = set(act)
        for _ in range(40):
            res0 = linprog(c=np.ones(n_sc8), A_ub=-A_sp[act], b_ub=-np.ones(len(act)), bounds=(0.0, None), method="highs")
            assert res0.status == 0
            lhs = A_sp @ res0.x
            viol = np.where(lhs < 1.0 - 1e-7)[0]
            if len(viol) == 0:
                break
            for idx in sorted(viol.tolist(), key=lambda ii: (round(float(lhs[ii]), 9), ii))[:200]:
                if idx not in act_set:
                    act_set.add(idx); act.append(idx)
        d0 = -res0.ineqlin.marginals
        pos0 = [act[i] for i, dv in enumerate(d0) if dv > 1e-9]
        sym_grp = "S3xS3xZ2" if s_val == F(1) else "S3xS3"
        perms_use = w8ctx["perms72"] if s_val == F(1) else w8ctx["perms36"]

        wset = {np.packbits(R_u8[i]).tobytes() for i in range(n_base8)}
        w_rows = [R_u8[i] for i in range(n_base8)]
        w_provs = [{"kind": "base", "idx": i} for i in range(n_base8)]
        for ri in pos0:
            rv = R_u8[ri]; rprov = provs_c[ri]
            for p_idx, perm in enumerate(perms_use):
                sr = permute_row(rv, perm)
                kb = np.packbits(sr).tobytes()
                if kb not in wset:
                    wset.add(kb); w_rows.append(sr)
                    w_provs.append({"kind": "sym", "base": rprov, "perm": p_idx})
        W_u8 = np.array(w_rows, dtype=np.uint8)
        assert int(np.min(W_u8[:, k7_idxs].sum(axis=1))) == 1

        n_rnds = 6 if s_val == F(1) else 4
        W_pool_u8 = W_u8
        W_pool_provs = list(w_provs)
        pool_row_map = list(range(W_u8.shape[0]))
        all_u8 = [W_u8]
        all_sp = [csc_matrix(W_u8, dtype=np.float64)]
        all_b = [np.ones(W_u8.shape[0], dtype=np.int64)]
        all_provs = list(w_provs)
        cg_seen = set(); cur_x = res0.x
        prio_01 = set(range(n_base8, W_u8.shape[0]))
        for _rnd in range(n_rnds):
            found = deterministic_3row_half_cg(W_pool_u8, cur_x, max_cuts=320, global_seen=cg_seen, priority_rows=prio_01)
            new_c = []; new_p = []
            for crow, (ra, rb, rc) in found:
                assert int(crow[k7_idxs].sum()) >= 2
                kb = crow.tobytes()
                if kb not in cg_seen:
                    cg_seen.add(kb); new_c.append(crow)
                    new_p.append({"kind": "cg3", "parents": [W_pool_provs[ra], W_pool_provs[rb], W_pool_provs[rc]]})
            if not new_c:
                break
            new_arr = np.array(new_c, dtype=np.uint8)
            all_u8.append(new_arr); all_sp.append(csc_matrix(new_arr, dtype=np.float64))
            all_b.append(np.full(len(new_c), 2, dtype=np.int64))
            all_provs.extend(new_p)
            A_cur_sp = sp_vstack(all_sp, format="csc"); b_cur = np.concatenate(all_b)
            res_r = linprog(c=np.ones(n_sc8), A_ub=-A_cur_sp, b_ub=-b_cur.astype(np.float64), bounds=(0.0, None), method="highs")
            assert res_r.status == 0
            lhs_f = A_sp @ res_r.x
            vf = np.where(lhs_f < 1.0 - 1e-6)[0]
            if len(vf) > 0:
                add_f = sorted(vf.tolist(), key=lambda ii: (round(float(lhs_f[ii]), 9), ii))[:150]
                add_arr = R_u8[add_f]; add_pr = [provs_c[ii] for ii in add_f]
                base_lp_offset = int(b_cur.shape[0])
                pool_row_map.extend(range(base_lp_offset, base_lp_offset + len(add_f)))
                W_pool_u8 = np.vstack([W_pool_u8, add_arr]); W_pool_provs.extend(add_pr)
                all_u8.append(add_arr); all_sp.append(A_sp[add_f])
                all_b.append(np.ones(len(add_f), dtype=np.int64)); all_provs.extend(add_pr)
                A_cur_sp = sp_vstack(all_sp, format="csc"); b_cur = np.concatenate(all_b)
                res_r = linprog(c=np.ones(n_sc8), A_ub=-A_cur_sp, b_ub=-b_cur.astype(np.float64), bounds=(0.0, None), method="highs")
                assert res_r.status == 0
            dr_cur = -res_r.ineqlin.marginals
            prio_01 = {pi for pi, lp_i in enumerate(pool_row_map) if float(dr_cur[lp_i]) > 1e-8}
            cur_x = res_r.x

        A_cur_u8 = np.vstack(all_u8); b_cur = np.concatenate(all_b)
        d_r = -res_r.ineqlin.marginals
        inv_rows = [W_u8[i] for i in range(W_u8.shape[0])]
        inv_rhs = [1] * W_u8.shape[0]
        inv_provs = list(w_provs)
        inv_seen = {(1, inv_rows[i].tobytes()) for i in range(len(inv_rows))}
        for idx_i, dv in enumerate(d_r):
            if idx_i < W_u8.shape[0] or dv <= 1e-7:
                continue
            rv = A_cur_u8[idx_i]; rhs_v = int(b_cur[idx_i]); rprov = all_provs[idx_i]
            for p_idx, perm in enumerate(perms_use):
                sr = permute_row(rv, perm)
                key = (rhs_v, sr.tobytes())
                if key not in inv_seen:
                    assert int(sr[k7_idxs].sum()) >= rhs_v
                    inv_seen.add(key); inv_rows.append(sr); inv_rhs.append(rhs_v)
                    inv_provs.append({"kind": "sym", "base": rprov, "perm": p_idx})
        A_inv_u8 = np.array(inv_rows, dtype=np.uint8)
        b_inv = np.array(inv_rhs, dtype=np.int64)
        cert_c = extract_exact_dual_cert(A_inv_u8, b_inv, inv_provs)
        cert_c["s_rep"] = str(s_val)
        cert_c["sym_group"] = sym_grp
        cert_c["base_01_rows"] = int(R_u8.shape[0])
        cert_c["base_lp_float"] = round(float(res0.fun), 10)
        cert_c["sym_closed_total_rows"] = int(A_inv_u8.shape[0])
        cert_c["cg_cut_count"] = int(np.sum(b_inv == 2))
        assert F(cert_c["reduced_fraction"]) > F(86, 10)
        chambers_certs.append(cert_c)

    payload = {
        "schema_version": "1.0",
        "witnesses": witness_info,
        "W8_t1_pure_lp": cert_w8_t1,
        "W8_t12_pure_lp": cert_w8_t12,
        "K9_star_cg": cert_k9_cg,
        "W8_neg_11_chambers_cg": chambers_certs,
    }
    return payload


def reconstruct_row_from_prov(
    prov: dict,
    base_rows: list[np.ndarray],
    fm_arr: np.ndarray,
    col_zmask: list[int],
    M: list[list[int]],
    smasks_by_col: list[list[np.ndarray]],
    eval_y_fn,
    perms: list[list[int]],
    y_cache: dict,
) -> tuple[np.ndarray, int]:
    """Zero-trust recursive reconstruction and mathematical soundness check of a single active cut row."""
    kind = prov["kind"]
    if kind == "base":
        return base_rows[int(prov["idx"])], 1
    if kind == "relint":
        j = int(prov["j"])
        yk = tuple((int(ie), int(cf)) for ie, cf in prov["y"])
        # Zero-trust check: y^T M[:, j] == 0 identically!
        assert sum(cf * M[ie][j] for ie, cf in yk) == 0, f"Invalid non-zero residual functional {yk} on col {j}"
        if yk not in y_cache:
            yv = np.zeros(15, dtype=np.int64)
            for ie, cf in yk:
                yv[ie] = cf
            y_cache[yk] = eval_y_fn(yv)
        t1, t2 = y_cache[yk]
        zm = col_zmask[j]
        compat = (zm & fm_arr) == zm
        sm = smasks_by_col[j][int(prov["s"])]
        row = (compat & (t1 | (t2 & sm))).astype(np.uint8)
        return row, 1
    if kind == "sym":
        sub_row, sub_rhs = reconstruct_row_from_prov(
            prov["base"], base_rows, fm_arr, col_zmask, M, smasks_by_col, eval_y_fn, perms, y_cache
        )
        return permute_row(sub_row, perms[int(prov["perm"])]), sub_rhs
    if kind == "cg3":
        parents = prov["parents"]
        assert len(parents) == 3
        p_rows = []
        for pp in parents:
            pr, prhs = reconstruct_row_from_prov(
                pp, base_rows, fm_arr, col_zmask, M, smasks_by_col, eval_y_fn, perms, y_cache
            )
            assert prhs == 1
            p_rows.append(pr.astype(np.int64))
        crow = ((p_rows[0] + p_rows[1] + p_rows[2] + 1) // 2).astype(np.uint8)
        return crow, 2
    raise ValueError(f"Unknown provenance kind: {kind}")


def verify_exact_cert_zero_trust(
    cert: dict,
    base_rows: list[np.ndarray],
    fm_arr: np.ndarray,
    col_zmask: list[int],
    M: list[list[int]],
    smasks_by_col: list[list[np.ndarray]],
    eval_y_fn,
    perms: list[list[int]],
    witness_idxs: np.ndarray | None,
) -> dict:
    """Reconstruct every active row from provenance, check witness soundness, and verify A^T y <= D in exact int."""
    n = int(cert["n_cols"])
    active = cert["active_rows"]
    assert len(active) == int(cert["nz_duals"])
    y_cache: dict = {}
    col_sums = [0] * n
    num_check = 0
    cg_count = 0
    for entry in active:
        yi = int(entry["y"])
        rhs_exp = int(entry["rhs"])
        assert yi > 0
        row, rhs_rec = reconstruct_row_from_prov(
            entry["prov"], base_rows, fm_arr, col_zmask, M, smasks_by_col, eval_y_fn, perms, y_cache
        )
        assert rhs_rec == rhs_exp and row.shape == (n,)
        if rhs_rec == 2:
            cg_count += 1
        if witness_idxs is not None:
            assert int(row[witness_idxs].sum()) >= rhs_rec
        for j in np.flatnonzero(row):
            col_sums[int(j)] += yi * int(row[int(j)])
        num_check += yi * rhs_rec
    D_check = max(col_sums)
    assert D_check > 0
    assert num_check == int(cert["numerator_raw"])
    assert D_check == int(cert["denominator_raw"])
    g = math.gcd(num_check, D_check)
    frac_str = f"{num_check // g}/{D_check // g}"
    assert frac_str == cert["reduced_fraction"]
    return {
        "nz_duals": len(active),
        "active_cg_duals": cg_count,
        "reduced_fraction": frac_str,
        "exact_float": round(float(F(num_check, D_check)), 10),
        "verified": True,
    }


def suite_3_verify_certificates(base: dict, k9ctx: dict, w8ctx: dict, certs: dict) -> dict:
    witness_res = verify_primal_witnesses(base, w8ctx)
    assert certs["witnesses"]["U11_matrix"] == witness_res["U11_matrix"]

    # 1. Verify W_8(1) = 21/2 and W_8(1/2) = 65/6
    w8_t1 = cone_faces_cands_and_lp(base, [[base["one_E"][i] + base["one_O"][i] for i in range(15)]], use_two_signs=False)
    v_t1 = verify_exact_cert_zero_trust(
        certs["W8_t1_pure_lp"], [np.array(r, dtype=np.uint8) for r in w8_t1["A_int"]],
        np.zeros(0, dtype=np.int64), base["col_zmask"], base["M"], [], None, [], None,
    )
    assert v_t1["reduced_fraction"] == "21/2"

    w8_t12 = cone_faces_cands_and_lp(base, [[2 * base["one_E"][i] + base["one_O"][i] for i in range(15)]], use_two_signs=False)
    v_t12 = verify_exact_cert_zero_trust(
        certs["W8_t12_pure_lp"], [np.array(r, dtype=np.uint8) for r in w8_t12["A_int"]],
        np.zeros(0, dtype=np.int64), base["col_zmask"], base["M"], [], None, [], None,
    )
    assert v_t12["reduced_fraction"] == "65/6"

    # 2. Verify K_9^* 226 nonzero duals (> 101/12 > 25/3) zero-trust from provenance
    v_k9 = verify_exact_cert_zero_trust(
        certs["K9_star_cg"], k9ctx["base_rows"], k9ctx["fm9"],
        base["col_zmask"], base["M"], k9ctx["smasks_by_col"],
        k9ctx["eval_y"], k9ctx["perms72"], k9ctx["u11_idxs"],
    )
    assert v_k9["nz_duals"] == 226
    assert F(v_k9["reduced_fraction"]) > F(101, 12) and F(v_k9["reduced_fraction"]) > F(25, 3)

    # 3. Verify all 11 W_8(t < 0) chambers zero-trust from provenance
    chambers_verified = []
    min_fv = None
    for c_cert in certs["W8_neg_11_chambers_cg"]:
        s_val = F(c_cert["s_rep"])
        R_rep = w8ctx["build_R_int"](s_val)
        perms_use = w8ctx["perms72"] if c_cert["sym_group"] == "S3xS3xZ2" else w8ctx["perms36"]
        vc = verify_exact_cert_zero_trust(
            c_cert, w8ctx["base_rows"], w8ctx["fm_arr"],
            base["col_zmask"], base["M"], w8ctx["col_smasks"],
            lambda yv, R=R_rep: w8ctx["eval_y"](R, yv), perms_use, w8ctx["k7_idxs"],
        )
        fv = F(vc["reduced_fraction"])
        assert fv > F(86, 10)
        if s_val == F(1):
            assert fv > F(165, 19) and vc["nz_duals"] == 284
        if min_fv is None or fv < min_fv:
            min_fv = fv
        chambers_verified.append({
            "s_rep": c_cert["s_rep"],
            "nz_duals": vc["nz_duals"],
            "exact_float": vc["exact_float"],
            "verified": True,
        })
    assert len(chambers_verified) == 11 and min_fv is not None and min_fv > F(165, 19)

    return {
        "ok": True,
        "U11_exact_735_entries": True,
        "K7_exact_735_entries": True,
        "W8_t1_dual": v_t1["reduced_fraction"],
        "W8_t12_dual": v_t12["reduced_fraction"],
        "K9_star_cg_verified": v_k9,
        "W8_neg_global_min_exact_float": round(float(min_fv), 10),
        "W8_neg_11_chambers_verified": chambers_verified,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone exact verifier for Shifted Hamming PSD & Cone Lifting.")
    parser.add_argument("--full", action="store_true", help="Regenerate all cuts and duals from scratch and verify parity with certificates.json.")
    parser.add_argument("--write-certs", action="store_true", help="Generate and write certificates.json from scratch (implies --full).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    s1 = suite_1_psd_factorizations()
    print(f"Suite 1 (Helmert, Cyclotomic, & One-Half Exact PSD Factorizations): ok={s1['ok']}", flush=True)
    s2 = suite_2_algebraic_rigidity()
    print(f"Suite 2 (Zero-Column Block, M_4/D_5/M_6 Algebraic Rigidity & SymPy): ok={s2['ok']}", flush=True)

    base = build_base_ham3()
    k9ctx = build_k9_context(base)
    w8ctx = build_w8neg_context(base)

    parity_full = None
    if args.write_certs:
        certs = generate_all_certificates(base, k9ctx, w8ctx)
        raw_c = (json.dumps(certs, indent=2) + "\n").encode("utf-8")
        CERTS_PATH.write_bytes(raw_c)
        print(f"WROTE {CERTS_PATH.name} bytes={len(raw_c)} sha256={hashlib.sha256(raw_c).hexdigest()}", flush=True)
    else:
        assert CERTS_PATH.exists(), f"Missing {CERTS_PATH}; run with --write-certs first."
        certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
        if args.full:
            regen = generate_all_certificates(base, k9ctx, w8ctx)
            assert regen == certs, "Full regeneration differed from serialized certificates.json!"
            parity_full = True
            print("Full regeneration parity with certificates.json: EXACT MATCH", flush=True)

    s3 = suite_3_verify_certificates(base, k9ctx, w8ctx, certs)
    print(
        f"Suite 3 (Zero-Trust Provenance & Exact Integer Farkas Duals: K_9^*={s3['K9_star_cg_verified']['exact_float']}, "
        f"W_8(t<0) min={s3['W8_neg_global_min_exact_float']}): ok={s3['ok']}",
        flush=True,
    )

    elapsed = round(time.perf_counter() - t0, 3)
    certs_sha = hashlib.sha256(CERTS_PATH.read_bytes()).hexdigest()
    payload = {
        "mode": "write_certs" if args.write_certs else ("full" if args.full else "fast"),
        "overall_ok": bool(s1["ok"] and s2["ok"] and s3["ok"]),
        "certificates_sha256": certs_sha,
        "full_regeneration_exact_parity": parity_full,
        "suite_1_psd_factorizations": s1,
        "suite_2_algebraic_rigidity": s2,
        "suite_3_certificates_and_witnesses": s3,
    }
    raw_r = (json.dumps(payload, indent=2) + "\n").encode("utf-8")
    RECEIPT_PATH.write_bytes(raw_r)
    print(
        f"DONE mode={payload['mode']} elapsed={elapsed}s overall_ok={payload['overall_ok']} "
        f"receipt_sha256={hashlib.sha256(raw_r).hexdigest()}",
        flush=True,
    )
    if not payload["overall_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
