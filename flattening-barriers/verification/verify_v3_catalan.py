r"""Deterministic double-run verification suite for the tropical Koszul
determinants, coordinate-free exterior realization, MacMahon q-Catalan
kernels through p <= 6, universal structural identities, and directed-multigraph
Cauchy-residue family in "Barriers for Linear and Kronecker--Koszul Flattenings
of 3-Tensors" (Version 3).

Runs under `python -B -W error` with Run 1 == Run 2 SHA-256 identity and writes
`v3_catalan_receipt.json` in the same directory.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import sys
from fractions import Fraction

sys.dont_write_bytecode = True

OUT_DIR = pathlib.Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "v3_catalan_receipt.json"

MOD_P = 1000003
MOD_P2 = 1000033
CRT_P1 = 1000000007
CRT_P2 = 1000000009


# ---------------------------------------------------------------------------
# Exact integer, modular, CRT + Wang reconstruction, and Fraction helpers
# ---------------------------------------------------------------------------

def mod_det(mat: list[list[int]], p: int) -> int:
    n = len(mat)
    a = [[x % p for x in row] for row in mat]
    det = 1
    for i in range(n):
        piv = -1
        for r in range(i, n):
            if a[r][i] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            det = (p - det) % p
        pv = a[i][i]
        det = (det * pv) % p
        inv = pow(pv, p - 2, p)
        row_i = a[i]
        for r in range(i + 1, n):
            factor = a[r][i]
            if factor != 0:
                mul = (factor * inv) % p
                row_r = a[r]
                for c in range(i + 1, n):
                    row_r[c] = (row_r[c] - mul * row_i[c]) % p
    return det


def mod_rank(mat: list[list[int]], p: int) -> int:
    if not mat or not mat[0]:
        return 0
    m = len(mat)
    n = len(mat[0])
    a = [[x % p for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if a[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            a[r], a[piv] = a[piv], a[r]
        inv = pow(a[r][c], p - 2, p)
        row_r = a[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, m):
            factor = a[i][c]
            if factor != 0:
                row_i = a[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        r += 1
        if r == m:
            break
    return r


def bareiss_det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free integer determinant via Bareiss algorithm."""
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0]
    a = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_i = -1
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap_i = i
                    break
            if swap_i == -1:
                return 0
            a[k], a[swap_i] = a[swap_i], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * piv - a[i][k] * a[k][j]
                assert num % prev_piv == 0
                a[i][j] = num // prev_piv
            a[i][k] = 0
        prev_piv = piv
    return sign * a[n - 1][n - 1]


def frac_rank(mat: list[list[Fraction]]) -> int:
    if not mat or not mat[0]:
        return 0
    m = len(mat)
    n = len(mat[0])
    a = [list(row) for row in mat]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if a[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            a[r], a[piv] = a[piv], a[r]
        inv = Fraction(1) / a[r][c]
        row_r = [x * inv for x in a[r]]
        a[r] = row_r
        for i in range(r + 1, m):
            if a[i][c] != 0:
                fac = a[i][c]
                a[i] = [a[i][j] - fac * row_r[j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def sparse_mod_rref_nullspace(
    n_cols: int, rows_sparse: list[dict[int, int]], mod: int
) -> tuple[int, list[list[int]], list[int]]:
    """Fast sparse Gaussian elimination mod `mod` returning (rank, nullspace_basis, pivot_cols)."""
    basis: dict[int, dict[int, int]] = {}
    for row in rows_sparse:
        cur = {c: v % mod for c, v in row.items() if v % mod != 0}
        while cur:
            piv = min(cur.keys())
            if piv not in basis:
                inv = pow(cur[piv], mod - 2, mod)
                basis[piv] = {c: (v * inv) % mod for c, v in cur.items()}
                break
            fac = cur[piv]
            brow = basis[piv]
            for c, bv in brow.items():
                nv = (cur.get(c, 0) - fac * bv) % mod
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv

    pivs = sorted(basis.keys())
    for piv in reversed(pivs):
        prow = basis[piv]
        for other_p in pivs:
            if other_p >= piv:
                break
            orow = basis[other_p]
            fac = orow.get(piv, 0)
            if fac:
                for c, pv in prow.items():
                    nv = (orow.get(c, 0) - fac * pv) % mod
                    if nv == 0:
                        orow.pop(c, None)
                    else:
                        orow[c] = nv

    piv_set = set(pivs)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    ns = []
    for fc in free_cols:
        vec = [0] * n_cols
        vec[fc] = 1
        for pcol in pivs:
            val = basis[pcol].get(fc, 0)
            if val:
                vec[pcol] = mod - val
        ns.append(vec)
    return len(pivs), ns, pivs


def wang_rat_reconstruct(a: int, m: int) -> tuple[int, int] | None:
    a %= m
    if a == 0:
        return 0, 1
    r0, r1 = m, a
    t0, t1 = 0, 1
    bound = math.isqrt(m // 2)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if 1 <= t1 <= bound and abs(r1) <= bound and math.gcd(abs(r1), t1) == 1:
        return r1, t1
    return None


# ---------------------------------------------------------------------------
# Exterior-algebra operators and partition combinatorics
# ---------------------------------------------------------------------------

def sort_wedge(exps: tuple[int, ...]) -> tuple[int, tuple[int, ...]] | None:
    arr = list(exps)
    n = len(arr)
    sign = 1
    for i in range(n):
        for j in range(i + 1, n):
            if arr[i] == arr[j]:
                return None
            if arr[i] < arr[j]:
                arr[i], arr[j] = arr[j], arr[i]
                sign = -sign
    return sign, tuple(arr)


def apply_T_tilde_basis(mu: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    r = len(mu)
    out: dict[tuple[int, ...], int] = {}
    for s in range(r):
        coeff = ((-1) ** s) * (r - s)
        first_exp = r - 1 - s
        for J in itertools.combinations(range(r), s):
            jset = set(J)
            raw = (first_exp,) + tuple(mu[i] + (1 if i in jset else 0) for i in range(r))
            sw = sort_wedge(raw)
            if sw is not None:
                sgn, nu = sw
                val = out.get(nu, 0) + coeff * sgn
                if val == 0:
                    out.pop(nu, None)
                else:
                    out[nu] = val
    return out


def apply_T_tilde_1_basis(eta: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    m = len(eta)
    out: dict[tuple[int, ...], int] = {}
    for s in range(m + 1):
        coeff = ((-1) ** s) * (m + 1 - s)
        first_exp = m - s
        for J in itertools.combinations(range(m), s):
            jset = set(J)
            raw = (first_exp,) + tuple(eta[i] + (1 if i in jset else 0) for i in range(m))
            sw = sort_wedge(raw)
            if sw is not None:
                sgn, nu = sw
                val = out.get(nu, 0) + coeff * sgn
                if val == 0:
                    out.pop(nu, None)
                else:
                    out[nu] = val
    return out


def apply_S_nilpotent_basis(mu: tuple[int, ...], p_ord: int) -> dict[tuple[int, ...], int]:
    q_lim = 2 * p_ord
    sign_p = -1 if (p_ord % 2 == 1) else 1
    out: dict[tuple[int, ...], int] = {}

    def rec_j(idx: int, rem: int, cur_exps: list[int], k_val: int) -> None:
        if idx == p_ord:
            if rem != 0:
                return
            sw = sort_wedge((k_val,) + tuple(cur_exps))
            if sw is not None:
                sgn, nu = sw
                coeff = sign_p * ((k_val + 2) * (k_val + 1) // 2) * sgn
                val = out.get(nu, 0) + coeff
                if val == 0:
                    out.pop(nu, None)
                else:
                    out[nu] = val
            return
        max_j = min(rem, q_lim - mu[idx])
        if max_j < 0:
            return
        if idx == p_ord - 1:
            if rem <= max_j:
                cur_exps.append(mu[idx] + rem)
                rec_j(idx + 1, 0, cur_exps, k_val)
                cur_exps.pop()
            return
        for j in range(max_j + 1):
            cur_exps.append(mu[idx] + j)
            rec_j(idx + 1, rem - j, cur_exps, k_val)
            cur_exps.pop()

    for k in range(p_ord):
        rec_j(0, p_ord - 1 - k, [], k)
    return out


def apply_D_wedge_basis(mu: tuple[int, ...]) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    r = len(mu)
    for k in range(r):
        if mu[k] > 0:
            sw = sort_wedge(mu[:k] + (mu[k] - 1,) + mu[k + 1 :])
            if sw is not None:
                sgn, nmu = sw
                val = out.get(nmu, 0) + mu[k] * sgn
                if val == 0:
                    out.pop(nmu, None)
                else:
                    out[nmu] = val
    return out


def partitions_bounded(num_parts: int, deg: int, max_part: int | None = None) -> list[tuple[int, ...]]:
    out = []
    cap = deg if max_part is None else min(deg, max_part)

    def rec(rem_p: int, bound: int, rem_s: int, cur: list[int]) -> None:
        if rem_p == 0:
            if rem_s == 0:
                out.append(tuple(cur))
            return
        if rem_p * bound < rem_s:
            return
        hi = min(bound, rem_s)
        for v in range(hi, -1, -1):
            cur.append(v)
            rec(rem_p - 1, v, rem_s - v, cur)
            cur.pop()

    rec(num_parts, cap, deg, [])
    return out


def q_catalan_coeffs(r: int) -> list[int]:
    def poly_mul(a: list[int], b: list[int]) -> list[int]:
        c = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    c[i + j] += ai * bj
        return c

    def poly_div_1_minus_qk(a: list[int], k: int) -> list[int]:
        q = list(a)
        out = [0] * (len(a) - k)
        for i in range(len(out)):
            out[i] = q[i]
            q[i + k] += out[i]
        assert all(v == 0 for v in q[len(out) :])
        return out

    num = [1]
    for j in range(r + 2, 2 * r + 1):
        fac = [0] * (j + 1)
        fac[0] = 1
        fac[j] = -1
        num = poly_mul(num, fac)
    for j in range(2, r + 1):
        num = poly_div_1_minus_qk(num, j)
    return num


def q_binomial_coeffs(n: int, k: int) -> list[int]:
    if k < 0 or k > n:
        return [0]
    if k == 0 or k == n:
        return [1]
    dp = [[1]] + [[0] for _ in range(k)]
    for i in range(1, n + 1):
        new_dp = [[1]]
        for j in range(1, min(i, k) + 1):
            a = dp[j] if j <= i - 1 else [0]
            b = dp[j - 1]
            shift = i - j
            L = max(len(a), len(b) + shift)
            c = [0] * L
            for idx, val in enumerate(a):
                c[idx] += val
            for idx, val in enumerate(b):
                c[idx + shift] += val
            new_dp.append(c)
        while len(new_dp) <= k:
            new_dp.append([0])
        dp = new_dp
    return dp[k]


def subsets_ordered(n: int, k: int, order: str = "lex") -> list[tuple[int, ...]]:
    subs = list(itertools.combinations(range(n), k))
    if order == "colex":
        subs.sort(key=lambda s: sum(1 << x for x in s))
    return subs


def ballot(b: int, a: int) -> int:
    if a < 0 or a > b:
        return 0
    if a == 0:
        return 1
    return math.comb(a + b, a) - math.comb(a + b, a - 1)


def catalan(k: int) -> int:
    return math.comb(2 * k, k) // (k + 1)


# ---------------------------------------------------------------------------
# Suite 1: Tropical Koszul powers, Catalan-power determinants, full rank,
#          and Cauchy-residue log-derivative checks
# ---------------------------------------------------------------------------

def build_Bs(n: int, k: int, s_val: int, signed: bool, order: str = "lex", p: int | None = None) -> list[list[int]]:
    rows = subsets_ordered(n, k + 1, order)
    cols = subsets_ordered(n, k, order)
    col_idx = {c: idx for idx, c in enumerate(cols)}
    mat = [[0] * len(cols) for _ in range(len(rows))]
    for ri, J in enumerate(rows):
        J_set = set(J)
        for pos, a in enumerate(J):
            I = J[:pos] + J[pos + 1 :]
            ci = col_idx[I]
            n_a = sum(1 for c in range(a) if c not in J_set)
            val = s_val + n_a
            if signed and (pos % 2 == 1):
                val = -val
            mat[ri][ci] = val % p if p is not None else val
    return mat


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    m, mid, n = len(A), len(B), len(B[0])
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        row_i = A[i]
        out_i = C[i]
        for t in range(mid):
            v = row_i[t]
            if v != 0:
                row_b = B[t]
                for j in range(n):
                    if row_b[j] != 0:
                        out_i[j] += v * row_b[j]
    return C


def exterior_sign(diff: list[int], I: tuple[int, ...]) -> int:
    seq = list(diff) + list(I)
    inv = 0
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if (inv % 2 == 1) else 1


def formula_det_Bs_signed(k: int, s_val: int, p: int | None = None) -> int:
    eps = 0
    const_num = 1
    for x in range(k + 1):
        for y in range(x, k + 1):
            f_yx = ballot(y, x)
            g_yx = ballot(k - x, k - y)
            p_yx = math.comb(x + y, x - 1) if x >= 1 else 0
            q_yx = math.comb(x + y, x)
            eps = (eps + g_yx * (p_yx * (q_yx + 1) + x * f_yx)) % 2
            if (y - x) % 2 == 1:
                base = (y - x + 1) // 2
                exp = f_yx * g_yx
                if p is None:
                    const_num *= base ** exp
                else:
                    const_num = (const_num * pow(base, exp, p)) % p
    ck = catalan(k)
    poly_prod = 1
    for t in range(k + 1):
        fac = s_val + t
        if p is None:
            poly_prod *= fac ** ck
        else:
            poly_prod = (poly_prod * pow(fac % p, ck, p)) % p
    if p is None:
        res = const_num * poly_prod
        return -res if eps == 1 else res
    res = (const_num * poly_prod) % p
    return (p - res) % p if eps == 1 else res


def formula_det_Bs_signless(k: int, s_val: int, p: int | None = None) -> int:
    eps = 0
    const_num = 1
    for x in range(k + 1):
        for y in range(x, k + 1):
            f_yx = ballot(y, x)
            g_yx = ballot(k - x, k - y)
            p_yx = math.comb(x + y, x - 1) if x >= 1 else 0
            q_yx = math.comb(x + y, x)
            eps = (eps + g_yx * (p_yx * (q_yx + 1))) % 2
            exp = f_yx * g_yx
            base = (y - x + 1) if (y - x) % 2 == 0 else ((y - x + 1) // 2)
            if p is None:
                const_num *= base ** exp
            else:
                const_num = (const_num * pow(base, exp, p)) % p
    ck = catalan(k)
    poly_prod = 1
    for t in range(k + 1):
        fac = s_val + t
        if p is None:
            poly_prod *= fac ** ck
        else:
            poly_prod = (poly_prod * pow(fac % p, ck, p)) % p
    for t in range(k):
        fac = 2 * s_val + 2 * t + 1
        if p is None:
            poly_prod *= fac ** ck
        else:
            poly_prod = (poly_prod * pow(fac % p, ck, p)) % p
    if p is None:
        res = const_num * poly_prod
        return -res if eps == 1 else res
    res = (const_num * poly_prod) % p
    return (p - res) % p if eps == 1 else res


def build_log_deriv_mod(nodes: list[int], k_col: int, signed: bool, p: int) -> list[list[int]]:
    q = len(nodes)
    rows = subsets_ordered(q, k_col + 1, "lex")
    cols = subsets_ordered(q, k_col, "lex")
    col_idx = {c: idx for idx, c in enumerate(cols)}
    mat = [[0] * len(cols) for _ in range(len(rows))]
    for ri, J in enumerate(rows):
        J_set = set(J)
        Jc = [c for c in range(q) if c not in J_set]
        for pos, a in enumerate(J):
            I = J[:pos] + J[pos + 1 :]
            ci = col_idx[I]
            acc = 0
            for c in Jc:
                diff = (nodes[a] - nodes[c]) % p
                acc = (acc + pow(diff, p - 2, p)) % p
            if signed and (pos % 2 == 1):
                acc = (p - acc) % p
            mat[ri][ci] = acc
    return mat


def build_hermite_kp_transpose_mod(nodes: list[int], p_deg: int, mod: int) -> list[list[int]]:
    q = len(nodes)
    assert q == 2 * p_deg + 1
    n_bc = 2 * p_deg + 1
    slices = []
    for a in range(q):
        al = nodes[a] % mod
        v0 = [pow(al, m, mod) for m in range(n_bc)]
        v1 = [(m * pow(al, m - 1, mod)) % mod if m >= 1 else 0 for m in range(n_bc)]
        ev0 = [pow(al, u, mod) for u in range(p_deg)]
        ev1 = [pow(al, u, mod) for u in range(p_deg + 1)]
        mt = [[0] * n_bc for _ in range(n_bc)]
        for r_idx in range(n_bc):
            for u in range(p_deg):
                mt[r_idx][u] = (v0[r_idx] * ev0[u]) % mod
            for u in range(p_deg + 1):
                mt[r_idx][p_deg + u] = (v1[r_idx] * ev1[u]) % mod
        slices.append(mt)

    rows_I = subsets_ordered(q, p_deg, "lex")
    cols_J = subsets_ordered(q, p_deg + 1, "lex")
    col_J_idx = {J: idx for idx, J in enumerate(cols_J)}
    nrows = len(rows_I) * n_bc
    ncols = len(cols_J) * n_bc
    big = [[0] * ncols for _ in range(nrows)]
    for ri, I in enumerate(rows_I):
        I_set = set(I)
        for a in range(q):
            if a in I_set:
                continue
            J = tuple(sorted(I + (a,)))
            pos = J.index(a)
            sgn = (mod - 1) if (pos % 2 == 1) else 1
            ci = col_J_idx[J]
            mt = slices[a]
            r0 = ri * n_bc
            c0 = ci * n_bc
            for dr in range(n_bc):
                row_big = big[r0 + dr]
                row_mt = mt[dr]
                for dc in range(n_bc):
                    row_big[c0 + dc] = (sgn * row_mt[dc]) % mod
    return big


def build_T_r_signless_mod(nodes: list[int], r: int, p: int) -> list[list[int]]:
    q = len(nodes)
    rows_M = subsets_ordered(q, r + 1, "lex")
    cols_K = subsets_ordered(q, r, "lex")
    col_idx = {K: idx for idx, K in enumerate(cols_K)}
    mat = [[0] * len(cols_K) for _ in range(len(rows_M))]
    for ri, M in enumerate(rows_M):
        for pos, a in enumerate(M):
            K = M[:pos] + M[pos + 1 :]
            ci = col_idx[K]
            acc = 0
            for c in K:
                acc = (acc + pow((nodes[a] - nodes[c]) % p, p - 2, p)) % p
            mat[ri][ci] = acc
    return mat


def suite_1_tropical_koszul() -> dict:
    # 1. Exact r-fold powers
    lemma_checks = 0
    lemma_ok = True
    for n in range(3, 8):
        for k in range(n):
            for s_val in (1, 2, 3):
                for signed in (True, False):
                    P_mat = None
                    for r in range(1, k + 2):
                        B_cur = build_Bs(n, k - r + 1, s_val, signed, "lex", None)
                        P_mat = B_cur if P_mat is None else mat_mul_int(P_mat, B_cur)
                        rows = subsets_ordered(n, k + 1, "lex")
                        cols = subsets_ordered(n, k + 1 - r, "lex")
                        for ri, L in enumerate(rows):
                            L_set = set(L)
                            for ci, I in enumerate(cols):
                                I_set = set(I)
                                if not I_set.issubset(L_set):
                                    exp = 0
                                else:
                                    diff = [a for a in L if a not in I_set]
                                    Xs = [s_val + sum(1 for c in range(a) if c not in L_set) for a in diff]
                                    if signed:
                                        sg = exterior_sign(diff, I)
                                        val = sg * math.factorial(r // 2)
                                        for j in range(1, (r + 1) // 2 + 1):
                                            val *= Xs[2 * j - 2] + j - 1
                                        exp = val
                                    else:
                                        val = 1
                                        for j in range(1, r + 1):
                                            val *= j * Xs[j - 1] + (j * (j - 1)) // 2
                                        exp = val
                                if P_mat[ri][ci] != exp:
                                    lemma_ok = False
                        lemma_checks += 1

    # 2. Exact integer Bareiss determinants (k = 0..3, s = 0..4, lex + colex) and modular k = 4, 5
    det_int_ok = True
    for k in range(4):
        for signed in (True, False):
            for order in ("lex", "colex"):
                for s_val in range(5):
                    M = build_Bs(2 * k + 1, k, s_val, signed, order, None)
                    d_act = bareiss_det_int(M)
                    d_exp = formula_det_Bs_signed(k, s_val, None) if signed else formula_det_Bs_signless(k, s_val, None)
                    if d_act != d_exp:
                        det_int_ok = False

    det_mod_ok = True
    det_mod_samples = []
    for k in (4, 5):
        size_k = math.comb(2 * k + 1, k)
        for s_val in (1, 2, 7):
            for signed in (True, False):
                for p in (MOD_P, MOD_P2):
                    M = build_Bs(2 * k + 1, k, s_val, signed, "lex", p)
                    d_act = mod_det(M, p)
                    d_exp = formula_det_Bs_signed(k, s_val, p) if signed else formula_det_Bs_signless(k, s_val, p)
                    if d_act != d_exp:
                        det_mod_ok = False
                    if p == MOD_P and s_val == 1:
                        det_mod_samples.append({
                            "k": k, "size": size_k, "signed": signed,
                            "det_mod_p": d_act, "formula_mod_p": d_exp, "match": d_act == d_exp,
                        })

    # 3. Full rank sweep N = 1..9 and excluded roots
    full_rank_ok = True
    full_rank_count = 0
    for n in range(1, 10):
        for k in range(n):
            exp_rk = min(math.comb(n, k + 1), math.comb(n, k))
            for s_val in (1, 2):
                for signed in (True, False):
                    M = build_Bs(n, k, s_val, signed, "lex", MOD_P)
                    if mod_rank(M, MOD_P) != exp_rk:
                        full_rank_ok = False
                    full_rank_count += 1

    roots_ok = True
    inv2 = pow(2, MOD_P - 2, MOD_P)
    for k in (1, 2, 3):
        for t in range(k + 1):
            if mod_det(build_Bs(2 * k + 1, k, -t, True, "lex", MOD_P), MOD_P) != 0:
                roots_ok = False
        for u in range(2 * k + 1):
            s_mod = ((-u) * inv2) % MOD_P
            if mod_det(build_Bs(2 * k + 1, k, s_mod, False, "lex", MOD_P), MOD_P) != 0:
                roots_ok = False

    # 4. Hermite--Vandermonde transpose isomorphism & symmetric-node signed jump & residue master identity
    iso_ok = True
    iso_records = []
    for p_deg in (1, 2, 3):
        nodes = list(range(2 * p_deg)) + [2 * p_deg + 1]
        L_sl = build_log_deriv_mod(nodes, p_deg, False, MOD_P)
        dim_L = len(L_sl[0]) - mod_rank(L_sl, MOD_P)
        Kp_T = build_hermite_kp_transpose_mod(nodes, p_deg, MOD_P)
        dim_Kp = len(Kp_T[0]) - mod_rank(Kp_T, MOD_P)
        ok_p = (dim_L == dim_Kp == catalan(p_deg))
        if not ok_p:
            iso_ok = False
        iso_records.append({"p": p_deg, "dim_ker_L_sl": dim_L, "dim_ker_Kp_T": dim_Kp, "C_p": catalan(p_deg), "ok": ok_p})

    sym_jump_ok = True
    for p_deg, exp_sym, exp_gen in ((2, 2, 1), (4, 6, 3)):
        L_sym = build_log_deriv_mod(list(range(2 * p_deg + 1)), p_deg, True, MOD_P)
        L_gen = build_log_deriv_mod(list(range(2 * p_deg)) + [2 * p_deg + 1], p_deg, True, MOD_P)
        if len(L_sym[0]) - mod_rank(L_sym, MOD_P) != exp_sym:
            sym_jump_ok = False
        if len(L_gen[0]) - mod_rank(L_gen, MOD_P) != exp_gen:
            sym_jump_ok = False

    master_ok = True
    master_tests = 0
    for r in (2, 3, 4):
        q = r + 3
        nodes = [i + 1 for i in range(q)]
        Tr = build_T_r_signless_mod(nodes, r, MOD_P)
        cols_K = subsets_ordered(q, r, "lex")
        rows_M = subsets_ordered(q, r + 1, "lex")
        for m in (1, 2, 3):
            ts = [100 + 17 * j for j in range(1, m + 1)]
            vec = []
            for K in cols_K:
                val = 1
                for tj in ts:
                    for x in K:
                        val = (val * (tj - nodes[x])) % MOD_P
                vec.append(val)
            for ri, M in enumerate(rows_M):
                lhs = sum(w * vec[ci] for ci, w in enumerate(Tr[ri]) if w) % MOD_P
                rhs = 0
                for ell in range(m):
                    tl = ts[ell]
                    d2 = 0
                    for u_i in range(len(M)):
                        for v_i in range(u_i + 1, len(M)):
                            pr = 1
                            for w_i in range(len(M)):
                                if w_i != u_i and w_i != v_i:
                                    pr = (pr * (tl - nodes[M[w_i]])) % MOD_P
                            d2 = (d2 + pr) % MOD_P
                    d2 = (2 * d2) % MOD_P
                    num = d2
                    den = 1
                    for j in range(m):
                        if j != ell:
                            om_j = 1
                            for x in M:
                                om_j = (om_j * (ts[j] - nodes[x])) % MOD_P
                            num = (num * om_j) % MOD_P
                            den = (den * (ts[j] - tl)) % MOD_P
                    rhs = (rhs + num * pow(den, MOD_P - 2, MOD_P)) % MOD_P
                rhs = (rhs * inv2) % MOD_P
                if lhs != rhs:
                    master_ok = False
            master_tests += 1

    ok_all = all([lemma_ok, det_int_ok, det_mod_ok, full_rank_ok, roots_ok, iso_ok, sym_jump_ok, master_ok])
    return {
        "ok": ok_all,
        "rfold_power_checks": lemma_checks,
        "rfold_powers_ok": lemma_ok,
        "bareiss_det_k0_to_3_ok": det_int_ok,
        "mod_det_k4_k5_ok": det_mod_ok,
        "mod_det_samples": det_mod_samples,
        "full_rank_cases": full_rank_count,
        "full_rank_ok": full_rank_ok,
        "excluded_roots_ok": roots_ok,
        "hermite_iso_ok": iso_ok,
        "hermite_iso_records": iso_records,
        "sym_node_signed_jump_ok": sym_jump_ok,
        "residue_master_tests": master_tests,
        "residue_master_ok": master_ok,
    }


# ---------------------------------------------------------------------------
# Suite 2: Exterior realization, intertwining, nilpotent q-Euler, and S(p)
# ---------------------------------------------------------------------------

def poly_mod_omega(exp_t: int, omega_coeffs: list[Fraction]) -> list[Fraction]:
    q = len(omega_coeffs)
    vec = [Fraction(0)] * q
    if exp_t < q:
        vec[exp_t] = Fraction(1)
        return vec
    vec[q - 1] = Fraction(1)
    for _ in range(exp_t - (q - 1)):
        top = vec[q - 1]
        nxt = [Fraction(0)] + vec[: q - 1]
        if top != 0:
            for j in range(q):
                nxt[j] -= top * omega_coeffs[j]
        vec = nxt
    return vec


def wedge_expand_mod_omega(
    mu: tuple[int, ...], omega_coeffs: list[Fraction], basis_idx: dict[tuple[int, ...], int]
) -> list[Fraction]:
    vecs = [poly_mod_omega(e, omega_coeffs) for e in mu]
    out = [Fraction(0)] * len(basis_idx)
    cur: dict[tuple[int, ...], Fraction] = {(): Fraction(1)}
    for v in vecs:
        nz = [(idx, val) for idx, val in enumerate(v) if val != 0]
        nxt: dict[tuple[int, ...], Fraction] = {}
        for prev_tup, pval in cur.items():
            for idx, val in nz:
                if idx in prev_tup:
                    continue
                sw = sort_wedge(prev_tup + (idx,))
                if sw is not None:
                    sgn, ntup = sw
                    nxt[ntup] = nxt.get(ntup, Fraction(0)) + pval * val * sgn
        cur = {k: val for k, val in nxt.items() if val != 0}
    for tup, val in cur.items():
        out[basis_idx[tup]] = val
    return out


def suite_2_exterior_and_Sp() -> dict:
    sim_ok = True
    for nodes, r in (([0, 1, 3], 1), ([0, 1, 2, 4, 7], 2), ([0, 1, 2, 4, 7, 11, 16], 3)):
        q = len(nodes)
        cols_K = list(itertools.combinations(range(q), r))
        rows_M = list(itertools.combinations(range(q), r + 1))
        col_idx = {c: i for i, c in enumerate(cols_K)}

        def delta_f(sub: tuple[int, ...]) -> Fraction:
            pr = Fraction(1)
            for i in range(len(sub)):
                for j in range(i + 1, len(sub)):
                    pr *= Fraction(nodes[sub[i]] - nodes[sub[j]])
            return pr

        T_sl = [[Fraction(0)] * len(cols_K) for _ in range(len(rows_M))]
        T_lag = [[Fraction(0)] * len(cols_K) for _ in range(len(rows_M))]
        for ri, M in enumerate(rows_M):
            for pos, a in enumerate(M):
                I = M[:pos] + M[pos + 1 :]
                ci = col_idx[I]
                T_sl[ri][ci] = sum(Fraction(1, nodes[a] - nodes[b]) for b in I)
                om_prime = Fraction(0)
                for b in I:
                    pr = Fraction(1)
                    for c in I:
                        if c != b:
                            pr *= Fraction(nodes[a] - nodes[c])
                    om_prime += pr
                sgn = -1 if (pos % 2 == 1) else 1
                T_lag[ri][ci] = Fraction(sgn) * om_prime

        for ri, M in enumerate(rows_M):
            dm = delta_f(M)
            for ci, K in enumerate(cols_K):
                if dm * T_sl[ri][ci] / delta_f(K) != T_lag[ri][ci]:
                    sim_ok = False

        om = [Fraction(1)]
        for a in nodes:
            nxt = [Fraction(0)] * (len(om) + 1)
            for j, c in enumerate(om):
                nxt[j] -= c * Fraction(a)
                nxt[j + 1] += c
            om = nxt
        omega_c = om[:q]

        mon_r = [tuple(reversed(c)) for c in itertools.combinations(range(q), r)]
        mon_rp1 = [tuple(reversed(c)) for c in itertools.combinations(range(q), r + 1)]
        idx_r = {t: i for i, t in enumerate(mon_r)}
        idx_rp1 = {t: i for i, t in enumerate(mon_rp1)}

        for om_c in (omega_c, [Fraction(0)] * q):
            T_om = [[Fraction(0)] * len(mon_r) for _ in range(len(mon_rp1))]
            for ci, mu in enumerate(mon_r):
                for nu, coef in apply_T_tilde_basis(mu).items():
                    ev = wedge_expand_mod_omega(nu, om_c, idx_rp1)
                    for ri in range(len(mon_rp1)):
                        T_om[ri][ci] += Fraction(coef) * ev[ri]
            for deg in range(7):
                for lam in partitions_bounded(r, deg):
                    mu = tuple(lam[i] + r - 1 - i for i in range(r))
                    lhs_v = [Fraction(0)] * len(mon_rp1)
                    for nu, coef in apply_T_tilde_basis(mu).items():
                        ev = wedge_expand_mod_omega(nu, om_c, idx_rp1)
                        for ri in range(len(mon_rp1)):
                            lhs_v[ri] += Fraction(coef) * ev[ri]
                    proj_v = wedge_expand_mod_omega(mu, om_c, idx_r)
                    rhs_v = [sum(T_om[ri][ci] * proj_v[ci] for ci in range(len(mon_r))) for ri in range(len(mon_rp1))]
                    if lhs_v != rhs_v:
                        sim_ok = False

    # Nilpotent q-Euler characteristic check for p = 1..4
    nilp_ok = True
    for p_ord in (1, 2, 3, 4):
        max_d = p_ord * (p_ord + 1)
        qcat = q_catalan_coeffs(p_ord)
        h_ker = []
        h_coker = []
        for d in range(max_d + 1):
            dom_mu = [
                tuple(lam[i] + p_ord - 1 - i for i in range(p_ord))
                for lam in partitions_bounded(p_ord, d, p_ord + 1)
            ]
            cod_nu = [
                tuple(lam[i] + p_ord - i for i in range(p_ord + 1))
                for lam in (partitions_bounded(p_ord + 1, d - 1, p_ord) if d >= 1 else [])
            ]
            cod_idx = {nu: i for i, nu in enumerate(cod_nu)}
            if not dom_mu or not cod_nu:
                rk = 0
            else:
                mat = [[Fraction(0)] * len(dom_mu) for _ in range(len(cod_nu))]
                for ci, mu in enumerate(dom_mu):
                    for nu, coef in apply_T_tilde_basis(mu).items():
                        if nu[0] <= 2 * p_ord and nu in cod_idx:
                            mat[cod_idx[nu]][ci] += Fraction(coef)
                rk = frac_rank(mat)
            h_ker.append(len(dom_mu) - rk)
            h_coker.append(len(cod_nu) - rk)
        exp_ker = qcat + [0] * (len(h_ker) - len(qcat))
        exp_coker = ([0] * (2 * p_ord + 1) + qcat + [0] * len(h_coker))[: len(h_coker)]
        if h_ker != exp_ker or h_coker != exp_coker:
            nilp_ok = False

    # Ferrers-diagram exclusion & S(p) exact values for p = 1..30
    max_N = 950
    part_num = [0] * (max_N + 1)
    part_num[0] = 1
    for n in range(1, max_N + 1):
        s = 0
        k = 1
        while True:
            g1 = k * (3 * k - 1) // 2
            g2 = k * (3 * k + 1) // 2
            if g1 > n:
                break
            sign = 1 if (k % 2 == 1) else -1
            s += sign * part_num[n - g1]
            if g2 <= n:
                s += sign * part_num[n - g2]
            k += 1
        part_num[n] = s
    pref_part = []
    acc = 0
    for val in part_num:
        acc += val
        pref_part.append(acc)

    ferrers_ok = True
    sp_samples = {}
    for p in range(1, 31):
        b = q_binomial_coeffs(2 * p + 1, p)
        L_b = len(b)
        for D in range(min(L_b, max_N + 1)):
            s1 = pref_part[D - p - 1] if D >= p + 1 else 0
            s2 = pref_part[D - p - 2] if D >= p + 2 else 0
            if b[D] < part_num[D] - s1 - s2:
                ferrers_ok = False
        S_p = sum(
            max(0, b[d] - (b[d - 1] if d >= 1 else 0) - (b[d - p - 2] if d >= p + 2 else 0))
            for d in range(L_b)
        )
        if p in (1, 2, 3, 4, 5, 6, 10, 20, 30):
            sp_samples[str(p)] = S_p

    anchors_ok = (
        sp_samples["1"] == 1
        and sp_samples["2"] == 2
        and sp_samples["3"] == 4
        and sp_samples["4"] == 7
        and sp_samples["5"] == 16
        and sp_samples["6"] == 34
        and sp_samples["10"] == 859
        and sp_samples["20"] == 3502545
        and sp_samples["30"] == 12515392328
    )

    return {
        "ok": sim_ok and nilp_ok and ferrers_ok and anchors_ok,
        "exterior_similarity_and_intertwining_ok": sim_ok,
        "nilpotent_q_euler_p1_to_4_ok": nilp_ok,
        "ferrers_exclusion_p1_to_30_ok": ferrers_ok,
        "Sp_anchors_ok": anchors_ok,
        "Sp_samples": sp_samples,
    }


# ---------------------------------------------------------------------------
# Suite 3: Exact Global Q/Z Closure Through p = 1..6 (Zero Modular Assumptions)
# ---------------------------------------------------------------------------

def build_exact_Z_kernel_for_p(p_ord: int) -> tuple[dict[int, tuple[list[tuple[int, ...]], list[list[int]]]], dict]:
    qcat = q_catalan_coeffs(p_ord)
    C_p = sum(qcat)
    M_crt = CRT_P1 * CRT_P2
    inv_p1_mod_p2 = pow(CRT_P1, CRT_P2 - 2, CRT_P2)

    ker_data: dict[int, tuple[list[tuple[int, ...]], list[list[int]]]] = {}
    all_zero_Z = True
    all_bareiss_nz = True
    total_vecs = 0
    max_bits = 0
    hilb_certified = []
    proj_rank_certified = 0

    for d in range(p_ord * (p_ord - 1) + 1):
        exp_cd = qcat[d]
        dom_mu = [
            tuple(lam[i] + p_ord - 1 - i for i in range(p_ord))
            for lam in partitions_bounded(p_ord, d, max_part=2 * (p_ord - 1))
        ]
        n_dom = len(dom_mu)
        cod_to_row: dict[tuple[int, ...], int] = {}
        rows_exact: list[dict[int, int]] = []
        for ci, mu in enumerate(dom_mu):
            for nu, coef in apply_T_tilde_basis(mu).items():
                ri = cod_to_row.get(nu)
                if ri is None:
                    ri = len(rows_exact)
                    cod_to_row[nu] = ri
                    rows_exact.append({})
                nv = rows_exact[ri].get(ci, 0) + coef
                if nv == 0:
                    rows_exact[ri].pop(ci, None)
                else:
                    rows_exact[ri][ci] = nv

        if not rows_exact:
            int_vecs = [[1 if i == j else 0 for j in range(n_dom)] for i in range(n_dom)]
        else:
            _, ns1, piv1 = sparse_mod_rref_nullspace(n_dom, rows_exact, CRT_P1)
            _, ns2, piv2 = sparse_mod_rref_nullspace(n_dom, rows_exact, CRT_P2)
            assert piv1 == piv2 and len(ns1) == len(ns2) == exp_cd
            int_vecs = []
            for v1, v2 in zip(ns1, ns2):
                rats: list[tuple[int, int]] = []
                lcm_d = 1
                for a1, a2 in zip(v1, v2):
                    if a1 == 0 and a2 == 0:
                        rats.append((0, 1))
                        continue
                    k_crt = ((a2 - a1) * inv_p1_mod_p2) % CRT_P2
                    val_crt = a1 + CRT_P1 * k_crt
                    rec = wang_rat_reconstruct(val_crt, M_crt)
                    assert rec is not None, f"Wang reconstruction failed at p={p_ord}, d={d}"
                    num, den = rec
                    rats.append((num, den))
                    lcm_d = math.lcm(lcm_d, den)
                ivec = [num * (lcm_d // den) for num, den in rats]
                g = 0
                for x in ivec:
                    g = math.gcd(g, abs(x))
                assert g > 0
                ivec = [x // g for x in ivec]
                int_vecs.append(ivec)

        # Direct exact integer certification (zero modular assumptions)
        for ivec in int_vecs:
            for x in ivec:
                bl = abs(x).bit_length()
                if bl > max_bits:
                    max_bits = bl
            for row in rows_exact:
                if sum(coef * ivec[ci] for ci, coef in row.items()) != 0:
                    all_zero_Z = False

        cd = len(int_vecs)
        hilb_certified.append(cd)
        total_vecs += cd
        if cd > 0:
            keep_cols = [ci for ci, mu in enumerate(dom_mu) if mu[0] <= 2 * p_ord]
            proj_rows_mod = [
                {vi: int_vecs[vi][ci] % CRT_P1 for vi in range(cd) if int_vecs[vi][ci] % CRT_P1 != 0}
                for ci in keep_cols
            ]
            chosen_keep: list[int] = []
            piv_basis: dict[int, dict[int, int]] = {}
            for local_i, r_sp in enumerate(proj_rows_mod):
                cur = dict(r_sp)
                while cur:
                    piv = min(cur.keys())
                    if piv not in piv_basis:
                        inv = pow(cur[piv], CRT_P1 - 2, CRT_P1)
                        piv_basis[piv] = {c: (v * inv) % CRT_P1 for c, v in cur.items()}
                        chosen_keep.append(keep_cols[local_i])
                        break
                    fac = cur[piv]
                    brow = piv_basis[piv]
                    for c, bv in brow.items():
                        nv = (cur.get(c, 0) - fac * bv) % CRT_P1
                        if nv == 0:
                            cur.pop(c, None)
                        else:
                            cur[c] = nv
                if len(chosen_keep) == cd:
                    break
            assert len(chosen_keep) == cd
            sub_mat = [[int_vecs[vi][ci] for ci in chosen_keep] for vi in range(cd)]
            if bareiss_det_int(sub_mat) == 0:
                all_bareiss_nz = False
            else:
                proj_rank_certified += cd

        ker_data[d] = (dom_mu, int_vecs)

    ok_p = (
        all_zero_Z
        and all_bareiss_nz
        and total_vecs == C_p
        and proj_rank_certified == C_p
        and hilb_certified == qcat
    )
    summary = {
        "p": p_ord,
        "C_p": C_p,
        "total_dim_certified_Z": total_vecs,
        "proj_rank_bareiss_Z": proj_rank_certified,
        "exact_hilb_eq_Cp_q": hilb_certified == qcat,
        "all_T_tilde_v_eq_0_in_Z": all_zero_Z,
        "all_bareiss_minors_nonzero_in_Z": all_bareiss_nz,
        "max_coeff_bit_length": max_bits,
        "ok": ok_p,
    }
    return ker_data, summary


def suite_3_exact_Z_closure_p1_to_6() -> tuple[dict, dict]:
    all_ker = {}
    records = []
    all_ok = True
    for p_ord in (1, 2, 3, 4, 5, 6):
        kdata, summ = build_exact_Z_kernel_for_p(p_ord)
        all_ker[p_ord] = kdata
        records.append(summ)
        if not summ["ok"]:
            all_ok = False
    return all_ker, {"ok": all_ok, "records_p1_to_6": records}


# ---------------------------------------------------------------------------
# Suite 4: Derivation, top-exponent recurrence, block decomposition,
#          wedge-adjoint S_{p, t^{2p+1}}, and multigraph family W_{a, G, k}
# ---------------------------------------------------------------------------

def h_diff_table(A_vals: list[Fraction], B_vals: list[Fraction], max_k: int) -> list[Fraction]:
    c = [Fraction(0)] * (max_k + 1)
    c[0] = Fraction(1)
    for y in B_vals:
        for k in range(max_k, 0, -1):
            c[k] -= y * c[k - 1]
    for x in A_vals:
        for k in range(1, max_k + 1):
            c[k] += x * c[k - 1]
    return c


def delta_sq(vals: list[Fraction]) -> Fraction:
    pr = Fraction(1)
    n = len(vals)
    for i in range(n):
        for j in range(i + 1, n):
            d = vals[i] - vals[j]
            pr *= d * d
    return pr


def eval_W_multigraph(xs: list[Fraction], comp: tuple[int, ...], edges: list[tuple[int, int, int]]) -> Fraction:
    r = len(xs)
    m = len(comp)
    max_k_pair: dict[tuple[int, int], int] = {}
    for u, v, ke in edges:
        if ke > max_k_pair.get((u, v), 0):
            max_k_pair[(u, v)] = ke

    def gen_ordered_parts(rem_idxs: list[int], block_i: int, acc: list[list[int]]):
        if block_i == m:
            yield acc
            return
        sz = comp[block_i]
        for comb in itertools.combinations(rem_idxs, sz):
            cset = set(comb)
            nxt = [idx for idx in rem_idxs if idx not in cset]
            acc.append(list(comb))
            yield from gen_ordered_parts(nxt, block_i + 1, acc)
            acc.pop()

    total = Fraction(0)
    for blocks in gen_ordered_parts(list(range(r)), 0, []):
        b_vals = [[xs[i] for i in blk] for blk in blocks]
        term = Fraction(1)
        for bv in b_vals:
            term *= delta_sq(bv)
        if term == 0:
            continue
        h_cache = {(u, v): h_diff_table(b_vals[u], b_vals[v], mk) for (u, v), mk in max_k_pair.items()}
        for u, v, ke in edges:
            term *= h_cache[(u, v)][ke]
        total += term
    return total


def generate_admissible_graphs(comp: tuple[int, ...], target_edge_deg: int) -> list[list[tuple[int, int, int]]]:
    m = len(comp)
    if target_edge_deg == 0:
        return [[]]
    edge_types = [
        (u, v, k)
        for u in range(m)
        for v in range(m)
        if u != v
        for k in range(1, min(target_edge_deg, 2 * comp[v]) + 1)
    ]
    out: list[list[tuple[int, int, int]]] = []
    caps = [2 * a for a in comp]

    def rec(start_idx: int, rem_deg: int, used_cap: list[int], cur: list[tuple[int, int, int]]) -> None:
        if rem_deg == 0:
            out.append(list(cur))
            return
        for idx in range(start_idx, len(edge_types)):
            u, v, k = edge_types[idx]
            if k > rem_deg:
                continue
            if used_cap[u] + 1 > caps[u] or used_cap[v] + k > caps[v]:
                continue
            used_cap[u] += 1
            used_cap[v] += k
            cur.append((u, v, k))
            rec(idx, rem_deg - k, used_cap, cur)
            cur.pop()
            used_cap[u] -= 1
            used_cap[v] -= k

    rec(0, target_edge_deg, [0] * m, [])
    return out


def suite_4_structure_and_multigraphs(all_ker: dict) -> dict:
    # 1. Derivation commutation and D(K_r) <= K_r
    comm_D_ok = True
    comm_D_checks = 0
    for r in (1, 2, 3, 4):
        for d in range(7):
            for lam in partitions_bounded(r, d):
                mu = tuple(lam[i] + r - 1 - i for i in range(r))
                lhs: dict[tuple[int, ...], int] = {}
                for nmu, c1 in apply_D_wedge_basis(mu).items():
                    for nu, c2 in apply_T_tilde_basis(nmu).items():
                        nv = lhs.get(nu, 0) + c1 * c2
                        if nv == 0:
                            lhs.pop(nu, None)
                        else:
                            lhs[nu] = nv
                rhs: dict[tuple[int, ...], int] = {}
                for nu, c1 in apply_T_tilde_basis(mu).items():
                    for nnu, c2 in apply_D_wedge_basis(nu).items():
                        nv = rhs.get(nnu, 0) + c1 * c2
                        if nv == 0:
                            rhs.pop(nnu, None)
                        else:
                            rhs[nnu] = nv
                if lhs != rhs:
                    comm_D_ok = False
                comm_D_checks += 1

    d_preserves_ok = True
    for r in (2, 3, 4, 5):
        for _, (dom_mu, int_vecs) in all_ker[r].items():
            for ivec in int_vecs:
                d_img: dict[tuple[int, ...], int] = {}
                for ci, val in enumerate(ivec):
                    if val != 0:
                        for nmu, c1 in apply_D_wedge_basis(dom_mu[ci]).items():
                            nv = d_img.get(nmu, 0) + val * c1
                            if nv == 0:
                                d_img.pop(nmu, None)
                            else:
                                d_img[nmu] = nv
                t_img: dict[tuple[int, ...], int] = {}
                for nmu, val in d_img.items():
                    for nu, c2 in apply_T_tilde_basis(nmu).items():
                        nv = t_img.get(nu, 0) + val * c2
                        if nv == 0:
                            t_img.pop(nu, None)
                        else:
                            t_img[nu] = nv
                if t_img:
                    d_preserves_ok = False

    # 2. Top-exponent recurrence & shuffle-commutator
    top_rec_ok = True
    top_rec_checks = 0
    for r in (2, 3, 4):
        for M in range(r, 2 * r + 3):
            for deg in range(6):
                for lam in partitions_bounded(r - 1, deg):
                    eta = tuple(lam[i] + (r - 2) - i for i in range(r - 1))
                    if eta[0] >= M:
                        continue
                    lhs = apply_T_tilde_basis((M,) + eta)
                    rhs: dict[tuple[int, ...], int] = {}
                    for nu, c in apply_T_tilde_basis(eta).items():
                        sw = sort_wedge((M + 1,) + nu)
                        if sw is not None:
                            sgn, fnu = sw
                            nv = rhs.get(fnu, 0) + c * sgn
                            if nv == 0:
                                rhs.pop(fnu, None)
                            else:
                                rhs[fnu] = nv
                    for nu, c in apply_T_tilde_1_basis(eta).items():
                        sw = sort_wedge((M,) + nu)
                        if sw is not None:
                            sgn, fnu = sw
                            nv = rhs.get(fnu, 0) - c * sgn
                            if nv == 0:
                                rhs.pop(fnu, None)
                            else:
                                rhs[fnu] = nv
                    if lhs != rhs:
                        top_rec_ok = False
                    top_rec_checks += 1

    # 3. Block lower-triangular decomposition, q = 2p surj/inj, wedge-adjoint, non-conjugacy
    block_ok = True
    for p_ord in (1, 2, 3, 4):
        for eta_asc in itertools.combinations(range(2 * p_ord), p_ord - 1):
            eta = tuple(reversed(eta_asc))
            mu = (2 * p_ord,) + eta
            img_full = {nu: c for nu, c in apply_T_tilde_basis(mu).items() if nu[0] <= 2 * p_ord}
            if any(nu[0] != 2 * p_ord for nu in img_full):
                block_ok = False
            exp_img = {(2 * p_ord,) + nu_s: -c for nu_s, c in apply_T_tilde_1_basis(eta).items() if nu_s[0] < 2 * p_ord}
            if img_full != exp_img:
                block_ok = False

    adjoint_ok = True
    adjoint_pairs = 0
    for p_ord in (1, 2, 3):
        basis_p = [tuple(reversed(c)) for c in itertools.combinations(range(2 * p_ord + 1), p_ord)]
        full_top = tuple(range(2 * p_ord, -1, -1))
        T_cache = {b: {nu: c for nu, c in apply_T_tilde_basis(b).items() if nu[0] <= 2 * p_ord} for b in basis_p}
        S_cache = {a: apply_S_nilpotent_basis(a, p_ord) for a in basis_p}
        for a in basis_p:
            for b in basis_p:
                lhs = 0
                for nu, coef in T_cache[b].items():
                    sw = sort_wedge(a + nu)
                    if sw is not None:
                        sgn, tup = sw
                        assert tup == full_top
                        lhs += coef * sgn
                rhs = 0
                for nu, coef in S_cache[a].items():
                    sw = sort_wedge(b + nu)
                    if sw is not None:
                        sgn, tup = sw
                        assert tup == full_top
                        rhs += coef * sgn
                if lhs != rhs:
                    adjoint_ok = False
                adjoint_pairs += 1

    kerS_ok = True
    for p_ord in (1, 2, 3, 4):
        qcat = q_catalan_coeffs(p_ord)
        max_d = p_ord * (p_ord + 1)
        h_s = []
        for d in range(max_d + 1):
            dom_mu = [tuple(lam[i] + p_ord - 1 - i for i in range(p_ord)) for lam in partitions_bounded(p_ord, d, p_ord + 1)]
            cod_nu = [
                tuple(lam[i] + p_ord - i for i in range(p_ord + 1))
                for lam in (partitions_bounded(p_ord + 1, d - 1, p_ord) if d >= 1 else [])
            ]
            cidx = {nu: i for i, nu in enumerate(cod_nu)}
            if not dom_mu:
                h_s.append(0)
            elif not cod_nu:
                h_s.append(len(dom_mu))
            else:
                mat = [[Fraction(0)] * len(dom_mu) for _ in range(len(cod_nu))]
                for ci, mu in enumerate(dom_mu):
                    for nu, coef in apply_S_nilpotent_basis(mu, p_ord).items():
                        if nu in cidx:
                            mat[cidx[nu]][ci] += Fraction(coef)
                h_s.append(len(dom_mu) - frac_rank(mat))
        if h_s != qcat + [0] * (len(h_s) - len(qcat)):
            kerS_ok = False

    t_20 = apply_T_tilde_basis((2, 0)).get((2, 1, 0), 0)
    s_20 = apply_S_nilpotent_basis((2, 0), 2).get((2, 1, 0), 0)
    t_32 = apply_T_tilde_basis((3, 2)).get((3, 2, 1), 0)
    s_32 = apply_S_nilpotent_basis((3, 2), 2).get((3, 2, 1), 0)
    nonconj_ok = (t_20 == -3 and s_20 == -2 and t_32 == 2 and s_32 == 3 and Fraction(s_20, t_20) != Fraction(s_32, t_32))

    # 4. Multigraph Cauchy-residue family Q-span for r = 1..4
    nodes_base = [Fraction(0), Fraction(1), Fraction(3), Fraction(7), Fraction(13), Fraction(21)]
    all_vanish_ok = True
    span_records = []
    span_all_ok = True

    def apply_T_eval(fn, M_vals: list[Fraction]) -> Fraction:
        acc = Fraction(0)
        sz = len(M_vals)
        for i in range(sz):
            w = sum(Fraction(1) / (M_vals[i] - M_vals[j]) for j in range(sz) if j != i)
            acc += w * fn(M_vals[:i] + M_vals[i + 1 :])
        return acc

    def block_partitions(r_val: int) -> list[tuple[int, ...]]:
        res = []

        def rec(rem: int, mn: int, cur: list[int]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for v in range(mn, rem + 1):
                cur.append(v)
                rec(rem - v, v, cur)
                cur.pop()

        rec(r_val, 1, [])
        return res

    def sample_r_tuples(r_val: int, count: int) -> list[list[Fraction]]:
        pts = []
        state = 20261228 + 101 * r_val
        while len(pts) < count:
            tup = []
            used = set()
            while len(tup) < r_val:
                state = (1103515245 * state + 12345) & 0x7FFFFFFF
                val = (state % 47) - 23
                if val not in used:
                    used.add(val)
                    tup.append(Fraction(val))
            pts.append(tup)
        return pts

    for r in (1, 2, 3, 4):
        qcat = q_catalan_coeffs(r)
        comps = block_partitions(r)
        M_test = nodes_base[: r + 1]
        pts_eval = sample_r_tuples(r, max(qcat) + 6)
        span_by_d = []
        vanish_cnt = 0
        for d in range(r * (r - 1) + 1):
            exp_cd = qcat[d]
            gens = []
            for comp in comps:
                base_deg = sum(a * (a - 1) for a in comp)
                if base_deg > d:
                    continue
                for g_edges in generate_admissible_graphs(comp, d - base_deg):
                    gens.append((comp, g_edges))
            for comp, g_edges in gens[:20]:
                if apply_T_eval(lambda vs, c=comp, ge=g_edges: eval_W_multigraph(vs, c, ge), M_test) != 0:
                    all_vanish_ok = False
                vanish_cnt += 1
            if exp_cd == 0:
                span_by_d.append(0)
                continue
            mat_cols: list[list[Fraction]] = []
            cur_rk = 0
            for comp, g_edges in gens:
                col = [eval_W_multigraph(pt, comp, g_edges) for pt in pts_eval]
                if not any(v != 0 for v in col):
                    continue
                cand_mat = [[mat_cols[c][ri] for c in range(len(mat_cols))] + [col[ri]] for ri in range(len(pts_eval))]
                new_rk = frac_rank(cand_mat)
                if new_rk > cur_rk:
                    mat_cols.append(col)
                    cur_rk = new_rk
                    if apply_T_eval(lambda vs, c=comp, ge=g_edges: eval_W_multigraph(vs, c, ge), M_test) != 0:
                        all_vanish_ok = False
                    if cur_rk == exp_cd:
                        break
            span_by_d.append(cur_rk)
        ok_r = (span_by_d == qcat and sum(span_by_d) == sum(qcat))
        if not ok_r:
            span_all_ok = False
        span_records.append({
            "r": r, "C_r": sum(qcat), "span_hilb_Q": span_by_d,
            "vanish_checks": vanish_cnt, "full_span_ok": ok_r,
        })

    ok_all = all([comm_D_ok, d_preserves_ok, top_rec_ok, block_ok, adjoint_ok, kerS_ok, nonconj_ok, all_vanish_ok, span_all_ok])
    return {
        "ok": ok_all,
        "comm_D_checks": comm_D_checks,
        "comm_D_ok": comm_D_ok,
        "D_preserves_K2_to_K5_in_Z_ok": d_preserves_ok,
        "top_exponent_checks": top_rec_checks,
        "top_exponent_recurrence_ok": top_rec_ok,
        "block_triangular_p1_to_4_ok": block_ok,
        "wedge_adjoint_pairs_checked": adjoint_pairs,
        "wedge_adjoint_ok": adjoint_ok,
        "hilb_ker_S_eq_Cp_q_p1_to_4_ok": kerS_ok,
        "p2_nonconjugacy_ratios": [str(Fraction(s_20, t_20)), str(Fraction(s_32, t_32))],
        "nonconj_ok": nonconj_ok,
        "multigraph_all_vanish_Q_ok": all_vanish_ok,
        "multigraph_full_span_r1_to_4_ok": span_all_ok,
        "multigraph_span_records": span_records,
    }


def run_all() -> dict:
    s1 = suite_1_tropical_koszul()
    s2 = suite_2_exterior_and_Sp()
    all_ker, s3 = suite_3_exact_Z_closure_p1_to_6()
    s4 = suite_4_structure_and_multigraphs(all_ker)
    suites = {
        "suite_1_tropical_koszul": s1,
        "suite_2_exterior_and_Sp": s2,
        "suite_3_exact_Z_closure_p1_to_6": s3,
        "suite_4_structure_and_multigraphs": s4,
    }
    return {
        "version": "v3",
        "overall_ok": all(v["ok"] for v in suites.values()),
        "suites": suites,
    }


def main() -> None:
    p1 = run_all()
    raw1 = (json.dumps(p1, indent=2) + "\n").encode("utf-8")
    h1 = hashlib.sha256(raw1).hexdigest()
    p2 = run_all()
    raw2 = (json.dumps(p2, indent=2) + "\n").encode("utf-8")
    h2 = hashlib.sha256(raw2).hexdigest()
    assert raw1 == raw2 and h1 == h2, f"Non-deterministic double-run: {h1} != {h2}"
    assert p1["overall_ok"], f"Verification failed: {json.dumps(p1, indent=2)}"
    OUT_JSON.write_bytes(raw1)
    print(f"WROTE {OUT_JSON.name} bytes={len(raw1)} sha256={h1} overall_ok={p1['overall_ok']} run1_eq_run2=True")


if __name__ == "__main__":
    main()
