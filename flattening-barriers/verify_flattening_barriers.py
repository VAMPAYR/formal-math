"""Standalone deterministic verifier for:
  "Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors"
and its accompanying note of unsuccessful approaches.

Checks performed (using exact integer/rational arithmetic, SymPy symbolic checks
required unless --allow-no-sympy is passed, modular Gaussian elimination modulo
P1 = 1_000_003 and P2 = 1_000_033, and double-precision floating-point evaluation
for real-valued bounds in Corollary 1.3 and Theorem 1.4 Table 2):
  1. Symbolic verification of Theorem 1.1's eight-projection identities, dual
     weights (c_000, c_100, c_010), primal optimality witness (X_A*, X_B*, X_C*),
     strict improvement over uniform factorizable scaling, Proposition 1.2's
     polynomial expansion, and Corollary 1.3's algebraic identity.
  2. Theorem 1.1: Exact rational LP strong duality for 1 <= nA <= nB <= nC <= 12
     (nC >= 2), numerical check of Lemma 3.1 balancing and eqs. (3.2)-(3.12) on
     a (2, 2, 3) matrix tuple, generic odd-q Koszul invertibility, and truncated
     Hermite--Vandermonde tensors S_{q,h} and U_5 oplus S_{5,1} (full rank mod
     P1 proves invertibility over C unconditionally since rank_C >= rank_{F_p}).
  3. Proposition 1.2: Explicit rectangular block-structured exponential tensor
     bounds T_{q,n}, including exponent bound j < m_B e < (3/2) n^{3/4} and the
     q <= n nonemptiness threshold n = 12,156.
  4. Corollary 1.3: Single-factor threshold at q = sqrt(2n) - 1 and exhaustive
     three-factor check (<= 4n - 4 after ceiling, plus unrounded bound) for
     2 <= n <= 60.
  5. Theorem 1.4: Slope signs, exhaustive check (via double-precision logs) over
     uniform single-block triples (c, c, c) with 1 <= c <= min(n, 3) for n in
     {2, 3, 4, 5, 6, 10, 36}, the linear-scaling Table 2 sweep for k in {2, 3},
     1/2/3 active factors, and n in {36, 100, 1000, 4096}, and a direct
     per-bipartition check of min(dim W_1, dim W_2) / B <= bound (5.2) across
     all nontrivial unordered bipartitions on diagrams with <= 5 blocks at n = 36.
  6. Theorem 1.5 (Example 6.2): Projector ranks and scalar idempotency checks
     (e_{(2,1)}^2 = 3 e_{(2,1)}, c_{T1}^2 = 3 c_{T1}, e_{(2,1,1)}^2 = 8 e_{(2,1,1)},
     c_{U1}^2 = 8 c_{U1}), plus rank factorization for both opposite-side (ratio
     f^alpha = 2) and same-side (ratio 1) bipartitions at n = 3, k = 1, a = 3,
     alpha = (2,1), lambda = (2,1,1).
  7. Companion note Section 5.1: Exact modular rank collapse of Phi_{0,0}
     (n = 3..6) and the asymmetric k = 2 map (n = 3..5) to n^2.
  8. Companion note Section 6 (Table 1): Exploratory hook-content Weyl-branching
     proxy ratios at n = 36 with exact branching-identity checks.

Requirements: Python 3.10+, numpy, sympy (pass --allow-no-sympy to skip #1).
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import pathlib
import random
import sys
from fractions import Fraction
from math import comb

import numpy as np

sys.dont_write_bytecode = True

P1 = 1_000_003
P2 = 1_000_033


def exact_rank_mod(mat: list[list[int]], p: int) -> int:
    """Compute exact rank of an integer matrix modulo a prime p (< 2^30)."""
    if not mat or not mat[0]:
        return 0
    A = np.array([[v % p for v in row] for row in mat], dtype=np.int64)
    m, n = A.shape
    r = 0
    for c in range(n):
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r, c:] = (A[r, c:] * inv) % p
        if r + 1 < m:
            factors = A[r + 1 :, c]
            mask = factors != 0
            if np.any(mask):
                sub = A[r + 1 :][mask]
                sub[:, c:] = (sub[:, c:] - factors[mask, None] * A[r, c:]) % p
                A[r + 1 :][mask] = sub
        r += 1
        if r == m:
            break
    return r


def dual_prime_rank(mat: list[list[int]]) -> int:
    """Return exact rank modulo P1 and P2, raising if the two primes disagree."""
    r1 = exact_rank_mod(mat, P1)
    r2 = exact_rank_mod(mat, P2)
    if r1 != r2:
        raise RuntimeError(f"Prime mismatch: {r1} != {r2}")
    return r1


def sparse_to_dense(op: dict[int, dict[int, int]], size: int) -> list[list[int]]:
    mat = [[0] * size for _ in range(size)]
    for i, row in op.items():
        for j, val in row.items():
            mat[i][j] = val
    return mat


def check_symbolic_identities() -> dict:
    """Symbolically verify the polynomial identities in Theorem 1.1, Prop. 1.2, Cor. 1.3."""
    try:
        import sympy as sp
    except ImportError:
        return {"sympy_available": False, "all_ok": False, "skipped": True}

    nA, nB, nC, eta, XA, XB, XC = sp.symbols("nA nB nC eta XA XB XC", positive=True)
    jA, jB, jC = sp.symbols("jA jB jC")
    exp_map = {
        frozenset(): eta,
        frozenset("A"): XA,
        frozenset("B"): XB,
        frozenset("C"): XC,
        frozenset("AB"): XC,
        frozenset("AC"): XB,
        frozenset("BC"): XA,
        frozenset("ABC"): eta,
    }

    def eval_proj(expr: sp.Expr) -> sp.Expr:
        poly = sp.Poly(sp.expand(expr), jA, jB, jC)
        res = sp.Integer(0)
        for (a, b, c), coeff in poly.terms():
            key = frozenset(("A" if a else "") + ("B" if b else "") + ("C" if c else ""))
            res += coeff * exp_map[key]
        return sp.expand(res)

    PA = {0: 1 - jA / nA, 1: jA / nA}
    PB = {0: 1 - jB / nB, 1: jB / nB}
    PC = {0: 1 - jC / nC, 1: jC / nC}
    projs = {
        (ea, eb, ec): sp.expand(nA * nB * nC * eval_proj(PA[ea] * PB[eb] * PC[ec]))
        for ea in (0, 1)
        for eb in (0, 1)
        for ec in (0, 1)
    }

    c000 = nA * nB * (nC - 1) + nA * nC + nB * nC
    c100 = nB * (nA + 1) * (nC - nA)
    c010 = nA * (nB + 1) * (nC - nB)
    W0 = nA * nB * (nC - 1) * (nA * nB + nC)
    Lam = eta + XA + XB + XC
    Q0 = sp.expand(c000 * projs[(0, 0, 0)] + c100 * projs[(1, 0, 0)] + c010 * projs[(0, 1, 0)])
    target = sp.expand(nA * nB * (nC - 1) * ((nA + 1) * (nB + 1) * (nC + 1) * eta - (nA * nB + nC) * Lam))

    star = {
        XA: (nA * nC + nB) / (nA * nB + nC) * eta,
        XB: (nB * nC + nA) / (nA * nB + nC) * eta,
        XC: (nA * nB * nC + 1) / (nA * nB + nC) * eta,
    }
    mA, mB, e = sp.symbols("mA mB e", integer=True, positive=True)
    s = 2 * e - 1
    q, qp, n = sp.symbols("q qp n", positive=True)

    checks = {
        "p000": sp.simplify(
            projs[(0, 0, 0)]
            - ((nA * nB * nC - 1) * eta - (nB * nC - nA) * XA - (nA * nC - nB) * XB - (nA * nB - nC) * XC)
        ) == 0,
        "p100": sp.simplify(projs[(1, 0, 0)] - (eta + nB * nC * XA - nB * XB - nC * XC)) == 0,
        "p010": sp.simplify(projs[(0, 1, 0)] - (eta - nA * XA + nA * nC * XB - nC * XC)) == 0,
        "p001": sp.simplify(projs[(0, 0, 1)] - (eta - nA * XA - nB * XB + nA * nB * XC)) == 0,
        "p011": sp.simplify(projs[(0, 1, 1)] - (nA * XA - eta)) == 0,
        "p101": sp.simplify(projs[(1, 0, 1)] - (nB * XB - eta)) == 0,
        "p110": sp.simplify(projs[(1, 1, 0)] - (nC * XC - eta)) == 0,
        "p111": sp.simplify(projs[(1, 1, 1)] - eta) == 0,
        "coeff_W0_A": sp.simplify(c000 * (nB * nC - nA) - c100 * nB * nC + c010 * nA - W0) == 0,
        "coeff_W0_B": sp.simplify(c000 * (nA * nC - nB) + c100 * nB - c010 * nA * nC - W0) == 0,
        "coeff_W0_C": sp.simplify(c000 * (nA * nB - nC) + c100 * nC + c010 * nC - W0) == 0,
        "Q0_target": sp.simplify(Q0 - target) == 0,
        "star_sum": sp.simplify(Lam.subs(star) - (nA + 1) * (nB + 1) * (nC + 1) / (nA * nB + nC) * eta) == 0,
        "star_p000": sp.simplify(projs[(0, 0, 0)].subs(star)) == 0,
        "star_p100": sp.simplify(projs[(1, 0, 0)].subs(star)) == 0,
        "star_p010": sp.simplify(projs[(0, 1, 0)].subs(star)) == 0,
        "star_p001": sp.simplify(
            projs[(0, 0, 1)].subs(star) - nC * (nA**2 - 1) * (nB**2 - 1) / (nA * nB + nC) * eta
        ) == 0,
        "star_p011": sp.simplify(projs[(0, 1, 1)].subs(star) - nC * (nA**2 - 1) / (nA * nB + nC) * eta) == 0,
        "star_p101": sp.simplify(projs[(1, 0, 1)].subs(star) - nC * (nB**2 - 1) / (nA * nB + nC) * eta) == 0,
        "star_p110": sp.simplify(projs[(1, 1, 0)].subs(star) - nA * nB * (nC**2 - 1) / (nA * nB + nC) * eta) == 0,
        "factorizable_gap": sp.simplify(
            2 * nA * nB * (nC + 1) / ((nA + 1) * (nB + 1))
            - 2 * nA * nB * nC / (nA * nB + nC)
            - 2 * nA * nB * (nC - nA) * (nC - nB) / ((nA + 1) * (nB + 1) * (nA * nB + nC))
        ) == 0,
        "prop12_expand": sp.expand(
            (mA * e**2 - mA * s + s * (mB * e - mA - e**2))
            - (mA * e**2 + 2 * mB * e**2 - mB * e - 4 * mA * e + 2 * mA - 2 * e**3 + e**2)
        ) == 0,
        "cor13_single": sp.simplify(
            (q - qp + 2 * qp * n / (qp + 1)) - (2 * n + q + 1 - ((qp + 1) + 2 * n / (qp + 1)))
        ) == 0,
    }
    return {"sympy_available": True, "all_ok": all(checks.values()), "checks": checks}


def koszul_matrix(T: list[list[list[int]]], p: int) -> list[list[int]]:
    """Build K_p(T): Lambda^p(A) x B* -> Lambda^{p+1}(A) x C for T in C^q x C^{nB} x C^{nC}."""
    q = len(T)
    nB = len(T[0])
    nC = len(T[0][0])
    cols_I = list(itertools.combinations(range(q), p))
    rows_J = list(itertools.combinations(range(q), p + 1))
    J_idx = {J: idx for idx, J in enumerate(rows_J)}
    nrows = len(rows_J) * nC
    ncols = len(cols_I) * nB
    M = [[0] * ncols for _ in range(nrows)]
    for ci, I in enumerate(cols_I):
        I_set = set(I)
        for a in range(q):
            if a in I_set:
                continue
            pos = sum(1 for x in I if x < a)
            sgn = -1 if (pos % 2 == 1) else 1
            J = I[:pos] + (a,) + I[pos:]
            ri = J_idx[J]
            for b in range(nB):
                col = ci * nB + b
                for c in range(nC):
                    val = T[a][b][c]
                    if val:
                        M[ri * nC + c][col] += sgn * val
    return M


def build_truncated_S(q: int, h: int, nodes: list[int]) -> list[list[list[int]]]:
    """Build S_{q, h} in C^q x C^{p+1+h} x C^{p+1+h} using exact integers."""
    if q < 5 or q % 2 != 1:
        raise ValueError(f"Expected odd q >= 5, got {q}")
    p = (q - 1) // 2
    if not (1 <= h <= p - 1) or len(nodes) != q:
        raise ValueError(f"Invalid h={h} or len(nodes)={len(nodes)} for q={q}")
    n = p + 1 + h
    T = [[[0] * n for _ in range(n)] for _ in range(q)]
    for i_idx, x in enumerate(nodes):
        for deg in range(n):
            val_f = x**deg
            val_df = deg * (x ** (deg - 1)) if deg >= 1 else 0
            for j in range(p + 1):
                T[i_idx][deg][j] = val_f * (x**j)
            for j in range(h):
                T[i_idx][deg][p + 1 + j] = val_df * (x**j)
    return T


def build_U_vandermonde(q: int) -> list[list[list[int]]]:
    """Build U_q in C^q x C^{p+1} x C^{p+1} with Vandermonde vectors at nodes 1..q."""
    p = (q - 1) // 2
    m = p + 1
    T = [[[0] * m for _ in range(m)] for _ in range(q)]
    for ell in range(q):
        x = ell + 1
        for j in range(m):
            for k in range(m):
                T[ell][j][k] = (x**j) * (x**k)
    return T


def shared_A_direct_sum(T1: list[list[list[int]]], T2: list[list[list[int]]]) -> list[list[list[int]]]:
    q = len(T1)
    n1 = len(T1[0])
    n2 = len(T2[0])
    n = n1 + n2
    T = [[[0] * n for _ in range(n)] for _ in range(q)]
    for a in range(q):
        for b in range(n1):
            for c in range(n1):
                T[a][b][c] = T1[a][b][c]
        for b in range(n2):
            for c in range(n2):
                T[a][n1 + b][n1 + c] = T2[a][b][c]
    return T


def check_fourth_moment_numeric() -> dict:
    """Numerically check Lemma 3.1 balancing and eqs. (3.2)-(3.12) on (nA, nB, nC, r) = (2, 2, 3, 3)."""
    nA, nB, nC, r = 2, 2, 3, 3
    gen = np.random.default_rng(20261217)
    V = gen.standard_normal((r, r, nA, nB, nC)) + 1j * gen.standard_normal((r, r, nA, nB, nC))
    for _ in range(80):
        H = np.einsum("abijk,cbijk->ac", V, V.conj())
        vals, vecs = np.linalg.eigh(H)
        H_inv_half = (vecs * (vals ** -0.5)) @ vecs.conj().T
        V = np.einsum("pa,abijk->pbijk", H_inv_half, V)
        K = np.einsum("abijk,adijk->bd", V.conj(), V)
        vals, vecs = np.linalg.eigh(K)
        K_inv_half = (vecs * (vals ** -0.5)) @ vecs.conj().T
        V = np.einsum("abijk,bq->aqijk", V, K_inv_half)
    H = np.einsum("abijk,cbijk->ac", V, V.conj())
    K = np.einsum("abijk,adijk->bd", V.conj(), V)
    iso_err = float(max(np.max(np.abs(H - np.eye(r))), np.max(np.abs(K - np.eye(r)))))

    def j_expect(axes: tuple[int, ...]) -> float:
        comp = tuple(ax for ax in range(5) if ax not in axes)
        mat = V.transpose(axes + comp).reshape(int(np.prod([V.shape[ax] for ax in axes])), -1)
        gram = mat @ mat.conj().T
        return float(np.sum(np.abs(gram) ** 2))

    eta = j_expect((0,)) + j_expect((1,))
    XA = j_expect((0, 2)) + j_expect((1, 2))
    XB = j_expect((0, 3)) + j_expect((1, 3))
    XC = j_expect((0, 4)) + j_expect((1, 4))
    Lam = sum(
        j_expect((0,) + tuple(sub))
        for mask in range(8)
        for sub in [[2 + m for m in range(3) if (mask >> m) & 1]]
    )
    cons_err = abs((XA + XB + XC) - (Lam - eta))
    # Exact spherical 2-design sum for nA(nA+1)nB(nB+1)nC(nC+1) E[tr((M^dag M)^2)],
    # using tr((M^dag M)^2) = sum M_{pr} M*_{pq} M_{sq} M*_{sr}.
    em4_scaled = 0.0
    pair_idx = {
        "a": (("i", "i", "I", "I"), ("i", "I", "I", "i")),
        "b": (("j", "j", "J", "J"), ("j", "J", "J", "j")),
        "c": (("k", "k", "K", "K"), ("k", "K", "K", "k")),
    }
    for ia, ja, ka, la in pair_idx["a"]:
        for ib, jb, kb, lb in pair_idx["b"]:
            for ic, jc, kc, lc in pair_idx["c"]:
                sub = f"pr{ia}{ib}{ic},pq{ja}{jb}{jc},sq{ka}{kb}{kc},sr{la}{lb}{lc}->"
                em4_scaled += float(np.einsum(sub, V, V.conj(), V, V.conj(), optimize=True).real)
    m4_err = abs(Lam - em4_scaled)
    p000 = (nA * nB * nC - 1) * eta - (nB * nC - nA) * XA - (nA * nC - nB) * XB - (nA * nB - nC) * XC
    p100 = eta + nB * nC * XA - nB * XB - nC * XC
    p010 = eta - nA * XA + nA * nC * XB - nC * XC
    p001 = eta - nA * XA - nB * XB + nA * nB * XC
    min_proj = min(p000, p100, p010, p001, nA * XA - eta, nB * XB - eta, nC * XC - eta, eta)
    return {
        "iso_err": iso_err,
        "cons_err": float(cons_err),
        "m4_err": float(m4_err),
        "min_proj": float(min_proj),
        "all_ok": iso_err < 1e-10 and cons_err < 1e-10 and m4_err < 1e-10 and min_proj > -1e-10,
    }


def check_theorem1_and_prop12() -> dict:
    rng = random.Random(20261216)

    lp_all_exact = True
    lp_examples = []
    for a in range(1, 13):
        for b in range(a, 13):
            for c in range(max(2, b), 13):
                c000 = a * b * (c - 1) + a * c + b * c
                c100 = b * (a + 1) * (c - a)
                c010 = a * (b + 1) * (c - b)
                W0 = a * b * (c - 1) * (a * b + c)
                wA = c000 * (b * c - a) - c100 * (b * c) + c010 * a
                wB = c000 * (a * c - b) + c100 * b - c010 * (a * c)
                wC = c000 * (a * b - c) + c100 * c + c010 * c
                eta_coeff = c000 * (a * b * c - 1) + c100 + c010 + W0
                target_eta = a * b * (c - 1) * (a + 1) * (b + 1) * (c + 1)
                denom = a * b + c
                xA = Fraction(a * c + b, denom)
                xB = Fraction(b * c + a, denom)
                xC = Fraction(a * b * c + 1, denom)
                p000 = (a * b * c - 1) - (b * c - a) * xA - (a * c - b) * xB - (a * b - c) * xC
                p100 = 1 + b * c * xA - b * xB - c * xC
                p010 = 1 - a * xA + a * c * xB - c * xC
                p001 = 1 - a * xA - b * xB + a * b * xC
                p110 = c * xC - 1
                p101 = b * xB - 1
                p011 = a * xA - 1
                if not (
                    c000 > 0
                    and c100 >= 0
                    and c010 >= 0
                    and wA == W0
                    and wB == W0
                    and wC == W0
                    and eta_coeff == target_eta
                    and 1 + xA + xB + xC == Fraction((a + 1) * (b + 1) * (c + 1), denom)
                    and p000 == 0
                    and p100 == 0
                    and p010 == 0
                    and p001 >= 0
                    and p110 > 0
                    and p101 >= 0
                    and p011 >= 0
                ):
                    lp_all_exact = False
                if (a, b, c) in [(2, 3, 4), (3, 4, 5), (2, 5, 8), (3, 5, 5)]:
                    hm = Fraction(2 * a * b * c, a * b + c)
                    fac = Fraction(2 * a * b * (c + 1), (a + 1) * (b + 1))
                    lp_examples.append(
                        {
                            "shape": [a, b, c],
                            "trivial_ab": a * b,
                            "factorizable_ub": str(fac),
                            "harmonic_mean_ub": str(hm),
                            "strict_improvement": hm < fac,
                        }
                    )

    koszul_checks = []
    for q, n in [(3, 3), (3, 4), (3, 5), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (7, 5), (7, 6)]:
        p = (q - 1) // 2
        T_rand = [[[rng.randrange(1, 97) for _ in range(n)] for _ in range(n)] for _ in range(q)]
        rk = dual_prime_rank(koszul_matrix(T_rand, p))
        full = n * comb(q, p)
        koszul_checks.append({"q": q, "n": n, "matrix_size": full, "rank": rk, "full_rank": rk == full})

    T_s51 = build_truncated_S(5, 1, [1, 2, 3, 4, 5])
    T_u5_s51 = shared_A_direct_sum(build_U_vandermonde(5), T_s51)
    T_s71 = build_truncated_S(7, 1, list(range(1, 8)))
    T_s72_arith = build_truncated_S(7, 2, list(range(1, 8)))
    T_s72_geom = build_truncated_S(7, 2, [2**i for i in range(7)])
    T_s91 = build_truncated_S(9, 1, list(range(1, 10)))
    T_s92 = build_truncated_S(9, 2, list(range(1, 10)))

    truncated = {}
    for label, T_mat, p_deg, full in [
        ("S51_5x4x4_arith", T_s51, 2, 4 * comb(5, 2)),
        ("U5_oplus_S51_5x7x7_arith", T_u5_s51, 2, 7 * comb(5, 2)),
        ("S71_7x5x5_arith", T_s71, 3, 5 * comb(7, 3)),
        ("S72_7x6x6_arith", T_s72_arith, 3, 6 * comb(7, 3)),
        ("S72_7x6x6_geom", T_s72_geom, 3, 6 * comb(7, 3)),
        ("S91_9x6x6_arith", T_s91, 4, 6 * comb(9, 4)),
        ("S92_9x7x7_arith", T_s92, 4, 7 * comb(9, 4)),
    ]:
        rk = dual_prime_rank(koszul_matrix(T_mat, p_deg))
        truncated[label] = {"rank": rk, "full": full, "full_rank": rk == full}

    h1_invertible_ok = all(
        truncated[k]["full_rank"]
        for k in ("S51_5x4x4_arith", "U5_oplus_S51_5x7x7_arith", "S71_7x5x5_arith", "S91_9x6x6_arith")
    )
    h2_drops_ok = (
        truncated["S72_7x6x6_arith"]["rank"] == 208
        and truncated["S72_7x6x6_geom"]["rank"] == 208
        and truncated["S92_9x7x7_arith"]["rank"] == 878
    )

    prop12_ok = True
    for n in [16, 20, 24, 100, 1000, 10000, 12155, 12156, 20736, 100000, 1000000]:
        e = int(round(n**0.25))
        while (e + 1) ** 4 <= n:
            e += 1
        while e**4 > n:
            e -= 1
        m_B_chk = n // (e * e)
        if not (m_B_chk * e <= n / e and (m_B_chk * e) * (n**(-0.75)) < 1.5):
            prop12_ok = False
        for q in [e * e, n // 10, n // 4, n // 2, n, min(n, int(round(9 * (n**0.75))))]:
            if q < e * e or q > n:
                continue
            m_B = n // (e * e)
            m_A = q // (e * e)
            s = 2 * e - 1
            a_concise = (m_A + e * e - 2) < (m_B * e)
            exact_lb = (m_A * e * e - m_A * s) + s * (m_B * e - m_A - e * e)
            clean_e = 2 * n + q - (n + 4 * q) / e - 2 * (e**3) - 2 * (e**2)
            clean_n34 = 2 * n + q - 4.5 * (n**0.75) - 6.0 * q * (n ** (-0.25))
            if not (a_concise and exact_lb > clean_e and exact_lb > clean_n34):
                prop12_ok = False
            if q * (1.0 - 6.0 * (n ** (-0.25))) >= 4.5 * (n**0.75) - 1e-12:
                if not (exact_lb > 2 * n and exact_lb > (2 * q * n) / (q + 1)):
                    prop12_ok = False
    if 2**4 * 12155 >= 21**4 or 2**4 * 12156 < 21**4:
        prop12_ok = False

    fm_num = check_fourth_moment_numeric()
    return {
        "lp_all_exact": lp_all_exact,
        "fourth_moment_numeric": fm_num,
        "lp_examples": lp_examples,
        "koszul_generic_all_full": all(r["full_rank"] for r in koszul_checks),
        "koszul_generic_checks": koszul_checks,
        "truncated_and_direct_sum": truncated,
        "h1_invertible_ok": h1_invertible_ok,
        "h2_drops_ok": h2_drops_ok,
        "prop12_ok": prop12_ok,
    }


def check_corollary13() -> dict:
    single_ok = True
    for n in [2, 5, 10, 50, 100, 500]:
        for q in [1, 2, 3, int(math.sqrt(2 * n)) - 1, int(math.sqrt(2 * n)), n // 2, n]:
            if q < 1 or q > n:
                continue
            best_qp = max(range(1, q + 1), key=lambda qp: (q - qp) + (2 * qp * n) / (qp + 1))
            best_val = (q - best_qp) + (2 * best_qp * n) / (best_qp + 1)
            if q + 1 <= math.sqrt(2 * n):
                if best_qp != q or abs(best_val - (2 * q * n) / (q + 1)) > 1e-12:
                    single_ok = False
            else:
                if best_val > 2 * n + q - 2 * math.sqrt(2 * n) + 1 + 1e-12:
                    single_ok = False

    three_ceil_ok = True
    three_real_ok = True
    for n in range(2, 61):
        for qA in range(1, n + 1):
            for qB in range(qA, n + 1):
                for qC in range(qB, n + 1):
                    pi_frac = min(Fraction(qA * qB, 1), Fraction(2 * qA * qB * qC, qA * qB + qC))
                    pi_ceil = (pi_frac.numerator + pi_frac.denominator - 1) // pi_frac.denominator
                    tot_ceil = (n - qA) + (n - qB) + (n - qC) + pi_ceil
                    tot_real = (n - qA) + (n - qB) + (n - qC) + float(pi_frac)
                    rhs_real = 3 * n + qC - 3.0 * (2.0 ** (1.0 / 3.0)) * (qC ** (2.0 / 3.0)) + 2.0 * math.sqrt(qC)
                    if tot_ceil > 4 * n - 4:
                        three_ceil_ok = False
                    if tot_real > rhs_real + 1e-11:
                        three_real_ok = False

    return {
        "single_factor_ok": single_ok,
        "three_factor_ceil_le_4n_minus_4_ok": three_ceil_ok,
        "three_factor_real_ok": three_real_ok,
    }


def set_partitions(collection: tuple[int, ...]) -> list[list[tuple[int, ...]]]:
    if len(collection) == 1:
        return [[collection]]
    first = collection[0]
    res = []
    for smaller in set_partitions(collection[1:]):
        for idx, subset in enumerate(smaller):
            res.append(smaller[:idx] + [(first,) + subset] + smaller[idx + 1 :])
        res.append([(first,)] + smaller)
    return res


def log_fall(a: int, c: int) -> float:
    return sum(math.log(a - ell) for ell in range(c))


def check_theorem14() -> dict:
    small_n_ok = True
    for n in [2, 3, 4, 5, 6, 10, 36]:
        if not (math.log(math.sqrt(n) * (1.0 + 1.0 / n) / 2.0) > 0.0 and math.log((1.0 + 1.0 / n) / 2.0) < 0.0):
            small_n_ok = False
        bound = 2.0 * n * (1.0 + 1.0 / n) ** 2
        for c in range(1, min(n, 3) + 1):
            for d1 in range(0, n - c + 1):
                for d2 in range(0, n - c + 1):
                    for d3 in range(0, n - c + 1):
                        logA = 0.0
                        logB = c * math.log(n)
                        for d in (d1, d2, d3):
                            M = max(d + c, n - d)
                            m = min(d + c, n - d)
                            logA += log_fall(n, c) - 0.5 * (log_fall(M, c) + log_fall(m, c))
                            logB += log_fall(n, c) - log_fall(M, c)
                        if math.exp(min(logA, logB) / c) >= bound:
                            small_n_ok = False

    alphas = [0.05, 0.1, 0.2, 0.25, 0.33, 0.4, 0.5, 0.67, 0.8, 0.9]
    ns = [36, 100, 1000, 4096]
    sweep_ok = True
    bipart_ok = True
    bipartitions_checked_n36 = 0
    table2_rows = []
    for k in (2, 3):
        parts_k = set_partitions(tuple(range(k)))
        for active in (1, 2, 3):
            diagrams = 0
            worst = 0.0
            worst_n = 0
            worst_alpha = 0.0
            for n in ns:
                bound_over_n = 2.0 * (1.0 + 1.0 / n) ** 2
                for parts in itertools.product(parts_k, repeat=3):
                    mode_cs = [[len(b) for b in part] for part in parts]
                    for alpha in alphas:
                        diagrams += 1
                        blocks = []
                        for mode_idx in range(3):
                            for c in mode_cs[mode_idx]:
                                d = max(0, min(n - c, int(alpha * n))) if mode_idx < active else 0
                                blocks.append((c, d))
                        logA = sum(
                            log_fall(n, c) - 0.5 * (log_fall(d + c, c) + log_fall(n - d, c)) for c, d in blocks
                        )
                        logB = k * math.log(n) + sum(
                            log_fall(n, c) - log_fall(max(d + c, n - d), c) for c, d in blocks
                        )
                        ratio = math.exp((min(logA, logB) - k * math.log(n)) / k)
                        if ratio >= bound_over_n:
                            sweep_ok = False
                        if ratio > worst:
                            worst = ratio
                            worst_n = n
                            worst_alpha = alpha
                        if n == 36 and len(blocks) <= 5:
                            f_logs = []
                            log_base = 0.0
                            for c, d in blocks:
                                lb = math.lgamma(n - c + 1) - math.lgamma(d + 1) - math.lgamma(n - c - d + 1)
                                log_base += lb
                                f_logs.append(lb + log_fall(n, c) - log_fall(d + c, c))
                                f_logs.append(lb + log_fall(n, c) - log_fall(n - d, c))
                            tot_log = sum(f_logs)
                            nf = len(f_logs)
                            for mask in range(1, 1 << (nf - 1)):
                                l1 = sum(f_logs[idx] for idx in range(nf) if (mask >> idx) & 1)
                                if min(l1, tot_log - l1) - log_base > logA + 1e-10:
                                    bipart_ok = False
                            bipartitions_checked_n36 += (1 << (nf - 1)) - 1
            table2_rows.append(
                {
                    "k": k,
                    "active_factors": active,
                    "diagrams": diagrams,
                    "largest_min_bound_root_over_n": round(worst, 6),
                    "at_n": worst_n,
                    "at_alpha": worst_alpha,
                    "bound_at_n": round(2.0 * (1.0 + 1.0 / worst_n) ** 2, 6),
                }
            )
    return {
        "small_n_ok": small_n_ok,
        "sweep_ok": sweep_ok,
        "bipartitions_n36_ok": bipart_ok,
        "bipartitions_checked_n36": bipartitions_checked_n36,
        "table2_rows": table2_rows,
    }


def check_theorem15_example() -> dict:
    n = 3
    rng = random.Random(20261216)

    def permute_tuple(tup: tuple[int, ...], perm: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(tup[perm[i]] for i in range(len(tup)))

    def cycle_type(perm: tuple[int, ...]) -> tuple[int, ...]:
        seen = set()
        lens = []
        for i in range(len(perm)):
            if i not in seen:
                cur = i
                length = 0
                while cur not in seen:
                    seen.add(cur)
                    cur = perm[cur]
                    length += 1
                lens.append(length)
        return tuple(sorted(lens, reverse=True))

    chi_21 = {(1, 1, 1): 2, (2, 1): 0, (3,): -1}
    chi_211 = {(1, 1, 1, 1): 3, (2, 1, 1): -1, (3, 1): 0, (2, 2): -1, (4,): 1}
    basis3 = list(itertools.product(range(n), repeat=3))
    idx3 = {t: i for i, t in enumerate(basis3)}
    basis4 = list(itertools.product(range(n), repeat=4))
    idx4 = {t: i for i, t in enumerate(basis4)}

    def build_central_op(basis, idx_map, k_len, chi_map):
        op = {i: {} for i in range(len(basis))}
        for perm in itertools.permutations(range(k_len)):
            c = chi_map[cycle_type(perm)]
            if c == 0:
                continue
            for i, tup in enumerate(basis):
                j = idx_map[permute_tuple(tup, perm)]
                op[i][j] = op[i].get(j, 0) + c
        return op

    def build_young_op(basis, idx_map, row_pairs, col_group):
        op = {i: {} for i in range(len(basis))}
        for i, tup in enumerate(basis):
            cur = {tup: 1}
            for u, v in row_pairs:
                nxt = {}
                for t, val in cur.items():
                    nxt[t] = nxt.get(t, 0) + val
                    lst = list(t)
                    lst[u], lst[v] = lst[v], lst[u]
                    ts = tuple(lst)
                    nxt[ts] = nxt.get(ts, 0) + val
                cur = nxt
            for t, val in cur.items():
                for perm, sgn in col_group:
                    j = idx_map[permute_tuple(t, perm)]
                    op[i][j] = op[i].get(j, 0) + val * sgn
        return op

    e_21 = build_central_op(basis3, idx3, 3, chi_21)
    e_211 = build_central_op(basis4, idx4, 4, chi_211)
    c_T1 = build_young_op(basis3, idx3, [(0, 1)], [((0, 1, 2), 1), ((2, 1, 0), -1)])
    col_023 = []
    for p3 in itertools.permutations([0, 2, 3]):
        inv = sum(1 for a in range(3) for b in range(a + 1, 3) if p3[a] > p3[b])
        col_023.append(((p3[0], 1, p3[1], p3[2]), -1 if inv % 2 else 1))
    c_U1 = build_young_op(basis4, idx4, [(0, 1)], col_023)

    def is_scalar_idempotent(mat: list[list[int]], scale: int) -> bool:
        arr = np.array(mat, dtype=np.int64)
        return bool(np.array_equal(arr @ arr, scale * arr))

    m_e21 = sparse_to_dense(e_21, 27)
    m_cT1 = sparse_to_dense(c_T1, 27)
    m_e211 = sparse_to_dense(e_211, 81)
    m_cU1 = sparse_to_dense(c_U1, 81)
    idemp_ok = (
        is_scalar_idempotent(m_e21, 3)
        and is_scalar_idempotent(m_cT1, 3)
        and is_scalar_idempotent(m_e211, 8)
        and is_scalar_idempotent(m_cU1, 8)
    )
    proj_ranks = {
        "e_21": dual_prime_rank(m_e21),
        "c_T1": dual_prime_rank(m_cT1),
        "e_211": dual_prime_rank(m_e211),
        "c_U1": dual_prime_rank(m_cU1),
    }
    proj_ok = proj_ranks == {"e_21": 16, "c_T1": 8, "e_211": 9, "c_U1": 3} and idemp_ok

    def make_rank_r(r_val: int) -> list[list[list[int]]]:
        us = [[rng.randrange(1, 50) for _ in range(n)] for _ in range(r_val)]
        vs = [[rng.randrange(1, 50) for _ in range(n)] for _ in range(r_val)]
        ws = [[rng.randrange(1, 50) for _ in range(n)] for _ in range(r_val)]
        T = [[[0] * n for _ in range(n)] for _ in range(n)]
        for r in range(r_val):
            for a in range(n):
                for b in range(n):
                    for c in range(n):
                        T[a][b][c] += us[r][a] * vs[r][b] * ws[r][c]
        return T

    T_unit = [[[1 if a == b == c else 0 for c in range(n)] for b in range(n)] for a in range(n)]
    T_rand = [[[rng.randrange(1, P1) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    tensors = [("rank_1", make_rank_r(1)), ("rank_2", make_rank_r(2)), ("unit_rank_3", T_unit), ("random", T_rand)]

    def build_projected_tensor(T, proj_in, proj_out):
        entries: dict[tuple[int, int, int, int], int] = {}
        for i3 in range(27):
            for j3, v_in in proj_in[i3].items():
                t3 = basis3[j3]
                for a3 in range(n):
                    i4 = idx4[t3 + (a3,)]
                    for b in range(n):
                        for c in range(n):
                            tval = T[a3][b][c]
                            if tval == 0:
                                continue
                            prod = v_in * tval
                            for j4, v_out in proj_out[i4].items():
                                key = (j4, i3, b, c)
                                entries[key] = entries.get(key, 0) + prod * v_out
        return entries

    def flatten_opposite(entries):
        M = [[0] * (27 * n) for _ in range(81 * n)]
        for (j4, i3, b, c), val in entries.items():
            M[j4 * n + c][i3 * n + b] = val
        return M

    def flatten_sameside(entries):
        row_keys = sorted({(j4, i3) for (j4, i3, _b, _c) in entries})
        rmap = {k: idx for idx, k in enumerate(row_keys)}
        M = [[0] * (n * n) for _ in range(len(row_keys))]
        for (j4, i3, b, c), val in entries.items():
            M[rmap[(j4, i3)]][b * n + c] = val
        return M

    rows = []
    ratios_ok = True
    for name, T in tensors:
        ef = build_projected_tensor(T, e_21, e_211)
        es = build_projected_tensor(T, c_T1, c_U1)
        of = dual_prime_rank(flatten_opposite(ef))
        os_ = dual_prime_rank(flatten_opposite(es))
        sf = dual_prime_rank(flatten_sameside(ef))
        ss = dual_prime_rank(flatten_sameside(es))
        if not (of == 2 * os_ and os_ > 0 and sf == ss and ss > 0):
            ratios_ok = False
        rows.append(
            {"tensor": name, "opposite_full": of, "opposite_single": os_, "sameside_full": sf, "sameside_single": ss}
        )
    return {"all_ok": proj_ok and ratios_ok, "idempotency_ok": idemp_ok, "projector_ranks": proj_ranks, "rows": rows}


def hook_content_dim(part: tuple[int, ...], n: int) -> int:
    """Exact dimension of the Schur functor S_part(C^n) via the hook-content formula."""
    part = tuple(x for x in part if x > 0)
    if len(part) > n:
        return 0
    num = 1
    den = 1
    for r, w in enumerate(part):
        for c in range(w):
            arm = w - c - 1
            leg = sum(1 for rr in range(r + 1, len(part)) if part[rr] > c)
            num *= n + c - r
            den *= arm + leg + 1
    if num % den != 0:
        raise RuntimeError(f"Non-integer hook-content dimension for {part}, n={n}")
    return num // den


def check_companion_schur_table() -> dict:
    """Reproduce the exploratory Weyl-branching proxy ratios in Companion Table 1 at n = 36."""
    n = 36
    branch_ok = True
    rect_k2 = []
    for m in (1, 2, 3, 5, 8):
        best = (0.0, 0)
        for p in range(2, n - 1):
            alpha = (m,) * p
            lam = (m,) * p + (1, 1)
            dim_a = hook_content_dim(alpha, n)
            dim_l = hook_content_dim(lam, n)
            tot = 0
            surv = 0
            for b1 in range(m + 1):
                for b2 in range(b1 + 1):
                    beta = (m,) * (p - 2) + (b1, b2)
                    db = hook_content_dim(beta, n - 2)
                    d_ab = b1 - b2 + 1
                    tot += db * d_ab
                    if b2 >= 1:
                        surv += db * d_ab
            if tot != dim_a:
                branch_ok = False
            ratio = min(dim_a, dim_l) / surv
            if ratio > best[0]:
                best = (ratio, p)
        rect_k2.append({"m": m, "best_p": best[1], "proxy_ratio": round(math.sqrt(best[0]), 5)})

    hooks_k2 = []
    for r0 in (2, 3, 5):
        best = (0.0, 0)
        for p in range(3, n - 1):
            alpha = (r0,) + (1,) * (p - 1)
            lam = (r0,) + (1,) * (p + 1)
            dim_a = hook_content_dim(alpha, n)
            dim_l = hook_content_dim(lam, n)
            tot = 0
            surv = 0
            for d_col in (0, 1, 2):
                tail_len = p - 1 - d_col
                mult_col = 2 if d_col == 1 else 1
                for b1 in range(1, r0 + 1):
                    beta = (b1,) + (1,) * tail_len
                    db = hook_content_dim(beta, n - 2)
                    d_ab = (r0 - b1 + 1) * mult_col
                    tot += db * d_ab
                    if d_col == 0:
                        surv += db * d_ab
            if tot != dim_a:
                branch_ok = False
            ratio = min(dim_a, dim_l) / surv
            if ratio > best[0]:
                best = (ratio, p)
        hooks_k2.append({"r0": r0, "best_p": best[1], "proxy_ratio": round(math.sqrt(best[0]), 5)})

    sym_k2 = []
    for p in (2, 9, 18, 36):
        dim_a = hook_content_dim((p,), n)
        dim_l = hook_content_dim((p + 1, 1), n)
        surv = sum(hook_content_dim((j,), n - 2) * (p - j + 1) for j in range(p + 1))
        if surv != dim_a:
            branch_ok = False
        sym_k2.append({"p": p, "proxy_ratio": round(math.sqrt(min(dim_a, dim_l) / surv), 5)})

    rect_k3 = []
    for m in (1, 2, 3):
        best = (0.0, 0)
        for p in range(3, n - 2):
            alpha = (m,) * p
            lam = (m,) * p + (1, 1, 1)
            dim_a = hook_content_dim(alpha, n)
            dim_l = hook_content_dim(lam, n)
            tot = 0
            surv = 0
            for b1 in range(m + 1):
                for b2 in range(b1 + 1):
                    for b3 in range(b2 + 1):
                        beta = (m,) * (p - 3) + (b1, b2, b3)
                        db = hook_content_dim(beta, n - 3)
                        skew_part = tuple(x for x in (b1 - b3, b1 - b2) if x > 0)
                        d_ab = 1 if not skew_part else hook_content_dim(skew_part, 3)
                        tot += db * d_ab
                        if b3 >= 1:
                            surv += db * d_ab
            if tot != dim_a:
                branch_ok = False
            ratio = min(dim_a, dim_l) / surv
            if ratio > best[0]:
                best = (ratio, p)
        rect_k3.append({"m": m, "best_p": best[1], "proxy_ratio": round(best[0] ** (1.0 / 3.0), 5)})

    return {
        "n": n,
        "branching_identities_ok": branch_ok,
        "rectangles_k2": rect_k2,
        "hooks_k2": hooks_k2,
        "sym_to_hook_k2": sym_k2,
        "rectangles_k3": rect_k3,
    }


def check_companion_phi00() -> dict:
    """Verify Phi_{0,0} (n = 3..6) and asymmetric k = 2 map (n = 3..5) collapse to rank n^2."""
    rng = random.Random(20261217)
    phi00_rows = []
    asym_rows = []
    all_ok = True
    for n in (3, 4, 5, 6):
        T = [[[rng.randrange(1, 500) for _ in range(n)] for _ in range(n)] for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        p_idx = {pair: idx for idx, pair in enumerate(pairs)}
        dim = len(pairs) * n
        M = [[0] * dim for _ in range(dim)]
        for pi_a, (a1, a2) in enumerate(pairs):
            for c1 in range(n):
                col = pi_a * n + c1
                for c2 in range(n):
                    for b1 in range(n):
                        for b2 in range(b1 + 1, n):
                            val = (
                                T[a1][b1][c1] * T[a2][b2][c2]
                                - T[a1][b2][c1] * T[a2][b1][c2]
                                - T[a2][b1][c1] * T[a1][b2][c2]
                                + T[a2][b2][c1] * T[a1][b1][c2]
                            )
                            M[p_idx[(b1, b2)] * n + c2][col] = val
        rk = dual_prime_rank(M)
        if rk != n * n:
            all_ok = False
        phi00_rows.append({"n": n, "ambient": dim, "rank": rk, "equals_n_sq": rk == n * n})
        if n <= 5:
            nrows = len(pairs) * n
            ncols = n * n * n
            Ma = [[0] * ncols for _ in range(nrows)]
            for b1 in range(n):
                for b2 in range(n):
                    for c1 in range(n):
                        col = (b1 * n + b2) * n + c1
                        for c2 in range(n):
                            for pi_a, (a1, a2) in enumerate(pairs):
                                Ma[pi_a * n + c2][col] = (
                                    T[a1][b1][c1] * T[a2][b2][c2] - T[a2][b1][c1] * T[a1][b2][c2]
                                )
            rka = dual_prime_rank(Ma)
            if rka != n * n:
                all_ok = False
            asym_rows.append({"n": n, "ambient_min": nrows, "rank": rka, "equals_n_sq": rka == n * n})
    return {"all_ok": all_ok, "phi00": phi00_rows, "asymmetric_k2": asym_rows}


def main() -> None:
    parser = argparse.ArgumentParser(description="Deterministic verifier for flattening_barriers.")
    parser.add_argument("--allow-no-sympy", action="store_true", help="Allow skipping SymPy checks if sympy is absent.")
    args = parser.parse_args()

    sym = check_symbolic_identities()
    sym_skipped = bool(sym.get("skipped", False))
    sym_ok = bool(sym["all_ok"]) or (args.allow_no_sympy and sym_skipped)
    t1 = check_theorem1_and_prop12()
    c13 = check_corollary13()
    t14 = check_theorem14()
    t15 = check_theorem15_example()
    comp = check_companion_phi00()
    schur = check_companion_schur_table()
    res = {
        "primes": [P1, P2],
        "symbolic_checks_skipped": sym_skipped,
        "symbolic_identities": sym,
        "theorem1_and_prop12": t1,
        "corollary13": c13,
        "theorem14": t14,
        "theorem15_example": t15,
        "companion_phi00": comp,
        "companion_schur_table": schur,
        "all_checks_pass": (
            sym_ok
            and t1["lp_all_exact"]
            and t1["fourth_moment_numeric"]["all_ok"]
            and t1["koszul_generic_all_full"]
            and t1["h1_invertible_ok"]
            and t1["h2_drops_ok"]
            and t1["prop12_ok"]
            and c13["single_factor_ok"]
            and c13["three_factor_ceil_le_4n_minus_4_ok"]
            and c13["three_factor_real_ok"]
            and t14["small_n_ok"]
            and t14["sweep_ok"]
            and t14["bipartitions_n36_ok"]
            and t15["all_ok"]
            and comp["all_ok"]
            and schur["branching_identities_ok"]
        ),
    }
    raw = (json.dumps(res, indent=2) + "\n").encode("utf-8")
    out_path = pathlib.Path(__file__).resolve().parent / "verification_receipt.json"
    out_path.write_bytes(raw)
    print(f"WROTE {out_path.name} bytes={len(raw)} sha256={hashlib.sha256(raw).hexdigest()}")
    print("ALL_CHECKS_PASS:", res["all_checks_pass"], "SYMPY:", sym["sympy_available"], "SKIPPED:", sym_skipped)
    print("FM_NUM:", t1["fourth_moment_numeric"])
    print("TABLE2:", json.dumps(t14["table2_rows"]))
    print("BIPART_N36:", t14["bipartitions_checked_n36"], t14["bipartitions_n36_ok"])
    print("T15:", t15["projector_ranks"], "idemp:", t15["idempotency_ok"], t15["rows"])
    print("PHI00:", comp["phi00"], comp["asymmetric_k2"])
    print("SCHUR:", json.dumps(schur))
    if not res["all_checks_pass"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
