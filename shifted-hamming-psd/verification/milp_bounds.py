r"""Integer-programming bounds of Theorem 5.3 for M_3.

  zero : no nonnegative factorization of M_3 with left factors in W_8(0) has 10 or fewer terms.
  neg  : no nonnegative factorization of M_3 with left factors in W_8(t), t < 0, has 9 or fewer terms.

The covering rows are generated in exact integer arithmetic from the signed-face candidates of
verify_all.py. Infeasibility is decided by the HiGHS branch-and-cut solver (scipy.optimize.milp),
which works in floating point, so these two bounds are computer-assisted. verify_all.py certifies
the bound 9 for t < 0 in exact arithmetic; the exact_lp_dual values below give 9 in both cases.
The full run takes about 8 minutes.

Usage: python -B milp_bounds.py [zero|neg|all]
"""

from __future__ import annotations

import json
import math
import pathlib
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

import verify_all as va

HERE = pathlib.Path(__file__).resolve().parent
CHAMBER_REPS = [F(1, 6), F(1, 3), F(5, 12), F(1, 2), F(3, 4), F(1), F(3, 2), F(2), F(5, 2), F(3), F(6)]
BIG = 10**12
EVEN, ODD = (0, 2, 4), (1, 3, 5)


def separation_vectors(col: list[int], arity3: bool):
    """All y with y^T M_3[:, j] = 0 of the forms e_a - e_b and, if arity3, +-(e_a + e_b - m e_c), m = 1, 2."""
    n = len(col)
    for a in range(n):
        for b in range(n):
            if a != b and col[a] == col[b]:
                y = np.zeros(n, dtype=np.int64)
                y[a], y[b] = 1, -1
                yield y
    if not arity3:
        return
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(n):
                if c in (a, b):
                    continue
                for m in (1, 2):
                    if col[a] + col[b] == m * col[c]:
                        for sgn in (1, -1):
                            y = np.zeros(n, dtype=np.int64)
                            y[a], y[b], y[c] = sgn, sgn, -m * sgn
                            yield y


def zero_context(base: dict) -> dict:
    """Signed-face candidates and cut evaluator on K_8(0); same conventions as verify_all.build_w8neg_context."""
    info = va.cone_faces_cands_and_lp(base, [base["one_E"]], use_two_signs=False)
    rays, rzm, cands = info["rays"], info["ray_zm"], info["cands"]
    n_r, n_sc = len(rays), len(cands)
    assert (n_r, n_sc) == (13, 1647)
    alpha = [base["beta_O"](r) for r in rays]
    asc = [(v > 0) - (v < 0) for v in alpha]
    scaled = [[v / abs(a) for v in r] if a else list(r) for r, a in zip(rays, alpha)]
    den = math.lcm(*(v.denominator for r in scaled for v in r))
    R = np.array([[int(v * den) for v in r] for r in scaled], dtype=np.int64).T
    fm = np.array([c[0] for c in cands], dtype=np.int64)
    sa = np.array([c[2] for c in cands], dtype=np.int64)
    in_F = np.zeros((n_sc, n_r), dtype=bool)
    for k, (_, face, _) in enumerate(cands):
        in_F[k, sorted(face)] = True
    asc_arr = np.array(asc)
    in_P, in_N, in_Z = in_F & (asc_arr > 0), in_F & (asc_arr < 0), in_F & (asc_arr == 0)
    has_pn = in_P.any(axis=1) & in_N.any(axis=1)

    def eval_y(R_int: np.ndarray, y: np.ndarray):
        yd = y @ R_int
        neg, nz = yd < 0, yd != 0
        min_p = np.where(in_P, yd, BIG).min(axis=1)
        min_n = np.where(in_N, yd, BIG).min(axis=1)
        max_p = np.where(in_P, yd, -BIG).max(axis=1)
        max_n = np.where(in_N, yd, -BIG).max(axis=1)
        type1 = (
            (in_Z & neg).any(axis=1)
            | ((sa == 1) & (in_P & neg).any(axis=1))
            | ((sa == -1) & (in_N & neg).any(axis=1))
            | (has_pn & (min_p + min_n < 0))
        )
        pairs_zero = ~has_pn | ((min_p == max_p) & (min_n == max_n) & (min_p + min_n == 0))
        type2 = np.where(sa != 0, ~(in_F & nz).any(axis=1), ~(in_Z & nz).any(axis=1) & pairs_zero)
        return type1, type2

    slopes = []
    for j, ycol in enumerate(base["B_cols"]):
        zm = base["col_zmask"][j]
        comp = [q for q in range(n_r) if (zm & rzm[q]) == zm]
        seen = {}
        for bp, hi, lo in base["all_12_edges"]:
            want = 1 if ycol[bp] == 0 else -1
            req = tuple(q for q in comp if (rays[q][hi] - rays[q][lo]) * want > 0)
            seen[req] = in_F[:, list(req)].any(axis=1) if req else np.zeros(n_sc, dtype=bool)
        slopes.append(list(seen.values()))
    return {
        "cands": cands, "fm_arr": fm, "eval_y": eval_y, "R_list": [R], "col_smasks": slopes,
        "base_rows": [np.array(r, dtype=np.uint8) for r in info["A_int"]],
        "perms36": va.build_sym_group(base, cands, is_two_sign=False, include_eo_swap=False),
    }


def neg_context(base: dict) -> dict:
    ctx = va.build_w8neg_context(base)
    ctx["R_list"] = [ctx["build_R_int"](s) for s in CHAMBER_REPS]
    return ctx


def covering_rows(base: dict, ctx: dict, arity3: bool) -> np.ndarray:
    """Rows a with a^T x >= 1. A row for several chambers is the entrywise maximum, valid in each of them."""
    M, fm = base["M"], ctx["fm_arr"]
    rows = {r.tobytes(): r for r in ctx["base_rows"]}
    cache: dict[bytes, list] = {}
    for j in range(49):
        zm = base["col_zmask"][j]
        compat = (zm & fm) == zm
        for y in separation_vectors([M[i][j] for i in range(15)], arity3):
            key = y.tobytes()
            if key not in cache:
                cache[key] = [ctx["eval_y"](R, y) for R in ctx["R_list"]]
            for sm in ctx["col_smasks"][j]:
                row = np.zeros(len(fm), dtype=bool)
                for t1, t2 in cache[key]:
                    row |= compat & (t1 | (t2 & sm))
                row = row.astype(np.uint8)
                rows.setdefault(row.tobytes(), row)
    return np.array(list(rows.values()), dtype=np.uint8)


def lp_active(A: np.ndarray, start: int) -> tuple[float, list[int]]:
    """Cutting-plane solution of min 1^T x, A x >= 1, x >= 0; returns the value and the rows with positive dual."""
    act = list(range(start))
    Af = A.astype(np.float64)
    while True:
        res = linprog(np.ones(A.shape[1]), A_ub=-Af[act], b_ub=-np.ones(len(act)), method="highs")
        assert res.status == 0
        lhs = Af @ res.x
        viol = np.flatnonzero(lhs < 1 - 1e-7)
        if len(viol) == 0:
            return float(res.fun), [act[i] for i, d in enumerate(-res.ineqlin.marginals) if d > 1e-9]
        act += [int(i) for i in viol[np.argsort(lhs[viol])[:300]]]


def scores(base: dict, cands) -> np.ndarray:
    """Six integer scores per candidate; S_3 x S_3 permutes the first three and the last three."""
    out = np.zeros((6, len(cands)))
    for g, bits in enumerate((EVEN, ODD)):
        for t in range(3):
            for weight, inside, outside in ((1, 1, 0), (11, 0, 1)):
                row = [1] * 6
                for s in range(3):
                    row[bits[s]] = inside if s == t else outside
                i = base["row_idx"][tuple(row)]
                out[3 * g + t] += [weight * (1 - ((c[0] >> i) & 1)) for c in cands]
    return out


def infeasible_at(base: dict, ctx: dict, target: int, arity3: bool, limit: float) -> dict:
    t0 = time.perf_counter()
    A = covering_rows(base, ctx, arity3)
    lp, active = lp_active(A, len(ctx["base_rows"]))
    exact = F(va.extract_clean_small_dual_cert(A[active].tolist())["reduced_fraction"])
    perms = ctx["perms36"]
    work = {}
    for i in list(range(len(ctx["base_rows"]))) + active:
        for p in perms:
            r = va.permute_row(A[i], p)
            work.setdefault(r.tobytes(), r)
    W = np.array(list(work.values()), dtype=np.uint8)

    # Keep the columns whose coverage set is inclusion-maximal. W is closed under the group, so this set is too.
    masks = [int.from_bytes(np.packbits(c).tobytes(), "big") for c in W.T]
    maximal: list[int] = []
    for m in sorted(set(masks), key=lambda v: -v.bit_count()):
        if not any(m & big == m for big in maximal):
            maximal.append(m)
    keep = [k for k, m in enumerate(masks) if m in set(maximal)]
    keep_set = set(keep)
    sc = scores(base, ctx["cands"])
    for p in perms:
        assert all(p[k] in keep_set for k in keep)
        for block in (sc[:3], sc[3:]):
            moved = {tuple(block[t][p]) for t in range(3)}
            assert moved == {tuple(block[t]) for t in range(3)}

    order = np.vstack([sc[0] - sc[1], sc[1] - sc[2], sc[3] - sc[4], sc[4] - sc[5]])[:, keep]
    cons = np.vstack([W[:, keep], order, np.ones(len(keep))])
    lo = np.concatenate([np.ones(len(W)), np.zeros(4), [0]])
    hi = np.concatenate([np.full(len(W) + 4, np.inf), [target]])
    t1 = time.perf_counter()
    sol = milp(np.zeros(len(keep)), integrality=np.ones(len(keep)), bounds=Bounds(0, target),
               constraints=LinearConstraint(cons, lo, hi), options={"time_limit": limit})
    return {
        "max_terms": target, "rows_generated": len(A), "lp_value": round(lp, 8),
        "exact_lp_dual": f"{exact.numerator}/{exact.denominator}", "exact_lp_bound": math.ceil(exact),
        "milp_rows": len(W),
        "milp_columns": len(keep), "solver_status": int(sol.status), "infeasible": sol.status == 2,
        "setup_seconds": round(t1 - t0, 1), "solver_seconds": round(time.perf_counter() - t1, 1),
    }


def main() -> int:
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    base = va.build_base_ham3()
    out = {}
    if which in ("zero", "all"):
        out["W8_zero"] = infeasible_at(base, zero_context(base), 10, True, 1800)
        print("W_8(0):", out["W8_zero"], flush=True)
    if which in ("neg", "all"):
        out["W8_neg"] = infeasible_at(base, neg_context(base), 9, False, 1800)
        print("W_8(t < 0):", out["W8_neg"], flush=True)
    if which == "all":
        kept = {k: {f: x for f, x in v.items() if not f.endswith("_seconds")} for k, v in out.items()}
        (HERE / "milp_bounds_receipt.json").write_bytes((json.dumps(kept, indent=2) + "\n").encode("utf-8"))
    return 0 if out and all(v["infeasible"] for v in out.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
