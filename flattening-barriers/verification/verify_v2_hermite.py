"""Standalone deterministic verifier for Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors (version 2).

Reproduces:
1. Python-versus-Rust exact modular determinant cross-checks (q = 5, 7, 9).
2. Exact (q, n) = (9, 13) certificates and diagnostics across primes and node shifts.
3. Exact (q, n) = (11, 15) and (11, 16) certificates, diagnostics, and conciseness.
4. Complementary 1-jet duality checks (exact (g, Q) system at q = 5, 7; Rust pairs at q = 9, 11).
5. Exact Frobenius number m(p + 1) - floor(m / 2) - 1 and p - 3 gap reduction for p = 1..40.
6. Vandermonde flag-filtration defect lower bounds.
7. Semigroup coverage for q = 9 (n >= 9) and q = 11 (n >= 11).

Invoke with: python -B verify_v2_hermite.py [--rust-bin PATH]
"""

import argparse
import hashlib
import itertools
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DEFAULT_RUST = HERE / ("exact_koszul_rank.exe" if sys.platform == "win32" else "exact_koszul_rank")
PRIMES_4 = (1000003, 1000033, 1000037, 1000039)
P0 = 1000003
P2 = 1000033


def py_build_jet_slices(q: int, blocks: Tuple[int, ...], mod: int, node_start: int) -> np.ndarray:
    n = sum(blocks)
    X = np.zeros((q, n, n), dtype=np.int64)
    for idx_i in range(q):
        alpha = (node_start + idx_i) % mod
        row_off = 0
        for j, b in enumerate(blocks):
            pows = [pow(alpha, k, mod) for k in range(b)]
            for d in range(j, n):
                deriv = (math.perm(d, j) * pow(alpha, d - j, mod)) % mod
                for k in range(b):
                    X[idx_i, row_off + k, d] = (deriv * pows[k]) % mod
            row_off += b
    return X


def py_mod_rank_det(mat: np.ndarray, mod: int) -> Tuple[int, int]:
    A = (mat % mod).astype(np.int64, copy=True)
    m, n = A.shape
    r = 0
    det = 1
    for c in range(n):
        if r >= m:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            det = 0
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
            det = (-det) % mod
        pv = int(A[r, c])
        det = (det * pv) % mod
        inv = pow(pv, mod - 2, mod)
        piv_row = (A[r, c:] * inv) % mod
        A[r, c:] = piv_row
        if r + 1 < m:
            factors = A[r + 1:, c]
            nz_rows = np.flatnonzero(factors)
            if nz_rows.size > 0:
                idx = r + 1 + nz_rows
                A[idx, c:] = (A[idx, c:] - factors[nz_rows, None] * piv_row[None, :]) % mod
        r += 1
    return r, det


def py_build_koszul(X: np.ndarray, pk: int, mod: int) -> np.ndarray:
    q, n_c, n_b = X.shape
    cols_idx = list(itertools.combinations(range(q), pk))
    rows_idx = list(itertools.combinations(range(q), pk + 1))
    row_map = {t: i for i, t in enumerate(rows_idx)}
    K = np.zeros((len(rows_idx) * n_c, len(cols_idx) * n_b), dtype=np.int64)
    for ci, I in enumerate(cols_idx):
        I_set = set(I)
        for a in range(q):
            if a in I_set:
                continue
            pos = 0
            while pos < len(I) and I[pos] < a:
                pos += 1
            J = I[:pos] + (a,) + I[pos:]
            ri = row_map[J]
            sgn = 1 if (pos % 2 == 0) else (mod - 1)
            K[ri * n_c:(ri + 1) * n_c, ci * n_b:(ci + 1) * n_b] = (X[a] * sgn) % mod
    return K


def run_rust(rust_bin: Path, q: int, pk: int, node_start: int, prime: int, blocks: Tuple[int, ...]) -> Dict:
    b_str = ",".join(str(x) for x in blocks)
    proc = subprocess.run(
        [str(rust_bin), str(q), str(pk), str(node_start), str(prime), b_str],
        check=True,
        capture_output=True,
        text=True,
    )
    d = json.loads(proc.stdout.strip())
    return {
        "q": d["q"],
        "pk": d["pk"],
        "n": d["n"],
        "blocks": d["blocks"],
        "node_start": d["node_start"],
        "prime": d["prime"],
        "size": d["size"],
        "rank": d["rank"],
        "defect": d["defect"],
        "det_mod_p": d["det_mod_p"],
        "full_rank": d["full_rank"],
    }


def check_conciseness(q: int, blocks: Tuple[int, ...], mod: int = P0) -> Dict:
    X = py_build_jet_slices(q, blocks, mod, 0)
    n = sum(blocks)
    rk_A, _ = py_mod_rank_det(X.reshape(q, n * n), mod)
    rk_B, _ = py_mod_rank_det(X.transpose(1, 0, 2).reshape(n, q * n), mod)
    rk_C, _ = py_mod_rank_det(X.transpose(2, 0, 1).reshape(n, q * n), mod)
    return {"q": q, "blocks": list(blocks), "rk_A": rk_A, "rk_B": rk_B, "rk_C": rk_C, "concise": bool(rk_A == q and rk_B == n and rk_C == n)}


def omega_prime_at(nodes: List[int], idx: int, mod: int) -> int:
    prod = 1
    a = nodes[idx]
    for j, b in enumerate(nodes):
        if j != idx:
            prod = (prod * (a - b)) % mod
    return prod


def sgn_insert(a: int, subset: Tuple[int, ...]) -> int:
    return 1 if (sum(1 for c in subset if c < a) % 2 == 0) else -1


def check_gq_involution(rust_bin: Path, q: int, b1: int, mod: int = P0) -> Dict:
    p = (q - 1) // 2
    d1 = p + 1 - b1
    nodes = list(range(q))
    op = [omega_prime_at(nodes, i, mod) for i in range(q)]
    I_list = list(itertools.combinations(range(q), p))
    J_list = list(itertools.combinations(range(q), p + 1))
    J_map = {t: i for i, t in enumerate(J_list)}
    n_g = len(I_list) * b1
    n_q = len(J_list) * d1
    M = np.zeros((len(I_list) * (p + 1), n_g + n_q), dtype=np.int64)
    row = 0
    for ii, I in enumerate(I_list):
        I_set = set(I)
        for a in range(q):
            if a in I_set:
                continue
            ji = J_map[tuple(sorted(I + (a,)))]
            s = sgn_insert(a, I) % mod
            xa = nodes[a] % mod
            for k in range(b1):
                M[row, ii * b1 + k] = (s * pow(xa, k, mod)) % mod
            for k in range(d1):
                M[row, n_g + ji * d1 + k] = (mod - pow(xa, k, mod)) % mod
            row += 1
    rk_M, _ = py_mod_rank_det(M, mod)
    nullity = (n_g + n_q) - rk_M
    rb = run_rust(rust_bin, q, p, 0, mod, (p + 1, b1))
    rd = run_rust(rust_bin, q, p, 0, mod, (p + 1, d1))
    all_set = set(range(q))
    sign_ok = True
    scale_ok = True
    for I in I_list:
        I_set = set(I)
        pI = 1
        for c in I:
            pI = (pI * op[c]) % mod
        for a in range(q):
            if a in I_set:
                continue
            J = tuple(sorted(I + (a,)))
            pJ = 1
            for c in J:
                pJ = (pJ * op[c]) % mod
            if (op[a] * pI) % mod != pJ:
                scale_ok = False
            Ic = tuple(sorted(all_set - set(J)))
            if sgn_insert(a, I) * sgn_insert(a, Ic) != (-1 if (sum(J) - sum(I)) % 2 == 1 else 1):
                sign_ok = False
    return {
        "q": q,
        "b1": b1,
        "d1": d1,
        "prime": mod,
        "nullity_gq": nullity,
        "defect_b1": rb["defect"],
        "defect_d1": rd["defect"],
        "ok": bool(nullity == rb["defect"] == rd["defect"] and sign_ok and scale_ok),
    }


def check_semigroups_and_frobenius(max_p: int = 40) -> Dict:
    all_ok = True
    samples = []
    for p in range(1, max_p + 1):
        a = p + 1
        gens = (a, a + 1, 2 * a - 1)
        limit = 2 * p * p + 25
        reach = {0}
        for n in range(1, limit + 1):
            if any((n - g) in reach for g in gens):
                reach.add(n)
        gaps = [n for n in range(1, limit + 1) if n not in reach]
        frob = max(gaps) if gaps else 0
        m = (2 * p + 1) // 3
        formula = m * (p + 1) - (m // 2) - 1
        extra = list(range(2 * p + 5, 3 * p + 2)) if p >= 4 else []
        reach2 = set(reach)
        for n in range(1, limit + 1):
            if any((n - g) in reach2 for g in list(gens) + extra):
                reach2.add(n)
        closed = all(n in reach2 for n in range(2 * p + 1, limit + 1))
        ok = bool(frob == formula and closed)
        if not ok:
            all_ok = False
        if p <= 8 or not ok:
            samples.append({"p": p, "q": 2 * p + 1, "frob": frob, "formula": formula, "gaps_ge_q": [g for g in gaps if g >= 2 * p + 1], "minimal_extra": extra, "ok": ok})
    # Check q = 9 ({5, 6, 9, 13}) and q = 11 ({6, 7, 11, 15, 16})
    def reach_ok(gens_t, start, hi=250):
        r = {0}
        for n in range(1, hi + 1):
            if any((n - g) in r for g in gens_t):
                r.add(n)
        return all(n in r for n in range(start, hi + 1)) and all(n in r for n in range(start, start + min(gens_t)))

    return {
        "max_p": max_p,
        "samples": samples,
        "q9_closed_ge_9": reach_ok((5, 6, 9, 13), 9),
        "q11_closed_ge_11": reach_ok((6, 7, 11, 15, 16), 11),
        "all_ok": bool(all_ok and reach_ok((5, 6, 9, 13), 9) and reach_ok((6, 7, 11, 15, 16), 11)),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rust-bin", type=Path, default=DEFAULT_RUST)
    args = parser.parse_args()
    rust_bin = args.rust_bin
    if not rust_bin.exists():
        raise FileNotFoundError(f"Compile exact_koszul_rank.rs first (rustc -O); missing {rust_bin}")

    cross = []
    for q, pk, blocks in ((5, 2, (3, 1)), (7, 3, (4, 1)), (9, 4, (5, 1)), (9, 4, (5, 4, 4)), (9, 4, (5, 4, 3, 1))):
        K = py_build_koszul(py_build_jet_slices(q, blocks, P0, 0), pk, P0)
        prk, pdet = py_mod_rank_det(K, P0)
        rres = run_rust(rust_bin, q, pk, 0, P0, blocks)
        cross.append({"q": q, "blocks": list(blocks), "py_rank": prk, "py_det": pdet, "rust_rank": rres["rank"], "rust_det": rres["det_mod_p"], "match": bool(prk == rres["rank"] and pdet == rres["det_mod_p"])})

    q9_certs = (
        [run_rust(rust_bin, 9, 4, 0, pr, (5, 4, 3, 1)) for pr in PRIMES_4]
        + [run_rust(rust_bin, 9, 4, 1, P0, (5, 4, 3, 1)), run_rust(rust_bin, 9, 4, 1, 1000033, (5, 4, 3, 1))]
        + [run_rust(rust_bin, 9, 4, 0, pr, (5, 3, 3, 2)) for pr in PRIMES_4]
        + [run_rust(rust_bin, 9, 4, 1, P0, (5, 3, 3, 2)), run_rust(rust_bin, 9, 4, 1, 1000033, (5, 3, 3, 2))]
    )
    q9_diag = [
        run_rust(rust_bin, 9, 4, 0, pr, b)
        for b in ((5, 4, 4), (5, 5, 3), (4, 4, 3, 2))
        for pr in (P0, P2)
    ]
    q11_certs = (
        [run_rust(rust_bin, 11, 5, 0, pr, (6, 5, 3, 1)) for pr in PRIMES_4]
        + [run_rust(rust_bin, 11, 5, 1, P0, (6, 5, 3, 1)), run_rust(rust_bin, 11, 5, 1, P2, (6, 5, 3, 1))]
        + [run_rust(rust_bin, 11, 5, 0, pr, (6, 5, 3, 2)) for pr in PRIMES_4]
        + [run_rust(rust_bin, 11, 5, 1, P0, (6, 5, 3, 2)), run_rust(rust_bin, 11, 5, 1, P2, (6, 5, 3, 2))]
    )
    q11_diag = (
        [run_rust(rust_bin, 11, 5, 0, P0, b) for b in ((6,), (6, 1), (6, 5), (6, 4, 4, 1), (6, 4, 4, 2))]
        + [
            run_rust(rust_bin, 11, 5, 0, pr, b)
            for b in ((5, 4, 3, 2), (6, 5, 4), (6, 4, 3, 2), (6, 5, 5), (6, 5, 4, 1))
            for pr in (P0, P2)
        ]
    )

    # Vandermonde flag-filtration lower bounds (Theorem 3.3(2)), reusing P0 runs above.
    def flag_lb(q: int, p: int, blocks: Tuple[int, ...]) -> int:
        n = sum(blocks)
        r = len(blocks) - 1
        lb = 0
        if blocks[0] <= p:
            lb = max(lb, math.comb(q - blocks[0], p - blocks[0]))
        for D in range(n):
            hD = min(q, D + max(blocks[j] - j for j in range(min(r, D) + 1)))
            lb = max(lb, math.comb(hD, p) * (D + 1) - math.comb(hD, p + 1) * sum(blocks[: min(r, D) + 1]))
        return lb

    lookup_p0 = {
        (row["q"], tuple(row["blocks"])): row["defect"]
        for row in q9_diag + q11_diag
        if row["prime"] == P0
    }
    flag_checks = []
    for q, p, b in ((9, 4, (4, 4, 3, 2)), (11, 5, (5, 4, 3, 2)), (11, 5, (6, 4, 3, 2)), (11, 5, (6, 5, 4, 1))):
        lb = flag_lb(q, p, b)
        defect = lookup_p0[(q, b)]
        flag_checks.append({"q": q, "p": p, "n": sum(b), "blocks": list(b), "flag_lb": lb, "defect_p0": defect, "ok": bool(defect >= lb)})

    conc = [
        check_conciseness(9, (5, 4, 3, 1)),
        check_conciseness(9, (5, 3, 3, 2)),
        check_conciseness(11, (6, 1)),
        check_conciseness(11, (6, 5)),
        check_conciseness(11, (6, 5, 3, 1)),
        check_conciseness(11, (6, 5, 3, 2)),
    ]
    duality_gq = [
        check_gq_involution(rust_bin, q, b1, pr)
        for q, b1 in ((5, 1), (5, 2), (7, 1), (7, 2), (7, 3))
        for pr in ((P0, P2) if (q, b1) == (7, 2) else (P0,))
    ]
    duality_pairs = []
    for q, b1 in ((9, 1), (9, 2), (11, 1), (11, 2), (11, 3)):
        p = (q - 1) // 2
        d1 = p + 1 - b1
        for pr in (P0, P2):
            rb = run_rust(rust_bin, q, p, 0, pr, (p + 1, b1))
            rd = run_rust(rust_bin, q, p, 0, pr, (p + 1, d1))
            duality_pairs.append({"q": q, "b1": b1, "d1": d1, "prime": pr, "defect_b1": rb["defect"], "defect_d1": rd["defect"], "match": bool(rb["defect"] == rd["defect"])})

    frob = check_semigroups_and_frobenius(40)
    trans_ok = bool(
        q9_certs[0]["det_mod_p"] == q9_certs[4]["det_mod_p"]
        and q9_certs[1]["det_mod_p"] == q9_certs[5]["det_mod_p"]
        and q9_certs[6]["det_mod_p"] == q9_certs[10]["det_mod_p"]
        and q9_certs[7]["det_mod_p"] == q9_certs[11]["det_mod_p"]
        and q11_certs[0]["det_mod_p"] == q11_certs[4]["det_mod_p"]
        and q11_certs[1]["det_mod_p"] == q11_certs[5]["det_mod_p"]
        and q11_certs[6]["det_mod_p"] == q11_certs[10]["det_mod_p"]
        and q11_certs[7]["det_mod_p"] == q11_certs[11]["det_mod_p"]
    )
    overall = bool(
        all(x["match"] for x in cross)
        and all(x["full_rank"] for x in q9_certs)
        and all(x["full_rank"] for x in q11_certs)
        and all(x["concise"] for x in conc)
        and all(x["ok"] for x in duality_gq)
        and all(x["match"] for x in duality_pairs)
        and all(x["ok"] for x in flag_checks)
        and frob["all_ok"]
        and trans_ok
    )
    payload = {
        "py_vs_rust_cross_checks": cross,
        "q9_n13_certificates": q9_certs,
        "q9_n13_diagnostics": q9_diag,
        "q11_n15_n16_certificates": q11_certs,
        "q11_diagnostics": q11_diag,
        "flag_filtration_checks": flag_checks,
        "conciseness_checks": conc,
        "duality_gq_q5_q7": duality_gq,
        "duality_pairs_q9_q11": duality_pairs,
        "frobenius_and_semigroups": frob,
        "translation_invariance_ok": trans_ok,
        "overall_ok": overall,
    }
    raw = (json.dumps(payload, indent=2) + "\n").encode("utf-8")
    out_p = HERE / "v2_hermite_receipt.json"
    out_p.write_bytes(raw)
    print(f"WROTE {out_p.name} bytes={len(raw)} sha256={hashlib.sha256(raw).hexdigest()} overall_ok={overall}")


if __name__ == "__main__":
    main()
