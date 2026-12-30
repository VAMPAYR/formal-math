"""Deterministic verification suite for barrier_notes.tex.

Verifies every explicit constant, inequality, and concrete small-dimension witness
for Theorems 3.1, 3.3, 3.4, 3.7, and 4.1, Corollary 3.2, Proposition 3.6, and
Observation 4.3 using Python standard library and NumPy with zero external data.

Run under:
    python -B -W error verify_barrier_notes.py
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import sys
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True

OUT_DIR = pathlib.Path(__file__).resolve().parent
MOD = 1_000_003


def bool_func_table(name: str):
    if name == "PARITY_3":
        n, f = 3, lambda x: sum(x) % 2
    elif name == "PARITY_4":
        n, f = 4, lambda x: sum(x) % 2
    elif name == "PARITY_5":
        n, f = 5, lambda x: sum(x) % 2
    elif name == "MAJ_3":
        n, f = 3, lambda x: 1 if sum(x) >= 2 else 0
    elif name == "MAJ_4":
        n, f = 4, lambda x: 1 if sum(x) >= 2 else 0
    elif name == "MAJ_5":
        n, f = 5, lambda x: 1 if sum(x) >= 3 else 0
    elif name == "IP_2":
        n, f = 4, lambda x: (x[0] * x[2] + x[1] * x[3]) % 2
    elif name == "HAM_3":
        n = 6
        f = lambda x: 1 if ((x[0] and x[2] and x[4]) or (x[1] and x[3] and x[5])) else 0
    else:
        raise ValueError(name)
    xs = list(itertools.product([0, 1], repeat=n))
    A = [x for x in xs if f(x) == 1]
    B = [x for x in xs if f(x) == 0]
    D = np.array([[sum(a != b for a, b in zip(x, y)) for y in B] for x in A], dtype=np.float64)
    return n, A, B, D


def check_thm_3_1_and_cor_3_2():
    names = ["PARITY_3", "PARITY_4", "PARITY_5", "MAJ_3", "MAJ_4", "MAJ_5", "IP_2", "HAM_3"]
    rows = []
    max_err = 0.0
    for name in names:
        n, A, B, D = bool_func_table(name)
        M0 = D
        M1 = D - 1.0
        for eps in (1.0, 0.5, 0.1, 2.0 ** (-n)):
            Me = D - eps
            split = (1.0 - eps) * M0 + eps * M1
            err = float(np.max(np.abs(Me - split)))
            max_err = max(max_err, err)
            assert err <= 1e-12
            assert np.all(Me >= -1e-12)
            assert np.all((1.0 - eps) * M0 >= -1e-12) and np.all((1.0 - eps) * M0 <= Me + 1e-12)
            assert np.all(M1 >= -1e-12) and np.all(M1 <= Me + 1e-12)
            ub = 2 * n + eps * min(len(A), len(B))
            ub_global = 2 * n + eps * (2 ** (n - 1))
            assert ub <= ub_global + 1e-12
            if eps <= 2.0 ** (-n):
                assert ub_global <= 2 * n + 0.5 + 1e-12
        rows.append({"func": name, "n": n, "A": len(A), "B": len(B), "ok": True})

    # Corollary 3.2: 3-variable tautological DNF with 5 overlapping terms so chi(A) - chi(1) != 0
    m = 3
    terms = [
        (0, 1),
        (0, 0, 1, 1),
        (0, 0, 1, 0, 2, 1),
        (0, 0, 1, 0, 2, 0),
        (0, 1, 1, 1, 2, 1),
    ]

    def eval_term(t, s):
        for i in range(0, len(t), 2):
            if s[t[i]] != t[i + 1]:
                return 0
        return 1

    sigmas = list(itertools.product([0, 1], repeat=m))
    chiA = np.array([sum(eval_term(t, s) for t in terms) for s in sigmas], dtype=np.float64)
    chi1 = np.ones_like(chiA)
    assert np.all(chiA >= chi1)
    assert np.any(chiA - chi1 > 0.0)
    for eps in (1.0, 0.5, 0.125):
        target = chiA - eps * chi1
        assert np.all((1.0 - eps) * chiA >= -1e-12) and np.all((1.0 - eps) * chiA <= target + 1e-12)
        assert np.all(chiA - chi1 >= -1e-12) and np.all(chiA - chi1 <= target + 1e-12)
        err = float(np.max(np.abs(target - ((1.0 - eps) * chiA + eps * (chiA - chi1)))))
        assert err == 0.0
    return {
        "pdf_label": "Theorem 3.1 & Corollary 3.2",
        "max_split_err": max_err,
        "controls": rows,
        "cor_3_2_dnf_terms": len(terms),
        "cor_3_2_overlap_nonzero_count": int((chiA - chi1 > 0).sum()),
        "cor_3_2_dnf_ub_at_0_125": len(terms) + 0.125 * 8,
        "ok": True,
    }


def check_thm_3_3():
    out = []
    for name in ("PARITY_4", "PARITY_5", "HAM_3"):
        n, A, B, D = bool_func_table(name)
        Q1 = D == 1
        eps = 2.0 ** (-n)
        Me = D - eps
        L_terms = []
        for i in range(n):
            for a in (0, 1):
                u = np.array([1.0 if x[i] == a else 0.0 for x in A])
                v = np.array([1.0 if y[i] == (1 - a) else 0.0 for y in B])
                L_terms.append((1.0 - eps) * np.outer(u, v))
        M1 = D - 1.0
        T_terms = []
        if len(A) <= len(B):
            for idx in range(len(A)):
                R = np.zeros_like(M1)
                R[idx, :] = M1[idx, :]
                if np.any(R > 0):
                    T_terms.append(R)
        else:
            for idx in range(len(B)):
                R = np.zeros_like(M1)
                R[:, idx] = M1[:, idx]
                if np.any(R > 0):
                    T_terms.append(R)
        assert len(T_terms) <= min(len(A), len(B))

        tau = 0.25
        in_L = lambda R: (float(R[Q1].sum()) / float(R.sum()) < tau) if float(R.sum()) > 0 else True
        P_can = np.zeros_like(Me)
        H_can = np.zeros_like(Me)
        tested_L = []
        l_in_count = 0
        for R in L_terms:
            assert np.all(R >= -1e-12) and np.all(R <= Me + 1e-12)
            if in_L(R):
                H_can += R
                tested_L.append(R)
                l_in_count += 1
            else:
                P_can += R
        for Tk in T_terms:
            assert float(Tk[Q1].sum()) == 0.0
            assert np.all(Tk >= -1e-12) and np.all(Tk <= Me + 1e-12)
            assert in_L(Tk) and in_L(eps * Tk)
            H_can += eps * Tk
            tested_L.append(Tk)
            tested_L.append(eps * Tk)

        recon_err = float(np.max(np.abs(Me - (P_can + H_can))))
        assert recon_err <= 1e-12

        W = np.where(Q1, -2.0, 1.0)
        for i, j in zip(*np.where(D >= 2)):
            E = np.zeros_like(Me)
            E[i, j] = Me[i, j]
            tested_L.append(E)
        alpha_lb = max(float(np.sum(W * R)) for R in tested_L)
        assert alpha_lb > 0.0
        ratio_ub = float(np.sum(W * H_can)) / alpha_lb
        thm_ub = l_in_count + eps * len(T_terms)
        global_ub = 2 * n + eps * min(len(A), len(B))
        assert ratio_ub <= thm_ub + 1e-12
        assert thm_ub <= global_ub + 1e-12
        assert global_ub <= 2 * n + 0.5 + 1e-12

        # Exercise nontrivial intermediate eps0 = 0.5 in (eps, 1) for scale-invariant split
        eps0 = 0.5
        c = eps / eps0
        L_base = [R / (1.0 - eps) for R in L_terms]
        U_terms = [(1.0 - eps0) * L for L in L_base] + [eps0 * Tk for Tk in T_terms]
        L_scaled = [(1.0 - c) * L for L in L_base]
        scale_recon = sum(L_scaled) + sum(c * U for U in U_terms)
        scale_err = float(np.max(np.abs(Me - scale_recon)))
        assert scale_err <= 1e-12
        H_sc = sum(R for R in L_scaled if in_L(R)) + sum(c * U for U in U_terms if in_L(c * U))
        l_sc_cnt = sum(1 for R in L_scaled if in_L(R))
        u_sc_pool = [U for U in U_terms if in_L(c * U)]
        for U in u_sc_pool:
            assert in_L(U)
        alpha_sc = max(float(np.sum(W * R)) for R in ([R for R in L_scaled if in_L(R)] + u_sc_pool + tested_L))
        ratio_sc = float(np.sum(W * H_sc)) / alpha_sc
        assert ratio_sc <= l_sc_cnt + c * len(U_terms) + 1e-12
        out.append(
            {
                "func": name,
                "n": n,
                "eps": eps,
                "eps0": eps0,
                "tau": tau,
                "l_in_H_can": l_in_count,
                "r1_terms": len(T_terms),
                "recon_err": recon_err,
                "ratio_ub": ratio_ub,
                "thm_ub": thm_ub,
                "global_ub": global_ub,
                "scale_inv_err": scale_err,
                "scale_inv_ratio_ub": ratio_sc,
            }
        )
    return {"pdf_label": "Theorem 3.3", "cases": out, "ok": True}


def check_thm_3_4():
    cases = []
    for name in ("PARITY_3", "PARITY_4", "MAJ_3", "MAJ_5", "HAM_3"):
        n, A, B, D = bool_func_table(name)
        Q1 = D == 1
        q1_count = int(Q1.sum())
        assert q1_count > 0
        k_vals = sorted(set(int(v) for v in D.ravel() if v >= 2))
        k_test = k_vals[0]
        qk_count = int((D == k_test).sum())
        idx_k = np.argwhere(D == k_test)[0]
        idx_1 = np.argwhere(Q1)[0]
        eps = 0.1
        Me = D - eps
        ratios = []
        for eta in (1e-2, 1e-4, 1e-6):
            if idx_k[0] != idx_1[0] and idx_k[1] != idx_1[1]:
                u = np.zeros(len(A))
                u[idx_k[0]] = 1.0
                u[idx_1[0]] = eta
                v = np.zeros(len(B))
                v[idx_k[1]] = 1.0
                v[idx_1[1]] = eta
            elif idx_k[0] == idx_1[0]:
                u = np.zeros(len(A))
                u[idx_k[0]] = 1.0
                v = np.zeros(len(B))
                v[idx_k[1]] = 1.0
                v[idx_1[1]] = eta
            else:
                u = np.zeros(len(A))
                u[idx_k[0]] = 1.0
                u[idx_1[0]] = eta
                v = np.zeros(len(B))
                v[idx_k[1]] = 1.0
            R = np.outer(u, v)
            assert np.all(R >= 0) and np.all(R <= Me + 1e-12)
            ratios.append(float(R[D == k_test].sum() / R[Q1].sum()))
        assert ratios[2] > ratios[1] > ratios[0] and ratios[2] > 1e5

        tau0 = q1_count / (k_test * qk_count)
        for eps_t in (0.5, 0.1):
            eps0 = 1.0
            delta = eps0 - eps_t
            M_base = D - eps0
            P_tau0 = np.zeros_like(D)
            H_tau0 = np.zeros_like(D)
            for i in range(n):
                for a in (0, 1):
                    u = np.array([1.0 if x[i] == a else 0.0 for x in A])
                    v = np.array([1.0 if y[i] == (1 - a) else 0.0 for y in B])
                    R = (1.0 - eps_t) * np.outer(u, v)
                    mk = float(R[D == k_test].sum())
                    m1 = float(R[Q1].sum())
                    if mk == 0.0 or (m1 / mk >= tau0):
                        P_tau0 += R
                    else:
                        H_tau0 += R
            H_tau0 += eps_t * M_base
            deficit_lb = eps_t * (k_test - 1) * qk_count
            actual_mk_H = float(H_tau0[D == k_test].sum())
            assert actual_mk_H >= deficit_lb - 1e-12

            u_list, v_list = [], []
            for i in range(len(A)):
                if np.any(M_base[i, :] > 0):
                    e = np.zeros(len(A))
                    e[i] = 1.0
                    u_list.append(e)
                    v_list.append(M_base[i, :].copy())
            r = len(u_list)
            gamma = delta / (4.0 * n)
            alphas = [gamma * u.sum() / len(A) for u in u_list]
            betas = [gamma * v.sum() / len(B) for v in v_list]
            Valpha = sum(a * v for a, v in zip(alphas, v_list))
            Ubeta = sum(b * u for b, u in zip(betas, u_list))
            s_val = sum(a * b for a, b in zip(alphas, betas))
            rem_b = 0.5 * (delta - s_val) * np.ones(len(B)) - Valpha
            rem_a = 0.5 * (delta - s_val) * np.ones(len(A)) - Ubeta
            assert np.all(rem_b >= delta / 8.0 - 1e-15) and np.all(rem_b <= delta / 2.0 + 1e-15)
            assert np.all(rem_a >= delta / 8.0 - 1e-15) and np.all(rem_a <= delta / 2.0 + 1e-15)
            terms = [np.outer(u + a, v + b) for u, v, a, b in zip(u_list, v_list, alphas, betas)]
            terms.append(np.outer(np.ones(len(A)), rem_b))
            terms.append(np.outer(rem_a, np.ones(len(B))))
            assert len(terms) == r + 2
            err_l1 = float(np.max(np.abs(sum(terms) - (D - eps_t))))
            assert err_l1 <= 1e-12
            l1_lb = (delta**2 / (25.0 * n**2)) * (q1_count / (len(A) * len(B)))
            tau_ceil = (1.0 - eps_t) * q1_count / float((D - eps_t).sum())
            min_tau = min(float(R[Q1].sum() / R.sum()) for R in terms)
            assert l1_lb <= min_tau <= tau_ceil + 1e-12
            for R in terms:
                mk_r = float(R[D == k_test].sum())
                if mk_r > 0.0:
                    assert float(R[Q1].sum()) / mk_r >= float(R[Q1].sum()) / float(R.sum()) - 1e-15

            u_inf, v_inf, rhos = [], [], []
            for u, v in zip(u_list, v_list):
                rho = math.sqrt(float(np.max(u) * np.max(v)))
                u_inf.append(u * (rho / np.max(u)))
                v_inf.append(v * (rho / np.max(v)))
                rhos.append(rho)
            sigma_inf = sum(rho**2 for rho in rhos)
            D_inf = max(sigma_inf, delta)
            a_inf = [delta / (4.0 * D_inf) * rho for rho in rhos]
            Val_i = sum(a * v for a, v in zip(a_inf, v_inf))
            Ube_i = sum(a * u for a, u in zip(a_inf, u_inf))
            s_i = sum(a**2 for a in a_inf)
            rb_i = 0.5 * (delta - s_i) * np.ones(len(B)) - Val_i
            ra_i = 0.5 * (delta - s_i) * np.ones(len(A)) - Ube_i
            terms_i = [np.outer(u + a, v + a) for u, v, a in zip(u_inf, v_inf, a_inf)]
            terms_i.append(np.outer(np.ones(len(A)), rb_i))
            terms_i.append(np.outer(ra_i, np.ones(len(B))))
            err_inf = float(np.max(np.abs(sum(terms_i) - (D - eps_t))))
            assert err_inf <= 1e-12
            edge_lb = delta**2 / (25.0 * D_inf**2)
            min_edge = min(float(R[Q1].sum() / (q1_count * float(np.max(R)))) for R in terms_i)
            assert min_edge >= edge_lb - 1e-15
            cases.append(
                {
                    "func": name,
                    "k_test": k_test,
                    "eps": eps_t,
                    "r_plus_2": r + 2,
                    "deficit_actual": actual_mk_H,
                    "deficit_lb": deficit_lb,
                    "err_l1": err_l1,
                    "min_tau_mass": min_tau,
                    "l1_lb": l1_lb,
                    "tau_ceil": tau_ceil,
                    "err_inf": err_inf,
                    "min_tau_edge": min_edge,
                    "edge_lb": edge_lb,
                }
            )
    return {"pdf_label": "Theorem 3.4", "cases": cases, "ok": True}


def max_fooling_set(D):
    nr, nc = D.shape
    pairs = [(i, j) for i in range(nr) for j in range(nc) if D[i, j] >= 2]
    compat = {
        p_idx: [
            q_idx
            for q_idx, (i2, j2) in enumerate(pairs)
            if q_idx > p_idx and (D[i1, j2] == 1 or D[i2, j1] == 1)
        ]
        for p_idx, (i1, j1) in enumerate(pairs)
    }
    best = 0

    def dfs(cand, size):
        nonlocal best
        if size + len(cand) <= best:
            return
        if not cand:
            best = max(best, size)
            return
        v = cand[0]
        cset = set(compat[v])
        dfs([w for w in cand[1:] if w in cset], size + 1)
        dfs(cand[1:], size)

    dfs(list(range(len(pairs))), 0)
    return best


def check_prop_3_6():
    funcs = ["PARITY_3", "PARITY_4", "PARITY_5", "MAJ_3", "MAJ_5", "HAM_3"]
    for name in funcs:
        n, A, B, D = bool_func_table(name)
        S = np.zeros_like(D)
        cnt = 0
        for i, j in itertools.combinations(range(n), 2):
            for a, b in itertools.product((0, 1), repeat=2):
                u = np.array([1.0 if (x[i] == a and x[j] == b) else 0.0 for x in A])
                v = np.array([1.0 if (y[i] == 1 - a and y[j] == 1 - b) else 0.0 for y in B])
                R = np.outer(u, v)
                assert np.all(R <= D - 1.0 + 1e-12)
                S += R
                cnt += 1
        assert cnt == 2 * n * (n - 1)
        assert np.allclose(S, D * (D - 1.0) / 2.0)
        assert np.all(S >= D - 1.0)

    n4, A4, B4, D4 = bool_func_table("PARITY_4")
    M1 = D4 - 1.0
    W1 = np.where(D4 == 1, -10.0, 1.0)
    best_alpha = -1e9
    for mask in range(1, 1 << len(A4)):
        rows = [i for i in range(len(A4)) if (mask >> i) & 1]
        col_scores = np.sum(W1[rows, :] * M1[rows, :], axis=0)
        score = 0.0
        for j in range(len(B4)):
            cap = float(np.min(M1[rows, j]))
            if cap > 0.0 and col_scores[j] > 0.0:
                score += cap * float(np.sum(W1[rows, j]))
        best_alpha = max(best_alpha, score)
    assert best_alpha == 8.0
    rr_p4 = float(np.sum(W1 * M1)) / best_alpha
    assert rr_p4 == 8.0 and rr_p4 <= 2 * n4 * (n4 - 1)

    fs_p3 = max_fooling_set(bool_func_table("PARITY_3")[3])
    fs_m3 = max_fooling_set(bool_func_table("MAJ_3")[3])
    assert fs_p3 <= 7 and fs_m3 <= 7
    return {
        "pdf_label": "Proposition 3.6",
        "q_ge_2_funcs": len(funcs),
        "parity4_W1_alpha_exact": best_alpha,
        "parity4_W1_RR": rr_p4,
        "parity4_cap": 2 * n4 * (n4 - 1),
        "parity3_max_fooling_set": fs_p3,
        "maj3_max_fooling_set": fs_m3,
        "ok": True,
    }


def check_thm_3_7():
    def p_s(s, k):
        if k < s or (k - s) % 2 != 0:
            return Fraction(0)
        return Fraction(math.comb(k, (k + s) // 2), 1 << k)

    max_ratio = {}
    for s in (2, 3):
        mr = Fraction(0)
        mk = s
        p0 = p_s(s, s)
        for k in range(s, 61):
            rat = p_s(s, k) / p0
            assert rat <= Fraction(k, s)
            if rat > mr:
                mr = rat
                mk = k
        max_ratio[f"s={s}"] = {"max_ratio": float(mr), "at_k": mk}
        assert mr == (Fraction(1) if s == 2 else Fraction(21, 16))

    cap_checks = []
    for name in ("PARITY_4", "PARITY_5", "MAJ_5", "HAM_3"):
        n, A, B, D = bool_func_table(name)
        zs = list(itertools.product([0, 1], repeat=n))
        for s in (2, 3):
            if n < s:
                continue
            slices = []
            avg_mat = np.zeros_like(D)
            for z in zs:
                dx = np.array([sum(a != zi for a, zi in zip(x, z)) for x in A])
                dy = np.array([sum(b != zi for b, zi in zip(y, z)) for y in B])
                for m in range(n - s + 1):
                    U = np.outer((dx == m).astype(np.float64), (dy == m + s).astype(np.float64))
                    assert np.all(D[U > 0] >= s)
                    avg_mat += U
                    if np.any(U > 0):
                        slices.append(U)
            avg_mat /= len(zs)
            for k in range(1, n + 1):
                mask = D == k
                if np.any(mask):
                    assert np.allclose(avg_mat[mask], float(p_s(s, k)))
            qs = int((D == s).sum())
            if qs == 0:
                continue
            higher_ks = [k for k in range(s + 1, n + 1) if np.any(D == k)]
            for eps in (1.0, 0.5, 0.1):
                W = np.zeros_like(D)
                W[D == 1] = -10.0
                if higher_ks:
                    for k in higher_ks:
                        W[D == k] = -1.0 / (len(higher_ks) * int((D == k).sum()))
                    W[D == s] = 2.0 / qs
                else:
                    W[D == s] = 1.0 / qs
                alpha_avg_lb = float(np.sum(W * ((s - eps) * avg_mat))) / (n - s + 1)
                alpha_max_slice = max(float(np.sum(W * ((s - eps) * U))) for U in slices)
                assert alpha_max_slice >= alpha_avg_lb - 1e-12
                if alpha_avg_lb > 0.0:
                    ratio_ub = float(np.sum(W * (D - eps))) / alpha_avg_lb
                    direct_cap = (2**s) * (n - s + 1)
                    assert ratio_ub <= direct_cap + 1e-9
                    beta = 0.2
                    H = np.zeros_like(D)
                    H[D == s] = beta * (s - eps)
                    peeled_ub = float(np.sum(W * H)) / alpha_avg_lb
                    kappa = 1.0 if s == 2 else 21.0 / 16.0
                    peeled_cap = (2**s) / (1.0 - kappa / 2.0) * (n - s + 1) * beta
                    assert peeled_ub <= peeled_cap + 1e-9
                    cap_checks.append(
                        {
                            "func": name,
                            "s": s,
                            "eps": eps,
                            "alpha_avg_lb": alpha_avg_lb,
                            "alpha_max_slice": alpha_max_slice,
                            "ratio_ub": ratio_ub,
                            "direct_cap": direct_cap,
                            "peeled_ub": peeled_ub,
                            "peeled_cap": peeled_cap,
                        }
                    )
    return {
        "pdf_label": "Theorem 3.7",
        "p_s_max_ratios": max_ratio,
        "cap_checks_count": len(cap_checks),
        "sample_checks": cap_checks[:6],
        "ok": True,
    }


def rank_mod_p(mat, p=MOD):
    a = [[int(v) % p for v in row] for row in mat]
    nrows = len(a)
    ncols = len(a[0]) if nrows else 0
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if a[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = pow(a[r][c], p - 2, p)
        row_r = [(v * inv) % p for v in a[r]]
        a[r] = row_r
        for i in range(nrows):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                row_i = a[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def koszul_matrix_mod_p(T, p2, p=MOD):
    dU, dV, dW = T.shape
    dom_subsets = list(itertools.combinations(range(dU), p2))
    cod_subsets = list(itertools.combinations(range(dU), p2 + 1))
    cod_map = {sub: idx for idx, sub in enumerate(cod_subsets)}
    M = np.zeros((len(cod_subsets) * dW, len(dom_subsets) * dV), dtype=np.int64)
    for j_idx, I in enumerate(dom_subsets):
        Iset = set(I)
        for u in range(dU):
            if u in Iset:
                continue
            J = tuple(sorted(I + (u,)))
            pos = J.index(u)
            sign = 1 if (pos % 2 == 0) else (p - 1)
            i_idx = cod_map[J]
            block = (sign * T[u].T) % p
            r0, c0 = i_idx * dW, j_idx * dV
            M[r0 : r0 + dW, c0 : c0 + dV] = (M[r0 : r0 + dW, c0 : c0 + dV] + block) % p
    return M


def det_tensor(n, seed):
    rng = np.random.default_rng(seed)
    return rng.integers(1, 50, size=(n, n, n), dtype=np.int64)


def matmul_2x2_tensor():
    T = np.zeros((4, 4, 4), dtype=np.int64)
    for i in range(2):
        for j in range(2):
            for k in range(2):
                T[2 * i + j, 2 * j + k, 2 * k + i] = 1
    return T


def check_thm_4_1():
    results = []
    for n, p2, seed in ((3, 1, 101), (4, 2, 102)):
        T = det_tensor(n, seed)
        K = koszul_matrix_mod_p(T, p2)
        rk = rank_mod_p(K)
        denom = math.comb(n - 1, p2)
        ratio = rk / denom
        rk_v = rank_mod_p(T.transpose(1, 0, 2).reshape(n, n * n))
        rk_w = rank_mod_p(T.transpose(2, 0, 1).reshape(n, n * n))
        cross_ub = (n / (n + 1)) * (rk_v + rk_w)
        iter_ub = (2 * n / (n + 1)) * (2 * n * (1 + 1 / n) ** 2)
        assert ratio <= cross_ub + 1e-9 and ratio < iter_ub
        assert rk <= math.comb(n, p2) * rk_v and rk <= math.comb(n, p2 + 1) * rk_w
        results.append({"case": f"n{n}_k1", "rk_K": rk, "ratio": ratio, "cross_ub": cross_ub, "iter_ub": iter_ub})

    def pleth_tensor(T):
        n = T.shape[0]
        pairs = list(itertools.combinations(range(n), 2))
        P = np.zeros((len(pairs), n * n, n * n), dtype=np.int64)
        for u_idx, (a1, a2) in enumerate(pairs):
            t1 = (T[a1, :, None, :, None] * T[a2, None, :, None, :]).reshape(n * n, n * n)
            t2 = (T[a2, :, None, :, None] * T[a1, None, :, None, :]).reshape(n * n, n * n)
            P[u_idx] = (t1 - t2) % MOD
        return P

    for label, T, p2 in (("n4_k2_pleth", det_tensor(4, 102), 2), ("M2_k2_pleth", matmul_2x2_tensor(), 1)):
        S = pleth_tensor(T)
        K = koszul_matrix_mod_p(S, p2)
        rk = rank_mod_p(K)
        denom = math.comb(S.shape[0] - 1, p2)
        ratio = rk / denom
        rk_v = rank_mod_p(S.transpose(1, 0, 2).reshape(16, 6 * 16))
        rk_w = rank_mod_p(S.transpose(2, 0, 1).reshape(16, 6 * 16))
        cross_ub = (6 / 7) * (rk_v + rk_w)
        iter_ub = (2 * 6 / 7) * (2 * 4 * (1 + 1 / 4) ** 2) ** 2
        assert ratio <= cross_ub + 1e-9 and ratio < iter_ub
        assert rk <= math.comb(6, p2) * rk_v and rk <= math.comb(6, p2 + 1) * rk_w
        if label == "n4_k2_pleth":
            assert rk == 204 and abs(ratio - 20.4) < 1e-9
        else:
            assert rk == 72 and abs(ratio - 14.4) < 1e-9
        results.append({"case": label, "rk_K": rk, "ratio": ratio, "cross_ub": cross_ub, "iter_ub": iter_ub})

    for label, T in (("T4_rand_tang", det_tensor(4, 102)), ("M2_tang", matmul_2x2_tensor())):
        triples = list(itertools.combinations(range(4), 3))
        tmap = {t: idx for idx, t in enumerate(triples)}
        M = np.zeros((64, 64), dtype=np.int64)
        S3 = np.zeros((4, 64, 16), dtype=np.int64)
        for k in range(4):
            for a1 in range(4):
                if a1 == k:
                    continue
                for a2 in range(4):
                    if a2 == k or a2 == a1:
                        continue
                    trp = tuple(sorted((a1, a2, k)))
                    perm = [a1, a2, k]
                    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if perm[i] > perm[j])
                    sgn = 1 if (inv % 2 == 0) else (MOD - 1)
                    r_idx = tmap[trp]
                    for b1 in range(4):
                        for c1 in range(4):
                            v1 = int(T[a1, b1, c1])
                            if v1 == 0:
                                continue
                            sv1 = (sgn * v1) % MOD
                            for b2 in range(4):
                                for c2 in range(4):
                                    v2 = int(T[a2, b2, c2])
                                    if v2 == 0:
                                        continue
                                    val = (sv1 * v2) % MOD
                                    ri = (r_idx * 4 + b1) * 4 + c2
                                    ci = (k * 4 + c1) * 4 + b2
                                    M[ri, ci] = (M[ri, ci] + val) % MOD
                                    vi = (k * 4 + b1) * 4 + b2
                                    wi = c1 * 4 + c2
                                    S3[r_idx, vi, wi] = (S3[r_idx, vi, wi] + val) % MOD
        rk_tang = rank_mod_p(M)
        assert rk_tang == 64
        K1 = koszul_matrix_mod_p(S3, 1)
        rk_K1 = rank_mod_p(K1)
        rk_v = rank_mod_p(S3.transpose(1, 0, 2).reshape(64, 4 * 16))
        rk_w = rank_mod_p(S3.transpose(2, 0, 1).reshape(16, 4 * 64))
        ratio_t1 = rk_K1 / 6.0
        cross_t1 = (4.0 / 5.0) * (rk_v / 2.0 + rk_w / 2.0)
        iter_t1 = (2 * 4 / 5) * (2 * 4 * (1 + 1 / 4) ** 2) ** 2
        assert rk_K1 <= math.comb(4, 1) * rk_v and rk_K1 <= math.comb(4, 2) * rk_w
        assert ratio_t1 <= cross_t1 + 1e-9 and ratio_t1 < iter_t1
        results.append(
            {
                "case": label,
                "rk_tang": rk_tang,
                "ratio_B2": rk_tang / 2.0,
                "t1_rk_K1": rk_K1,
                "t1_ratio_P6": ratio_t1,
                "t1_cross_ub": cross_t1,
                "t1_iter_ub": iter_t1,
            }
        )
    return {"pdf_label": "Theorem 4.1", "cases": results, "ok": True}


def check_obs_4_3():
    bound = 2.0 / math.sqrt(3.0)

    def fermat_sum(a, b, c):
        s1, s2, s3 = sorted([a, b, c])
        if s3 * s3 >= s1 * s1 + s2 * s2 + s1 * s2 - 1e-12:
            return s1 + s2
        delta = 0.5 * (a + b + c)
        area = math.sqrt(max(0.0, delta * (delta - a) * (delta - b) * (delta - c)))
        return math.sqrt(0.5 * (a * a + b * b + c * c) + 2.0 * math.sqrt(3.0) * area)

    max_rat = 0.0
    checked = 0
    for ix in range(1, 11):
        for iy in range(1, 11):
            for iz in range(1, 11):
                x, y, z = float(ix), float(iy), float(iz)
                a, b, c = y + z, z + x, x + y
                u = x + y + z
                q = x * y + y * z + z * x
                r = x * y * z
                lhs = (u * u + 3.0 * q) ** 2 - 108.0 * u * r
                rhs = (u * u - 3.0 * q) ** 2 + 12.0 * q * (u * u - 3.0 * q) + 36.0 * (q * q - 3.0 * u * r)
                assert abs(lhs - rhs) <= 1e-9 and rhs >= -1e-12
                rat = fermat_sum(a, b, c) / u
                if ix == iy == iz:
                    assert abs(rat - bound) <= 1e-12
                else:
                    assert rat < bound - 1e-6
                max_rat = max(max_rat, rat)
                checked += 1

    named = [
        ("equilateral", 1.0, 1.0, 1.0, True),
        ("right_3_4_5", 3.0, 4.0, 5.0, False),
        ("right_isosceles", 1.0, 1.0, math.sqrt(2.0), False),
        ("obtuse_120", 1.0, 1.0, math.sqrt(3.0), False),
        ("obtuse_150", 1.0, 1.0, math.sqrt(2.0 + math.sqrt(3.0)), False),
        ("degenerate_flat", 1.0, 2.0, 3.0, False),
        ("two_coincident", 0.0, 1.0, 1.0, False),
    ]
    named_out = []
    for label, a, b, c, is_eq in named:
        rat = fermat_sum(a, b, c) / (0.5 * (a + b + c))
        if is_eq:
            assert abs(rat - bound) <= 1e-12
        else:
            assert rat < bound - 1e-6
        named_out.append({"label": label, "ratio": rat, "strictly_below": (not is_eq)})
    return {
        "pdf_label": "Observation 4.3",
        "bound": bound,
        "ravi_triples": checked,
        "max_grid_ratio": max_rat,
        "named": named_out,
        "ok": True,
    }


def main():
    payload = {
        "version": "v3",
        "date": "2026-12-29",
        "thm_3_1_and_cor_3_2": check_thm_3_1_and_cor_3_2(),
        "thm_3_3": check_thm_3_3(),
        "thm_3_4": check_thm_3_4(),
        "prop_3_6": check_prop_3_6(),
        "thm_3_7": check_thm_3_7(),
        "thm_4_1": check_thm_4_1(),
        "obs_4_3": check_obs_4_3(),
    }
    payload["overall_ok"] = all(payload[k]["ok"] for k in payload if isinstance(payload[k], dict))
    raw = (json.dumps(payload, indent=2) + "\n").encode("utf-8")
    out_path = OUT_DIR / "barrier_notes_verify_receipt.json"
    out_path.write_bytes(raw)
    print(
        f"WROTE {out_path} bytes={len(raw)} "
        f"sha256={hashlib.sha256(raw).hexdigest()} overall_ok={payload['overall_ok']}"
    )


if __name__ == "__main__":
    main()
