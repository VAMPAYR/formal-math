# QuadraticRigidity: Standalone Pure Core Lean 4 Formalization

Self-contained Lean 4 formalization accompanying *Quadratic Rigidity over $\mathbb{F}_2$ and the Multiplicative Complexity of $2 \times 2$ Binary Matrix Multiplication* (Albaraa Mesawi, 2026).

## Trusted Computing Base

- **Toolchain:** `leanprover/lean4:v4.28.0` (see `lean-toolchain`).
- **Dependencies:** Core `Init` only; zero Mathlib dependency, zero external libraries.
- **Axiom Boundary:** Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom `axiom` declarations, and zero SAT/LRAT oracle calls. Every audited theorem in `QuadraticRigidity/Audit.lean` (103 theorems; 10 zero-axiom constructive proofs, 93 using only Lean's standard core axioms `propext`, `Classical.choice`, `Quot.sound`) is recorded in `axioms_receipt.txt`.

## Module Map

| Module | Lines | Theorems | Scope |
|---|---:|---:|---|
| `QuadraticRigidity/Prelims.lean` | 870 | 49 | Fixed-length bitstrings, constructive finite pigeonhole, finite XOR sums, $\mathbb{F}_2$ matrix rank factorizations, left-inverse kernel lemma |
| `QuadraticRigidity/BoolCircuit.lean` | 1,532 | 42 | Unrestricted arbitrary-depth XOR-AND-1 circuit model (`BoolCircuit`, `HasMC`), affine invariance, first-gate 2-flat elimination (`mc_first_gate_hyperplane_elim`), nonlinear variable elimination (`mc_nonlinear_var_elim`) |
| `QuadraticRigidity/DicksonAndQuad.lean` | 3,184 | 68 | Universal all-$n$ affine Dickson normal form (`dickson_normal_form_universal`) and pure-linear counterexample, all-$n$ quadratic product rigidity (`universal_quad_product_rigidity`), all-$n,m$ quadratic rigidity (`universal_m_gate_quadratic_rigidity_in_span`), dual-blocker refutation (`mc_gt_of_dual_blocks_altMat_rank2`) |
| `QuadraticRigidity/MM2x2CertData.lean` | 2,110 | 0 | Kernel-checked binary-tree certificate tables (255 orbit mappings, 626 $L_2$ Pfaffian rigidity certificates, 63 $L_3$ minors certificates) |
| `QuadraticRigidity/MM2x2LowerBound.lean` | 3,322 | 139 | Pfaffian rank-4 criterion (`alt4_pfaffian_rank_ge_4`), reflection verifiers, order-432 $\mathrm{Aut}(\mathrm{MM}_{2\times 2})$ reduction, exact arbitrary-depth bounds `mm2x2_mc_eq_7`, `minors_2x3_mc_eq_5`, `mul3_mc_eq_6`, `gf4_mc_eq_3` |
| `QuadraticRigidity/CubicWitnesses.lean` | 378 | 15 | Finite witnesses for $S_6$ circulant (depth-2 and depth-3 4-AND, formal integer divergence), $\operatorname{Tr}_{\mathbb{F}_{64}/\mathbb{F}_2}(x^{13})$ (4-AND $Q \cdot Q$, formal degree-4 term, $\mathrm{AI} \ge 3$ annihilator-free certificates), 5-AND $\mathrm{minors}_{2\times 3}$, 8-AND $\det_3$, 11-AND $f_{3,1}$ |
| `QuadraticRigidity/CubicRigidity.lean` | 4,446 | 184 | Boolean Leibniz rule, 4th-derivative exterior wedge identity (`quad_mul_fourth_deriv_eq_wedge4`), symplectic rank $\ge 6$ and rank $4$ wedge kernels, `universal_rank6_cubic_product_collapse`, `universal_mc3_cubic_divisibility`, `mc_ge_cd3_add_two`, native proofs `tr6_x13_mc_eq_4`, `s6_circulant_mc_eq_4`, `tr7_x7_mc_ge_5`, and exact symplectic count `dickson_symplectic_f2_count` |
| `QuadraticRigidity/Audit.lean` | 211 | 0 | `#check` and `#print axioms` audit across 103 exported theorems |

Total core library (excluding `Audit.lean` and root importer): 15,842 lines and 497 machine-checked theorems.

## Build and Verification

Run from this `lean/` directory:

```bash
lake build QuadraticRigidity
lake env lean QuadraticRigidity/Audit.lean
```

## Formalization Scope Boundary

- **Machine-checked in Lean 4:** All universal arbitrary-depth circuit, Dickson normal form, quadratic rigidity, Pfaffian reflection, cubic exterior-wedge rigidity, and symplectic counting theorems, together with exact bounds for $\mathrm{MM}_{2\times 2}$ ($=7$), $\mathrm{minors}_{2\times 3}$ ($=5$), $\mathrm{Mul}_3$ ($=6$), $\mathbb{F}_4$ ($=3$), $\operatorname{Tr}_{\mathbb{F}_{64}/\mathbb{F}_2}(x^{13})$ ($=4$, $\mathrm{AI}=3$), $S_6$ circulant ($=4$), and $\operatorname{Tr}_{\mathbb{F}_{128}/\mathbb{F}_2}(x^7)$ ($\ge 5$).
- **Verified in the companion Python verifier (`../verify_quadratic_rigidity.py`):** Extended $(m+1)$-gate rigidity bounds for $\mathbb{F}_8$ ($=6$), $\mathbb{F}_{16}$ ($\ge 8$), $\mathrm{MM}_{2\times 3}$ ($\ge 9$), $S_5 \oplus S_5'$ ($=6$), and the algebraic reduction for $f_{3,1}$ ($\ge 2 + \mathrm{MC}_{\mathrm{arb}}(S_8) \ge 7$), plus independent cross-checks of all Lean-certified targets.
