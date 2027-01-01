# Lean 4 Formalization: Shifted Hamming Positive Semidefinite Ranks and Cone Lifting

This directory contains a zero-sorry Lean 4 formalization of the core universal algebraic, spectral-rigidity, and cone-duality theorems in *Exact Positive Semidefinite Ranks, Real-Complex Separations, and Projective Cone Lifting for Shifted Hamming Slack Matrices* (`shifted_hamming_psd_cones.tex`).

## Toolchain and Dependencies

- Lean toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`)
- Library dependency: `mathlib` pinned at `v4.28.0` (`lakefile.toml`, `lake-manifest.json`)
- Package directory: `packagesDir = ".p"` in `lakefile.toml` and `lake-manifest.json` keeps nested Mathlib `.olean` cache paths below Windows path-length limits while preserving identical behavior across Linux, macOS, and Windows.

## Building and Checking Axioms

Run the build and axiom audit from inside the `lean/` directory:

```bash
lake exe cache get
lake build ShiftedHamming
lake env lean ShiftedHamming/Audit.lean
```

Every theorem in `ShiftedHamming/Audit.lean` compiles with zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` calls. The recorded `#print axioms` output in `axioms_receipt.txt` covers 50 exported declarations and uses exclusively standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

1. `ShiftedHamming/Helmert.lean`: defines the punctured hypercube `U k`, Hamming weight `weightQ`, Hamming distance `hammingDist`, `Dk_entry`, `Mk_entry`, and the rational Helmert basis `helmertH` / `helmertD` for all integers $k \ge 2$. Proves the exact telescoping Gram identity (`helmert_gram_identity`), inner-product identity (`helmert_inner_product`), Parseval identity (`helmert_parseval`), Theorem 3.1 rational PSDness and trace reconstruction for both $D_k$ (`helmert_Dk_psd_A`, `helmert_Dk_psd_B`, `helmert_Dk_trace`) and $M_k$ (`helmert_Mk_schur_nonneg`, `helmert_Mk_psd_A`, `helmert_Mk_psd_B`, `helmert_Mk_trace`), and Proposition 3.3 exact constant-trace operator `C_const_R` and one-half $M_k|_E$ extension (`onehalf_C_const_psd`, `onehalf_C_const_trace`, `onehalf_B_E_psd`, `onehalf_Mk_E_trace_non1`, `onehalf_Mk_E_trace_ones`).
2. `ShiftedHamming/RigidityCore.lean`: proves all core algebraic obstructions underlying Section 4. Proves the exact eigenstructure and invertibility of Lemma 4.1's $k \times k$ zero-column block $(k + 1 - w(a)) J_k - 2 I_k$ (`zeroColBlock_mul_ones`, `zeroColBlock_mul_zeroSum`, `zeroColBlock_injective`, `zeroColBlock_det_ne_zero`, `zeroColBlock_eq_Mk_submatrix`, `zeroCol_entry_eq_zero`), self-contained finite-dimensional Cholesky/Gram factorization over $\mathbb{R}$ and $\mathbb{C}$ (`posSemidef_R_exists_gram`, `isHermPSD_C_exists_gram`), PSD zero-trace kernel forcing (`psd_trace_mul_eq_zero_imp_mul_eq_zero_R`, `psd_trace_mul_eq_zero_imp_mul_eq_zero_C`), exact real vector-space dimensions of symmetric and Hermitian matrices (`finrank_symSubspaceR`, `finrank_hermSubspaceC`), Lemma 4.1 monotonicity bounds (`rank1_forcing_dim_bound_R`, `rank1_forcing_dim_bound_C`), the Theorem 4.4 codimension-0 2-face Schur rigidity core (`d5_two_face_schur_identity`, `d5_quad_form_det`, `d5_quad_form_forces_collinear`, `d5_ratio_disjointness`, `d5_no_three_nonzero_solutions`), and the Theorem 4.5 complex shear invariance (`m6_shear_preserves_H`, `m6_shear_det_eq_one`).
3. `ShiftedHamming/HigherClosures.lean`: proves the elementary central-binomial upper bound and strict all-$k$ Sperner antichain gap for Corollary 3.4 (`central_binom_sq_bound_even`, `central_binom_sq_bound`, `sperner_strict_gt_k`), the exact finite ceilings of Lemma 4.1 rank-1 forcing in Remark 4.8 (`rank1_forcing_exact_ceiling_R`, `rank1_forcing_exact_ceiling_C`), and the general-$s$ complex 2-face Schur identity, determinant, collinearity, and 4-vector linear-dependence negative-inertia contradiction for Theorem 4.6(3) (`d_general_two_face_schur_identity`, `d_general_quad_form_det`, `d_general_quad_form_forces_collinear_C`, `d8_no_four_nonzero_complex_solutions`).
4. `ShiftedHamming/ConeDuality.lean`: proves the unconditional validity of Rank-1 3-row and general odd-row $\{0, 1/2\}$ Chvatal--Gomory cuts over $\mathbb{Z}_{\ge 0}^n$ (`cg_3row_half_sound`, `cg_odd_half_sound`) and exact arbitrary-precision integer Farkas weak duality over $\mathbb{Q}$ and $\mathbb{N}$ (`integer_farkas_weak_duality_Q`, `integer_farkas_weak_duality_Nat`, `integer_farkas_strict_ceil_lb`).
5. `ShiftedHamming/Audit.lean` and `ShiftedHamming.lean`: import the full library and run `#print axioms` on all 50 exported theorems; output is recorded verbatim in `axioms_receipt.txt`.

## Formalization Scope and Verification Boundary

All 50 declarations in `ShiftedHamming/Audit.lean` are proved unconditionally from Mathlib and the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following finite computations and manuscript arguments remain outside the Lean 4 kernel and are checked independently in exact arithmetic by `../verification/verify_all.py` and `../verification/certificates.json`:

- The cyclotomic complex factorizations of Theorem 3.2 for $k \in \{2, 3, 4, 5, 6\}$ over $\mathbb{Q}$, $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(i)$, and $\mathbb{Q}(\zeta_5)$ (plus the complex one-half extension of $M_6|_E$ in Proposition 3.3), verified symbolically and exactly over cyclotomic number fields in `verify_all.py` (`suite_1_psd_factorizations`).
- The explicit small-$k$ rank checks of Proposition 2.5 and Examples 2.3--2.4, the $(4k+2)$-term nonnegative factorization of $M_k$ ($k \le 5$) and Sperner values ($k \le 50$) in Corollary 3.4, the finite pair checks in Theorems 4.2, 4.3, and 4.6 ($15/15$ weight-$2$ pairs for $M_4$, $210/210$ weight-$2$ pairs for $M_7$), the $961$-entry affine evaluation of $D_5$ in Theorem 4.4, the $\mathrm{rk}_{\mathbb{Q}}(M_6) = 13$ check in Theorem 4.5, the $65{,}025$-entry affine evaluation of $D_8$ and $\mathrm{rk}_{\mathbb{Q}}(M_{12}) = 25$ check in Theorem 4.6, and the $\mathbb{Q}(\sqrt{5})$ icosahedral factorization of $J_6 - I_6$ in Remark 4.8, verified in exact rational/SymPy arithmetic in `verify_all.py` (`suite_2_algebraic_rigidity`) alongside full human-checked proofs in the manuscript.
- The finite polyhedral evaluations of Section 5 and Table 2: primal witnesses $U_{11}$ and $K_7$, Minkowski--Weyl extreme ray enumeration of $K_8(t)$ and $K_9^*$, the $11$-chamber parametric decomposition of $W_8(t < 0)$, and exact integer Farkas dual verification of all $226$ nonzero duals on $K_9^*$ and all $11$ symbolic chambers of $W_8(t < 0)$, verified in exact integer and rational arithmetic by `verify_all.py` (`suite_3_verify_certificates`) against `certificates.json` (and re-derived from scratch under `verify_all.py --full`).
