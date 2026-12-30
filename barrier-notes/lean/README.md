# Lean 4 Formalization: Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank

This directory contains a standalone Lean 4 formalization of the main theorems, structural lemmas, and geometric characterizations in *Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank* (`barrier_notes.tex`).

## Toolchain and Dependencies

- Lean toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`)
- Library dependency: `mathlib` pinned at `v4.28.0` (`lakefile.toml`, `lake-manifest.json`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Building and Checking Axioms

Run the build and axiom audit from inside the `lean/` directory:

```bash
lake build BarrierNotes
lake env lean BarrierNotes/Audit.lean
```

Every theorem in `BarrierNotes/Audit.lean` compiles with zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` calls. The recorded `#print axioms` output in `axioms_receipt.txt` uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

1. `BarrierNotes/ShiftedMatrix.lean`: defines Boolean functions, separation sets $A = f^{-1}(1)$ and $B = f^{-1}(0)$, Hamming strata $Q_k(f)$, shifted separation matrices $M^\varepsilon = M(f) - \varepsilon J$, nonnegative rank $\mathrm{rk}_+$, fractional nonnegative rank $\mathrm{rk}_+^{\mathrm{frac}}$, the rank-one box, the Rothvoß ratio $\mathrm{RR}(W; M)$, stratum masses $\mu_k$, $\ell_1$/$\ell_\infty$ norms, and the heavy-on-$Q_1$ ratios $\tau_{\mathrm{mass}}$, $\tau_k$, $\tau_\infty$, and $\tau_{\mathrm{edge}}$. Proves `nonconstant_Q1_nonempty`, `shiftedMat_nonneg_iff`, `isNonnegRankOne_iff_rank_le_one`, `sepMat_eq_sum_Lia`, `sepMat_rkp_le`, `shifted1_rkp_le_min`, `shifted1_rkp_le_pow`, `rkpFrac_le_rkp`, and weak duality `rr_le_rkpFrac`.
2. `BarrierNotes/AdaptiveAndPeeling.lean`: proves Theorem 3.1 (`rkpFrac_shiftedMat_le`, `theorem_3_1_adaptive_frac`, `theorem_3_1_eps_small`), defines set-multilinear tensors, tensor nonnegative rank $\mathrm{rk}_+^\otimes$, fractional tensor nonnegative rank $\mathrm{rk}_+^{\otimes,\mathrm{frac}}$, and tautological DNFs, proves Corollary 3.2 (`isNonnegRankOneTensor_iff_prod`, `rkpt_le_two_pow`, `corollary_3_2_amc_frac`), and proves Theorem 3.3 (`theorem_3_3_peeling_ceiling`, `theorem_3_3_scale_invariant`).
3. `BarrierNotes/PerturbationAndEps1.lean`: proves Theorem 3.4 across all three parts (`theorem_3_4_part1_unbounded`, `tauMassStar_le`, `theorem_3_4_part2_thresholds_and_deficit`, `theorem_3_4_part3_rplus2_identity`, `theorem_3_4_part3_l1_scaling`, `theorem_3_4_part3_linf_scaling`) and Proposition 3.6 across both parts (`proposition_3_6_part1_eps1_witness`, `proposition_3_6_part2_fooling_set`).
4. `BarrierNotes/SliceRectangle.lean`: constructs the triangle-inequality slice rectangles $R_{z,m}$, proves support distance lower bounds and $Q_1$-freeness (`sliceRect_isNonnegRankOne`, `sliceRect_support_dist_ge`, `sliceRect_Q1_free`, `sliceRect_scaled_mem_box`), proves the hypercube averaging identity `sliceRect_avg_z`, proves exact combinatorial ratios (`p2_ratio_le_one`, `p3_ratio_le_21_over_16`, `ps_ratio_le_k_over_s`), and proves Theorem 3.7 (`slice_averaging_ineq`, `theorem_3_7_direct_cap`, `theorem_3_7_peeled_cap`).
5. `BarrierNotes/IteratedKoszul.lean`: proves matrix-rank factorization and Kronecker/reindexing lemmas (`exists_mul_eq_of_rank`, `rank_kronecker_one_le`, `rank_submatrix_equiv_eq`), formalizes exact exterior-product Koszul flattenings via `ExtBasis` and `wedgeCoeff`, proves Theorem 4.1(1) (`theorem_4_1_part1_crossing`), constructs multi-factor `TensorState`, `KoszulStep`, and `NestedKoszulFrom`, proves the single-step propagation bound (`KoszulStep.step_rank_bound`), proves Theorem 4.1(2) and the border-rank ceiling (`theorem_4_1_part2_ceiling`, `chromatic_ge_pow_general`, `theorem_4_1_border_rank_cap`), and proves the asymptotic corollaries (`theorem_4_1_cor_t1_lt_3n`, `theorem_4_1_cor_general_lt_3n`, `theorem_4_1_cor_general_lt_6n_minus_4`).
6. `BarrierNotes/EquilateralSOS.lean`: proves the Ravi-variable sum-of-squares polynomial identity and equality characterization (`ravi_sos_identity`, `ravi_sos_nonneg_iff`), proves both cases of the Fermat-Torricelli inequality in an arbitrary real inner product space `E` (`fermat_le_two_over_sqrt3_case1`, `fermat_le_two_over_sqrt3_case2`), proves the unconditional geometric characterization of Observation 4.3 (`observation_4_3_equilateral_iff`), and proves the conditional $3$-site Euclidean spectral bound wrapper (`observation_4_3_spectral_cap`).
7. `BarrierNotes/Audit.lean`: runs `#print axioms` across all 55 exported theorems and lemmas; output is stored verbatim in `axioms_receipt.txt`.

## Formalization Scope

All Part I barrier theorems (Theorem 3.1, Corollary 3.2, Theorem 3.3, Theorem 3.4, Proposition 3.6, and Theorem 3.7), the crossing lemma, single-step propagation, $t$-nested ceiling, chromatic-polynomial bound, and asymptotic corollaries of Theorem 4.1, and the complete Ravi sum-of-squares equilateral maximality theorem of Observation 4.3 are proved unconditionally from Mathlib and the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The following external premises from the literature appear as explicit theorem hypotheses rather than axioms so that this formalization remains completely standalone:

- Equation (4.1) from the companion paper (*Barriers for Linear and Kronecker-Koszul Flattenings of $3$-Tensors*, Theorem 1.4, formalized independently as `FlatteningBarriers.KKData.theorem14_ratio`), passed as the explicit base-step hypothesis `hbase` to `theorem_4_1_part2_ceiling` and `theorem_4_1_border_rank_cap`.
- The cited external certification implication of Dolezalek and Michalek (Theorem 3.3 and Corollary 3.5) linking inequality (4.2) to $\underline{\mathrm{R}}(T) > r$, invoked in the setup preceding Theorem 4.1.
- The external $3$-site Euclidean spectral-price capacity inequality $H(T; S) \le F(S)\log_2 N$ (from `OpenAI2026Euclid` Theorem 1.1 and Liu Lemma 2.1), passed as the explicit hypothesis `hprice` to `observation_4_3_spectral_cap`, along with the cited external comparisons in Remark 3.8 and Remark 4.4.
