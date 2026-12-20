# Lean 4 Formalization: Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

This directory contains a Lean 4 formalization of the five main results and supporting lemmas in *Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors* (`flattening_barriers.tex`).

## Toolchain and Dependencies

- Lean toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`)
- Library dependency: `mathlib` pinned at `v4.28.0` (`lakefile.toml`, `lake-manifest.json`)

## Building and Checking Axioms

Run the build and axiom audit from inside the `lean/` directory:

```bash
lake build FlatteningBarriers
lake env lean FlatteningBarriers/Audit.lean
```

Every theorem in `FlatteningBarriers/Audit.lean` compiles with zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` calls. The recorded `#print axioms` output in `axioms_receipt.txt` uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

1. `FlatteningBarriers/AlgebraicCore.lean`: proves the linear-programming master identity (`Q0_master_identity`), dual ceiling (`lp_dual_lambda_bound`), primal witness (`lp_primal_witness`), specialization `harmonic_qnn`, odd-dimension Koszul potency identity (`koszul_potency_odd`), Sylvester odd-semigroup closure (`sylvester_semigroup_odd`), single-factor and three-factor border-substitution bounds (`cor13_single_factor`, `cor13_three_factor_ceil`, `cor13_three_factor_real`), and the rectangular polynomial inequalities (`prop12_final_ineq`).
2. `FlatteningBarriers/BorderSubAndProp12.lean`: defines `Tensor3`, border rank, $A$-conciseness, and Koszul flattenings; proves rank lower semicontinuity, the Koszul border-rank bound (`koszul_borderRank_bound`), Lemma 2.2 (`lemma_border_substitution`), and the core reduction for Proposition 1.2 (`prop12_explicit_rectangular`).
3. `FlatteningBarriers/Theorem11.lean`: proves Lemma 3.1 (`lemma_balancing`), Haar unitary 1-design and 2-design spherical moments (`spherical_design_moments`), the rectangular upper bound (`theorem11_upper_bound`), flat-regime attainment (`theorem11_flat_tight`), and semigroup assembly (`theorem11_odd_sharp`).
4. `FlatteningBarriers/LovitzLemmas.lean`: provides self-contained Lean proofs of the three external Lovitz results used in Theorem 1.1(2) and Proposition 1.2 (arXiv:2610.08504v1, Lemma 3.1 `lovitz_lemma31`, Lemma 3.3 `lovitz_lemma33`, Lemmas 5.3 and 5.4 `lovitz_lemma53` and `lovitz_lemma54`, and Theorem 5.2 `lovitz_theorem52`).
5. `FlatteningBarriers/Theorem14.lean`: defines general Kronecker--Koszul diagrams (`KKData`), proves Lemma 5.1 (`KKData.lemma_mincut`), the ratio bound (`KKData.theorem14_ratio`), and the border-rank ceiling (`KKData.theorem14_border_rank`).
6. `FlatteningBarriers/Theorem15.lean`: proves Schur's lemma factorization (`equivariant_tensor_factor`) and auxiliary Specht multiplicity cancellation (`theorem15_specht_cancellation`, `theorem15_from_schur`).
7. `FlatteningBarriers/SpechtAndIsotypic.lean`: develops Maschke's theorem, character orthogonality, Young symmetrizers, Specht modules of $S_n$ (irreducibility, pairwise non-isomorphism, completeness, and inverse-character invariance), central idempotents, canonical isotypic decomposition (`isotypic_decomp`), single-mode factorization (`single_mode_isotypic_factor`), and the end-to-end factorization across all 64 bipartitions (`theorem15_end_to_end`).
8. `FlatteningBarriers/MainTheorems.lean`: defines `optimalPotency` ($\Pi(n_A, n_B, n_C)$), proves `linearFlattening_borderRank_bound`, and exports unconditional top-level wrappers (`theorem_1_1_part1`, `theorem_1_1_part2`, `proposition_1_2`, `corollary_1_3_part1`, `corollary_1_3_part1_cert`, `corollary_1_3_part2`, `theorem_1_4`, `theorem_1_5`) with zero external theorem hypotheses.
9. `FlatteningBarriers/HigherJetDuality.lean`: proves all Version 2 analytical results in Subsection 3.1 directly from Mathlib and the untouched Version 1 modules (`LovitzLemmas` and `MainTheorems`): `jetTensor_eq_lovitzS`, `theorem_3_3_part1`, `theorem_3_3_part2_subspace`, `theorem_3_3_part2_flag`, `theorem_3_3_part3_leibniz`, `theorem_3_3_part3_factor`, `theorem_3_3_part3_shift`, `theorem_3_3_part3_det_shift`, `theorem_3_3_part3_ker_shift`, `theorem_3_3_part4` (algebraic Cauchy-residue cokernel representation), `theorem_3_4_one_jet_duality` (complementary $1$-jet duality), `lovitzSq1_inj`, `lovitzSq1_rank`, `corollary_3_5_part1_brk`, `koszul_three_gen_semigroup_full_rank`, `theorem_1_1_part2_v2`, `semigroup3_iff_intervals`, `corollary_3_5_part2`, `corollary_3_5_small_odd`, `corollary_3_5_part3`, `corollary_3_5_q13_reduction`, `koszul_invertible_implies_concise`, `semigroup_q9_ge_9`, `semigroup_q11_ge_11`, and the conditional structural wrapper `proposition_3_6_from_certs` (taking only the three finite integer matrix-rank inequalities for $(9, 13)$, $(11, 15)$, and $(11, 16)$).
10. `FlatteningBarriers/Audit.lean`: runs `#print axioms` across all 73 exported theorems and lemmas (48 from Version 1 and 25 from Version 2); output is stored in `axioms_receipt.txt`.

## Formalization Scope

All five main results in `FlatteningBarriers/MainTheorems.lean` (Theorem 1.1(1) and 1.1(2), Proposition 1.2, Corollary 1.3(1) and 1.3(2), Theorem 1.4, and Theorem 1.5) and all analytical results in Version 2 Subsection 3.1 (`FlatteningBarriers/HigherJetDuality.lean`: Theorems 3.3 and 3.4, Corollary 3.5 including unconditional closure of $q \in \{3, 5, 7\}$, the upgraded Theorem 1.1(2) three-generator semigroup theorem, and the structural wrappers for Proposition 3.6) are proved unconditionally from Mathlib and the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external literature hypotheses. The following items from the manuscript remain outside the Lean kernel:

- The three finite integer matrix-rank certificates in Proposition 3.6 for $(q, n) \in \{(9, 13), (11, 15), (11, 16)\}$ (`13 * choose 9 4`, `15 * choose 11 5`, and `16 * choose 11 5` square matrices over $\mathbb{Z}$), which appear as explicit hypotheses to `proposition_3_6_from_certs` and are verified independently by exact modular Gaussian elimination across four primes and two shifted node sets in `../verification/verify_v2_hermite.py` and `../verification/exact_koszul_rank.rs`.
- The cited background implication of Dolezalek and Michalek (Corollary 3.5) stating that inequality (1.7) implies $\underline{R}(T) > r$, invoked in the setup preceding Theorem 1.4.
- A formal Turing-machine bit-runtime wrapper for printing the explicit tensor $T_{q,n}$ in Proposition 1.2; `proposition_1_2` verifies the closed-form entries and the exact exponent bound $\alpha(j + u + v) \le e^2(m_B e + 2e)$ with $m_B e < \frac{3}{2} n^{3/4}$.
- Remark 3.2(1) pencil diagonalization, Remark 3.7 diagnostic boundary drops, Example 6.2, and Table 2. Those finite computations are verified independently in `verify_flattening_barriers.py` and `../verification/verify_v2_hermite.py`.
