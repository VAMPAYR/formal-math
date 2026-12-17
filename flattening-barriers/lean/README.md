# Lean 4 Formalization: Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

This directory contains a Lean 4 formalization of the main theorems and supporting lemmas in *Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors* (`flattening_barriers.tex`).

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

1. `FlatteningBarriers/AlgebraicCore.lean`: proves the linear-programming master identity (`Q0_master_identity`), dual ceiling (`lp_dual_lambda_bound`), primal witness (`lp_primal_witness`), Sylvester odd-semigroup closure (`sylvester_semigroup_odd`), single-factor and three-factor border-substitution bounds (`cor13_single_factor`, `cor13_three_factor_ceil`), and the rectangular polynomial inequalities (`prop12_final_ineq`).
2. `FlatteningBarriers/BorderSubAndProp12.lean`: defines `Tensor3`, border rank, $A$-conciseness, and Koszul flattenings; proves rank lower semicontinuity, the Koszul border-rank bound (`koszul_borderRank_bound`), Lemma 2.2 (`lemma_border_substitution`), and Proposition 1.2 (`prop12_explicit_rectangular`).
3. `FlatteningBarriers/Theorem11.lean`: proves Lemma 3.1 (`lemma_balancing`), Haar unitary 1-design and 2-design spherical moments (`spherical_design_moments`), the rectangular upper bound Theorem 1.1(1) (`theorem11_upper_bound`), flat-regime attainment (`theorem11_flat_tight`), and odd-$q$ sharpness Theorem 1.1(2) (`theorem11_odd_sharp`).
4. `FlatteningBarriers/Theorem14.lean`: defines general Kronecker--Koszul diagrams (`KKData`), proves Lemma 5.1 (`KKData.lemma_mincut`), the ratio bound (`KKData.theorem14_ratio`), and the border-rank ceiling Theorem 1.4 (`KKData.theorem14_border_rank`).
5. `FlatteningBarriers/Theorem15.lean`: proves Schur's lemma factorization (`equivariant_tensor_factor`) and auxiliary Specht multiplicity cancellation Theorem 1.5 (`theorem15_specht_cancellation`, `theorem15_from_schur`).
6. `FlatteningBarriers/Audit.lean`: runs `#print axioms` across all 23 exported theorems and lemmas; output is stored in `axioms_receipt.txt`.

## Explicit External Hypotheses

Three theorems accept external results from the literature as explicit theorem hypotheses rather than re-proving them inside Lean:

- `prop12_explicit_rectangular` (`BorderSubAndProp12.lean`) takes Lovitz's Hermite--Vandermonde kernel-dimension bound (arXiv:2610.08504v1, Lemma 3.3) as hypothesis `hLovitz33`.
- `theorem11_odd_sharp` (`Theorem11.lean`) takes the invertibility of the Koszul flattenings of Lovitz's base tensors $U_q$ and $S_q$ (arXiv:2610.08504v1, Lemma 3.1 and Theorem 5.2) as hypotheses `hUq` and `hSq`.
- `theorem15_from_schur` (`Theorem15.lean`) takes the three equivariant isotypic projections produced by Schur--Weyl duality and skew-Specht restriction as explicit hypotheses (`eA`, `eB`, `eC` with equivariance and simplicity assumptions).
