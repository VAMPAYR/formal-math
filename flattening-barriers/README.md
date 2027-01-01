# Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

- **Author:** Albaraa Mesawi (`albaraa010@gmail.com`)
- **ORCID:** [0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)
- **MSC 2020:** Primary `15A69`, `14N07`; Secondary `68Q17`, `20C30`, `05E10`, `05E05`, `15A15`
- **Zenodo Archive:** [10.5281/zenodo.25335262](https://doi.org/10.5281/zenodo.25335262) (all versions)
- **Manuscript:** [`flattening_barriers.pdf`](flattening_barriers.pdf) (version 4; 35 pages, 3 figures, 2 numbered tables, and 2 inline certificate tables)

## Contents

- [`flattening_barriers.pdf`](flattening_barriers.pdf): Compiled version 4 manuscript (35 pages).
- [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf): Supplementary companion note, *Unsuccessful Approaches and Exploratory Notes on Tensor Flattening Barriers* (version 4; 5 pages), recording the unsuccessful proof strategies, deceptive heuristics, higher-jet and exterior-kernel dead ends, and exploratory Schur-functor calculations referenced in the main paper.
- [`verify_flattening_barriers.py`](verify_flattening_barriers.py): Deterministic symbolic, rational, modular, and numerical checks supporting the main tables and finite-$n$ examples.
- [`verification/`](verification/):
  - Modular Hermite--Vandermonde rank verifier ([`exact_koszul_rank.rs`](verification/exact_koszul_rank.rs), [`verify_v2_hermite.py`](verification/verify_v2_hermite.py)) and verification log ([`v2_hermite_receipt.json`](verification/v2_hermite_receipt.json)) covering Proposition 3.6 certificates for $(9, 13)$, $(11, 15)$, and $(11, 16)$, boundary examples, complementary $1$-jet duality checks, Vandermonde flag-filtration lower bounds, and exact Frobenius/semigroup coverage.
  - Exact integer tropical Koszul and MacMahon $q$-Catalan verifier ([`verify_v3_catalan.py`](verification/verify_v3_catalan.py)) and verification log ([`v3_catalan_receipt.json`](verification/v3_catalan_receipt.json)) certifying primitive integer kernel vectors and nonzero Bareiss determinants establishing Theorem 3.13(1) over $\mathbb{Q}$ and $\mathbb{C}$ through $p \in \{1, 2, 3, 4, 5, 6\}$ ($C_5 = 42, C_6 = 132$) with no modular assumptions in the final certificate, certifying full $\mathbb{Q}$-span of the directed-multigraph Cauchy-residue family for $r \in \{1, 2, 3, 4\}$, and cross-checking Lemma 3.8 and Theorems 3.9 through 3.13.
- [`lean/`](lean/): Self-contained Lean 4 (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`) formalization with **122 verified declarations across 13 modules** in [`lean/axioms_receipt.txt`](lean/axioms_receipt.txt), no `sorry`, `admit`, or `native_decide`, and dependencies restricted to subsets of the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It proves unconditionally from Mathlib: Theorem 1.1, Proposition 1.2, Corollary 1.3, Theorem 1.4, Theorem 1.5, Theorem 3.3, Theorem 3.4, Corollary 3.5, Lemma 3.8, Theorem 3.9, Theorem 3.10, Theorem 3.11, Theorem 3.12 (with the classical two-sided multiplicative Hardy--Ramanujan asymptotic passed as an explicit hypothesis to the final asymptotic corollary), Theorem 3.13(2)--(4) (universal multigraph membership), Lean kernel verification of Theorem 3.13(1) for $p \in \{1, 2, 3, 4\}$, and the exact integer lifting theorems for Proposition 3.6 and Theorem 3.13(1). Only the three finite matrix-rank certificates $(9, 13)$, $(11, 15)$, and $(11, 16)$ in Proposition 3.6, the exact integer kernel and Bareiss certificates at $p \in \{5, 6\}$ and finite multigraph full-span checks for $r \in \{1, 2, 3, 4\}$ in Theorem 3.13, and the two-sided multiplicative Hardy--Ramanujan asymptotic remain outside the Lean kernel, backed by [`verification/`](verification/). See [`lean/README.md`](lean/README.md) for the complete declaration map.

## Running Verification

### Lean 4 Formalization and Axiom Audit

From `flattening-barriers/lean/`:

```bash
cd lean
lake exe cache get
lake build FlatteningBarriers
lake env lean FlatteningBarriers/Audit.lean
```

### Python and Rust Verification Scripts

From `flattening-barriers/` (`sympy` and `numpy` required by default; pass `--allow-no-sympy` to skip SymPy checks):

```bash
python -B -W error verify_flattening_barriers.py
```

For the exact modular $3$-jet certificates (requires `rustc` and `numpy`):

```bash
cd verification
rustc -O exact_koszul_rank.rs -o exact_koszul_rank
python -B -W error verify_v2_hermite.py
```

For the exact integer tropical Koszul and MacMahon $q$-Catalan certificates (pure Python standard library):

```bash
cd verification
python -B -W error verify_v3_catalan.py
```

## Licensing

- Code and Lean 4 formalization files are licensed under the MIT License ([`../LICENSE`](../LICENSE)).
- The PDF documents ([`flattening_barriers.pdf`](flattening_barriers.pdf) and [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf)) are licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
