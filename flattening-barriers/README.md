# Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

- **Author:** Albaraa Mesawi (`albaraa010@gmail.com`)
- **ORCID:** [0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)
- **MSC 2020:** Primary `15A69`, `14N07`; Secondary `68Q17`, `20C30`, `05E10`
- **Manuscript:** [`flattening_barriers.pdf`](flattening_barriers.pdf) (version 2; 25 pages, 3 figures, 2 numbered tables, and 1 inline certificate table)

## Contents

- [`flattening_barriers.pdf`](flattening_barriers.pdf): Compiled version 2 manuscript (25 pages).
- [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf): Supplementary companion note, *Unsuccessful Approaches and Exploratory Notes on Tensor Flattening Barriers* (5 pages), recording the unsuccessful proof strategies, deceptive heuristics, higher-jet dead ends, and exploratory Schur-functor calculations referenced in the main paper.
- [`verify_flattening_barriers.py`](verify_flattening_barriers.py): Deterministic symbolic, rational, modular, and numerical checks supporting the main tables and finite-$n$ examples.
- [`verification/`](verification/): Deterministic Rust + Python modular rank verifier ([`exact_koszul_rank.rs`](verification/exact_koszul_rank.rs), [`verify_v2_hermite.py`](verification/verify_v2_hermite.py)) and saved receipt ([`v2_hermite_receipt.json`](verification/v2_hermite_receipt.json)) covering Proposition 3.6 certificates for $(9, 13)$, $(11, 15)$, and $(11, 16)$, diagnostic boundary drops, complementary $1$-jet duality checks, Vandermonde flag-filtration lower bounds, and exact Frobenius/semigroup coverage.
- [`lean/`](lean/): Self-contained Lean 4 (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`) formalization with **73 audited declarations** in [`lean/axioms_receipt.txt`](lean/axioms_receipt.txt), zero `sorry`, and exclusively standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It keeps all 48 unconditional v1 declarations proving Theorem 1.1, Proposition 1.2, Corollary 1.3, Theorem 1.4, and Theorem 1.5 (archived at commit `cacab36`), and adds 25 v2 declarations in `FlatteningBarriers/HigherJetDuality.lean` (published from commit `1f936a0`) proving Theorem 3.3, Theorem 3.4, Corollary 3.5, `theorem_1_1_part2_v2`, and the structural wrappers for Proposition 3.6. Only the three finite integer matrix-rank certificates $(9, 13)$, $(11, 15)$, and $(11, 16)$ in Proposition 3.6 remain outside Lean's kernel as explicit hypotheses to `proposition_3_6_from_certs`. See [`lean/README.md`](lean/README.md) for the complete declaration map.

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
python -B verify_flattening_barriers.py
```

For the version 2 exact modular certificates (requires `rustc` and `numpy`):

```bash
cd verification
rustc -O exact_koszul_rank.rs -o exact_koszul_rank
python -B verify_v2_hermite.py
```

## Licensing

- Code and Lean 4 formalization files are licensed under the MIT License ([`../LICENSE`](../LICENSE)).
- The PDF documents ([`flattening_barriers.pdf`](flattening_barriers.pdf) and [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf)) are licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
