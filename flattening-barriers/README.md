# Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

- **Author:** Albaraa Mesawi (`albaraa010@gmail.com`)
- **ORCID:** [0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)
- **MSC 2020:** Primary `15A69`, `14N07`; Secondary `68Q17`, `20C30`, `05E10`
- **Manuscript:** [`flattening_barriers.pdf`](flattening_barriers.pdf) (21 pages, 3 figures, 2 tables)

## Contents

- [`flattening_barriers.pdf`](flattening_barriers.pdf): Compiled manuscript (21 pages).
- [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf): Supplementary companion note, *Unsuccessful Approaches and Exploratory Notes on Tensor Flattening Barriers* (4 pages), recording the unsuccessful proof strategies, deceptive heuristics, and exploratory Schur-functor calculations referenced in the main paper.
- [`verify_flattening_barriers.py`](verify_flattening_barriers.py): Deterministic symbolic, rational, modular, and numerical checks supporting all tables and finite-$n$ examples.
- [`lean/`](lean/): Self-contained Lean 4 (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`) formalization proving all five main results (Theorem 1.1, Proposition 1.2, Corollary 1.3, Theorem 1.4, and Theorem 1.5) unconditionally from Mathlib with zero external theorem hypotheses, zero `sorry`, and 48 audited declarations in [`lean/axioms_receipt.txt`](lean/axioms_receipt.txt). The five original modules from commit `154ff4c` remain intact; the updated formalization adds self-contained proofs of Lovitz's lemmas (`LovitzLemmas.lean`), symmetric-group Specht modules and isotypic factorization (`SpechtAndIsotypic.lean`), and top-level wrappers (`MainTheorems.lean`). Section 1.3 of the archived `flattening_barriers.pdf` (v1) reflects the earlier five-module commit prior to discharging those hypotheses. See [`lean/README.md`](lean/README.md) for the remaining non-theorem items checked in Python.

## Running Verification

### Lean 4 Formalization and Axiom Audit

From `flattening-barriers/lean/`:

```bash
cd lean
lake exe cache get
lake build FlatteningBarriers
lake env lean FlatteningBarriers/Audit.lean
```

### Python Verification Script

From `flattening-barriers/` (`sympy` and `numpy` required by default; pass `--allow-no-sympy` to skip SymPy checks):

```bash
python verify_flattening_barriers.py
```

## Licensing

- Code and Lean 4 formalization files are licensed under the MIT License ([`../LICENSE`](../LICENSE)).
- The PDF documents ([`flattening_barriers.pdf`](flattening_barriers.pdf) and [`failed_attempts_companion.pdf`](failed_attempts_companion.pdf)) are licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
