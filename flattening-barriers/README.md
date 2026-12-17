# Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors

- **Author:** Albaraa Mesawi (`albaraa010@gmail.com`)
- **ORCID:** [0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)
- **MSC 2020:** Primary `15A69`, `14N07`; Secondary `68Q17`, `20C30`, `05E10`
- **Manuscript:** [`flattening_barriers.pdf`](flattening_barriers.pdf) (21 pages, 3 figures, 2 tables)

## Contents

- [`flattening_barriers.pdf`](flattening_barriers.pdf): Compiled manuscript.
- [`verify_flattening_barriers.py`](verify_flattening_barriers.py): Deterministic symbolic, rational, modular, and numerical checks supporting all tables and finite-$n$ examples.
- [`lean/`](lean/): Self-contained Lean 4 (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`) formalization covering Lemma 2.2, Lemma 3.1, Proposition 1.2, Corollary 1.3, Theorem 1.1, Theorem 1.4, and Theorem 1.5, plus [`lean/axioms_receipt.txt`](lean/axioms_receipt.txt). See [`lean/README.md`](lean/README.md) for the exact scope of the three external theorem hypotheses.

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
- The manuscript [`flattening_barriers.pdf`](flattening_barriers.pdf) is licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
