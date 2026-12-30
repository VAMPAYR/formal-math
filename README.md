# formal-math

Mathematical papers, verification scripts, and machine-checked Lean 4 formalizations by Albaraa Mesawi ([ORCID: 0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)).

Each top-level paper directory is self-contained with its own manuscript PDF, verification scripts, README, and independent Lean 4 / Mathlib toolchain pin (`lean-toolchain` and `lakefile.toml`). Projects build cleanly from inside their own directory so different papers can pin different versions of Lean and Mathlib without conflicts.

## Papers and Formalizations

| Project | Summary | Verification / Toolchain |
|---|---|---|
| [`flattening-barriers/`](flattening-barriers/) | Four finite-$n$ barriers for linear, Kronecker--Koszul, and Kronecker--Young flattenings of complex $3$-tensors, explicit rectangular constructions exceeding $\Pi(q,n,n)$ for $q = \omega(n^{3/4})$, and version 2 higher-jet duality and exact modular closure for $q \in \{9, 11\}$ ([PDF](flattening-barriers/flattening_barriers.pdf), [companion note](flattening-barriers/failed_attempts_companion.pdf)). | `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0`, 73 audited declarations ([`lean/`](flattening-barriers/lean/)), Python ([`verify_flattening_barriers.py`](flattening-barriers/verify_flattening_barriers.py)), and Rust + Python ([`verification/`](flattening-barriers/verification/)) |
| [`barrier-notes/`](barrier-notes/) | Unconditional dual-witness, peeling, perturbation, and slice-rectangle barriers for Hrubeš's shifted Boolean separation matrix $M(f) - \varepsilon J$ and unpeeled $\Sigma\Pi\Sigma\text{-}\mathrm{AMC}$, universal $t$-nested Koszul flattening ceilings for Kronecker--Koszul $3$-tensors, and a Ravi-variable sum-of-squares proof of strict equilateral maximality for $F(S)/\delta(S) \le 2/\sqrt{3}$ ([PDF](barrier-notes/barrier_notes.pdf), [Zenodo](https://doi.org/10.5281/zenodo.25800894)). | `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0`, 55 audited declarations ([`lean/`](barrier-notes/lean/)) and Python ([`verify_barrier_notes.py`](barrier-notes/verify_barrier_notes.py)) |

## Repository Structure

```text
formal-math/
├── .github/workflows/verify-projects.yml   # Per-project CI (Lean 4 + Python checks)
├── .gitignore
├── LICENSE                                 # MIT license for code and Lean formalizations
├── README.md
└── <paper-slug>/
    ├── <paper>.pdf                         # Compiled manuscript PDF
    ├── README.md                           # Paper metadata, build, and citation notes
    ├── verify_<paper>.py                   # Optional verification script
    └── lean/                               # Self-contained Lake project (or at <paper-slug>/)
        ├── lean-toolchain
        ├── lakefile.toml
        ├── lake-manifest.json
        └── ...
```

## CI Verification

Pushes to `main` and pull requests trigger [`.github/workflows/verify-projects.yml`](.github/workflows/verify-projects.yml) only on the top-level paper directories whose files changed. Manual runs (`workflow_dispatch`) can verify a named folder or `"all"`.

## Licensing

- Source code, verification scripts, and Lean 4 formalizations (`*.py`, `*.lean`, `lakefile.toml`, `.github/`) are licensed under the MIT License ([`LICENSE`](LICENSE)).
- Manuscript PDFs are licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
