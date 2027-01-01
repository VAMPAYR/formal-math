# formal-math

Mathematical papers, verification scripts, and machine-checked Lean 4 formalizations by Albaraa Mesawi ([ORCID: 0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)).

Each top-level paper directory is self-contained with its own manuscript PDF, verification scripts, README, and independent Lean 4 / Mathlib toolchain pin (`lean-toolchain` and `lakefile.toml`). Projects build cleanly from inside their own directory so different papers can pin different versions of Lean and Mathlib without conflicts.

## Papers and Formalizations

| Project | Summary | Verification / Toolchain |
|---|---|---|
| [`flattening-barriers/`](flattening-barriers/) | Four finite-$n$ barriers for linear, Kronecker--Koszul, and Kronecker--Young flattenings of complex $3$-tensors, explicit rectangular constructions exceeding $\Pi(q,n,n)$ for $q = \omega(n^{3/4})$, higher-jet Hermite--Vandermonde duality for $q \in \{9, 11\}$, and exact tropical Koszul and MacMahon $q$-Catalan kernel theory through $p \le 6$ ([PDF](flattening-barriers/flattening_barriers.pdf), [companion note](flattening-barriers/failed_attempts_companion.pdf), [Zenodo](https://doi.org/10.5281/zenodo.25335262)). | `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0`, 122 verified declarations ([`lean/`](flattening-barriers/lean/)), Python ([`verify_flattening_barriers.py`](flattening-barriers/verify_flattening_barriers.py)), and Rust + Python ([`verification/`](flattening-barriers/verification/)) |
| [`barrier-notes/`](barrier-notes/) | Unconditional dual-witness, peeling, perturbation, and slice-rectangle barriers for Hrubeš's shifted Boolean separation matrix $M(f) - \varepsilon J$ and unpeeled $\Sigma\Pi\Sigma\text{-}\mathrm{AMC}$, universal $t$-nested Koszul flattening ceilings for Kronecker--Koszul $3$-tensors, and a Ravi-variable sum-of-squares proof of strict equilateral maximality for $F(S)/\delta(S) \le 2/\sqrt{3}$ ([PDF](barrier-notes/barrier_notes.pdf), [Zenodo](https://doi.org/10.5281/zenodo.25800893)). | `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0`, 55 verified declarations ([`lean/`](barrier-notes/lean/)) and Python ([`verify_barrier_notes.py`](barrier-notes/verify_barrier_notes.py)) |
| [`shifted-hamming-psd/`](shifted-hamming-psd/) | Exact positive semidefinite ranks, non-dimensional real-versus-complex separations ($D_3, M_3, M_4, D_5, M_7$), all-$k$ nonnegative-versus-PSD rank gaps, and projective cone $11$-chamber $\{0, 1/2\}$-Chvátal--Gomory Farkas bounds for shifted Hamming slack matrices $M_k = M(\mathrm{HAM}_k) - J$ and $D_k$ ([PDF](shifted-hamming-psd/shifted_hamming_psd_cones.pdf)). | `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0`, 50 verified declarations ([`lean/`](shifted-hamming-psd/lean/)) and exact-arithmetic Python + certificates ([`verification/`](shifted-hamming-psd/verification/)) |
| [`quadratic-rigidity/`](quadratic-rigidity/) | Universal all-$n$ affine Dickson normal form and quadratic/cubic exterior-wedge rigidity over $\mathbb{F}_2$, SAT-free proof of $\mathrm{MC}(\mathrm{MM}_{2\times 2}) = 7$ alongside $\mathrm{MC}(\mathrm{minors}_{2\times 3}) = 5$, $\mathrm{MC}(\mathrm{Mul}_3) = 6$, and $\mathrm{MC}(\mathbb{F}_4) = 3$, and strict algebraic-immunity separation $\mathrm{MC}(\operatorname{Tr}_{\mathbb{F}_{64}/\mathbb{F}_2}(x^{13})) = 4$ at $\mathrm{AI} = 3$ ([PDF](quadratic-rigidity/quadratic_rigidity.pdf)). | `leanprover/lean4:v4.28.0` (`Init` only, no Mathlib), 497 theorems across 7 modules (`103` checked in [`lean/`](quadratic-rigidity/lean/)) and solver-free Python ([`verify_quadratic_rigidity.py`](quadratic-rigidity/verify_quadratic_rigidity.py)) |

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
