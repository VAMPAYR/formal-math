# Exact Positive Semidefinite Ranks, Real-Complex Separations, and Projective Cone Lifting for Shifted Hamming Slack Matrices

- **Author:** Albaraa Mesawi (`albaraa010@gmail.com`)
- **ORCID:** [0009-0007-6371-9724](https://orcid.org/0009-0007-6371-9724)
- **MSC 2020:** Primary `15A23`, `90C22`; Secondary `52B12`, `05C50`, `90C57`
- **Manuscript:** [`shifted_hamming_psd_cones.pdf`](shifted_hamming_psd_cones.pdf) (26 pages, 3 tables, 18 references)

## Contents

- [`shifted_hamming_psd_cones.pdf`](shifted_hamming_psd_cones.pdf): Compiled `amsart` manuscript (26 pages).
- [`verification/`](verification/):
  - [`verify_all.py`](verification/verify_all.py) and [`verify_all_receipt.json`](verification/verify_all_receipt.json): Exact-arithmetic Python verifier (`Fraction`, cyclotomic arithmetic, SymPy, NumPy, and SciPy) checking all Helmert real and cyclotomic complex PSD factorizations, one-half $M_k|_E$ lifts, rank-1 forcing and algebraic rigidity identities, primal witnesses $U_{11}$ and $K_7$, and exact integer Farkas dual bounds on $K_9^*$ and all 11 symbolic chambers of $W_8(t < 0)$.
  - [`certificates.json`](verification/certificates.json): Serialized exact integer Farkas dual certificates and primal witnesses verified by `verify_all.py` (regenerated from scratch under `--full`).
  - [`milp_bounds.py`](verification/milp_bounds.py) and [`milp_bounds_receipt.json`](verification/milp_bounds_receipt.json): Reproduces the two floating-point HiGHS mixed-integer linear programming bounds of Theorem 5.3 ($\sum x \le 10$ on $W_8(0)$ and $\sum x \le 9$ on $W_8(t < 0)$).
- [`lean/`](lean/): Self-contained Lean 4 (`leanprover/lean4:v4.28.0`, Mathlib `v4.28.0`) formalization with **50 verified declarations across 4 modules** (`Helmert.lean`, `RigidityCore.lean`, `HigherClosures.lean`, `ConeDuality.lean`) plus `Audit.lean` in [`lean/axioms_receipt.txt`](lean/axioms_receipt.txt), no `sorry`, `admit`, or `native_decide`, and dependencies restricted to subsets of the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`lean/README.md`](lean/README.md) for the complete declaration map and verification boundary.

## Running Verification

### Lean 4 Formalization and Axiom Audit

From `shifted-hamming-psd/lean/`:

```bash
cd lean
lake exe cache get
lake build ShiftedHamming
lake env lean ShiftedHamming/Audit.lean
```

### Python Verification Scripts

From `shifted-hamming-psd/verification/` (requires `numpy`, `scipy`, and `sympy`; default `--fast` mode runs in under a minute):

```bash
cd verification
python -B -W error verify_all.py
```

To regenerate every Relint-Exact and Rank-1 $\{0, 1/2\}$-CG cut pool and dual certificate from scratch (approximately 4 to 5 minutes):

```bash
cd verification
python -B -W error verify_all.py --full
```

To rerun the two MILP bounds of Theorem 5.3 (approximately 8 minutes):

```bash
cd verification
python -B milp_bounds.py
```

## Licensing

- Code and Lean 4 formalization files are licensed under the MIT License ([`../LICENSE`](../LICENSE)).
- The PDF document ([`shifted_hamming_psd_cones.pdf`](shifted_hamming_psd_cones.pdf)) is licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
