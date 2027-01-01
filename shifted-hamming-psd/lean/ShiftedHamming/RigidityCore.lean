import ShiftedHamming.Helmert
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Algebraic Rigidity Cores for Lemma 4.1, Theorem 4.4 (`D_5`), and Theorem 4.5 (`M_6`)

This module proves, with zero `sorry` and zero custom axioms, the core reusable
algebraic theorems underpinning Section 4 of the manuscript:

1. **Lemma 4.1 zero-column block (`zeroColBlock_mul_ones`, `zeroColBlock_mul_zeroSum`,
   `zeroColBlock_injective`, `zeroColBlock_det_ne_zero`, `zeroColBlock_eq_Mk_submatrix`):**
   The `k × k` zero-column block `(k + 1 - w(a)) J_k - 2 I_k` has eigenvalues `-2`
   (on the `(k - 1)`-dimensional zero-sum hyperplane) and `k (k + 1 - w(a)) - 2 ≥ 2`
   (on the all-ones vector), establishing exact invertibility and rank `k` for all `k ≥ 2`.
2. **Lemma 4.1 PSD kernel-dimension forcing (`posSemidef_R_exists_gram`,
   `isHermPSD_C_exists_gram`, `psd_trace_mul_eq_zero_imp_mul_eq_zero_R`,
   `psd_trace_mul_eq_zero_imp_mul_eq_zero_C`, `finrank_symSubspaceR`,
   `finrank_hermSubspaceC`, `rank1_forcing_dim_bound_R`, `rank1_forcing_dim_bound_C`):**
   For PSD matrices `A, B ⪰ 0`, `Tr(A B) = 0` forces `A B = 0`, placing every
   zero-column factor `B` inside the symmetric/Hermitian space of `ker(A)` of real
   dimension `C(r - rk(A) + 1, 2)` (over `ℝ`) or `(r - rk(A))^2` (over `ℂ`).
3. **Theorem 4.4 (`D_5` codimension-0 2-face Schur rigidity):**
   - `d5_two_face_schur_identity`: exact 2-face algebraic reduction to
     `x_i x_i^T + x_j x_j^T - 3 (x_i x_j^T + x_j x_i^T) = 0`;
   - `d5_quad_form_det`: `det !![1, -3; -3, 1] = -8 ≠ 0`;
   - `d5_quad_form_forces_collinear`: non-invertibility of `[x_i, x_j]`;
   - `d5_ratio_disjointness`: exact disjointness of `R = {3 - 2√2, 3 + 2√2}` from
     `{1, 17 - 12√2, 17 + 12√2}`;
   - `d5_no_three_nonzero_solutions`: unconditional impossibility of three nonzero
     vectors `x_3, x_4, x_5 ∈ ℝ^2` solving the 2-face quadratic relation on all three pairs.
4. **Theorem 4.5 (`M_6` complex double-hyperplane shear invariance):**
   `m6_shear_preserves_H` and `m6_shear_det_eq_one` proving `P H P^* = H` and `det P = 1`.
-/

open scoped BigOperators Matrix
open Finset Matrix

namespace ShiftedHamming

/-! ## Section 1: Lemma 4.1 Zero-Column Block Eigenvalues and Invertibility -/

/-- The `k × k` symmetric matrix `(k + 1 - w) J_k - 2 I_k`. -/
def zeroColBlock (k : ℕ) (w : ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => ((k : ℚ) + 1 - w) - if i = j then 2 else 0

/-- Eigenvalue `k(k + 1 - w) - 2` on the all-ones vector `1_k`. -/
theorem zeroColBlock_mul_ones (k : ℕ) (w : ℚ) :
    (zeroColBlock k w).mulVec (fun _ => 1) =
      (((k : ℚ) * ((k : ℚ) + 1 - w) - 2) : ℚ) • (fun _ : Fin k => (1 : ℚ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, zeroColBlock, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Eigenvalue `-2` on every vector `v` in the zero-sum hyperplane `{v : ∑ v_j = 0}`. -/
theorem zeroColBlock_mul_zeroSum (k : ℕ) (w : ℚ) (v : Fin k → ℚ)
    (hv : ∑ j : Fin k, v j = 0) :
    (zeroColBlock k w).mulVec v = (-2 : ℚ) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, zeroColBlock, Pi.smul_apply, smul_eq_mul]
  have hexp :
      ∑ j : Fin k, (((k : ℚ) + 1 - w) - if i = j then 2 else 0) * v j =
      ((k : ℚ) + 1 - w) * (∑ j : Fin k, v j) - ∑ j : Fin k, (if i = j then 2 * v j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  rw [hexp, hv, mul_zero, zero_sub, Finset.sum_ite_eq]
  simp

/-- Unconditional positivity of the top eigenvalue `k(k + 1 - w) - 2 ≥ 2` for `k ≥ 2`, `w ≤ k - 1`. -/
lemma zeroColBlock_top_eig_ge_two {k : ℕ} (hk : 2 ≤ k) {w : ℚ} (hw : w ≤ (k : ℚ) - 1) :
    (2 : ℚ) ≤ (k : ℚ) * ((k : ℚ) + 1 - w) - 2 := by
  have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  nlinarith

/-- Unconditional injectivity of `(k + 1 - w) J_k - 2 I_k` for `k ≥ 2` and `w ≤ k - 1`. -/
theorem zeroColBlock_injective {k : ℕ} (hk : 2 ≤ k) {w : ℚ} (hw : w ≤ (k : ℚ) - 1) :
    Function.Injective (zeroColBlock k w).mulVec := by
  intro u v huv
  have hdiff : (zeroColBlock k w).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  -- Sum all coordinates of (zeroColBlock k w).mulVec (u - v) = 0
  have hsum_zero : ∑ i : Fin k, ((zeroColBlock k w).mulVec (u - v)) i = 0 := by
    rw [hdiff]; simp
  have hsum_eval :
      ∑ i : Fin k, ((zeroColBlock k w).mulVec (u - v)) i =
      ((k : ℚ) * ((k : ℚ) + 1 - w) - 2) * ∑ j : Fin k, (u - v) j := by
    simp only [Matrix.mulVec, dotProduct, zeroColBlock]
    calc ∑ i : Fin k, ∑ j : Fin k, (((k : ℚ) + 1 - w) - if i = j then 2 else 0) * (u - v) j
        = ∑ j : Fin k, ∑ i : Fin k, (((k : ℚ) + 1 - w) - if i = j then 2 else 0) * (u - v) j :=
          Finset.sum_comm
      _ = ∑ j : Fin k, ((k : ℚ) * ((k : ℚ) + 1 - w) - 2) * (u - v) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
          simp
      _ = ((k : ℚ) * ((k : ℚ) + 1 - w) - 2) * ∑ j : Fin k, (u - v) j :=
          (Finset.mul_sum _ _ _).symm
  rw [hsum_eval] at hsum_zero
  have htop : ((k : ℚ) * ((k : ℚ) + 1 - w) - 2) ≠ 0 := by
    linarith [zeroColBlock_top_eig_ge_two hk hw]
  have hv_sum : ∑ j : Fin k, (u - v) j = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_left htop
  have hneg2 := zeroColBlock_mul_zeroSum k w (u - v) hv_sum
  rw [hdiff] at hneg2
  ext i
  have hi : ((-2 : ℚ) • (u - v)) i = 0 := by rw [← hneg2]; rfl
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi
  linarith

/-- Unconditional invertibility (`IsUnit` and `det ≠ 0`) of `(k + 1 - w) J_k - 2 I_k`. -/
theorem zeroColBlock_det_ne_zero {k : ℕ} (hk : 2 ≤ k) {w : ℚ} (hw : w ≤ (k : ℚ) - 1) :
    (zeroColBlock k w).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hinj := zeroColBlock_injective hk hw
  have h0 : v = 0 := hinj (by rw [hv_mul, Matrix.mulVec_zero])
  exact hv_ne h0

/-- Punctured weight-`(k - 1)` vertex `1_k - e_i ∈ U_k`. -/
def dropBit {k : ℕ} (i : Fin k) : U k :=
  ⟨fun t => decide (t ≠ i), ⟨i, by simp⟩⟩

lemma weightQ_dropBit {k : ℕ} (i : Fin k) : weightQ (dropBit i).1 = (k : ℚ) - 1 := by
  unfold weightQ dropBit bitVal
  have h1 : ∀ t : Fin k, (if decide (t ≠ i) = true then (1 : ℚ) else 0) =
      (1 : ℚ) - if t = i then 1 else 0 := by
    intro t; by_cases h : t = i <;> simp [h]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_sub_distrib]
  simp

lemma hammingDist_dropBit {k : ℕ} (j i : Fin k) :
    hammingDist (dropBit j).1 (dropBit i).1 = if j = i then 0 else 2 := by
  unfold hammingDist dropBit
  by_cases hji : j = i
  · subst hji; simp
  · simp only [hji, ↓reduceIte]
    have hterm : ∀ t : Fin k,
        (if decide (t ≠ j) = decide (t ≠ i) then (0 : ℚ) else 1) =
        (if t = j then 1 else 0) + (if t = i then 1 else 0) := by
      intro t
      by_cases htj : t = j
      · subst htj; simp [hji]
      · by_cases hti : t = i
        · subst hti; simp [Ne.symm hji]
        · simp [htj, hti]
    rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib]
    simp; norm_num

/-- Exact identity matching the `k × k` submatrix of `M_k` on zero-columns of `E_row a`
with `zeroColBlock k (weightQ a.1)`. -/
theorem zeroColBlock_eq_Mk_submatrix {k : ℕ} (a : U k) (j i : Fin k) :
    Mk_entry (MkRow.O_row (dropBit j)) (dropBit i, a) =
      zeroColBlock k (weightQ a.1) j i := by
  simp only [Mk_entry, zeroColBlock, hammingDist_dropBit]
  by_cases hji : j = i <;> simp [hji] <;> ring

/-- Every column `(dropBit i, a)` is an exact zero-column of `E_row a` in `M_k`. -/
theorem zeroCol_entry_eq_zero {k : ℕ} (a : U k) (i : Fin k) :
    Mk_entry (MkRow.E_row a) (dropBit i, a) = 0 := by
  simp only [Mk_entry, weightQ_dropBit]
  have hd0 : hammingDist a.1 a.1 = 0 := by simp [hammingDist]
  rw [hd0]; ring

/-! ## Section 2: Lemma 4.1 PSD Zero-Trace Kernel Forcing and Dimension Bounds -/

section PSDForcing

private lemma dotProduct_single_one_left {n : ℕ} {R : Type*} [Semiring R]
    (i : Fin n) (v : Fin n → R) :
    (Pi.single i (1 : R) : Fin n → R) ⬝ᵥ v = v i := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_single_one_right {n : ℕ} {R : Type*} [Semiring R]
    (v : Fin n → R) (i : Fin n) :
    v ⬝ᵥ (Pi.single i (1 : R) : Fin n → R) = v i := by
  simp [dotProduct, Pi.single_apply]

private lemma star_single_one_C {n : ℕ} (i : Fin n) :
    star (Pi.single i (1 : ℂ) : Fin n → ℂ) = Pi.single i (1 : ℂ) := by
  ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]

/-- Complex Hermitian positive semidefiniteness defined directly via quadratic forms:
`Mᴴ = M` and `Re(xᴴ M x) ≥ 0` for all `x ∈ ℂ^r` (the imaginary part vanishes identically
for every Hermitian matrix, proved in `herm_quad_im_eq_zero`). -/
def IsHermPSD_C {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  Mᴴ = M ∧ ∀ x : Fin r → ℂ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re

lemma herm_quad_im_eq_zero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hH : Mᴴ = M)
    (x : Fin r → ℂ) : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc star (star x ⬝ᵥ (M *ᵥ x))
        = (star (M *ᵥ x)) ⬝ᵥ x := by rw [star_dotProduct, star_star, dotProduct_comm]
      _ = (star x ᵥ* Mᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
      _ = star x ⬝ᵥ (Mᴴ *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ (M *ᵥ x) := by rw [hH]
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Elementary real PSD radical lemma: if `A ∈ Sym_r^+(ℝ)` and `x^T A x = 0`, then `A x = 0`. -/
lemma posSemidef_R_mulVec_eq_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) {x : Fin r → ℝ} (hx : x ⬝ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hA.1
  ext i
  let y : Fin r → ℝ := Pi.single i 1
  have hquad : ∀ t : ℝ, 0 ≤ (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) := by
    intro t
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (x + t • y)
  have hexp : ∀ t : ℝ, (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) =
      2 * t * (y ⬝ᵥ (A *ᵥ x)) + t ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
    intro t
    have hxy : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hx, hxy]
    simp only [smul_eq_mul]
    ring
  have hyy : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg y
  set a : ℝ := y ⬝ᵥ (A *ᵥ x)
  set c : ℝ := y ⬝ᵥ (A *ᵥ y)
  have ha0 : a = 0 := by
    by_contra ha
    have hden : 0 < 1 + c := by linarith
    have hspec := hquad (-a / (1 + c))
    rw [hexp] at hspec
    have hneg : 2 * (-a / (1 + c)) * a + (-a / (1 + c)) ^ 2 * c < 0 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hrew : 2 * (-a / (1 + c)) * a + (-a / (1 + c)) ^ 2 * c =
          -(a ^ 2 * (2 + c)) / (1 + c) ^ 2 := by
        have hd0 : 1 + c ≠ 0 := ne_of_gt hden
        field_simp [hd0]; ring
      rw [hrew]
      have hnum : 0 < a ^ 2 * (2 + c) := mul_pos ha2 (by linarith)
      have hden2 : 0 < (1 + c) ^ 2 := sq_pos_of_pos hden
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
    linarith
  have hsingle : y ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := dotProduct_single_one_left i (A *ᵥ x)
  rw [← hsingle]; exact ha0

/-- Elementary Cholesky/Gram factorization over `ℝ`: every real PSD matrix factors as `Sᵀ * S`. -/
theorem posSemidef_R_exists_gram :
    ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ), A.PosSemidef →
      ∃ S : Matrix (Fin r) (Fin r) ℝ, A = Sᵀ * S
  | 0, A, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | r + 1, A, hA => by
    have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hA.1
    have hd_nonneg : 0 ≤ A 0 0 := hA.diag_nonneg
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have h00 : A 0 0 = 0 := hd0.symm
      let e0 : Fin (r + 1) → ℝ := Pi.single 0 1
      have he0_quad : e0 ⬝ᵥ (A *ᵥ e0) = 0 := by
        dsimp only [e0]
        rw [dotProduct_single_one_left]
        simpa [Matrix.mulVec, dotProduct_single_one_right] using h00
      have hcol0 : A *ᵥ e0 = 0 := posSemidef_R_mulVec_eq_zero hA he0_quad
      have hAi0 : ∀ i : Fin (r + 1), A i 0 = 0 := fun i => by
        have := congr_fun hcol0 i
        dsimp only [e0] at this
        simpa [Matrix.mulVec, dotProduct_single_one_right] using this
      have hA0j : ∀ j : Fin (r + 1), A 0 j = 0 := fun j => by
        have := congr_fun (congr_fun hsym j) 0
        simpa [Matrix.transpose_apply, hAi0 j] using this
      have hsub : (A.submatrix Fin.succ Fin.succ).PosSemidef := hA.submatrix Fin.succ
      obtain ⟨S', hS'⟩ := posSemidef_R_exists_gram (A.submatrix Fin.succ Fin.succ) hsub
      let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => S' i' j') j) i
      refine ⟨S, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [S, hA0j j]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [S, hAi0 (Fin.succ i')]
        · have hij := congr_fun (congr_fun hS' i') j'
          simpa [S, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply] using hij
    · let α : ℝ := Real.sqrt (A 0 0)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr hd_pos
      have hα0 : α ≠ 0 := ne_of_gt hα_pos
      have hα2 : α * α = A 0 0 := Real.mul_self_sqrt hd_nonneg
      let u : Fin (r + 1) → ℝ := fun j => A 0 j / α
      have hu0 : u 0 = α := by
        simp only [u]; rw [div_eq_iff hα0]; exact hα2.symm
      let R : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun i j => A i j - u i * u j
      have hR_sym : R.IsHermitian := by
        ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, R]
        have hji : A j i = A i j := congr_fun (congr_fun hsym i) j
        rw [hji]; ring
      have hR_psd : R.PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hR_sym fun x => ?_
        let c : ℝ := (u ⬝ᵥ x) / α
        let e0 : Fin (r + 1) → ℝ := Pi.single 0 1
        let x' : Fin (r + 1) → ℝ := x - c • e0
        have hAe0 : A *ᵥ e0 = α • u := by
          ext i
          have hi0 : A i 0 = A 0 i := congr_fun (congr_fun hsym 0) i
          simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, u, hi0]
          exact (mul_div_cancel₀ _ hα0).symm
        have he0A : e0 ⬝ᵥ (A *ᵥ x) = α * (u ⬝ᵥ x) := by
          rw [dotProduct_single_one_left]
          simp only [Matrix.mulVec, dotProduct, u, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hα0]
        have hxe0 : x ⬝ᵥ (A *ᵥ e0) = α * (u ⬝ᵥ x) := by
          rw [hAe0, dotProduct_smul, smul_eq_mul, dotProduct_comm]
        have he0Ae0 : e0 ⬝ᵥ (A *ᵥ e0) = α * α := by
          rw [hAe0, dotProduct_smul, smul_eq_mul, dotProduct_single_one_left, hu0]
        have hRx : x ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (A *ᵥ x) - (u ⬝ᵥ x) ^ 2 := by
          have hRmul : R *ᵥ x = A *ᵥ x - (u ⬝ᵥ x) • u := by
            ext i
            simp only [Matrix.mulVec, dotProduct, R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have : ∑ j : Fin (r + 1), (A i j - u i * u j) * x j =
                (∑ j : Fin (r + 1), A i j * x j) - u i * ∑ j : Fin (r + 1), u j * x j := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [this]; ring
          rw [hRmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]
        have hx'eq : x' ⬝ᵥ (A *ᵥ x') = x ⬝ᵥ (R *ᵥ x) := by
          rw [hRx]
          dsimp only [x']
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            hxe0, he0A, he0Ae0]
          simp only [smul_eq_mul, c]
          field_simp [hα0]
          ring
        have hnonneg : 0 ≤ x' ⬝ᵥ (A *ᵥ x') := by
          simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x'
        simpa [star_trivial, hx'eq] using hnonneg
      have hR0j : ∀ j : Fin (r + 1), R 0 j = 0 := fun j => by
        simp only [R, u, hu0]; rw [mul_div_cancel₀ _ hα0, sub_self]
      have hRi0 : ∀ i : Fin (r + 1), R i 0 = 0 := fun i => by
        have hji := congr_fun (congr_fun hR_sym i) 0
        simpa [Matrix.conjTranspose_apply, star_trivial, hR0j i] using hji.symm
      have hRsub : (R.submatrix Fin.succ Fin.succ).PosSemidef := hR_psd.submatrix Fin.succ
      obtain ⟨S', hS'⟩ := posSemidef_R_exists_gram (R.submatrix Fin.succ Fin.succ) hRsub
      let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        fun i j => Fin.cases (u j) (fun i' => Fin.cases 0 (fun j' => S' i' j') j) i
      refine ⟨S, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [S, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
        have := hR0j j
        simp only [R] at this
        linarith
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [S, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
          have := hRi0 (Fin.succ i')
          simp only [R] at this
          linarith
        · have hij := congr_fun (congr_fun hS' i') j'
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, R] at hij
          simp only [S, Fin.cases_zero, Fin.cases_succ]
          linarith

/-- Elementary complex PSD radical lemma: if `IsHermPSD_C A` and `Re(xᴴ A x) = 0`, then `A x = 0`. -/
lemma isHermPSD_C_mulVec_eq_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsHermPSD_C A) {x : Fin r → ℂ} (hx : (star x ⬝ᵥ (A *ᵥ x)).re = 0) :
    A *ᵥ x = 0 := by
  have hx0 : star x ⬝ᵥ (A *ᵥ x) = 0 :=
    Complex.ext hx (herm_quad_im_eq_zero hA.1 x)
  ext i
  let y : Fin r → ℂ := Pi.single i 1
  let z : ℂ := star y ⬝ᵥ (A *ᵥ x)
  have hxy : star x ⬝ᵥ (A *ᵥ y) = star z := by
    calc star x ⬝ᵥ (A *ᵥ y)
        = (star x ᵥ* A) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ y := by rw [hA.1]
      _ = star (A *ᵥ x) ⬝ᵥ y := by rw [← Matrix.star_mulVec]
      _ = star (star y ⬝ᵥ (A *ᵥ x)) := by rw [star_dotProduct, dotProduct_comm]
      _ = star z := rfl
  let c : ℝ := (star y ⬝ᵥ (A *ᵥ y)).re
  have hc0 : 0 ≤ c := hA.2 y
  have hyy_eq : star y ⬝ᵥ (A *ᵥ y) = (c : ℂ) :=
    Complex.ext rfl (herm_quad_im_eq_zero hA.1 y)
  have hz_eq : z = (A *ᵥ x) i := by
    dsimp only [z, y]; rw [star_single_one_C, dotProduct_single_one_left]
  have hz0 : z = 0 := by
    by_contra hzne
    have hnorm : 0 < z.re ^ 2 + z.im ^ 2 := by
      have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
        by_contra h; push_neg at h; exact hzne (Complex.ext h.1 h.2)
      rcases hne with h1 | h2
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg z.im]
      · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg z.re]
    let t : ℝ := -1 / (1 + c)
    let w : Fin r → ℂ := x + ((t : ℂ) * z) • y
    have hw_nonneg : 0 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := hA.2 w
    have hstar_w : star w = star x + ((t : ℂ) * star z) • star y := by
      ext j
      simp [w, Complex.star_def, mul_comm]
    have hquad : star w ⬝ᵥ (A *ᵥ w) =
        ((2 * t * (z.re ^ 2 + z.im ^ 2) + t ^ 2 * (z.re ^ 2 + z.im ^ 2) * c : ℝ) : ℂ) := by
      rw [hstar_w, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        hx0, hxy, hyy_eq]
      change 0 + (t : ℂ) * z * star z +
        ((t : ℂ) * star z * z + (t : ℂ) * star z * ((t : ℂ) * z * (c : ℂ))) = _
      have hzz : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re]; ring
        · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_im]; ring
      have hzz' : star z * z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact hzz
      calc 0 + (t : ℂ) * z * star z +
            ((t : ℂ) * star z * z + (t : ℂ) * star z * ((t : ℂ) * z * (c : ℂ)))
          = (t : ℂ) * (z * star z) + (t : ℂ) * (star z * z) +
              (t : ℂ) ^ 2 * (star z * z) * (c : ℂ) := by ring
        _ = (t : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) +
            (t : ℂ) * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) +
            (t : ℂ) ^ 2 * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) * (c : ℂ) := by rw [hzz, hzz']
        _ = ((2 * t * (z.re ^ 2 + z.im ^ 2) + t ^ 2 * (z.re ^ 2 + z.im ^ 2) * c : ℝ) : ℂ) := by
            push_cast; ring
    rw [hquad, Complex.ofReal_re] at hw_nonneg
    have hden : 0 < 1 + c := by linarith
    have hneg : 2 * t * (z.re ^ 2 + z.im ^ 2) + t ^ 2 * (z.re ^ 2 + z.im ^ 2) * c < 0 := by
      have hrew : 2 * t * (z.re ^ 2 + z.im ^ 2) + t ^ 2 * (z.re ^ 2 + z.im ^ 2) * c =
          -((z.re ^ 2 + z.im ^ 2) * (2 + c)) / (1 + c) ^ 2 := by
        dsimp only [t]
        have hd0 : 1 + c ≠ 0 := ne_of_gt hden
        field_simp [hd0]; ring
      rw [hrew]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hnorm (by linarith)))
        (sq_pos_of_pos hden)
    linarith
  rw [← hz_eq]; exact hz0

/-- Elementary Cholesky/Gram factorization over `ℂ`: every Hermitian PSD matrix factors as `Sᴴ * S`. -/
theorem isHermPSD_C_exists_gram :
    ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ), IsHermPSD_C A →
      ∃ S : Matrix (Fin r) (Fin r) ℂ, A = Sᴴ * S
  | 0, A, _ => ⟨0, by ext i; exact Fin.elim0 i⟩
  | r + 1, A, hA => by
    let e0 : Fin (r + 1) → ℂ := Pi.single 0 1
    have hA00_quad : star e0 ⬝ᵥ (A *ᵥ e0) = A 0 0 := by
      dsimp only [e0]
      rw [star_single_one_C, dotProduct_single_one_left]
      exact dotProduct_single_one_right (A 0) 0
    have hd_nonneg : 0 ≤ (A 0 0).re := by
      rw [← hA00_quad]; exact hA.2 e0
    have hd_im : (A 0 0).im = 0 := by
      rw [← hA00_quad]; exact herm_quad_im_eq_zero hA.1 e0
    have hA00_real : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl hd_im
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have he0_re : (star e0 ⬝ᵥ (A *ᵥ e0)).re = 0 := by rw [hA00_quad, ← hd0]
      have hcol0 : A *ᵥ e0 = 0 := isHermPSD_C_mulVec_eq_zero hA he0_re
      have hAi0 : ∀ i : Fin (r + 1), A i 0 = 0 := fun i => by
        have := congr_fun hcol0 i
        dsimp only [e0] at this
        simpa [Matrix.mulVec, dotProduct_single_one_right] using this
      have hA0j : ∀ j : Fin (r + 1), A 0 j = 0 := fun j => by
        have := congr_fun (congr_fun hA.1 0) j
        simpa [Matrix.conjTranspose_apply, hAi0 j] using this.symm
      have hsub : IsHermPSD_C (A.submatrix Fin.succ Fin.succ) := by
        refine ⟨by ext i j; exact congr_fun (congr_fun hA.1 (Fin.succ i)) (Fin.succ j), fun x => ?_⟩
        let x' : Fin (r + 1) → ℂ := Fin.cases 0 x
        have heq : star x' ⬝ᵥ (A *ᵥ x') = star x ⬝ᵥ (A.submatrix Fin.succ Fin.succ *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x', Pi.star_apply,
            Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, zero_add, mul_zero,
            Matrix.submatrix_apply]
        rw [← heq]; exact hA.2 x'
      obtain ⟨S', hS'⟩ := isHermPSD_C_exists_gram (A.submatrix Fin.succ Fin.succ) hsub
      let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => S' i' j') j) i
      refine ⟨S, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [S, hA0j j]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [S, hAi0 (Fin.succ i')]
        · have hij := congr_fun (congr_fun hS' i') j'
          simpa [S, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using hij
    · let α : ℝ := Real.sqrt (A 0 0).re
      have hα_pos : 0 < α := Real.sqrt_pos.mpr hd_pos
      have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
      have hα2 : (α : ℂ) * (α : ℂ) = A 0 0 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_nonneg, ← hA00_real]
      let u : Fin (r + 1) → ℂ := fun j => A 0 j / (α : ℂ)
      have hu0 : u 0 = (α : ℂ) := by
        simp only [u]; rw [div_eq_iff hα0]; exact hα2.symm
      let R : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun i j => A i j - star (u i) * u j
      have hR_herm : Rᴴ = R := by
        ext i j
        simp only [Matrix.conjTranspose_apply, R, star_sub, star_mul', star_star]
        have hji : star (A j i) = A i j := congr_fun (congr_fun hA.1 i) j
        rw [hji]; ring
      have hR_psd : IsHermPSD_C R := by
        refine ⟨hR_herm, fun x => ?_⟩
        let c : ℂ := (u ⬝ᵥ x) / (α : ℂ)
        let x' : Fin (r + 1) → ℂ := x - c • e0
        have hAe0 : A *ᵥ e0 = (α : ℂ) • star u := by
          ext i
          have hi0 : A i 0 = star (A 0 i) := by
            have := congr_fun (congr_fun hA.1 i) 0
            simpa [Matrix.conjTranspose_apply] using this.symm
          simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            Pi.star_apply, u, star_div₀, Complex.star_def, Complex.conj_ofReal, hi0]
          exact (mul_div_cancel₀ _ hα0).symm
        have he0A : star e0 ⬝ᵥ (A *ᵥ x) = (α : ℂ) * (u ⬝ᵥ x) := by
          have : star e0 ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) 0 := by
            dsimp only [e0]; rw [star_single_one_C, dotProduct_single_one_left]
          rw [this]
          simp only [Matrix.mulVec, dotProduct, u, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [hα0]
        have hxe0 : star x ⬝ᵥ (A *ᵥ e0) = (α : ℂ) * star (u ⬝ᵥ x) := by
          rw [hAe0, dotProduct_smul, smul_eq_mul]
          congr 1
          simp only [dotProduct, star_sum, star_mul', mul_comm, Pi.star_apply]
        have he0Ae0 : star e0 ⬝ᵥ (A *ᵥ e0) = (α : ℂ) * (α : ℂ) := by
          rw [hA00_quad, hα2]
        have hRx : star x ⬝ᵥ (R *ᵥ x) = star x ⬝ᵥ (A *ᵥ x) - star (u ⬝ᵥ x) * (u ⬝ᵥ x) := by
          have hRmul : R *ᵥ x = A *ᵥ x - (u ⬝ᵥ x) • star u := by
            ext i
            simp only [Matrix.mulVec, dotProduct, R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Pi.star_apply]
            have : ∑ j : Fin (r + 1), (A i j - star (u i) * u j) * x j =
                (∑ j : Fin (r + 1), A i j * x j) - star (u i) * ∑ j : Fin (r + 1), u j * x j := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [this]; ring
          rw [hRmul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have hsu : star x ⬝ᵥ star u = star (u ⬝ᵥ x) := by
            simp only [dotProduct, star_sum, star_mul', mul_comm, Pi.star_apply]
          rw [hsu, mul_comm]
        have hstar_x' : star x' = star x - star c • star e0 := by
          ext j; simp [x', star_sub, star_mul']
        have hx'eq : star x' ⬝ᵥ (A *ᵥ x') = star x ⬝ᵥ (R *ᵥ x) := by
          rw [hRx, hstar_x']
          dsimp only [x']
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            hxe0, he0A, he0Ae0]
          simp only [smul_eq_mul, c, star_div₀, Complex.star_def, Complex.conj_ofReal]
          field_simp [hα0]
          ring
        rw [← hx'eq]
        exact hA.2 x'
      have hR0j : ∀ j : Fin (r + 1), R 0 j = 0 := fun j => by
        simp only [R, u, hu0, Complex.star_def, Complex.conj_ofReal]
        rw [mul_div_cancel₀ _ hα0, sub_self]
      have hRi0 : ∀ i : Fin (r + 1), R i 0 = 0 := fun i => by
        have hji := congr_fun (congr_fun hR_herm i) 0
        simpa [Matrix.conjTranspose_apply, hR0j i] using hji.symm
      have hRsub : IsHermPSD_C (R.submatrix Fin.succ Fin.succ) := by
        refine ⟨by ext i j; exact congr_fun (congr_fun hR_herm (Fin.succ i)) (Fin.succ j), fun x => ?_⟩
        let x' : Fin (r + 1) → ℂ := Fin.cases 0 x
        have heq : star x' ⬝ᵥ (R *ᵥ x') = star x ⬝ᵥ (R.submatrix Fin.succ Fin.succ *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, x', Pi.star_apply,
            Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, zero_add, mul_zero,
            Matrix.submatrix_apply]
        rw [← heq]; exact hR_psd.2 x'
      obtain ⟨S', hS'⟩ := isHermPSD_C_exists_gram (R.submatrix Fin.succ Fin.succ) hRsub
      let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
        fun i j => Fin.cases (u j) (fun i' => Fin.cases 0 (fun j' => S' i' j') j) i
      refine ⟨S, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [S, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, Finset.sum_const_zero,
          add_zero]
        have := hR0j j
        simp only [R] at this
        exact eq_of_sub_eq_zero this
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [S, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
          have := hRi0 (Fin.succ i')
          simp only [R] at this
          exact eq_of_sub_eq_zero this
        · have hij := congr_fun (congr_fun hS' i') j'
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, R] at hij
          simp only [S, Fin.cases_zero, Fin.cases_succ]
          rw [← hij]; ring

/-- Complex PSD zero-trace forcing: if `A, B ∈ Mat_r(ℂ)` are Hermitian PSD
and `Tr(A * B) = 0`, then `A * B = 0` (so `range(B) ⊆ ker(A)`). -/
theorem psd_trace_mul_eq_zero_imp_mul_eq_zero_C {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : IsHermPSD_C A) (hB : IsHermPSD_C B) (htr : (A * B).trace = 0) :
    A * B = 0 := by
  obtain ⟨S, hS⟩ := isHermPSD_C_exists_gram A hA
  obtain ⟨T, hT⟩ := isHermPSD_C_exists_gram B hB
  let X := S * Tᴴ
  have hX_tr : (X * Xᴴ).trace = 0 := by
    have hX_eq : X * Xᴴ = S * B * Sᴴ := by
      simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT]
      simp only [Matrix.mul_assoc]
    rw [hX_eq, Matrix.trace_mul_cycle, ← hS, htr]
  have hX_zero : X = 0 := by
    have hre : ((X * Xᴴ).trace).re = 0 := by rw [hX_tr]; simp
    have hsum : ∑ i : Fin r, ∑ j : Fin r, ((X i j).re ^ 2 + (X i j).im ^ 2) = 0 := by
      rw [← hre]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin r)),
        ∑ b : Fin r, ((X a b).re ^ 2 + (X a b).im ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => by positivity).mp hsum
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin r)),
        ((X i b).re ^ 2 + (X i b).im ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp (h1 i (Finset.mem_univ i))
    have h3 := h2 j (Finset.mem_univ j)
    have hre0 : (X i j).re = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    have him0 : (X i j).im = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    exact Complex.ext hre0 him0
  calc A * B = (Sᴴ * S) * (Tᴴ * T) := by rw [hS, hT]
    _ = Sᴴ * (S * Tᴴ) * T := by simp only [Matrix.mul_assoc]
    _ = Sᴴ * X * T := rfl
    _ = 0 := by rw [hX_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Real PSD zero-trace forcing: if `A, B ∈ Mat_r(ℝ)` are symmetric PSD and
`Tr(A * B) = 0`, then `A * B = 0`. -/
theorem psd_trace_mul_eq_zero_imp_mul_eq_zero_R {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) :
    A * B = 0 := by
  obtain ⟨S, hS⟩ := posSemidef_R_exists_gram A hA
  obtain ⟨T, hT⟩ := posSemidef_R_exists_gram B hB
  let X := S * Tᵀ
  have hX_tr : (X * Xᵀ).trace = 0 := by
    have hX_eq : X * Xᵀ = S * B * Sᵀ := by
      simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, hT]
      simp only [Matrix.mul_assoc]
    rw [hX_eq, Matrix.trace_mul_cycle, ← hS, htr]
  have hX_zero : X = 0 := by
    have hsum : ∑ i : Fin r, ∑ j : Fin r, (X i j) ^ 2 = 0 := by
      rw [← hX_tr]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin r)), ∑ b : Fin r, (X a b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin r)), (X i b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
  calc A * B = (Sᵀ * S) * (Tᵀ * T) := by rw [hS, hT]
    _ = Sᵀ * (S * Tᵀ) * T := by simp only [Matrix.mul_assoc]
    _ = Sᵀ * X * T := rfl
    _ = 0 := by rw [hX_zero, Matrix.mul_zero, Matrix.zero_mul]

private lemma sum_range_succ_eq_choose (n : ℕ) :
    ∑ m ∈ Finset.range n, (m + 1) = Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    ring

/-- Real symmetric dimension count: the subspace of real symmetric `d × d` matrices
has `ℝ`-dimension `d (d + 1) / 2 = C(d + 1, 2)`. -/
def symSubspaceR (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := { M | Mᵀ = M }
  add_mem' {a b} ha hb := by
    change aᵀ = a at ha; change bᵀ = b at hb
    change (a + b)ᵀ = a + b
    rw [Matrix.transpose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change aᵀ = a at ha
    change (c • a)ᵀ = c • a
    rw [Matrix.transpose_smul, ha]

theorem finrank_symSubspaceR (d : ℕ) :
    Module.finrank ℝ (symSubspaceR d) = Nat.choose (d + 1) 2 := by
  -- Bijection with upper-triangular pairs {(i, j) : i ≤ j}
  let idx := { p : Fin d × Fin d // p.1 ≤ p.2 }
  have hcard : Fintype.card idx = Nat.choose (d + 1) 2 := by
    have h1 : Fintype.card idx = ∑ i : Fin d, (d - i.1) := by
      classical
      rw [Fintype.card_subtype]
      have hfil :
          (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2).card =
          ∑ i : Fin d, (Finset.univ.filter fun j : Fin d => i ≤ j).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp; simp at hp ⊢; exact hp
        · intro p1 _ p2 _ heq; cases p1; cases p2; simp at heq; exact Prod.ext heq.1 heq.2
        · intro q hq; simp at hq; exact ⟨(q.1, q.2), by simp [hq], rfl⟩
      rw [hfil]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbij : (Finset.univ.filter fun j : Fin d => i ≤ j).card =
          (Finset.Ico i.1 d).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico] at hj ⊢
          exact ⟨hj, j.2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_Ico] at hm
          refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm.1
      rw [hbij, Nat.card_Ico]
    rw [h1]
    have hsum_rev : ∑ i : Fin d, (d - i.1) = ∑ m ∈ Finset.range d, (m + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => d - t) d]
      rw [← Finset.sum_range_reflect (fun m => m + 1) d]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      omega
    rw [hsum_rev, sum_range_succ_eq_choose]
  -- Construct linear equivalence symSubspaceR d ≃ₗ[ℝ] (idx → ℝ)
  let e : symSubspaceR d ≃ₗ[ℝ] (idx → ℝ) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩,
         by
          ext i j
          simp only [Matrix.transpose_apply]
          by_cases h1 : j ≤ i
          · by_cases h2 : i ≤ j
            · have heq : i = j := le_antisymm h2 h1
              subst heq; simp
            · simp [h1, h2]
          · have h2 : i ≤ j := le_of_not_ge h1
            simp [h1, h2]⟩
      left_inv := fun M => by
        ext i j
        by_cases h : i ≤ j
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hsym := M.2
          have := congr_fun (congr_fun hsym j) i
          simpa [Matrix.transpose_apply] using this.symm
      right_inv := fun f => by
        ext p
        simp [p.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, hcard]

/-- Real-vector-space dimension of `d × d` complex Hermitian matrices equals `d^2`. -/
def hermSubspaceC (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := { M | Mᴴ = M }
  add_mem' {a b} ha hb := by
    change aᴴ = a at ha; change bᴴ = b at hb
    change (a + b)ᴴ = a + b
    rw [Matrix.conjTranspose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c {M} ha := by
    change Mᴴ = M at ha
    change (c • M)ᴴ = c • M
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hji : star (M j i) = M i j := congr_fun (congr_fun ha i) j
    rw [Complex.star_def] at hji
    rw [hji]

theorem finrank_hermSubspaceC (d : ℕ) :
    Module.finrank ℝ (hermSubspaceC d) = d * d := by
  let e : hermSubspaceC d ≃ₗ[ℝ] (Fin d × Fin d → ℝ) :=
    { toFun := fun M p =>
        if p.1 ≤ p.2 then (M.1 p.1 p.2).re else (M.1 p.2 p.1).im
      map_add' := fun A B => by
        ext p; by_cases h : p.1 ≤ p.2 <;> simp [h]
      map_smul' := fun c A => by
        ext p; by_cases h : p.1 ≤ p.2 <;> simp [h, Complex.real_smul]
      invFun := fun f =>
        ⟨fun i j =>
          if hlt : i < j then ⟨f (i, j), f (j, i)⟩
          else if heq : i = j then ⟨f (i, i), 0⟩
          else ⟨f (j, i), -f (i, j)⟩,
         by
          ext i j
          simp only [Matrix.conjTranspose_apply, Complex.star_def]
          by_cases hlt : j < i
          · have h1 : ¬(i < j) := not_lt.mpr (le_of_lt hlt)
            have h2 : i ≠ j := ne_of_gt hlt
            simp [hlt, h1, h2, Complex.ext_iff]
          · by_cases heq : j = i
            · subst heq; simp [Complex.ext_iff]
            · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
              simp [hlt, heq, hij, Complex.ext_iff]⟩
      left_inv := fun M => by
        ext i j
        have hH := M.2
        have hij_star : (star (M.1 j i)) = M.1 i j := congr_fun (congr_fun hH i) j
        by_cases hlt : i < j
        · have hle : i ≤ j := le_of_lt hlt
          have hnot : ¬(j ≤ i) := not_le.mpr hlt
          simp [hlt, hle, hnot]
        · by_cases heq : i = j
          · subst heq
            have him : (M.1 i i).im = 0 := by
              have hreim := congr_arg Complex.im hij_star
              simp only [Complex.star_def, Complex.conj_im] at hreim
              linarith
            simp [Complex.ext_iff, him]
          · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
            have hle : j ≤ i := le_of_lt hji
            have hnot : ¬(i ≤ j) := not_le.mpr hji
            have hre : (M.1 j i).re = (M.1 i j).re := by
              simpa [Complex.star_def] using congr_arg Complex.re hij_star
            have him : -(M.1 j i).im = (M.1 i j).im := by
              simpa [Complex.star_def] using congr_arg Complex.im hij_star
            simp [hlt, heq, hle, hnot, hre, him]
      right_inv := fun f => by
        ext ⟨i, j⟩
        by_cases hle : i ≤ j
        · by_cases hlt : i < j
          · simp [hle, hlt]
          · have heq : i = j := le_antisymm hle (le_of_not_gt hlt)
            subst heq; simp
        · have hji : j < i := lt_of_not_ge hle
          simp [hle, hji] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]
  simp

/-- Monotonicity of kernel-space dimension bounds for Lemma 4.1:
if `A` has rank at least `2` inside `r × r` matrices, then `r - rk(A) ≤ r - 2`,
so `C(r - rk(A) + 1, 2) ≤ C(r - 1, 2)` (real) and `(r - rk(A))^2 ≤ (r - 2)^2` (complex). -/
theorem rank1_forcing_dim_bound_R {r rkA k : ℕ} (hrk : 2 ≤ rkA) (hle : rkA ≤ r)
    (hstrict : Nat.choose (r - 1) 2 < k) :
    Nat.choose (r - rkA + 1) 2 < k := by
  have hd : r - rkA + 1 ≤ r - 1 := by omega
  have hmono : Nat.choose (r - rkA + 1) 2 ≤ Nat.choose (r - 1) 2 :=
    Nat.choose_le_choose 2 hd
  omega

theorem rank1_forcing_dim_bound_C {r rkA k : ℕ} (hrk : 2 ≤ rkA) (hle : rkA ≤ r)
    (hstrict : (r - 2) * (r - 2) < k) :
    (r - rkA) * (r - rkA) < k := by
  have hd : r - rkA ≤ r - 2 := by omega
  have hmono : (r - rkA) * (r - rkA) ≤ (r - 2) * (r - 2) := Nat.mul_le_mul hd hd
  omega

end PSDForcing

/-! ## Section 3: Theorem 4.4 (`D_5` Codimension-0 2-Face Schur-Complement Rigidity) -/

/-- Exact outer-product `2 × 2` matrix `u u^T`. -/
def outer2 (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => u a * u b

/-- Exact symmetrized rank-2 outer product `u v^T + v u^T`. -/
def symOuter2 (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => u a * v b + v a * u b

/-- Exact 2-face Schur-complement algebraic identity in Theorem 4.4 (`D_5` real `r = 3`). -/
theorem d5_two_face_schur_identity (W xi xj : Fin 2 → ℝ) :
    let wi : Fin 2 → ℝ := fun t => (1 / 2 : ℝ) * W t + xi t
    let wj : Fin 2 → ℝ := fun t => (1 / 2 : ℝ) * W t + xj t
    (12 : ℝ) •
      ((1 / 3 : ℝ) • outer2 (W + wi) + (1 / 3 : ℝ) • outer2 (W + wj) -
        (1 / 2 : ℝ) • outer2 W - (1 / 4 : ℝ) • outer2 (W + wi + wj)) =
    outer2 xi + outer2 xj - (3 : ℝ) • symOuter2 xi xj := by
  ext a b
  simp only [outer2, symOuter2, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply,
    smul_eq_mul]
  ring

/-- Exact determinant `-8 ≠ 0` of the `2 × 2` quadratic form `[[1, -3], [-3, 1]]`. -/
theorem d5_quad_form_det :
    (!![(1 : ℝ), -3; -3, 1]).det = -8 := by
  simp [Matrix.det_fin_two]
  norm_num

/-- The 2-face matrix equation `x_i x_i^T + x_j x_j^T - 3(x_i x_j^T + x_j x_i^T) = 0`
forces `x_i` and `x_j` in `ℝ^2` to be linearly dependent (`det [x_i, x_j] = 0`). -/
theorem d5_quad_form_forces_collinear (xi xj : Fin 2 → ℝ)
    (heq : outer2 xi + outer2 xj - (3 : ℝ) • symOuter2 xi xj = 0) :
    xi 0 * xj 1 - xi 1 * xj 0 = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![xi 0, xj 0; xi 1, xj 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -3; -3, 1]
  have hprod : X * Q * Xᵀ =
      outer2 xi + outer2 xj - (3 : ℝ) • symOuter2 xi xj := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [X, Q, outer2, symOuter2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdet0 : (X * Q * Xᵀ).det = 0 := by
    rw [hprod, heq]
    simp [Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, d5_quad_form_det] at hdet0
  have hXdet : X.det = xi 0 * xj 1 - xi 1 * xj 0 := by
    simp [X, Matrix.det_fin_two]; ring
  rw [hXdet] at hdet0
  nlinarith

/-- Exact root characterization of `c^2 - 6 c + 1 = 0` and disjointness of
`R = {3 - 2√2, 3 + 2√2}` from its pairwise ratio set `{1, 17 - 12√2, 17 + 12√2}`. -/
theorem d5_ratio_disjointness :
    let r1 : ℝ := 3 - 2 * Real.sqrt 2
    let r2 : ℝ := 3 + 2 * Real.sqrt 2
    (r1 ^ 2 - 6 * r1 + 1 = 0) ∧
    (r2 ^ 2 - 6 * r2 + 1 = 0) ∧
    (r1 / r2 = 17 - 12 * Real.sqrt 2) ∧
    (r2 / r1 = 17 + 12 * Real.sqrt 2) ∧
    (r1 ≠ 1 ∧ r1 ≠ 17 - 12 * Real.sqrt 2 ∧ r1 ≠ 17 + 12 * Real.sqrt 2) ∧
    (r2 ≠ 1 ∧ r2 ≠ 17 - 12 * Real.sqrt 2 ∧ r2 ≠ 17 + 12 * Real.sqrt 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [hsq, hpos]
  have hlt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    nlinarith [hsq, hpos]
  have hr1_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by nlinarith
  have hr2_pos : (0 : ℝ) < 3 + 2 * Real.sqrt 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [hsq]
  · nlinarith [hsq]
  · rw [div_eq_iff (ne_of_gt hr2_pos)]; nlinarith [hsq]
  · rw [div_eq_iff (ne_of_gt hr1_pos)]; nlinarith [hsq]
  · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Complete algebraic endgame of Theorem 4.4: no three nonzero vectors `x3, x4, x5 ∈ ℝ^2`
can satisfy `x_i x_i^T + x_j x_j^T - 3(x_i x_j^T + x_j x_i^T) = 0` on all three pairs. -/
theorem d5_no_three_nonzero_solutions (x3 x4 x5 : Fin 2 → ℝ)
    (h3 : x3 ≠ 0)
    (h34 : outer2 x3 + outer2 x4 - (3 : ℝ) • symOuter2 x3 x4 = 0)
    (h35 : outer2 x3 + outer2 x5 - (3 : ℝ) • symOuter2 x3 x5 = 0)
    (h45 : outer2 x4 + outer2 x5 - (3 : ℝ) • symOuter2 x4 x5 = 0) :
    False := by
  have hcol34 := d5_quad_form_forces_collinear x3 x4 h34
  have hcol35 := d5_quad_form_forces_collinear x3 x5 h35
  -- Pick a nonzero coordinate of x3 to extract exact collinearity ratios c43, c53
  have hex3 : x3 0 ≠ 0 ∨ x3 1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply h3
    ext t; fin_cases t <;> [exact hall.1; exact hall.2]
  have extract_ratio : ∀ (u : Fin 2 → ℝ),
      x3 0 * u 1 - x3 1 * u 0 = 0 →
      outer2 x3 + outer2 u - (3 : ℝ) • symOuter2 x3 u = 0 →
      ∃ c : ℝ, u = c • x3 ∧ c ^ 2 - 6 * c + 1 = 0 := by
    intro u hcol hu
    rcases hex3 with h0 | h1
    · refine ⟨u 0 / x3 0, ?_, ?_⟩
      · ext t; fin_cases t
        · simp [div_mul_cancel₀ _ h0]
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          field_simp [h0]; linarith
      · have h00 := congr_fun (congr_fun hu 0) 0
        simp only [outer2, symOuter2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul] at h00
        have : (u 0 / x3 0) ^ 2 - 6 * (u 0 / x3 0) + 1 =
            (x3 0 * x3 0 + u 0 * u 0 - 3 * (x3 0 * u 0 + u 0 * x3 0)) / (x3 0 ^ 2) := by
          field_simp [h0]; ring
        rw [this, h00, zero_div]
    · refine ⟨u 1 / x3 1, ?_, ?_⟩
      · ext t; fin_cases t
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_zero]
          field_simp [h1]; linarith
        · simp [div_mul_cancel₀ _ h1]
      · have h11 := congr_fun (congr_fun hu 1) 1
        simp only [outer2, symOuter2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, smul_eq_mul] at h11
        have : (u 1 / x3 1) ^ 2 - 6 * (u 1 / x3 1) + 1 =
            (x3 1 * x3 1 + u 1 * u 1 - 3 * (x3 1 * u 1 + u 1 * x3 1)) / (x3 1 ^ 2) := by
          field_simp [h1]; ring
        rw [this, h11, zero_div]
  obtain ⟨c4, hx4, hc4⟩ := extract_ratio x4 hcol34 h34
  obtain ⟨c5, hx5, hc5⟩ := extract_ratio x5 hcol35 h35
  -- Evaluate h45 on the nonzero coordinate of x3 to get c4^2 + c5^2 - 6 c4 c5 = 0
  have h45_poly : c4 ^ 2 + c5 ^ 2 - 6 * c4 * c5 = 0 := by
    rcases hex3 with h0 | h1
    · have h00 := congr_fun (congr_fun h45 0) 0
      simp only [outer2, symOuter2, hx4, hx5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, Pi.smul_apply, smul_eq_mul] at h00
      have hfac : (c4 ^ 2 + c5 ^ 2 - 6 * c4 * c5) * x3 0 ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 h0)
    · have h11 := congr_fun (congr_fun h45 1) 1
      simp only [outer2, symOuter2, hx4, hx5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, Pi.smul_apply, smul_eq_mul] at h11
      have hfac : (c4 ^ 2 + c5 ^ 2 - 6 * c4 * c5) * x3 1 ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 h1)
  -- Pure polynomial contradiction from c4^2 - 6 c4 + 1 = 0, c5^2 - 6 c5 + 1 = 0, c4^2 + c5^2 = 6 c4 c5
  have hdiff : (c4 - c5) * (c4 + c5 - 6) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with heq | hsum
  · have hc45 : c4 = c5 := sub_eq_zero.mp heq
    subst hc45
    have : c4 = 0 := by nlinarith [h45_poly]
    linarith [hc4]
  · have hsum6 : c4 + c5 = 6 := sub_eq_zero.mp hsum
    -- Then c4 * c5 = 1 (Vieta) and c4^2 + c5^2 = 34, contradicting c4^2 + c5^2 = 6 c4 c5 = 6!
    nlinarith [hc4, hc5, h45_poly, hsum6]

/-! ## Section 4: Theorem 4.5 (`M_6` Complex Double-Hyperplane Shear Invariance) -/

/-- The rank-2 signature-`(1, 1)` null-basis Hermitian matrix `H|_{U_3} = E_{23} + E_{32}`. -/
def m6_H_null : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The unit-determinant complex shear `P(c_+, c_-)` used in Theorem 4.5. -/
def m6_P_shear (cp cm : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; -cp, 1, 0; -cm, 0, 1]

/-- Exact complex shear invariance `P H P^* = H` for all `c_+, c_- ∈ ℂ`. -/
theorem m6_shear_preserves_H (cp cm : ℂ) :
    m6_P_shear cp cm * m6_H_null * (m6_P_shear cp cm)ᴴ = m6_H_null := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m6_P_shear, m6_H_null, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three]

/-- Exact unit determinant `det P(c_+, c_-) = 1`. -/
theorem m6_shear_det_eq_one (cp cm : ℂ) :
    (m6_P_shear cp cm).det = 1 := by
  simp [m6_P_shear, Matrix.det_fin_three]

end ShiftedHamming
