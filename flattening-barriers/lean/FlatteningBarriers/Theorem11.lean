import FlatteningBarriers.AlgebraicCore
import FlatteningBarriers.BorderSubAndProp12
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic

/-!
# Theorem 1.1 and Lemma 3.1: Rectangular Linear Flattening Barrier

This file proves, with zero `sorry` and zero custom axioms, Lemma 3.1 and
Theorem 1.1 of *Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors*:
1. **Lemma 3.1 (`lemma_balancing`):** Given a nonzero linear flattening
   `L : ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC} → Mat_{u,v}(ℂ)` with `rank L(T_*) = r ≥ 1` and
   rank-one bound `ρ`, there exist `M_{ijk} ∈ Mat_r(ℂ)` satisfying
   `∑ M_{ijk} M_{ijk}† = I_r`, `∑ M_{ijk}† M_{ijk} = I_r`, and
   `rank (∑ x_i y_j z_k M_{ijk}) ≤ ρ` for all `x, y, z`.
2. **Spherical 1-design and 2-design (`spherical_1design`, `spherical_2design`):**
   Using the normalized Haar probability measure on the compact unitary group
   `U(n)` applied to the first basis vector `u = U e_0`, we prove equation (3.2)
   via invariance under the diagonal order-4 phase matrices `diag(I, 1, ...)`,
   permutation matrices, and the `2 × 2` Hadamard unitary.
3. **Fourth-moment identities (3.3)--(3.9):** Schmidt duality `(3.4)`,
   `Λ = nA(nA+1) nB(nB+1) nC(nC+1) E‖M‖_4^4` `(3.5)`, conservation `(3.6)`, and
   nonnegativity of `⟨(J_P + J_Q) P_000⟩`, `⟨(J_P + J_Q) P_100⟩`, `⟨(J_P + J_Q) P_010⟩`.
4. **Theorem 1.1(1) (`theorem11_upper_bound`, `theorem11_flat_tight`):**
   `r / ρ ≤ min (nA * nB) (2 * nA * nB * nC / (nA * nB + nC))` for all
   `1 ≤ nA ≤ nB ≤ nC`, and attainment of `nA * nB` whenever `nC ≥ nA * nB`.
5. **Theorem 1.1(2) (`theorem11_odd_sharp`):** For odd `q = 2p + 1` and every `n`
   in `ℤ_{≥0}(p + 1) + ℤ_{≥0}(2p + 1)`, the degree-`p` Koszul flattening attains
   rank `n * C(q, p)` (hence potency `2q / (q + 1) * n`), taking Lovitz's
   invertibility of `𝒦_p(U_q)` (Lemma 3.1) and `𝒦_p(S_q)` (Theorem 5.2) as
   explicit theorem hypotheses `hUq`, `hSq`.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker
open Finset MeasureTheory

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Hilbert--Schmidt norm and Lemma 3.1 (Balancing) -/

private def hsSq {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ∑ a : Fin r, ∑ b : Fin r, ‖X a b‖ ^ 2

private lemma hsSq_eq_trace_mul_conj {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    hsSq X = ((X * Xᴴ).trace).re := by
  simp only [hsSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hsSq_eq_trace_conj_mul {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    hsSq X = ((Xᴴ * X).trace).re := by
  rw [hsSq_eq_trace_mul_conj, Matrix.trace_mul_comm]

private lemma hsSq_nonneg {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ hsSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Existence of an invertible Hermitian inverse square root `R = H^{-1/2}` for a
positive definite Hermitian matrix `H ∈ Mat_r(ℂ)`, with `Rᴴ = R`, `R * H * R = 1`,
and `‖R.det‖ = (‖H.det‖)^(-1/2)` (via spectral decomposition). -/
private lemma exists_inv_sqrt_posDef {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.PosDef) :
    ∃ R : Matrix (Fin r) (Fin r) ℂ,
      Rᴴ = R ∧ R * H * R = 1 ∧ ‖R.det‖ ^ 2 * H.det.re = 1 ∧
      (∀ i : Fin r, 0 < hH.isHermitian.eigenvalues i) := by
  classical
  have hHerm := hH.isHermitian
  let U : Matrix (Fin r) (Fin r) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * Uᴴ := by
    have := hHerm.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using this
  have hev : ∀ i : Fin r, 0 < hHerm.eigenvalues i := fun i => hH.eigenvalues_pos i
  let d : Fin r → ℝ := fun i => (Real.sqrt (hHerm.eigenvalues i))⁻¹
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  let R : Matrix (Fin r) (Fin r) ℂ := U * D * Uᴴ
  have hDMD : D * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hsq : (hHerm.eigenvalues i : ℂ) = (Real.sqrt (hHerm.eigenvalues i) : ℂ) ^ 2 := by
        exact_mod_cast (Real.sq_sqrt (hev i).le).symm
      have hspos : (Real.sqrt (hHerm.eigenvalues i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hev i)).ne'
      simp only [d, Complex.ofReal_inv, hsq]
      field_simp [hspos]
    · rfl
  have hRHR : R * H * R = 1 := by
    have heig_mul : Uᴴ * H * U = Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU_mul', Matrix.one_mul, Matrix.mul_one]
    calc R * H * R
        = U * D * (Uᴴ * H * U) * D * Uᴴ := by dsimp only [R]; simp only [Matrix.mul_assoc]
      _ = U * (D * Matrix.diagonal (fun i => (hHerm.eigenvalues i : ℂ)) * D) * Uᴴ := by
          rw [heig_mul]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hDMD]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  refine ⟨R, ?_, hRHR, ?_, hev⟩
  · have hDs : (star fun i : Fin r => (d i : ℂ)) = fun i => (d i : ℂ) := by
      funext i; simp [d]
    simp only [R, D, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hDs]
  · have hdet_prod : R.det * H.det * R.det = 1 := by
      have h := congrArg Matrix.det hRHR
      simpa [Matrix.det_mul, Matrix.det_one] using h
    have hHdet : H.det = ((∏ i : Fin r, hHerm.eigenvalues i : ℝ) : ℂ) := by
      rw [hHerm.det_eq_prod_eigenvalues]; push_cast; rfl
    have hHre : H.det.re = ∏ i : Fin r, hHerm.eigenvalues i := by
      rw [hHdet, Complex.ofReal_re]
    have hHpos : 0 < ∏ i : Fin r, hHerm.eigenvalues i := Finset.prod_pos fun i _ => hev i
    have hnorm := congrArg norm hdet_prod
    simp only [norm_mul, norm_one, hHdet, Complex.norm_real, Real.norm_of_nonneg hHpos.le] at hnorm
    rw [hHre]
    linarith [show ‖R.det‖ * (∏ i, hHerm.eigenvalues i) * ‖R.det‖ =
      ‖R.det‖ ^ 2 * ∏ i, hHerm.eigenvalues i by ring]

/-- If `H` is Hermitian positive definite with `tr(H) ≤ r` and `det(H) ≥ 1`, then `H = 1`. -/
private lemma eq_one_of_posDef_trace_le_det_ge {r : ℕ} (hr : 1 ≤ r)
    {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef)
    (htr : H.trace.re ≤ (r : ℝ)) (hdet : 1 ≤ H.det.re) : H = 1 := by
  classical
  have hHerm := hH.isHermitian
  let ev := hHerm.eigenvalues
  have hev : ∀ i : Fin r, 0 < ev i := hH.eigenvalues_pos
  have hsum_eq : ∑ i : Fin r, ev i = H.trace.re := by
    rw [hHerm.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [ev]
  have hprod_eq : ∏ i : Fin r, ev i = H.det.re := by
    rw [hHerm.det_eq_prod_eigenvalues]
    have hcast : (∏ i : Fin r, (RCLike.ofReal (hHerm.eigenvalues i) : ℂ)) =
        ((∏ i : Fin r, ev i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let w : Fin r → ℝ := fun _ => (r : ℝ)⁻¹
  have hw_sum : ∑ i ∈ (univ : Finset (Fin r)), w i = 1 := by
    simp [w, mul_inv_cancel₀ hr_pos.ne']
  have ham : ∏ i ∈ univ, ev i ^ w i ≤ ∑ i ∈ univ, w i * ev i :=
    Real.geom_mean_le_arith_mean_weighted univ w ev (fun _ _ => inv_nonneg.mpr hr_pos.le)
      hw_sum (fun i _ => (hev i).le)
  have hprod_rpow : ∏ i ∈ univ, ev i ^ w i = (∏ i : Fin r, ev i) ^ (r : ℝ)⁻¹ := by
    simpa only [w] using Real.finset_prod_rpow univ ev (fun i _ => (hev i).le) (r : ℝ)⁻¹
  have hge1 : 1 ≤ ∏ i ∈ univ, ev i ^ w i := by
    rw [hprod_rpow, hprod_eq]
    exact Real.one_le_rpow hdet (inv_nonneg.mpr hr_pos.le)
  have hle1 : ∑ i ∈ univ, w i * ev i ≤ 1 := by
    rw [show (∑ i ∈ univ, w i * ev i) = (r : ℝ)⁻¹ * ∑ i : Fin r, ev i by
      dsimp only [w]; rw [Finset.mul_sum], hsum_eq]
    exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
  have heq_am : ∏ i ∈ univ, ev i ^ w i = ∑ i ∈ univ, w i * ev i := le_antisymm ham (hle1.trans hge1)
  have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff' univ w ev
    (fun _ _ => inv_pos.mpr hr_pos) hw_sum (fun i _ => (hev i).le)).mp heq_am
  have hsum_mean_one : ∑ i ∈ univ, w i * ev i = 1 := le_antisymm hle1 (hge1.trans ham)
  have hev_one : ∀ i : Fin r, ev i = 1 := fun i =>
    (hall_eq i (mem_univ i)).trans hsum_mean_one
  have hspec := hHerm.spectral_theorem
  have hU_mul : (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) *
      (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2
  have hdiag1 : Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : Fin r → ℂ) = 1 := by
    rw [show (RCLike.ofReal ∘ hHerm.eigenvalues : Fin r → ℂ) = fun _ => 1 from
      funext fun i => by simp [ev, hev_one i], Matrix.diagonal_one]
  rw [hspec, Unitary.conjStarAlgAut_apply, hdiag1, mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hHerm.eigenvectorUnitary.2

/-- Lemma 3.1 (Balancing): every nonzero linear flattening on `ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC}`
can be balanced into isotropic `r × r` matrices `M_{ijk}` preserving the rank-one bound `ρ`. -/
theorem lemma_balancing {nA nB nC u v r ρ : ℕ} (hr : 1 ≤ r)
    (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (Tstar : Tensor3 nA nB nC)
    (hr_eq : (∑ i, ∑ j, ∑ k, Tstar i j k • L i j k).rank = r)
    (hrho : ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
      (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k).rank ≤ ρ) :
    ∃ M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ,
      (∑ i, ∑ j, ∑ k, M i j k * (M i j k)ᴴ = 1) ∧
      (∑ i, ∑ j, ∑ k, (M i j k)ᴴ * M i j k = 1) ∧
      (∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
        (∑ i, ∑ j, ∑ k, (x i * y j * z k) • M i j k).rank ≤ ρ) := by
  classical
  -- Restrict to an invertible `r × r` submatrix of `L(T_*)`.
  obtain ⟨f, g, hdet0⟩ := exists_invertible_submatrix_of_rank (∑ i, ∑ j, ∑ k, Tstar i j k • L i j k)
  let f' : Fin r ↪ Fin u := (finCongr hr_eq.symm).toEmbedding.trans f
  let g' : Fin r ↪ Fin v := (finCongr hr_eq.symm).toEmbedding.trans g
  let X : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ := fun i j k => (L i j k).submatrix f' g'
  have hX_det : (∑ i, ∑ j, ∑ k, Tstar i j k • X i j k).det ≠ 0 := by
    have heq : (∑ i, ∑ j, ∑ k, Tstar i j k • X i j k) =
        ((∑ i, ∑ j, ∑ k, Tstar i j k • L i j k).submatrix f g).reindex (finCongr hr_eq) (finCongr hr_eq) := by
      ext a b; simp [X, f', g', Matrix.sum_apply, Matrix.smul_apply]
    rw [heq, Matrix.det_reindex_self]; exact hdet0
  have hX_rho : ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
      (∑ i, ∑ j, ∑ k, (x i * y j * z k) • X i j k).rank ≤ ρ := by
    intro x y z
    have heq : (∑ i, ∑ j, ∑ k, (x i * y j * z k) • X i j k) =
        (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k).submatrix f' g' := by
      ext a b; simp [X, Matrix.sum_apply, Matrix.smul_apply]
    rw [heq]; exact (rank_submatrix_le_any _ f' g').trans (hrho x y z)
  let Tuple := Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ
  let totalHS (Y : Tuple) : ℝ := ∑ i, ∑ j, ∑ k, hsSq (Y i j k)
  let evalT (Y : Tuple) : Matrix (Fin r) (Fin r) ℂ := ∑ i, ∑ j, ∑ k, Tstar i j k • Y i j k
  let Cset : Set Tuple :=
    {Y | totalHS Y ≤ (r : ℝ) ∧
      ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
        (∑ i, ∑ j, ∑ k, (x i * y j * z k) • Y i j k).rank ≤ ρ}
  have hC_comp : IsCompact Cset := by
    have hcont_hs : Continuous totalHS :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun a _ =>
          continuous_finset_sum _ fun b _ =>
            (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp
              ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i)))))).pow 2
    have hcl_hs : IsClosed {Y : Tuple | totalHS Y ≤ (r : ℝ)} := isClosed_le hcont_hs continuous_const
    have hcl_rk : IsClosed {Y : Tuple | ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
        (∑ i, ∑ j, ∑ k, (x i * y j * z k) • Y i j k).rank ≤ ρ} := by
      have : {Y : Tuple | ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
          (∑ i, ∑ j, ∑ k, (x i * y j * z k) • Y i j k).rank ≤ ρ} =
          ⋂ (x : Fin nA → ℂ), ⋂ (y : Fin nB → ℂ), ⋂ (z : Fin nC → ℂ),
            (fun Y : Tuple => ∑ i, ∑ j, ∑ k, (x i * y j * z k) • Y i j k) ⁻¹'
              {A : Matrix (Fin r) (Fin r) ℂ | A.rank ≤ ρ} := by ext Y; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        (isClosed_rank_le ρ).preimage (continuous_pi fun a => continuous_pi fun b => by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
            continuous_finset_sum _ fun k _ => continuous_const.mul
              ((continuous_apply b).comp ((continuous_apply a).comp
                ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))))))
    have hEntry_le : ∀ (Y : Tuple) (i : Fin nA) (j : Fin nB) (k : Fin nC) (a b : Fin r),
        ‖Y i j k a b‖ ^ 2 ≤ totalHS Y := by
      intro Y i j k a b
      have h1 : ‖Y i j k a b‖ ^ 2 ≤ ∑ b' : Fin r, ‖Y i j k a b'‖ ^ 2 :=
        Finset.single_le_sum (f := fun b' => ‖Y i j k a b'‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
      have h2 : ∑ b' : Fin r, ‖Y i j k a b'‖ ^ 2 ≤ hsSq (Y i j k) :=
        Finset.single_le_sum (f := fun a' => ∑ b' : Fin r, ‖Y i j k a' b'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
      have h3 : hsSq (Y i j k) ≤ ∑ k' : Fin nC, hsSq (Y i j k') :=
        Finset.single_le_sum (f := fun k' => hsSq (Y i j k')) (fun _ _ => hsSq_nonneg _) (mem_univ k)
      have h4 : ∑ k' : Fin nC, hsSq (Y i j k') ≤ ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (Y i j' k') :=
        Finset.single_le_sum (f := fun j' => ∑ k' : Fin nC, hsSq (Y i j' k'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _) (mem_univ j)
      have h5 : ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (Y i j' k') ≤ totalHS Y :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (Y i' j' k'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _) (mem_univ i)
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hsub : Cset ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ =>
        Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 (Real.sqrt (r : ℝ)) := by
      intro Y hY i _ j _ k _ a _ b _
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le ((hEntry_le Y i j k a b).trans hY.1)
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 _).of_isClosed_subset
      (hcl_hs.inter hcl_rk) hsub
  -- Scale `X` into `Cset`.
  have hX_hs_pos : 0 < totalHS X := by
    by_contra hle; push_neg at hle
    have h0 : totalHS X = 0 := le_antisymm hle
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _)
    have hXz : ∀ i j k a b, X i j k a b = 0 := by
      intro i j k a b
      have h1 : ‖X i j k a b‖ ^ 2 ≤ totalHS X := by
        have ha : ‖X i j k a b‖ ^ 2 ≤ ∑ b' : Fin r, ‖X i j k a b'‖ ^ 2 :=
          Finset.single_le_sum (f := fun b' => ‖X i j k a b'‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
        have hb : ∑ b' : Fin r, ‖X i j k a b'‖ ^ 2 ≤ hsSq (X i j k) :=
          Finset.single_le_sum (f := fun a' => ∑ b' : Fin r, ‖X i j k a' b'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
        have hc : hsSq (X i j k) ≤ ∑ k' : Fin nC, hsSq (X i j k') :=
          Finset.single_le_sum (f := fun k' => hsSq (X i j k')) (fun _ _ => hsSq_nonneg _) (mem_univ k)
        have hd : ∑ k' : Fin nC, hsSq (X i j k') ≤ ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (X i j' k') :=
          Finset.single_le_sum (f := fun j' => ∑ k' : Fin nC, hsSq (X i j' k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _) (mem_univ j)
        have he : ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (X i j' k') ≤ totalHS X :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin nB, ∑ k' : Fin nC, hsSq (X i' j' k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _) (mem_univ i)
        exact ha.trans (hb.trans (hc.trans (hd.trans he)))
      have : ‖X i j k a b‖ = 0 := by nlinarith [norm_nonneg (X i j k a b)]
      exact norm_eq_zero.mp this
    exact hX_det (by
      have h0m : (∑ i, ∑ j, ∑ k, Tstar i j k • X i j k) = 0 := by
        ext a b; simp [Matrix.sum_apply, Matrix.smul_apply, hXz]
      haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      rw [h0m]; exact Matrix.det_zero this)
  let c : ℝ := Real.sqrt ((r : ℝ) / totalHS X)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by positivity) hX_hs_pos)
  let X0 : Tuple := fun i j k => (c : ℂ) • X i j k
  have hX0_mem : X0 ∈ Cset := by
    refine ⟨?_, fun x y z => ?_⟩
    · have : totalHS X0 = c ^ 2 * totalHS X := by
        simp only [totalHS, hsSq, X0, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, mul_pow, ← Finset.mul_sum]
      rw [this, Real.sq_sqrt (div_nonneg (by positivity) hX_hs_pos.le), div_mul_cancel₀ _ hX_hs_pos.ne']
    · have heq : (∑ i, ∑ j, ∑ k, (x i * y j * z k) • X0 i j k) =
          ((c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) * (∑ i, ∑ j, ∑ k, (x i * y j * z k) • X i j k) := by
        rw [Matrix.smul_mul, Matrix.one_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
      rw [heq]; exact (Matrix.rank_mul_le_right _ _).trans (hX_rho x y z)
  have hX0_det : 0 < ‖(evalT X0).det‖ := by
    have heq : evalT X0 = (c : ℂ) • evalT X := by
      ext a b; simp only [evalT, X0, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [heq, Matrix.det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    exact mul_pos (pow_pos hc_pos _) (norm_pos_iff.mpr hX_det)
  have hcont_obj : Continuous (fun Y : Tuple => ‖(evalT Y).det‖) :=
    continuous_norm.comp <| Continuous.matrix_det <| continuous_pi fun a => continuous_pi fun b => by
      simp only [evalT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ => continuous_const.mul
          ((continuous_apply b).comp ((continuous_apply a).comp
            ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i)))))
  obtain ⟨M, hM_mem, hM_max⟩ := hC_comp.exists_isMaxOn ⟨X0, hX0_mem⟩ hcont_obj.continuousOn
  have hM_det : 0 < ‖(evalT M).det‖ := lt_of_lt_of_le hX0_det (hM_max hX0_mem)
  set H : Matrix (Fin r) (Fin r) ℂ := ∑ i, ∑ j, ∑ k, M i j k * (M i j k)ᴴ
  set K : Matrix (Fin r) (Fin r) ℂ := ∑ i, ∑ j, ∑ k, (M i j k)ᴴ * M i j k
  -- Helper: `star v ⬝ᵥ (A * Aᴴ).mulVec v = ∑ b, ‖(Aᴴ.mulVec v) b‖^2`.
  have hquad_AAh : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
      star v ⬝ᵥ (A * Aᴴ).mulVec v = ∑ b : Fin r, ((‖(Aᴴ.mulVec v) b‖ ^ 2 : ℝ) : ℂ) := by
    intro A v
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hst : star v ᵥ* A = star (Aᴴ.mulVec v) := by
      ext b; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hst, dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  -- Prove `H` is positive definite, then `H = 1`.
  have hH_pd : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [H, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul], ?_⟩
    intro v hv
    have hq : star v ⬝ᵥ H.mulVec v =
        ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [H, Matrix.sum_mulVec, dotProduct_sum, hquad_AAh, Complex.ofReal_sum]
    have hpos_r : 0 < ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 := by
      have hnn : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rcases hnn.eq_or_lt with heq | hpos
      · exfalso
        have hall : ∀ i j k b, ((M i j k)ᴴ.mulVec v) b = 0 := by
          intro i j k b
          have h1 : ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 ≤ ∑ b' : Fin r, ‖((M i j k)ᴴ.mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun b' => ‖((M i j k)ᴴ.mulVec v) b'‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
          have h2 : ∑ b' : Fin r, ‖((M i j k)ᴴ.mulVec v) b'‖ ^ 2 ≤
              ∑ k', ∑ b' : Fin r, ‖((M i j k')ᴴ.mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun k' => ∑ b' : Fin r, ‖((M i j k')ᴴ.mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)
          have h3 : ∑ k', ∑ b' : Fin r, ‖((M i j k')ᴴ.mulVec v) b'‖ ^ 2 ≤
              ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i j' k')ᴴ.mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun j' => ∑ k', ∑ b' : Fin r, ‖((M i j' k')ᴴ.mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
          have h4 : ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i j' k')ᴴ.mulVec v) b'‖ ^ 2 ≤
              ∑ i', ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i' j' k')ᴴ.mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun i' => ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i' j' k')ᴴ.mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
          have hle := h1.trans (h2.trans (h3.trans h4))
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (((M i j k)ᴴ.mulVec v) b)])
        have hmul0 : (evalT M)ᴴ.mulVec v = 0 := by
          ext b
          simp only [evalT, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mulVec,
            Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => by
            rw [hall i j k b, mul_zero]
        have hdet_h : (evalT M)ᴴ.det ≠ 0 := by
          rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr (norm_pos_iff.mp hM_det)
        exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet_h hmul0)
      · exact hpos
    rw [hq, Complex.lt_def]
    have hre : ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 : ℝ) : ℂ).re =
        ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 := Complex.ofReal_re _
    have him : ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k)ᴴ.mulVec v) b‖ ^ 2 : ℝ) : ℂ).im = 0 :=
      Complex.ofReal_im _
    exact ⟨by rw [hre]; exact hpos_r, by rw [Complex.zero_im, him]⟩
  have hK_pd : K.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [K, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul], ?_⟩
    intro v hv
    have hq : star v ⬝ᵥ K.mulVec v =
        ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [K, Matrix.sum_mulVec, dotProduct_sum]
      simp_rw [show ∀ i j k, star v ⬝ᵥ ((M i j k)ᴴ * M i j k).mulVec v =
          ∑ b : Fin r, ((‖((M i j k).mulVec v) b‖ ^ 2 : ℝ) : ℂ) from fun i j k => by
        simpa using hquad_AAh (M i j k)ᴴ v]
      simp only [Complex.ofReal_sum]
    have hpos_r : 0 < ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 := by
      have hnn : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rcases hnn.eq_or_lt with heq | hpos
      · exfalso
        have hall : ∀ i j k b, ((M i j k).mulVec v) b = 0 := by
          intro i j k b
          have h1 : ‖((M i j k).mulVec v) b‖ ^ 2 ≤ ∑ b' : Fin r, ‖((M i j k).mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun b' => ‖((M i j k).mulVec v) b'‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
          have h2 : ∑ b' : Fin r, ‖((M i j k).mulVec v) b'‖ ^ 2 ≤
              ∑ k', ∑ b' : Fin r, ‖((M i j k').mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun k' => ∑ b' : Fin r, ‖((M i j k').mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)
          have h3 : ∑ k', ∑ b' : Fin r, ‖((M i j k').mulVec v) b'‖ ^ 2 ≤
              ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i j' k').mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun j' => ∑ k', ∑ b' : Fin r, ‖((M i j' k').mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
          have h4 : ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i j' k').mulVec v) b'‖ ^ 2 ≤
              ∑ i', ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i' j' k').mulVec v) b'‖ ^ 2 :=
            single_le_sum (f := fun i' => ∑ j', ∑ k', ∑ b' : Fin r, ‖((M i' j' k').mulVec v) b'‖ ^ 2)
              (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
          have hle := h1.trans (h2.trans (h3.trans h4))
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg (((M i j k).mulVec v) b)])
        have hmul0 : (evalT M).mulVec v = 0 := by
          ext b
          simp only [evalT, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => by
            rw [hall i j k b, mul_zero]
        exact hv (Matrix.eq_zero_of_mulVec_eq_zero (norm_pos_iff.mp hM_det) hmul0)
      · exact hpos
    rw [hq, Complex.lt_def]
    have hre : ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 : ℝ) : ℂ).re =
        ∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 := Complex.ofReal_re _
    have him : ((∑ i, ∑ j, ∑ k, ∑ b : Fin r, ‖((M i j k).mulVec v) b‖ ^ 2 : ℝ) : ℂ).im = 0 :=
      Complex.ofReal_im _
    exact ⟨by rw [hre]; exact hpos_r, by rw [Complex.zero_im, him]⟩
  obtain ⟨RH, hRH_h, hRH_inv, hRH_det, _⟩ := exists_inv_sqrt_posDef hH_pd
  have hRH_mem : (fun i j k => RH * M i j k) ∈ Cset := by
    refine ⟨?_, fun x y z => ?_⟩
    · have : totalHS (fun i j k => RH * M i j k) = (RH * H * RH).trace.re := by
        simp only [totalHS, hsSq_eq_trace_mul_conj, Matrix.conjTranspose_mul, hRH_h, ← Complex.re_sum,
          ← Matrix.trace_sum, H, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [this, hRH_inv, Matrix.trace_one, Fintype.card_fin]; simp
    · have : (∑ i, ∑ j, ∑ k, (x i * y j * z k) • (RH * M i j k)) =
          RH * (∑ i, ∑ j, ∑ k, (x i * y j * z k) • M i j k) := by
        simp only [Matrix.mul_sum, Matrix.mul_smul]
      rw [this]; exact (Matrix.rank_mul_le_right _ _).trans (hM_mem.2 x y z)
  have hH_det_ge : 1 ≤ H.det.re := by
    have hle : ‖(evalT (fun i j k => RH * M i j k)).det‖ ≤ ‖(evalT M).det‖ := hM_max hRH_mem
    have hev : evalT (fun i j k => RH * M i j k) = RH * evalT M := by
      simp only [evalT, Matrix.mul_sum, Matrix.mul_smul]
    rw [hev, Matrix.det_mul, norm_mul] at hle
    have hR1 : ‖RH.det‖ ≤ 1 := by nlinarith
    have hR2 : ‖RH.det‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg RH.det]
    have hHp : 0 < H.det.re := by
      rw [hH_pd.isHermitian.det_eq_prod_eigenvalues]
      have hpr : (∏ i : Fin r, (RCLike.ofReal (hH_pd.isHermitian.eigenvalues i) : ℂ)) =
          ((∏ i : Fin r, hH_pd.isHermitian.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
      rw [hpr, Complex.ofReal_re]
      exact Finset.prod_pos fun i _ => hH_pd.eigenvalues_pos i
    nlinarith
  have hH_tr_le : H.trace.re ≤ (r : ℝ) := by
    have : H.trace.re = totalHS M := by
      simp only [H, totalHS, hsSq_eq_trace_mul_conj, Matrix.trace_sum, Complex.re_sum]
    linarith [hM_mem.1]
  have hH_eq : H = 1 := eq_one_of_posDef_trace_le_det_ge hr hH_pd hH_tr_le hH_det_ge
  obtain ⟨RK, hRK_h, hRK_inv, hRK_det, _⟩ := exists_inv_sqrt_posDef hK_pd
  have hRK_mem : (fun i j k => M i j k * RK) ∈ Cset := by
    refine ⟨?_, fun x y z => ?_⟩
    · have : totalHS (fun i j k => M i j k * RK) = (RK * K * RK).trace.re := by
        simp only [totalHS, hsSq_eq_trace_conj_mul, Matrix.conjTranspose_mul, hRK_h, ← Complex.re_sum,
          ← Matrix.trace_sum, K, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [this, hRK_inv, Matrix.trace_one, Fintype.card_fin]; simp
    · have : (∑ i, ∑ j, ∑ k, (x i * y j * z k) • (M i j k * RK)) =
          (∑ i, ∑ j, ∑ k, (x i * y j * z k) • M i j k) * RK := by
        simp only [Matrix.sum_mul, Matrix.smul_mul]
      rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (hM_mem.2 x y z)
  have hK_det_ge : 1 ≤ K.det.re := by
    have hle : ‖(evalT (fun i j k => M i j k * RK)).det‖ ≤ ‖(evalT M).det‖ := hM_max hRK_mem
    have hev : evalT (fun i j k => M i j k * RK) = evalT M * RK := by
      simp only [evalT, Matrix.sum_mul, Matrix.smul_mul]
    rw [hev, Matrix.det_mul, norm_mul] at hle
    have hR2 : ‖RK.det‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg RK.det]
    have hKp : 0 < K.det.re := by
      rw [hK_pd.isHermitian.det_eq_prod_eigenvalues]
      have hpr : (∏ i : Fin r, (RCLike.ofReal (hK_pd.isHermitian.eigenvalues i) : ℂ)) =
          ((∏ i : Fin r, hK_pd.isHermitian.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
      rw [hpr, Complex.ofReal_re]
      exact Finset.prod_pos fun i _ => hK_pd.eigenvalues_pos i
    nlinarith
  have hK_tr_le : K.trace.re ≤ (r : ℝ) := by
    have : K.trace.re = totalHS M := by
      simp only [K, totalHS, hsSq_eq_trace_conj_mul, Matrix.trace_sum, Complex.re_sum]
    linarith [hM_mem.1]
  have hK_eq : K = 1 := eq_one_of_posDef_trace_le_det_ge hr hK_pd hK_tr_le hK_det_ge
  exact ⟨M, hH_eq, hK_eq, hM_mem.2⟩

/-! ## Section 2: Spherical 1-design and 2-design via Haar measure on `U(n)` -/

instance instMeasurableSpaceUnitaryGroup (n : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _

instance instBorelSpaceUnitaryGroup (n : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩

instance instSecondCountableUnitaryGroup (n : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))

private lemma compactSpace_unitaryGroup (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [← isCompact_univ_iff]
  have hcl : IsClosed {U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
    have : {U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ} =
        {U | U * Uᴴ = 1} := by ext U; simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [this]
    refine isClosed_eq ?_ continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply k).comp (continuous_apply i) :
          Continuous (fun U : Matrix (Fin n) (Fin n) ℂ => U i k)).mul
        ((continuous_star.comp ((continuous_apply k).comp (continuous_apply j))) :
          Continuous (fun U : Matrix (Fin n) (Fin n) ℂ => star (U j k)))
  have hsub : {U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ} ⊆
      Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1 := by
    intro U hU i _ j _
    simp only [Set.mem_setOf_eq, Matrix.mem_unitaryGroup_iff] at hU
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hdiag := congrArg Complex.re (congrFun (congrFun hU i) i)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re] at hdiag
    have hle : ‖U i j‖ ^ 2 ≤ ∑ k : Fin n, ‖U i k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith [norm_nonneg (U i j)]
  have hcomp : IsCompact {U : Matrix (Fin n) (Fin n) ℂ | U ∈ Matrix.unitaryGroup (Fin n) ℂ} :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

/-- Equation (3.2): spherical 1-design and 2-design moments for `u = U e_0` with `U ~ Haar(U(n))`. -/
private lemma integrable_unitaryGroup {n : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ] [CompactSpace (Matrix.unitaryGroup (Fin n) ℂ)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin n) ℂ → E) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Equation (3.2): spherical 1-design and 2-design moments for `u = U e_0` with `U ~ Haar(U(n))`. -/
theorem spherical_design_moments (n : ℕ) [NeZero n] :
    ∃ (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)),
      IsProbabilityMeasure μ ∧
      (∀ (a b : Fin n),
        ∫ U, (U.1 a 0) * star (U.1 b 0) ∂μ = if a = b then (1 : ℂ) / (n : ℂ) else 0) ∧
      (∀ (a b c d : Fin n),
        ∫ U, (U.1 a 0) * star (U.1 b 0) * (U.1 c 0) * star (U.1 d 0) ∂μ =
          ((if a = b ∧ c = d then (1 : ℂ) else 0) + (if a = d ∧ c = b then (1 : ℂ) else 0)) /
            ((n : ℂ) * ((n : ℂ) + 1))) := by
  classical
  haveI : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := compactSpace_unitaryGroup n
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin n) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K₀
  have hμ_univ : μ Set.univ = 1 := by simpa [μ, K₀] using Measure.haarMeasure_self (K₀ := K₀)
  haveI hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hcont_u : ∀ a : Fin n, Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 a 0) :=
    fun a => (continuous_apply 0).comp ((continuous_apply a).comp continuous_subtype_val)
  -- Left-multiplication by a diagonal order-4 phase matrix `diag(if k = t then I else 1)`.
  let phaseU (t : Fin n) : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.diagonal (fun k => if k = t then Complex.I else 1), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; by_cases hit : i = t <;> simp [hit, Complex.I_mul_I]
      · simp [hij]⟩
  have hphase_col : ∀ (t k : Fin n) (U : Matrix.unitaryGroup (Fin n) ℂ),
      (phaseU t * U).1 k 0 = (if k = t then Complex.I else 1) * U.1 k 0 := by
    intro t k U; simp [phaseU, Matrix.diagonal_mul]
  -- Left-multiplication by a permutation matrix `P_σ`.
  let permU (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨fun i j => if σ i = j then 1 else 0, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]⟩
  have hperm_col : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin n) (U : Matrix.unitaryGroup (Fin n) ℂ),
      (permU σ * U).1 k 0 = U.1 (σ k) 0 := by
    intro σ k U; simp [permU, Matrix.mul_apply]
  have hnorm1 : ∀ U : Matrix.unitaryGroup (Fin n) ℂ, ∑ a : Fin n, U.1 a 0 * star (U.1 a 0) = 1 := by
    intro U
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) 0) 0
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    simpa [mul_comm] using h
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  -- Phase invariance on 1-design.
  have h1_off : ∀ a b : Fin n, a ≠ b → ∫ U, U.1 a 0 * star (U.1 b 0) ∂μ = 0 := by
    intro a b hne
    have hinv := integral_mul_left_eq_self (μ := μ)
      (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 a 0 * star (U.1 b 0)) (phaseU a)
    simp only [hphase_col, ↓reduceIte, hne.symm, one_mul, mul_assoc, integral_const_mul] at hinv
    have hI : Complex.I ≠ (1 : ℂ) := by intro h; simpa using congrArg Complex.re h
    exact (mul_eq_zero.mp (show (Complex.I - 1) * ∫ U, U.1 a 0 * star (U.1 b 0) ∂μ = 0 by linear_combination hinv)).resolve_left (sub_ne_zero.mpr hI)
  have h1_eq : ∀ a : Fin n, ∫ U, U.1 a 0 * star (U.1 a 0) ∂μ = ∫ U, U.1 0 0 * star (U.1 0 0) ∂μ := by
    intro a
    have hinv := integral_mul_left_eq_self (μ := μ)
      (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 0 0 * star (U.1 0 0)) (permU (Equiv.swap 0 a))
    simpa [hperm_col] using hinv
  have h1 : ∀ a b : Fin n, ∫ U, U.1 a 0 * star (U.1 b 0) ∂μ = if a = b then 1 / (n : ℂ) else 0 := by
    intro a b
    split_ifs with hab
    · subst hab
      have hsum : ∑ k : Fin n, ∫ U, U.1 k 0 * star (U.1 k 0) ∂μ = 1 := by
        rw [← integral_finset_sum univ
          (f := fun k (U : Matrix.unitaryGroup (Fin n) ℂ) => U.1 k 0 * star (U.1 k 0))
          fun k _ => integrable_unitaryGroup μ _ ((hcont_u k).mul (hcont_u k).star)]
        simp only [hnorm1, integral_const, probReal_univ, one_smul]
      simp_rw [h1_eq] at hsum
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [h1_eq a]
      exact eq_div_of_mul_eq hn_ne (by linear_combination hsum)
    · exact h1_off a b hab
  -- Phase invariance on 2-design: vanishes unless `{a, c} = {b, d}` as multisets.
  let ph (t k : Fin n) : ℂ := if k = t then Complex.I else 1
  have h2_phase : ∀ t a b c d : Fin n,
      (ph t a * star (ph t b) * ph t c * star (ph t d)) *
        ∫ U, U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0) ∂μ =
      ∫ U, U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0) ∂μ := by
    intro t a b c d
    have hinv := integral_mul_left_eq_self (μ := μ)
      (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0)) (phaseU t)
    simp only [hphase_col, star_mul'] at hinv
    rw [← integral_const_mul]
    convert hinv using 2 with U
    simp only [ph]; ring
  have h2_off : ∀ a b c d : Fin n, ¬ (a = b ∧ c = d) → ¬ (a = d ∧ c = b) →
      ∫ U, U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0) ∂μ = 0 := by
    intro a b c d h12 h13
    have hfac_ne : ∃ t : Fin n, ph t a * star (ph t b) * ph t c * star (ph t d) ≠ 1 := by
      by_cases hab : a = b
      · subst hab; have hcd : c ≠ d := fun h => h12 ⟨rfl, h⟩
        refine ⟨c, ?_⟩
        simp only [ph, ↓reduceIte, hcd.symm]
        by_cases hac : a = c
        · subst hac; simp only [↓reduceIte, Complex.star_def, Complex.conj_I]; norm_num [Complex.ext_iff]
        · simp only [hac, ↓reduceIte, Complex.star_def]; norm_num [Complex.ext_iff]
      · by_cases had : a = d
        · subst had; have hcb : c ≠ b := fun h => h13 ⟨rfl, h⟩
          refine ⟨c, ?_⟩
          simp only [ph, ↓reduceIte, hcb.symm]
          by_cases hac : a = c
          · subst hac; simp only [↓reduceIte, Complex.star_def, Complex.conj_I]; norm_num [Complex.ext_iff]
          · simp only [hac, ↓reduceIte, Complex.star_def]; norm_num [Complex.ext_iff]
        · refine ⟨a, ?_⟩
          simp only [ph, ↓reduceIte, Ne.symm hab, Ne.symm had]
          by_cases hca : c = a
          · subst hca; simp only [↓reduceIte, Complex.star_def]; norm_num [Complex.ext_iff]
          · simp only [hca, ↓reduceIte, Complex.star_def]; norm_num [Complex.ext_iff]
    obtain ⟨t, ht⟩ := hfac_ne
    have h := h2_phase t a b c d
    exact (mul_eq_zero.mp (show (ph t a * star (ph t b) * ph t c * star (ph t d) - 1) * _ = 0 by linear_combination h)).resolve_left (sub_ne_zero.mpr ht)
  let A : ℂ := ∫ U, U.1 0 0 * star (U.1 0 0) * U.1 0 0 * star (U.1 0 0) ∂μ
  have h2_diag : ∀ a : Fin n, ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 a 0 * star (U.1 a 0) ∂μ = A := by
    intro a
    have hinv := integral_mul_left_eq_self (μ := μ)
      (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 0 0 * star (U.1 0 0) * U.1 0 0 * star (U.1 0 0))
      (permU (Equiv.swap 0 a))
    simpa [hperm_col, A] using hinv
  have h2_sum : ∑ a : Fin n, ∑ c : Fin n,
      ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) ∂μ = 1 := by
    have hint : ∀ a c : Fin n, Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
        U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0)) μ :=
      fun a c => integrable_unitaryGroup μ _ ((((hcont_u a).mul (hcont_u a).star).mul (hcont_u c)).mul (hcont_u c).star)
    simp_rw [← integral_finset_sum _ fun c _ => hint _ c]
    rw [← integral_finset_sum _ fun a _ => integrable_finset_sum _ fun c _ => hint a c]
    have hone : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        ∑ a : Fin n, ∑ c : Fin n, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) = 1 := by
      intro U
      have h := congrArg (fun x => x * x) (hnorm1 U)
      simp only [one_mul, Finset.sum_mul, Finset.mul_sum] at h
      rw [← h]; refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    simp only [hone, integral_const, probReal_univ, one_smul]
  -- Evaluate `A` and `B` (`n = 1` vs `n ≥ 2`).
  have h2_pair : ∀ a c : Fin n, a ≠ c →
      A = 2 * ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) ∂μ := by
    intro a c hne
    have hsplit : ∀ f : Fin n → ℂ, (∀ k, k ≠ a → k ≠ c → f k = 0) →
        ∑ k : Fin n, f k = f a + f c := by
      intro f hf
      rw [← Finset.add_sum_erase _ f (mem_univ a),
          ← Finset.add_sum_erase _ f (mem_erase.mpr ⟨hne.symm, mem_univ c⟩), ← add_assoc]
      have hz : ∑ k ∈ (univ.erase a).erase c, f k = 0 :=
        Finset.sum_eq_zero fun k hk => hf k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
      rw [hz, add_zero]
    -- Define the `2 × 2` Hadamard unitary acting on `{a, c}` (and identity elsewhere).
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    have hs2_sq : s2 ^ 2 = 2 := by
      have hr2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [s2]
      exact_mod_cast hr2
    have hs2_ne : s2 ≠ 0 := by
      dsimp only [s2]
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hs2_st : star s2 = s2 := by simp [s2]
    let Hmat : Matrix (Fin n) (Fin n) ℂ := fun i j =>
      if i = a ∧ j = a then s2⁻¹
      else if i = a ∧ j = c then s2⁻¹
      else if i = c ∧ j = a then s2⁻¹
      else if i = c ∧ j = c then -s2⁻¹
      else if i ≠ a ∧ i ≠ c ∧ i = j then 1
      else 0
    let HU : Matrix.unitaryGroup (Fin n) ℂ := ⟨Hmat, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      by_cases hia : i = a <;> by_cases hic : i = c <;> by_cases hja : j = a <;> by_cases hjc : j = c
      all_goals
        try (exfalso; exact absurd (hia.symm.trans hic) hne)
        try (exfalso; exact absurd (hja.symm.trans hjc) hne)
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hia, hka, hkc])]
        simp only [Hmat, hia, hja, hne.symm, ↓reduceIte, and_self, true_and, star_inv₀, hs2_st]
        calc s2⁻¹ * s2⁻¹ + s2⁻¹ * s2⁻¹ = 2 * (s2 ^ 2)⁻¹ := by ring
          _ = 1 := by rw [hs2_sq]; norm_num
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hia, hka, hkc])]
        simp [Hmat, hia, hjc, hne, hne.symm, hs2_st]
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hia, hka, hkc])]
        simp [Hmat, hia, hja, hjc, hne, hne.symm, Ne.symm hja]
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hic, hka, hkc])]
        simp [Hmat, hic, hja, hne, hne.symm, hs2_st]
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hic, hka, hkc])]
        simp only [Hmat, hic, hjc, hne, hne.symm, ↓reduceIte, and_self, true_and, false_and, star_neg,
          star_inv₀, hs2_st, neg_mul_neg]
        calc s2⁻¹ * s2⁻¹ + s2⁻¹ * s2⁻¹ = 2 * (s2 ^ 2)⁻¹ := by ring
          _ = 1 := by rw [hs2_sq]; norm_num
      · rw [hsplit _ (fun k hka hkc => by simp [Hmat, hic, hka, hkc])]
        simp [Hmat, hic, hja, hjc, hne, hne.symm, Ne.symm hjc]
      · rw [Finset.sum_eq_single i]
        · simp [Hmat, hia, hic, hja]
        · intro k _ hki; simp [Hmat, hia, hic, hki.symm]
        · intro h; exact absurd (mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · simp [Hmat, hia, hic, hjc]
        · intro k _ hki; simp [Hmat, hia, hic, hki.symm]
        · intro h; exact absurd (mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · simp [Hmat, hia, hic, hja, hjc]
          by_cases hij : i = j <;> simp [hij, Eq.comm]
        · intro k _ hki; simp [Hmat, hia, hic, hki.symm]
        · intro h; exact absurd (mem_univ i) h⟩
    have hHU_a : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        (HU * U).1 a 0 = s2⁻¹ * (U.1 a 0 + U.1 c 0) := by
      intro U
      change (Hmat * U.1) a 0 = s2⁻¹ * (U.1 a 0 + U.1 c 0)
      rw [Matrix.mul_apply]
      have hz : ∀ k : Fin n, k ≠ a → k ≠ c → Hmat a k * U.1 k 0 = 0 :=
        fun k hka hkc => by simp [Hmat, hka, hkc]
      rw [hsplit _ hz]
      simp [Hmat, hne.symm]; ring
    have hinv := integral_mul_left_eq_self (μ := μ)
      (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 a 0 * star (U.1 a 0) * U.1 a 0 * star (U.1 a 0)) HU
    let q (x₁ x₂ x₃ x₄ : Fin n) (U : Matrix.unitaryGroup (Fin n) ℂ) : ℂ :=
      U.1 x₁ 0 * star (U.1 x₂ 0) * U.1 x₃ 0 * star (U.1 x₄ 0)
    have hs4_inv : (s2⁻¹ : ℂ) ^ 4 = (4 : ℂ)⁻¹ := by
      have hs4 : s2 ^ 4 = 4 := by linear_combination (s2 ^ 2 + 2) * hs2_sq
      rw [inv_pow, hs4]
    have hexp : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
        (HU * U).1 a 0 * star ((HU * U).1 a 0) * (HU * U).1 a 0 * star ((HU * U).1 a 0) =
        (4 : ℂ)⁻¹ * (
          q a a a a U + q c c c c U + 4 * q a a c c U +
          q a c a c U + q c a c a U +
          2 * q a a a c U + 2 * q a a c a U + 2 * q a c c c U + 2 * q c a c c U) := by
      intro U
      simp only [hHU_a, star_mul', star_add, star_inv₀, hs2_st]
      calc (s2⁻¹ * (U.1 a 0 + U.1 c 0)) * (s2⁻¹ * (star (U.1 a 0) + star (U.1 c 0))) *
            (s2⁻¹ * (U.1 a 0 + U.1 c 0)) * (s2⁻¹ * (star (U.1 a 0) + star (U.1 c 0)))
          = (s2⁻¹ : ℂ) ^ 4 * ((U.1 a 0 + U.1 c 0) * (star (U.1 a 0) + star (U.1 c 0)) *
              (U.1 a 0 + U.1 c 0) * (star (U.1 a 0) + star (U.1 c 0))) := by ring
        _ = (4 : ℂ)⁻¹ * (
            q a a a a U + q c c c c U + 4 * q a a c c U +
            q a c a c U + q c a c a U +
            2 * q a a a c U + 2 * q a a c a U + 2 * q a c c c U + 2 * q c a c c U) := by
          rw [hs4_inv]; simp only [q]; ring
    have hi : ∀ x₁ x₂ x₃ x₄, Integrable (q x₁ x₂ x₃ x₄) μ :=
      fun x₁ x₂ x₃ x₄ => integrable_unitaryGroup μ _ ((((hcont_u x₁).mul (hcont_u x₂).star).mul (hcont_u x₃)).mul (hcont_u x₄).star)
    have hinv_exp : ∫ U, (4 : ℂ)⁻¹ * (
        q a a a a U + q c c c c U + 4 * q a a c c U +
        q a c a c U + q c a c a U +
        2 * q a a a c U + 2 * q a a c a U + 2 * q a c c c U + 2 * q c a c c U) ∂μ =
        ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 a 0 * star (U.1 a 0) ∂μ := by
      simpa only [hexp] using hinv
    rw [integral_const_mul] at hinv_exp
    have hz1 : ∫ U, q a c a c U ∂μ = 0 := h2_off a c a c (fun h => hne h.1) (fun h => hne h.1)
    have hz2 : ∫ U, q c a c a U ∂μ = 0 := h2_off c a c a (fun h => hne h.1.symm) (fun h => hne h.1.symm)
    have hz3 : ∫ U, q a a a c U ∂μ = 0 := h2_off a a a c (fun h => hne h.2) (fun h => hne h.1)
    have hz4 : ∫ U, q a a c a U ∂μ = 0 := h2_off a a c a (fun h => hne h.2.symm) (fun h => hne h.2.symm)
    have hz5 : ∫ U, q a c c c U ∂μ = 0 := h2_off a c c c (fun h => hne h.1) (fun h => hne h.1)
    have hz6 : ∫ U, q c a c c U ∂μ = 0 := h2_off c a c c (fun h => hne h.1.symm) (fun h => hne h.2.symm)
    have hsplit_int : ∫ U, (q a a a a U + q c c c c U + 4 * q a a c c U +
        q a c a c U + q c a c a U +
        2 * q a a a c U + 2 * q a a c a U + 2 * q a c c c U + 2 * q c a c c U) ∂μ =
        A + A + 4 * ∫ U, q a a c c U ∂μ := by
      have hi1 : Integrable (fun U => q a a a a U + q c c c c U) μ := (hi a a a a).add (hi c c c c)
      have hi2 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U) μ :=
        hi1.add ((hi a a c c).const_mul 4)
      have hi3 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U + q a c a c U) μ :=
        hi2.add (hi a c a c)
      have hi4 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U + q a c a c U + q c a c a U) μ :=
        hi3.add (hi c a c a)
      have hi5 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U + q a c a c U + q c a c a U +
          2 * q a a a c U) μ := hi4.add ((hi a a a c).const_mul 2)
      have hi6 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U + q a c a c U + q c a c a U +
          2 * q a a a c U + 2 * q a a c a U) μ := hi5.add ((hi a a c a).const_mul 2)
      have hi7 : Integrable (fun U => q a a a a U + q c c c c U + 4 * q a a c c U + q a c a c U + q c a c a U +
          2 * q a a a c U + 2 * q a a c a U + 2 * q a c c c U) μ := hi6.add ((hi a c c c).const_mul 2)
      rw [integral_add hi7 ((hi c a c c).const_mul 2),
          integral_add hi6 ((hi a c c c).const_mul 2),
          integral_add hi5 ((hi a a c a).const_mul 2),
          integral_add hi4 ((hi a a a c).const_mul 2),
          integral_add hi3 (hi c a c a),
          integral_add hi2 (hi a c a c),
          integral_add hi1 ((hi a a c c).const_mul 4),
          integral_add (hi a a a a) (hi c c c c),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul,
          hz1, hz2, hz3, hz4, hz5, hz6,
          h2_diag a, h2_diag c]
      ring
    rw [hsplit_int] at hinv_exp
    have hda' : ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 a 0 * star (U.1 a 0) ∂μ = A := h2_diag a
    rw [hda'] at hinv_exp
    linear_combination -2 * hinv_exp
  have hA_val : A = 2 / ((n : ℂ) * ((n : ℂ) + 1)) := by
    have hrow : ∀ a : Fin n, ∑ c : Fin n, ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) ∂μ =
        ((n : ℂ) + 1) / 2 * A := by
      intro a
      rw [← Finset.add_sum_erase _ _ (mem_univ a), h2_diag a]
      have her : ∀ c ∈ univ.erase a,
          ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) ∂μ = A / 2 := by
        intro c hc
        have h := h2_pair a c (mem_erase.mp hc).1.symm
        linear_combination -h / 2
      rw [Finset.sum_congr rfl her, sum_const, card_erase_of_mem (mem_univ a), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn_pos, Nat.cast_one]
      ring
    simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2_sum
    field_simp [hn_ne, hn1_ne]
    linear_combination 2 * h2_sum
  refine ⟨μ, hprob, h1, fun a b c d => ?_⟩
  by_cases h12 : a = b ∧ c = d
  · rcases h12 with ⟨rfl, rfl⟩
    by_cases hac : a = c
    · subst hac; simp only [↓reduceIte, and_self]; rw [h2_diag a, hA_val]; ring
    · simp only [↓reduceIte, hac, Ne.symm hac, and_self, add_zero]
      have hp := h2_pair a c hac
      linear_combination (hA_val - hp) / 2
  · by_cases h13 : a = d ∧ c = b
    · rcases h13 with ⟨rfl, rfl⟩
      have hac : a ≠ c := fun h => h12 ⟨h, h.symm⟩
      simp only [↓reduceIte, hac, Ne.symm hac, and_self, zero_add]
      have hcomm : (∫ U, U.1 a 0 * star (U.1 c 0) * U.1 c 0 * star (U.1 a 0) ∂μ) =
          ∫ U, U.1 a 0 * star (U.1 a 0) * U.1 c 0 * star (U.1 c 0) ∂μ := by
        congr 1; ext U; ring
      rw [hcomm]
      have hp := h2_pair a c hac
      linear_combination (hA_val - hp) / 2
    · rw [if_neg h12, if_neg h13, zero_add, zero_div]
      exact h2_off a b c d h12 h13

/-! ## Section 3: Schmidt duality, eight projections, and Cauchy--Schwarz -/

/-- Projection operator `P_D^{(ε)}` (`false` = `I - J_D/n`, `true` = `J_D/n`) on `Fin n × Fin n`. -/
private def projJ (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

private def projP (n : ℕ) (ε : Bool) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  if ε then (1 / (n : ℂ)) • projJ n else 1 - (1 / (n : ℂ)) • projJ n

private lemma projP_conj_mul_self {n : ℕ} (hn : 1 ≤ n) (ε : Bool) :
    (projP n ε)ᴴ * projP n ε = projP n ε := by
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hJh : (projJ n)ᴴ = projJ n := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [projJ, Matrix.conjTranspose_apply, and_comm]
  have hJ2 : projJ n * projJ n = (n : ℂ) • projJ n := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [projJ, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b <;> by_cases hcd : c = d
    · simp [hab, hcd]
    · simp [hab, hcd]
    · simp [hab, hcd]
    · simp [hab, hcd]
  cases ε
  · simp only [projP, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hJh, star_div₀, star_one, Complex.star_def,
      Complex.conj_natCast, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, hJ2, smul_smul]
    have hc : (1 / (n : ℂ)) * ((1 / (n : ℂ)) * (n : ℂ)) = 1 / (n : ℂ) := by field_simp [hn_ne]
    rw [hc]; ext p q; simp [Matrix.sub_apply]
  · simp only [projP, ↓reduceIte, Matrix.conjTranspose_smul, hJh, star_div₀, star_one,
      Complex.star_def, Complex.conj_natCast, Matrix.smul_mul, Matrix.mul_smul, hJ2, smul_smul]
    congr 1; field_simp [hn_ne]

/-- Expectation `⟨J_S⟩ = ‖V_S V_Sᴴ‖_2^2` for `S ⊆ {P, Q, A, B, C}` encoded by five booleans.
Each factor `D` contributes index quadruple `(t₀, t₁, t₀, t₁)` when `eD = true` and
`(t₀, t₀, t₁, t₁)` when `eD = false`, so Schmidt duality `S ↔ Sᶜ` swaps factors 2 and 3. -/
private def gramSq {nA nB nC r : ℕ}
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (eP eQ eA eB eC : Bool) : ℂ :=
  ∑ α₀ : Fin r, ∑ α₁ : Fin r, ∑ β₀ : Fin r, ∑ β₁ : Fin r,
  ∑ a₀ : Fin nA, ∑ a₁ : Fin nA, ∑ b₀ : Fin nB, ∑ b₁ : Fin nB, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
    M a₀ b₀ c₀ α₀ β₀ *
    star (M (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀)
            (if eP then α₁ else α₀) (if eQ then β₁ else β₀)) *
    star (M (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁)
            (if eP then α₀ else α₁) (if eQ then β₀ else β₁)) *
    M a₁ b₁ c₁ α₁ β₁

/-- Equation (3.4): Schmidt duality `⟨J_{Sᶜ}⟩ = ⟨J_S⟩` by swapping the two conjugated factors. -/
private lemma gramSq_compl {nA nB nC r : ℕ}
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (eP eQ eA eB eC : Bool) :
    gramSq M (!eP) (!eQ) (!eA) (!eB) (!eC) = gramSq M eP eQ eA eB eC := by
  simp only [gramSq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c₀ _ => sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α₀ _ => sum_congr rfl fun α₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun β₀ _ => sum_congr rfl fun β₁ _ => ?_
  cases eP <;> cases eQ <;> cases eA <;> cases eB <;> cases eC <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring

private def jMat (n : ℕ) (e : Bool) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  if e then projJ n else 1

/-- Quadratic-form formula linking `⟨J_P J_S⟩` and `⟨J_Q J_S⟩` to `jMat` Kronecker products. -/
private lemma quadForm_jMat {nA nB nC r : ℕ}
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (eA eB eC : Bool) :
    (∑ β₀ : Fin r, ∑ β₁ : Fin r,
      let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
        fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ α : Fin r, M a b c α β₀ * star (M a' b' c' α β₁)
      star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y) =
      gramSq M true false eA eB eC ∧
    (∑ α₀ : Fin r, ∑ α₁ : Fin r,
      let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
        fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ β : Fin r, M a b c α₀ β * star (M a' b' c' α₁ β)
      star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y) =
      gramSq M false true eA eB eC := by
  have h1D : ∀ {n : ℕ} (e : Bool) (g : Fin n → Fin n → Fin n → Fin n → ℂ),
      (∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, jMat n e x y * g x.1 x.2 y.1 y.2) =
      ∑ t₀ : Fin n, ∑ t₁ : Fin n, g (if e then t₁ else t₀) (if e then t₁ else t₁) t₀ (if e then t₀ else t₁) := by
    intro n e g
    simp only [Fintype.sum_prod_type]
    cases e
    · simp only [jMat, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq, ite_mul,
        one_mul, zero_mul]
      refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_eq_single t₀ (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
            (fun h => absurd (mem_univ t₀) h),
          Finset.sum_eq_single t₁ (fun b _ hb => by simp [Ne.symm hb])
            (fun h => absurd (mem_univ t₁) h)]
      simp
    · simp only [jMat, ↓reduceIte, projJ, ite_mul, one_mul, zero_mul]
      have hl : ∀ a : Fin n, ∑ a' : Fin n, ∑ b : Fin n, ∑ b' : Fin n,
          (if a = a' ∧ b = b' then g a a' b b' else 0) = ∑ b : Fin n, g a a b b := by
        intro a
        rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha'])
              (fun h => absurd (mem_univ a) h)]
        refine sum_congr rfl fun b _ => by simp
      simp_rw [hl]
      exact Finset.sum_comm
  -- Apply `h1D` on `C`, `B`, `A` in succession.
  have hmain : ∀ (F : Fin r → Fin nA → Fin nB → Fin nC → Fin r → ℂ),
      (∑ u₀ : Fin r, ∑ u₁ : Fin r,
        ∑ xA : Fin nA × Fin nA, ∑ xB : Fin nB × Fin nB, ∑ xC : Fin nC × Fin nC,
        ∑ yA : Fin nA × Fin nA, ∑ yB : Fin nB × Fin nB, ∑ yC : Fin nC × Fin nC,
          jMat nA eA xA yA * (jMat nB eB xB yB * jMat nC eC xC yC) *
          (∑ α₁ : Fin r, star (F α₁ xA.1 xB.1 xC.1 u₀) * F α₁ xA.2 xB.2 xC.2 u₁) *
          (∑ α₀ : Fin r, F α₀ yA.1 yB.1 yC.1 u₀ * star (F α₀ yA.2 yB.2 yC.2 u₁))) =
      ∑ α₀ : Fin r, ∑ α₁ : Fin r, ∑ u₀ : Fin r, ∑ u₁ : Fin r,
      ∑ a₀ : Fin nA, ∑ a₁ : Fin nA, ∑ b₀ : Fin nB, ∑ b₁ : Fin nB, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
        F α₀ a₀ b₀ c₀ u₀ *
        star (F α₁ (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀) u₀) *
        star (F α₀ (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁) u₁) *
        F α₁ a₁ b₁ c₁ u₁ := by
    intro F
    have hinner : ∀ u₀ u₁ : Fin r,
        (∑ xA : Fin nA × Fin nA, ∑ xB : Fin nB × Fin nB, ∑ xC : Fin nC × Fin nC,
          ∑ yA : Fin nA × Fin nA, ∑ yB : Fin nB × Fin nB, ∑ yC : Fin nC × Fin nC,
            jMat nA eA xA yA * (jMat nB eB xB yB * jMat nC eC xC yC) *
            (∑ α₁ : Fin r, star (F α₁ xA.1 xB.1 xC.1 u₀) * F α₁ xA.2 xB.2 xC.2 u₁) *
            (∑ α₀ : Fin r, F α₀ yA.1 yB.1 yC.1 u₀ * star (F α₀ yA.2 yB.2 yC.2 u₁))) =
        ∑ a₀ : Fin nA, ∑ a₁ : Fin nA, ∑ b₀ : Fin nB, ∑ b₁ : Fin nB, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
          ∑ α₀ : Fin r, ∑ α₁ : Fin r,
            F α₀ a₀ b₀ c₀ u₀ *
            star (F α₁ (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀) u₀) *
            star (F α₀ (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁) u₁) *
            F α₁ a₁ b₁ c₁ u₁ := by
      intro u₀ u₁
      let G (xa₁ xa₂ ya₁ ya₂ : Fin nA) (xb₁ xb₂ yb₁ yb₂ : Fin nB) (xc₁ xc₂ yc₁ yc₂ : Fin nC) : ℂ :=
        (∑ α₁ : Fin r, star (F α₁ xa₁ xb₁ xc₁ u₀) * F α₁ xa₂ xb₂ xc₂ u₁) *
        (∑ α₀ : Fin r, F α₀ ya₁ yb₁ yc₁ u₀ * star (F α₀ ya₂ yb₂ yc₂ u₁))
      have hstep1 : ∀ (xA : Fin nA × Fin nA) (xB : Fin nB × Fin nB)
          (yA : Fin nA × Fin nA) (yB : Fin nB × Fin nB),
          (∑ xC : Fin nC × Fin nC, ∑ yC : Fin nC × Fin nC,
            jMat nC eC xC yC * G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2 xC.1 xC.2 yC.1 yC.2) =
          ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
            G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2 (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁) :=
        fun xA xB yA yB => by simpa [ite_self] using h1D eC (G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2)
      calc _ = ∑ xA, ∑ yA, jMat nA eA xA yA *
                (∑ xB, ∑ yB, jMat nB eB xB yB *
                  (∑ xC, ∑ yC, jMat nC eC xC yC * G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2 xC.1 xC.2 yC.1 yC.2)) := by
            simp only [Finset.mul_sum]
            refine sum_congr rfl fun xA _ => ?_
            simp_rw [Finset.sum_comm (s := (univ : Finset (Fin nC × Fin nC))) (t := (univ : Finset (Fin nA × Fin nA)))]
            simp_rw [Finset.sum_comm (s := (univ : Finset (Fin nB × Fin nB))) (t := (univ : Finset (Fin nA × Fin nA)))]
            refine sum_congr rfl fun yA _ => ?_
            refine sum_congr rfl fun xB _ => ?_
            simp_rw [Finset.sum_comm (s := (univ : Finset (Fin nC × Fin nC))) (t := (univ : Finset (Fin nB × Fin nB)))]
            refine sum_congr rfl fun yB _ => sum_congr rfl fun xC _ => sum_congr rfl fun yC _ => ?_
            dsimp only [G]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = ∑ xA, ∑ yA, jMat nA eA xA yA *
              (∑ xB, ∑ yB, jMat nB eB xB yB *
                ∑ c₀, ∑ c₁, G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2 (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁)) := by
            simp_rw [hstep1]
        _ = ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁,
              G (if eA then a₁ else a₀) a₁ a₀ (if eA then a₀ else a₁)
                (if eB then b₁ else b₀) b₁ b₀ (if eB then b₀ else b₁)
                (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁) := by
            have hB : ∀ xA yA : Fin nA × Fin nA,
                (∑ xB : Fin nB × Fin nB, ∑ yB : Fin nB × Fin nB, jMat nB eB xB yB *
                  ∑ c₀, ∑ c₁, G xA.1 xA.2 yA.1 yA.2 xB.1 xB.2 yB.1 yB.2 (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁)) =
                ∑ b₀ : Fin nB, ∑ b₁ : Fin nB, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
                  G xA.1 xA.2 yA.1 yA.2 (if eB then b₁ else b₀) b₁ b₀ (if eB then b₀ else b₁)
                    (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁) := by
              intro xA yA
              have hb := h1D eB (fun xb₁ xb₂ yb₁ yb₂ =>
                ∑ c₀, ∑ c₁, G xA.1 xA.2 yA.1 yA.2 xb₁ xb₂ yb₁ yb₂ (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁))
              simpa [ite_self] using hb
            rw [Finset.sum_congr rfl fun xA _ => Finset.sum_congr rfl fun yA _ =>
              congrArg (jMat nA eA xA yA * ·) (hB xA yA)]
            have ha := h1D eA (fun xa₁ xa₂ ya₁ ya₂ =>
              ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁, G xa₁ xa₂ ya₁ ya₂ (if eB then b₁ else b₀) b₁ b₀ (if eB then b₀ else b₁)
                (if eC then c₁ else c₀) c₁ c₀ (if eC then c₀ else c₁))
            simpa [ite_self] using ha
        _ = ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁, ∑ α₀, ∑ α₁,
              F α₀ a₀ b₀ c₀ u₀ *
              star (F α₁ (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀) u₀) *
              star (F α₀ (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁) u₁) *
              F α₁ a₁ b₁ c₁ u₁ := by
            refine sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ =>
              sum_congr rfl fun b₀ _ => sum_congr rfl fun b₁ _ =>
              sum_congr rfl fun c₀ _ => sum_congr rfl fun c₁ _ => ?_
            simp only [G, Finset.mul_sum]
            refine sum_congr rfl fun α₀ _ => ?_
            rw [Finset.sum_mul]
            refine sum_congr rfl fun α₁ _ => by ring
    calc _ = ∑ u₀, ∑ u₁, ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁, ∑ α₀, ∑ α₁,
              F α₀ a₀ b₀ c₀ u₀ *
              star (F α₁ (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀) u₀) *
              star (F α₀ (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁) u₁) *
              F α₁ a₁ b₁ c₁ u₁ := sum_congr rfl fun u₀ _ => sum_congr rfl fun u₁ _ => hinner u₀ u₁
      _ = _ := by
          simp only [← Fintype.sum_prod_type']
          let e : (Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC × Fin r × Fin r) ≃
                  (Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) :=
            { toFun := fun ⟨u₀, u₁, a₀, a₁, b₀, b₁, c₀, c₁, α₀, α₁⟩ => ⟨α₀, α₁, u₀, u₁, a₀, a₁, b₀, b₁, c₀, c₁⟩
              invFun := fun ⟨α₀, α₁, u₀, u₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ => ⟨u₀, u₁, a₀, a₁, b₀, b₁, c₀, c₁, α₀, α₁⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hdot : ∀ (F : Fin r → Fin nA → Fin nB → Fin nC → Fin r → ℂ) (u₀ u₁ : Fin r),
      (let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
        fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ α : Fin r, F α a b c u₀ * star (F α a' b' c' u₁)
       star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y) =
      ∑ xA : Fin nA × Fin nA, ∑ xB : Fin nB × Fin nB, ∑ xC : Fin nC × Fin nC,
      ∑ yA : Fin nA × Fin nA, ∑ yB : Fin nB × Fin nB, ∑ yC : Fin nC × Fin nC,
        jMat nA eA xA yA * (jMat nB eB xB yB * jMat nC eC xC yC) *
        (∑ α₁ : Fin r, star (F α₁ xA.1 xB.1 xC.1 u₀) * F α₁ xA.2 xB.2 xC.2 u₁) *
        (∑ α₀ : Fin r, F α₀ yA.1 yB.1 yC.1 u₀ * star (F α₀ yA.2 yB.2 yC.2 u₁)) := by
    intro F u₀ u₁
    dsimp only
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun xA _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun xB _ => ?_
    refine sum_congr rfl fun xC _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin nB × Fin nB) (α₂ := Fin nC × Fin nC)]
    simp only [Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun yA _ => sum_congr rfl fun yB _ => sum_congr rfl fun yC _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  constructor
  · have h := hmain (fun α a b c β => M a b c α β)
    refine (Finset.sum_congr rfl fun β₀ _ => Finset.sum_congr rfl fun β₁ _ =>
      hdot (fun α a b c β => M a b c α β) β₀ β₁).trans ?_
    exact h.trans (by simp only [gramSq, ↓reduceIte, Bool.false_eq_true])
  · have h := hmain (fun β a b c α => M a b c α β)
    have hsw : (∑ β₀ : Fin r, ∑ β₁ : Fin r, ∑ α₀ : Fin r, ∑ α₁ : Fin r,
        ∑ a₀ : Fin nA, ∑ a₁ : Fin nA, ∑ b₀ : Fin nB, ∑ b₁ : Fin nB, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
          M a₀ b₀ c₀ α₀ β₀ *
          star (M (if eA then a₁ else a₀) (if eB then b₁ else b₀) (if eC then c₁ else c₀) α₀ β₁) *
          star (M (if eA then a₀ else a₁) (if eB then b₀ else b₁) (if eC then c₀ else c₁) α₁ β₀) *
          M a₁ b₁ c₁ α₁ β₁) = gramSq M false true eA eB eC := by
      simp only [gramSq, Bool.false_eq_true, ↓reduceIte, ← Fintype.sum_prod_type']
      let e : (Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) ≃
              (Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) :=
        { toFun := fun ⟨β₀, β₁, α₀, α₁, rest⟩ => ⟨α₀, α₁, β₀, β₁, rest⟩
          invFun := fun ⟨α₀, α₁, β₀, β₁, rest⟩ => ⟨β₀, β₁, α₀, α₁, rest⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    refine (Finset.sum_congr rfl fun α₀ _ => Finset.sum_congr rfl fun α₁ _ =>
      hdot (fun β a b c α => M a b c α β) α₀ α₁).trans ?_
    exact h.trans hsw

/-- Nonnegativity of `⟨(J_P + J_Q) P_ε⟩.re` for every `ε = (εA, εB, εC) ∈ Bool³`. -/
private lemma proj_expect_nonneg {nA nB nC r : ℕ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (εA εB εC : Bool) :
    let P3 := projP nA εA ⊗ₖ (projP nB εB ⊗ₖ projP nC εC)
    0 ≤ (∑ β₀ : Fin r, ∑ β₁ : Fin r,
      let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
        fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ α : Fin r, M a b c α β₀ * star (M a' b' c' α β₁)
      (star y ⬝ᵥ P3.mulVec y).re) +
    (∑ α₀ : Fin r, ∑ α₁ : Fin r,
      let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
        fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ β : Fin r, M a b c α₀ β * star (M a' b' c' α₁ β)
      (star y ⬝ᵥ P3.mulVec y).re) := by
  intro P3
  have hP3 : P3ᴴ * P3 = P3 := by
    simp only [P3, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      projP_conj_mul_self hA, projP_conj_mul_self hB, projP_conj_mul_self hC]
  have hvec_nn : ∀ y, 0 ≤ (star y ⬝ᵥ P3.mulVec y).re := by
    intro y
    rw [← hP3, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hst : star y ᵥ* P3ᴴ = star (P3.mulVec y) := by
      ext x; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hst]
    have h_sq (z : ℂ) : 0 ≤ (star z * z).re := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
    rw [dotProduct, Complex.re_sum]
    exact sum_nonneg fun _ _ => h_sq _
  simpa using add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hvec_nn _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hvec_nn _)

/-- Multilinear expansion of `(P_A(εA) ⊗ P_B(εB) ⊗ P_C(εC))` gives (3.7)--(3.9). -/
private lemma proj_inequalities {nA nB nC r : ℕ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC)
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ) :
    let g (eA eB eC : Bool) : ℝ := (gramSq M true false eA eB eC + gramSq M false true eA eB eC).re
    let η := g false false false
    let XA := g true false false
    let XB := g false true false
    let XC := g false false true
    0 ≤ rhsP000 (nA : ℝ) nB nC η XA XB XC ∧
    0 ≤ rhsP100 (nB : ℝ) nC η XA XB XC ∧
    0 ≤ rhsP010 (nA : ℝ) nC η XA XB XC ∧
    (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, (gramSq M true false eA eB eC).re) = η + XA + XB + XC := by
  intro g η XA XB XC
  have hnA : (nA : ℂ) ≠ 0 := by exact_mod_cast (show nA ≠ 0 by omega)
  have hnB : (nB : ℂ) ≠ 0 := by exact_mod_cast (show nB ≠ 0 by omega)
  have hnC : (nC : ℂ) ≠ 0 := by exact_mod_cast (show nC ≠ 0 by omega)
  -- Express `g` at complements via `gramSq_compl`.
  have hg_sym : ∀ eA eB eC : Bool, g (!eA) (!eB) (!eC) = g eA eB eC := by
    intro eA eB eC; simp only [g]
    rw [gramSq_compl M true false eA eB eC |>.symm, gramSq_compl M false true eA eB eC |>.symm]
    simp [add_comm]
  have hsum_lam : (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, (gramSq M true false eA eB eC).re) =
      η + XA + XB + XC := by
    have hpair : ∀ eA eB eC : Bool,
        gramSq M true false (!eA) (!eB) (!eC) = gramSq M false true eA eB eC := by
      intro eA eB eC
      simpa using gramSq_compl M false true eA eB eC
    simp only [Fintype.sum_bool, η, XA, XB, XC, g, Complex.add_re]
    have h1 := congrArg Complex.re (hpair false false false)
    have h2 := congrArg Complex.re (hpair true false false)
    have h3 := congrArg Complex.re (hpair false true false)
    have h4 := congrArg Complex.re (hpair false false true)
    simp only [Bool.not_false, Bool.not_true] at h1 h2 h3 h4
    linarith
  -- Write `projP n ε = (if ε then 0 else 1) • jMat n false + (if ε then 1/n else -1/n) • jMat n true`.
  let coeff (n : ℕ) (ε e : Bool) : ℂ :=
    match ε, e with
    | false, false => 1
    | false, true => -(1 / (n : ℂ))
    | true, false => 0
    | true, true => 1 / (n : ℂ)
  have hproj_eq : ∀ (n : ℕ) (ε : Bool),
      projP n ε = coeff n ε false • jMat n false + coeff n ε true • jMat n true := by
    intro n ε; cases ε <;> simp [projP, coeff, jMat, sub_eq_add_neg, neg_smul]
  have hexp : ∀ (εA εB εC : Bool),
      0 ≤ (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool,
        (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC).re * g eA eB eC) := by
    intro εA εB εC
    have hnn := proj_expect_nonneg hA hB hC M εA εB εC
    have hcre : ∀ (n : ℕ) (ε e : Bool), coeff n ε e = ((coeff n ε e).re : ℂ) := by
      intro n ε e; cases ε <;> cases e <;> simp [coeff]
    have hP_exp : ∀ y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ,
        star y ⬝ᵥ (projP nA εA ⊗ₖ (projP nB εB ⊗ₖ projP nC εC)).mulVec y =
        ∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool,
          (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) *
            (star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y) := by
      intro y
      rw [hproj_eq nA εA, hproj_eq nB εB, hproj_eq nC εC]
      simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
        Matrix.kronecker_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, Fintype.sum_bool]
      ring
    simp_rw [hP_exp] at hnn
    have hreal : ∀ eA eB eC : Bool,
        ((coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) *
          (gramSq M true false eA eB eC + gramSq M false true eA eB eC)).re =
        (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC).re * g eA eB eC := by
      intro eA eB eC
      rw [hcre nA εA eA, hcre nB εB eB, hcre nC εC eC]
      simp [g]
    have hpull : (∑ β₀ : Fin r, ∑ β₁ : Fin r,
          (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool,
            (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) *
              (let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
                fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ α : Fin r, M a b c α β₀ * star (M a' b' c' α β₁)
               star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y)).re) +
        (∑ α₀ : Fin r, ∑ α₁ : Fin r,
          (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool,
            (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) *
              (let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
                fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ β : Fin r, M a b c α₀ β * star (M a' b' c' α₁ β)
               star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y)).re) =
        ∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool,
          (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC).re * g eA eB eC := by
      have hcomm3 : ∀ (F : Fin r → Fin r → Bool → Bool → Bool → ℂ),
          (∑ p : Fin r, ∑ q : Fin r, (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, F p q eA eB eC).re) =
          (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, ∑ p : Fin r, ∑ q : Fin r, F p q eA eB eC).re := by
        intro F
        simp_rw [← Complex.re_sum]
        congr 1
        simp_rw [Fintype.sum_bool]
        simp only [Finset.sum_add_distrib]
      have hq1 : ∀ eA eB eC : Bool,
          (∑ β₀ : Fin r, ∑ β₁ : Fin r,
            coeff nA εA eA * coeff nB εB eB * coeff nC εC eC *
              (let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
                fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ α : Fin r, M a b c α β₀ * star (M a' b' c' α β₁)
               star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y)) =
          (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) * gramSq M true false eA eB eC := by
        intro eA eB eC; simp_rw [← Finset.mul_sum]; rw [(quadForm_jMat M eA eB eC).1]
      have hq2 : ∀ eA eB eC : Bool,
          (∑ α₀ : Fin r, ∑ α₁ : Fin r,
            coeff nA εA eA * coeff nB εB eB * coeff nC εC eC *
              (let y : (Fin nA × Fin nA) × (Fin nB × Fin nB) × (Fin nC × Fin nC) → ℂ :=
                fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩ => ∑ β : Fin r, M a b c α₀ β * star (M a' b' c' α₁ β)
               star y ⬝ᵥ (jMat nA eA ⊗ₖ (jMat nB eB ⊗ₖ jMat nC eC)).mulVec y)) =
          (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC) * gramSq M false true eA eB eC := by
        intro eA eB eC; simp_rw [← Finset.mul_sum]; rw [(quadForm_jMat M eA eB eC).2]
      rw [hcomm3 _, hcomm3 _]
      simp_rw [hq1, hq2]
      rw [← Complex.add_re, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun eA _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun eB _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun eC _ => hreal eA eB eC
    linarith
  have h000 := hexp false false false
  have h100 := hexp true false false
  have h010 := hexp false true false
  have hprod_pos : (0 : ℝ) < (nA : ℝ) * nB * nC := by positivity
  have hs000 : g true true true = η := by simpa using hg_sym false false false
  have hs011 : g false true true = XA := by simpa using hg_sym true false false
  have hs101 : g true false true = XB := by simpa using hg_sym false true false
  have hs110 : g true true false = XC := by simpa using hg_sym false false true
  have hnAr : (nA : ℝ) ≠ 0 := by positivity
  have hnBr : (nB : ℝ) ≠ 0 := by positivity
  have hnCr : (nC : ℝ) ≠ 0 := by positivity
  have hcoeff_re : ∀ (n : ℕ) (ε e : Bool), (coeff n ε e).re =
      match ε, e with
      | false, false => 1
      | false, true  => -(n : ℝ)⁻¹
      | true,  false => 0
      | true,  true  => (n : ℝ)⁻¹ := by
    intro n ε e; cases ε <;> cases e <;> simp [coeff]
  have hcoeff_re_mul : ∀ (εA εB εC eA eB eC : Bool),
      (coeff nA εA eA * coeff nB εB eB * coeff nC εC eC).re =
      (coeff nA εA eA).re * (coeff nB εB eB).re * (coeff nC εC eC).re := by
    intro εA εB εC eA eB eC
    have hcre : ∀ (n : ℕ) (ε e : Bool), coeff n ε e = ((coeff n ε e).re : ℂ) := by
      intro n ε e; cases ε <;> cases e <;> simp [coeff]
    rw [hcre nA εA eA, hcre nB εB eB, hcre nC εC eC]
    norm_cast
  refine ⟨?_, ?_, ?_, hsum_lam⟩
  · have hm := mul_nonneg hprod_pos.le h000
    simp only [Fintype.sum_bool, hcoeff_re_mul, hcoeff_re, hs000, hs011, hs101, hs110,
      rhsP000, η, XA, XB, XC] at hm ⊢
    have : (nA : ℝ) * nB * nC *
        (g false false false * (-(nA : ℝ)⁻¹ * -(nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
         g false false true * (-(nA : ℝ)⁻¹ * -(nB : ℝ)⁻¹ * 1) +
         g false true false * (-(nA : ℝ)⁻¹ * 1 * -(nC : ℝ)⁻¹) +
         g true false false * (-(nA : ℝ)⁻¹ * 1 * 1) +
         g true false false * (1 * -(nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
         g false true false * (1 * -(nB : ℝ)⁻¹ * 1) +
         g false false true * (1 * 1 * -(nC : ℝ)⁻¹) +
         g false false false * (1 * 1 * 1)) =
        ((nA : ℝ) * nB * nC - 1) * g false false false - (nB * nC - nA) * g true false false -
        (nA * nC - nB) * g false true false - (nA * nB - nC) * g false false true := by
      field_simp [hnAr, hnBr, hnCr]; ring
    linarith
  · have hm := mul_nonneg hprod_pos.le h100
    simp only [Fintype.sum_bool, hcoeff_re_mul, hcoeff_re, hs000, hs011, hs101, hs110,
      rhsP100, η, XA, XB, XC] at hm ⊢
    have : (nA : ℝ) * nB * nC *
        (g false false false * ((nA : ℝ)⁻¹ * -(nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
         g false false true * ((nA : ℝ)⁻¹ * -(nB : ℝ)⁻¹ * 1) +
         g false true false * ((nA : ℝ)⁻¹ * 1 * -(nC : ℝ)⁻¹) +
         g true false false * ((nA : ℝ)⁻¹ * 1 * 1) +
         (g true false false * (0 * -(nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
          g false true false * (0 * -(nB : ℝ)⁻¹ * 1) +
          g false false true * (0 * 1 * -(nC : ℝ)⁻¹) +
          g false false false * (0 * 1 * 1))) =
        g false false false + nB * nC * g true false false - nB * g false true false - nC * g false false true := by
      field_simp [hnAr, hnBr, hnCr]; ring
    linarith
  · have hm := mul_nonneg hprod_pos.le h010
    simp only [Fintype.sum_bool, hcoeff_re_mul, hcoeff_re, hs000, hs011, hs101, hs110,
      rhsP010, η, XA, XB, XC] at hm ⊢
    have : (nA : ℝ) * nB * nC *
        (g false false false * (-(nA : ℝ)⁻¹ * (nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
         g false false true * (-(nA : ℝ)⁻¹ * (nB : ℝ)⁻¹ * 1) +
         (g false true false * (-(nA : ℝ)⁻¹ * 0 * -(nC : ℝ)⁻¹) +
          g true false false * (-(nA : ℝ)⁻¹ * 0 * 1)) +
         (g true false false * (1 * (nB : ℝ)⁻¹ * -(nC : ℝ)⁻¹) +
          g false true false * (1 * (nB : ℝ)⁻¹ * 1) +
          (g false false true * (1 * 0 * -(nC : ℝ)⁻¹) +
           g false false false * (1 * 0 * 1)))) =
        g false false false - nA * g true false false + nA * nC * g false true false - nC * g false false true := by
      field_simp [hnAr, hnBr, hnCr]; ring
    linarith

/-- Schatten 2-norm and 4-norm inequality `‖X‖_2^4 ≤ (rank X) * ‖X‖_4^4`. -/
lemma hsSq_sq_le_rank_mul_s4 {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    (hsSq X) ^ 2 ≤ (X.rank : ℝ) * (((Xᴴ * X) * (Xᴴ * X)).trace).re := by
  classical
  set A := Xᴴ * X
  have hAh : A.IsHermitian := by simp [A, Matrix.IsHermitian, Matrix.conjTranspose_mul]
  let ev := hAh.eigenvalues
  have htr : ((A).trace).re = ∑ i : Fin r, ev i := by
    rw [hAh.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [ev]
  have hspec := hAh.spectral_theorem
  let U : Matrix (Fin r) (Fin r) ℂ := (hAh.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.2
  have hA_eq : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec
  have hA2_tr : (A * A).trace.re = ∑ i : Fin r, (ev i) ^ 2 := by
    have hA2 : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
      calc A * A
          = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by simp only [hA_eq, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; simp [sq]
    rw [hA2, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal,
      show (∑ i : Fin r, ((ev i) ^ 2 : ℂ)) = ((∑ i : Fin r, (ev i) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  let supp := univ.filter fun i : Fin r => ev i ≠ 0
  have hsum_supp : ∑ i : Fin r, ev i = ∑ i ∈ supp, ev i :=
    (Finset.sum_subset (subset_univ _) fun i _ hi => by simpa [supp] using hi).symm
  have hsum2_supp : ∑ i ∈ supp, (ev i) ^ 2 ≤ ∑ i : Fin r, (ev i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard_le : supp.card ≤ X.rank := by
    have hAd : (Matrix.diagonal (fun i => (ev i : ℂ))).rank = A.rank := by
      have h1 : Matrix.diagonal (fun i => (ev i : ℂ)) = Uᴴ * A * U := by
        rw [hA_eq]
        calc Matrix.diagonal (fun i => (ev i : ℂ))
            = 1 * Matrix.diagonal (fun i => (ev i : ℂ)) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by rw [hU2]
          _ = Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      apply le_antisymm
      · rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · rw [hA_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hAr : A.rank = X.rank := Matrix.rank_conjTranspose_mul_self X
    rw [← hAr, ← hAd]
    -- `rank (diagonal d) = #{i | d i ≠ 0}`.
    rw [Matrix.rank_diagonal]
    simp only [Fintype.card_subtype, supp, ne_eq, Complex.ofReal_eq_zero, le_rfl]
  rw [hsSq_eq_trace_conj_mul, show Xᴴ * X = A from rfl, htr, hA2_tr, hsum_supp]
  calc (∑ i ∈ supp, ev i) ^ 2
      ≤ (supp.card : ℝ) * ∑ i ∈ supp, (ev i) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (X.rank : ℝ) * ∑ i : Fin r, (ev i) ^ 2 :=
        mul_le_mul (by exact_mod_cast hcard_le) hsum2_supp (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Iterated Cauchy--Schwarz `(∫ f)^2 ≤ ∫ f^2` for a real continuous function on a probability space. -/
private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set m := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∀ x, (f x - m) ^ 2 = (f x) ^ 2 + (-2 * m) * f x + m ^ 2 := fun x => by ring
  simp_rw [hexp] at hnn
  have hi1 : Integrable (fun x => (f x) ^ 2 + (-2 * m) * f x) μ := hf2.add (hf.const_mul _)
  rw [integral_add hi1 (integrable_const _), integral_add hf2 (hf.const_mul _),
    integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn
  nlinarith

private lemma unitary_hI_cont {n : ℕ} [CompactSpace (Matrix.unitaryGroup (Fin n) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup (Fin n) ℂ → E) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma unitary_hcont_u {n : ℕ} [NeZero n] (a : Fin n) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.1 a 0) :=
  (continuous_apply 0).comp ((continuous_apply a).comp continuous_subtype_val)

private lemma unitary_h1_sum {n : ℕ} [NeZero n] [CompactSpace (Matrix.unitaryGroup (Fin n) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (h1 : ∀ a b : Fin n, ∫ U, U.1 a 0 * star (U.1 b 0) ∂μ = if a = b then 1 / (n : ℂ) else 0)
    (f : Fin n → Fin n → ℂ) :
    (∫ U, ∑ a : Fin n, ∑ b : Fin n, f a b * (U.1 a 0 * star (U.1 b 0)) ∂μ) =
      (1 / (n : ℂ)) * ∑ a : Fin n, f a a := by
  have hc : ∀ a b : Fin n, Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      f a b * (U.1 a 0 * star (U.1 b 0))) μ :=
    fun a b => unitary_hI_cont μ _ (continuous_const.mul ((unitary_hcont_u a).mul (unitary_hcont_u b).star))
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hc a b]
  simp only [integral_finset_sum _ fun b _ => hc _ b, integral_const_mul, h1, mul_ite, mul_zero,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma unitary_h2_sum {n : ℕ} [NeZero n] [CompactSpace (Matrix.unitaryGroup (Fin n) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (h2 : ∀ a b c d : Fin n, ∫ U, U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0) ∂μ =
      ((if a = b ∧ c = d then (1 : ℂ) else 0) + (if a = d ∧ c = b then (1 : ℂ) else 0)) /
        ((n : ℂ) * ((n : ℂ) + 1)))
    (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∫ U, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        f a b c d * (U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0)) ∂μ) =
      (1 / ((n : ℂ) * ((n : ℂ) + 1))) * ∑ e : Bool, ∑ t₀ : Fin n, ∑ t₁ : Fin n,
        f t₀ (if e then t₁ else t₀) t₁ (if e then t₀ else t₁) := by
  have hc : ∀ a b c d : Fin n, Integrable (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      f a b c d * (U.1 a 0 * star (U.1 b 0) * U.1 c 0 * star (U.1 d 0))) μ :=
    fun a b c d => unitary_hI_cont μ _
      (continuous_const.mul ((((unitary_hcont_u a).mul (unitary_hcont_u b).star).mul (unitary_hcont_u c)).mul
        (unitary_hcont_u d).star))
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
    integrable_finset_sum _ fun c _ => integrable_finset_sum _ fun d _ => hc a b c d]
  simp only [integral_finset_sum _ fun b _ => integrable_finset_sum _ fun c _ =>
      integrable_finset_sum _ fun d _ => hc _ b c d,
    integral_finset_sum _ fun c _ => integrable_finset_sum _ fun d _ => hc _ _ c d,
    integral_finset_sum _ fun d _ => hc _ _ _ d,
    integral_const_mul, h2, mul_div_assoc', mul_add, mul_ite, mul_one, mul_zero,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_div, inv_mul_eq_div]
  simp_rw [← Finset.sum_div]
  rw [← add_div]
  refine congrArg (· / ((n : ℂ) * n + n)) ?_
  simp_rw [Finset.sum_add_distrib]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun t₀ _ => ?_
    have hswap : ∀ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (if t₀ = d ∧ c = b then f t₀ b c d else 0) = f t₀ b b t₀ := by
      intro b
      rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [hc])
            (fun h => absurd (mem_univ _) h)]
      simp
    simp_rw [hswap]
  · refine sum_congr rfl fun t₀ _ => ?_
    rw [Finset.sum_eq_single t₀ (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
          (fun h => absurd (mem_univ _) h)]
    refine sum_congr rfl fun t₁ _ => by simp

private lemma unitary_re_int {n : ℕ} [CompactSpace (Matrix.unitaryGroup (Fin n) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (f : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (hf : Continuous f) :
    (∫ U, (f U).re ∂μ) = (∫ U, f U ∂μ).re :=
  (Complex.reCLM.integral_comp_comm (unitary_hI_cont μ f hf)).trans rfl

private lemma gramSq_P_eq_r {nA nB nC r : ℕ}
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (hH_eq : ∑ i, ∑ j, ∑ k, M i j k * (M i j k)ᴴ = 1) :
    gramSq M true false false false false = (r : ℂ) := by
  have : gramSq M true false false false false = ∑ α₀ : Fin r, ∑ α₁ : Fin r,
      (∑ i, ∑ j, ∑ k, M i j k * (M i j k)ᴴ) α₀ α₁ *
      star ((∑ i, ∑ j, ∑ k, M i j k * (M i j k)ᴴ) α₀ α₁) := by
    simp only [gramSq, Bool.false_eq_true, ↓reduceIte, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum,
      ← Fintype.sum_prod_type']
    let e : (Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) ≃
        (Fin r × Fin r × (Fin nA × (Fin nB × Fin nC) × Fin r) × (Fin nA × (Fin nB × Fin nC) × Fin r)) :=
      { toFun := fun ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ =>
          ⟨α₀, α₁, ⟨a₁, ⟨b₁, c₁⟩, β₁⟩, ⟨a₀, ⟨b₀, c₀⟩, β₀⟩⟩
        invFun := fun ⟨α₀, α₁, ⟨a₁, ⟨b₁, c₁⟩, β₁⟩, ⟨a₀, ⟨b₀, c₀⟩, β₀⟩⟩ =>
          ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ fun ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]; ring
  rw [this, hH_eq]; simp [Matrix.one_apply]

private lemma gramSq_Q_eq_r {nA nB nC r : ℕ}
    (M : Fin nA → Fin nB → Fin nC → Matrix (Fin r) (Fin r) ℂ)
    (hK_eq : ∑ i, ∑ j, ∑ k, (M i j k)ᴴ * M i j k = 1) :
    gramSq M false true false false false = (r : ℂ) := by
  have : gramSq M false true false false false = ∑ β₀ : Fin r, ∑ β₁ : Fin r,
      (∑ i, ∑ j, ∑ k, (M i j k)ᴴ * M i j k) β₀ β₁ *
      star ((∑ i, ∑ j, ∑ k, (M i j k)ᴴ * M i j k) β₀ β₁) := by
    simp only [gramSq, Bool.false_eq_true, ↓reduceIte, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum,
      ← Fintype.sum_prod_type']
    let e : (Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) ≃
        (Fin r × Fin r × (Fin nA × (Fin nB × Fin nC) × Fin r) × (Fin nA × (Fin nB × Fin nC) × Fin r)) :=
      { toFun := fun ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ =>
          ⟨β₁, β₀, ⟨a₁, ⟨b₁, c₁⟩, α₁⟩, ⟨a₀, ⟨b₀, c₀⟩, α₀⟩⟩
        invFun := fun ⟨β₁, β₀, ⟨a₁, ⟨b₁, c₁⟩, α₁⟩, ⟨a₀, ⟨b₀, c₀⟩, α₀⟩⟩ =>
          ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ fun ⟨α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ => by
      dsimp only [e, Equiv.coe_fn_mk]; ring
  rw [this, hK_eq]; simp [Matrix.one_apply]

/-- Theorem 1.1(1), equation (1.1): every linear flattening on `ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC}`
(`1 ≤ nA ≤ nB ≤ nC`) with `rank L(T_*) = r` and rank-one bound `ρ ≥ 1` obeys
`(r : ℝ) ≤ (ρ : ℝ) * min (nA * nB) (2 * nA * nB * nC / (nA * nB + nC))`. -/
theorem theorem11_upper_bound {nA nB nC u v r ρ : ℕ}
    (hA : 1 ≤ nA) (hAB : nA ≤ nB) (hBC : nB ≤ nC)
    (L : Fin nA → Fin nB → Fin nC → Matrix (Fin u) (Fin v) ℂ)
    (Tstar : Tensor3 nA nB nC)
    (hr_eq : (∑ i, ∑ j, ∑ k, Tstar i j k • L i j k).rank = r)
    (hrho : ∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
      (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k).rank ≤ ρ) :
    (r : ℝ) ≤ (ρ : ℝ) * min ((nA : ℝ) * nB) (2 * nA * nB * nC / (nA * nB + nC)) := by
  classical
  have hB : 1 ≤ nB := by omega
  have hC : 1 ≤ nC := by omega
  -- Part A: trivial rank-1 sum bound `r ≤ nA * nB * ρ`.
  have htriv : r ≤ nA * nB * ρ := by
    have hsum_rk : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin u) (Fin v) ℂ),
        (∀ t ∈ s, (f t).rank ≤ ρ) → (∑ t ∈ s, f t).rank ≤ s.card * ρ := by
      intro ι s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_mul, one_mul]
        have := rank_add_le_add (f x) (∑ t ∈ s, f t)
        have := hf x (mem_insert_self x s)
        have := ih fun t ht => hf t (mem_insert_of_mem ht)
        omega
    rw [← hr_eq]
    have h1 : (∑ i : Fin nA, ∑ j : Fin nB, ∑ k : Fin nC, Tstar i j k • L i j k) =
        ∑ p : Fin nA × Fin nB, ∑ k : Fin nC, Tstar p.1 p.2 k • L p.1 p.2 k :=
      (Fintype.sum_prod_type
        (fun p : Fin nA × Fin nB => ∑ k : Fin nC, Tstar p.1 p.2 k • L p.1 p.2 k)).symm
    rw [h1]
    have h2 := hsum_rk univ (fun p : Fin nA × Fin nB => ∑ k : Fin nC, Tstar p.1 p.2 k • L p.1 p.2 k)
      fun ⟨i₀, j₀⟩ _ => by
        have heq : (∑ k : Fin nC, Tstar i₀ j₀ k • L i₀ j₀ k) =
            ∑ i, ∑ j, ∑ k, ((if i = i₀ then 1 else 0) * (if j = j₀ then 1 else 0) * Tstar i₀ j₀ k) • L i j k := by
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (mem_univ _) h),
            Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ _) h)]
          simp
        change (∑ k : Fin nC, Tstar i₀ j₀ k • L i₀ j₀ k).rank ≤ ρ
        rw [heq]; exact hrho _ _ _
    simpa [Fintype.card_prod] using h2
  have htriv_r : (r : ℝ) ≤ (ρ : ℝ) * ((nA : ℝ) * nB) := by
    have : (r : ℝ) ≤ (nA : ℝ) * nB * ρ := by exact_mod_cast htriv
    linarith
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg ρ)]
  refine le_min htriv_r ?_
  by_cases hrz : r = 0
  · subst hrz; simp only [Nat.cast_zero]; positivity
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hrz
  by_cases hC1 : nC = 1
  · have hA1 : nA = 1 := by omega
    have hB1 : nB = 1 := by omega
    subst hA1 hB1 hC1; norm_num at htriv_r ⊢; exact htriv_r
  have hC2 : 2 ≤ nC := by omega
  obtain ⟨M, hH_eq, hK_eq, hM_rho⟩ := lemma_balancing hr1 L Tstar hr_eq hrho
  haveI : NeZero nA := ⟨by omega⟩
  haveI : NeZero nB := ⟨by omega⟩
  haveI : NeZero nC := ⟨by omega⟩
  obtain ⟨μA, hμA_p, hμA1, hμA2⟩ := spherical_design_moments nA
  obtain ⟨μB, hμB_p, hμB1, hμB2⟩ := spherical_design_moments nB
  obtain ⟨μC, hμC_p, hμC1, hμC2⟩ := spherical_design_moments nC
  letI : CompactSpace (Matrix.unitaryGroup (Fin nA) ℂ) := compactSpace_unitaryGroup nA
  letI : CompactSpace (Matrix.unitaryGroup (Fin nB) ℂ) := compactSpace_unitaryGroup nB
  letI : CompactSpace (Matrix.unitaryGroup (Fin nC) ℂ) := compactSpace_unitaryGroup nC
  let M_ (UA : Matrix.unitaryGroup (Fin nA) ℂ) (UB : Matrix.unitaryGroup (Fin nB) ℂ)
      (UC : Matrix.unitaryGroup (Fin nC) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
    ∑ i, ∑ j, ∑ k, (UA.1 i 0 * UB.1 j 0 * UC.1 k 0) • M i j k
  -- Helpers for integrability, Haar 1-design / 2-design contractions, and `Complex.re`.
  let hI_cont := @unitary_hI_cont
  let hcont_u := @unitary_hcont_u
  let h1_sum := @unitary_h1_sum
  let h2_sum := @unitary_h2_sum
  let hre_int := @unitary_re_int
  -- `∫ M_(UA, UB, UC) 2-norm squared = r / (nA nB nC)` (equation (3.3)).
  have hEM2 : (∫ UA, ∫ UB, ∫ UC, hsSq (M_ UA UB UC) ∂μC ∂μB ∂μA) =
      (r : ℝ) / ((nA : ℝ) * nB * nC) := by
    let g2 (UA UB UC) : ℂ := ∑ α : Fin r, ∑ β : Fin r,
      (M_ UA UB UC) α β * star ((M_ UA UB UC) α β)
    have hg2_eq : ∀ UA UB UC, hsSq (M_ UA UB UC) = (g2 UA UB UC).re := fun UA UB UC => by
      simp only [hsSq, g2, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    let sB (UA : Matrix.unitaryGroup (Fin nA) ℂ) (UB : Matrix.unitaryGroup (Fin nB) ℂ) : ℂ :=
      (1 / (nC : ℂ)) * ∑ α : Fin r, ∑ β : Fin r,
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, ∑ k,
        (M i₁ j₁ k α β * star (M i₂ j₂ k α β)) *
        (UA.1 i₁ 0 * star (UA.1 i₂ 0)) * (UB.1 j₁ 0 * star (UB.1 j₂ 0))
    let sA (UA : Matrix.unitaryGroup (Fin nA) ℂ) : ℂ :=
      (1 / (nB : ℂ)) * ((1 / (nC : ℂ)) * ∑ α : Fin r, ∑ β : Fin r,
      ∑ i₁, ∑ i₂, ∑ j, ∑ k,
        (M i₁ j k α β * star (M i₂ j k α β)) * (UA.1 i₁ 0 * star (UA.1 i₂ 0)))
    have hstepC : ∀ UA UB, (∫ UC, g2 UA UB UC ∂μC) = sB UA UB := by
      intro UA UB
      have heq : ∀ UC, g2 UA UB UC = ∑ k₁, ∑ k₂,
          (∑ α, ∑ β, ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
            (M i₁ j₁ k₁ α β * star (M i₂ j₂ k₂ α β)) *
            (UA.1 i₁ 0 * star (UA.1 i₂ 0)) * (UB.1 j₁ 0 * star (UB.1 j₂ 0))) *
          (UC.1 k₁ 0 * star (UC.1 k₂ 0)) := by
        intro UC; simp only [g2, M_, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
          star_mul', Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
        let eL : (Fin r × Fin r × (Fin nA × Fin nB × Fin nC) × (Fin nA × Fin nB × Fin nC)) ≃
            (Fin nC × Fin nC × Fin r × Fin r × Fin nA × Fin nB × Fin nA × Fin nB) :=
          { toFun := fun ⟨α, β, ⟨i₁, j₁, k₁⟩, ⟨i₂, j₂, k₂⟩⟩ => ⟨k₂, k₁, α, β, i₂, j₂, i₁, j₁⟩
            invFun := fun ⟨k₂, k₁, α, β, i₂, j₂, i₁, j₁⟩ => ⟨α, β, ⟨i₁, j₁, k₁⟩, ⟨i₂, j₂, k₂⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv eL _ _ fun ⟨α, β, ⟨i₁, j₁, k₁⟩, ⟨i₂, j₂, k₂⟩⟩ => by
          dsimp only [eL, Equiv.coe_fn_mk]; ring
      simp_rw [heq]; rw [h1_sum μC hμC1]; congr 1
      let eR : (Fin nC × Fin r × Fin r × Fin nA × Fin nB × Fin nA × Fin nB) ≃
          (Fin r × Fin r × Fin nA × Fin nB × Fin nA × Fin nB × Fin nC) :=
        { toFun := fun ⟨k, α, β, i₁, j₁, i₂, j₂⟩ => ⟨α, β, i₁, j₁, i₂, j₂, k⟩
          invFun := fun ⟨α, β, i₁, j₁, i₂, j₂, k⟩ => ⟨k, α, β, i₁, j₁, i₂, j₂⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eR _ _ fun _ => rfl
    have hstepB : ∀ UA, (∫ UB, sB UA UB ∂μB) = sA UA := by
      intro UA
      dsimp only [sB, sA]
      rw [integral_const_mul]
      have heq : ∀ UB : Matrix.unitaryGroup (Fin nB) ℂ,
          (∑ α : Fin r, ∑ β : Fin r, ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, ∑ k,
            (M i₁ j₁ k α β * star (M i₂ j₂ k α β)) *
            (UA.1 i₁ 0 * star (UA.1 i₂ 0)) * (UB.1 j₁ 0 * star (UB.1 j₂ 0))) =
          ∑ j₁, ∑ j₂, (∑ α : Fin r, ∑ β : Fin r, ∑ i₁, ∑ i₂, ∑ k,
            (M i₁ j₁ k α β * star (M i₂ j₂ k α β)) * (UA.1 i₁ 0 * star (UA.1 i₂ 0))) *
            (UB.1 j₁ 0 * star (UB.1 j₂ 0)) := by
        intro UB; simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        let e : (Fin r × Fin r × Fin nA × Fin nB × Fin nA × Fin nB × Fin nC) ≃
            (Fin nB × Fin nB × Fin r × Fin r × Fin nA × Fin nA × Fin nC) :=
          { toFun := fun ⟨α, β, i₁, j₁, i₂, j₂, k⟩ => ⟨j₁, j₂, α, β, i₁, i₂, k⟩
            invFun := fun ⟨j₁, j₂, α, β, i₁, i₂, k⟩ => ⟨α, β, i₁, j₁, i₂, j₂, k⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [Filter.Eventually.of_forall heq |> integral_congr_ae, h1_sum μB hμB1, mul_left_comm]
      congr 2
      simp only [← Fintype.sum_prod_type']
      let eR : (Fin nB × Fin r × Fin r × Fin nA × Fin nA × Fin nC) ≃
          (Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nC) :=
        { toFun := fun ⟨j, α, β, i₁, i₂, k⟩ => ⟨α, β, i₁, i₂, j, k⟩
          invFun := fun ⟨α, β, i₁, i₂, j, k⟩ => ⟨j, α, β, i₁, i₂, k⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv eR _ _ fun _ => rfl
    have hstepA : (∫ UA, sA UA ∂μA) = (r : ℂ) / ((nA : ℂ) * nB * nC) := by
      dsimp only [sA]
      rw [integral_const_mul, integral_const_mul]
      have heq : ∀ UA : Matrix.unitaryGroup (Fin nA) ℂ,
          (∑ α : Fin r, ∑ β : Fin r, ∑ i₁, ∑ i₂, ∑ j, ∑ k,
            (M i₁ j k α β * star (M i₂ j k α β)) * (UA.1 i₁ 0 * star (UA.1 i₂ 0))) =
          ∑ i₁, ∑ i₂, (∑ α : Fin r, ∑ β : Fin r, ∑ j, ∑ k,
            M i₁ j k α β * star (M i₂ j k α β)) * (UA.1 i₁ 0 * star (UA.1 i₂ 0)) := by
        intro UA; simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        let e : (Fin r × Fin r × Fin nA × Fin nA × Fin nB × Fin nC) ≃
            (Fin nA × Fin nA × Fin r × Fin r × Fin nB × Fin nC) :=
          { toFun := fun ⟨α, β, i₁, i₂, j, k⟩ => ⟨i₁, i₂, α, β, j, k⟩
            invFun := fun ⟨i₁, i₂, α, β, j, k⟩ => ⟨α, β, i₁, i₂, j, k⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [Filter.Eventually.of_forall heq |> integral_congr_ae, h1_sum μA hμA1]
      have htrH : (∑ i, ∑ α : Fin r, ∑ β : Fin r, ∑ j, ∑ k, M i j k α β * star (M i j k α β)) = (r : ℂ) := by
        have h := congrArg Matrix.trace hH_eq
        rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum] at h
        simp_rw [Matrix.trace_sum] at h
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          ← Fintype.sum_prod_type'] at h ⊢
        rw [← h]
        let e : (Fin nA × Fin r × Fin r × Fin nB × Fin nC) ≃ (Fin nA × Fin nB × Fin nC × Fin r × Fin r) :=
          { toFun := fun ⟨i, α, β, j, k⟩ => ⟨i, j, k, α, β⟩
            invFun := fun ⟨i, j, k, α, β⟩ => ⟨i, α, β, j, k⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun ⟨i, α, β, j, k⟩ => by
          dsimp only [e, Equiv.coe_fn_mk]
      rw [htrH]; ring
    have hcont_g2 : ∀ UA UB, Continuous (g2 UA UB) := by
      intro UA UB
      refine continuous_finset_sum _ fun α _ => continuous_finset_sum _ fun β _ => ?_
      have hcM : Continuous (fun UC : Matrix.unitaryGroup (Fin nC) ℂ => (M_ UA UB UC) α β) := by
        simp only [M_, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          continuous_finset_sum _ fun k _ => ((continuous_const.mul (hcont_u k)).mul continuous_const)
      exact hcM.mul hcM.star
    have hcont_sB : ∀ UA, Continuous (sB UA) := fun UA =>
      continuous_const.mul (continuous_finset_sum _ fun α _ => continuous_finset_sum _ fun β _ =>
        continuous_finset_sum _ fun i₁ _ => continuous_finset_sum _ fun j₁ _ =>
        continuous_finset_sum _ fun i₂ _ => continuous_finset_sum _ fun j₂ _ =>
        continuous_finset_sum _ fun k _ => continuous_const.mul ((hcont_u j₁).mul (hcont_u j₂).star))
    have hcont_sA : Continuous sA :=
      continuous_const.mul (continuous_const.mul (continuous_finset_sum _ fun α _ =>
        continuous_finset_sum _ fun β _ => continuous_finset_sum _ fun i₁ _ =>
        continuous_finset_sum _ fun i₂ _ => continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ => continuous_const.mul ((hcont_u i₁).mul (hcont_u i₂).star)))
    simp_rw [hg2_eq]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun UA =>
      integral_congr_ae (Filter.Eventually.of_forall fun UB =>
        (hre_int μC _ (hcont_g2 UA UB)).trans (congrArg Complex.re (hstepC UA UB))))]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun UA =>
      (hre_int μB _ (hcont_sB UA)).trans (congrArg Complex.re (hstepB UA)))]
    rw [hre_int μA _ hcont_sA, hstepA]
    rw [show (r : ℂ) / ((nA : ℂ) * nB * nC) = (((r : ℝ) / ((nA : ℝ) * nB * nC) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  -- `∫ M_(UA, UB, UC) 4-norm^4 = Λ / (nA(nA+1) nB(nB+1) nC(nC+1))` (equation (3.5)).
  have hEM4 : (∫ UA, ∫ UB, ∫ UC, (((M_ UA UB UC)ᴴ * M_ UA UB UC) * ((M_ UA UB UC)ᴴ * M_ UA UB UC)).trace.re ∂μC ∂μB ∂μA) =
      (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, (gramSq M true false eA eB eC).re) /
        ((nA : ℝ) * (nA + 1) * (nB * (nB + 1)) * (nC * (nC + 1))) := by
    let term (α₀ α₁ β₀ β₁ : Fin r) (a₁ a₂ a₃ a₄ : Fin nA) (b₁ b₂ b₃ b₄ : Fin nB) (c₁ c₂ c₃ c₄ : Fin nC) : ℂ :=
      M a₁ b₁ c₁ α₀ β₀ * star (M a₂ b₂ c₂ α₁ β₀) * M a₃ b₃ c₃ α₁ β₁ * star (M a₄ b₄ c₄ α₀ β₁)
    let wU {n : ℕ} [NeZero n] (U : Matrix.unitaryGroup (Fin n) ℂ) (x₁ x₂ x₃ x₄ : Fin n) : ℂ :=
      U.1 x₁ 0 * star (U.1 x₂ 0) * U.1 x₃ 0 * star (U.1 x₄ 0)
    let g4 (UA UB UC) : ℂ := (((M_ UA UB UC)ᴴ * M_ UA UB UC) * ((M_ UA UB UC)ᴴ * M_ UA UB UC)).trace
    let rC (UA : Matrix.unitaryGroup (Fin nA) ℂ) (UB : Matrix.unitaryGroup (Fin nB) ℂ) : ℂ :=
      (1 / ((nC : ℂ) * (nC + 1))) * ∑ eC : Bool, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
      ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
        term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁) *
        wU UA a₁ a₂ a₃ a₄ * wU UB b₁ b₂ b₃ b₄
    let rB (UA : Matrix.unitaryGroup (Fin nA) ℂ) : ℂ := (1 / ((nB : ℂ) * (nB + 1))) * ((1 / ((nC : ℂ) * (nC + 1))) *
      ∑ eB : Bool, ∑ eC : Bool, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁,
      ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄,
        term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₀ (if eB then b₁ else b₀) b₁ (if eB then b₀ else b₁)
          c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁) * wU UA a₁ a₂ a₃ a₄)
    have hstepC : ∀ UA UB, (∫ UC, g4 UA UB UC ∂μC) = rC UA UB := by
      intro UA UB
      have heq : ∀ UC, g4 UA UB UC = ∑ c₁, ∑ c₂, ∑ c₃, ∑ c₄,
          (∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
            term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ * wU UA a₁ a₂ a₃ a₄ * wU UB b₁ b₂ b₃ b₄) *
          wU UC c₁ c₂ c₃ c₄ := by
        intro UC
        simp only [g4, M_, term, wU, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
        let e : (Fin r × Fin r ×
                 ((Fin nA × Fin nB × Fin nC) × Fin r × Fin nA × Fin nB × Fin nC) ×
                 ((Fin nA × Fin nB × Fin nC) × Fin r × Fin nA × Fin nB × Fin nC)) ≃
                (Fin nC × Fin nC × Fin nC × Fin nC × Fin r × Fin r × Fin r × Fin r ×
                 Fin nA × Fin nA × Fin nA × Fin nA × Fin nB × Fin nB × Fin nB × Fin nB) :=
          { toFun := fun ⟨β₁, β₀, ⟨⟨a₃, b₃, c₃⟩, α₁, a₂, b₂, c₂⟩, ⟨⟨a₁, b₁, c₁⟩, α₀, a₄, b₄, c₄⟩⟩ =>
              ⟨c₁, c₂, c₃, c₄, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩
            invFun := fun ⟨c₁, c₂, c₃, c₄, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩ =>
              ⟨β₁, β₀, ⟨⟨a₃, b₃, c₃⟩, α₁, a₂, b₂, c₂⟩, ⟨⟨a₁, b₁, c₁⟩, α₀, a₄, b₄, c₄⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun ⟨β₁, β₀, ⟨⟨a₃, b₃, c₃⟩, α₁, a₂, b₂, c₂⟩, ⟨⟨a₁, b₁, c₁⟩, α₀, a₄, b₄, c₄⟩⟩ => by
          dsimp only [e, Equiv.coe_fn_mk]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall heq), h2_sum μC hμC2]
    have hstepB : ∀ UA, (∫ UB, rC UA UB ∂μB) = rB UA := by
      intro UA
      have hheq : ∀ UB, (∑ eC : Bool, ∑ c₀ : Fin nC, ∑ c₁ : Fin nC,
          ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
            term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁) *
            wU UA a₁ a₂ a₃ a₄ * wU UB b₁ b₂ b₃ b₄) =
          ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄,
          (∑ eC : Bool, ∑ c₀, ∑ c₁, ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄,
            term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁) *
            wU UA a₁ a₂ a₃ a₄) * wU UB b₁ b₂ b₃ b₄ := by
        intro UB; simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        let e : (Bool × Fin nC × Fin nC × Fin r × Fin r × Fin r × Fin r ×
                 Fin nA × Fin nA × Fin nA × Fin nA × Fin nB × Fin nB × Fin nB × Fin nB) ≃
                (Fin nB × Fin nB × Fin nB × Fin nB × Bool × Fin nC × Fin nC ×
                 Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nA × Fin nA) :=
          { toFun := fun ⟨eC, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩ =>
              ⟨b₁, b₂, b₃, b₄, eC, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄⟩
            invFun := fun ⟨b₁, b₂, b₃, b₄, eC, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄⟩ =>
              ⟨eC, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      dsimp only [rC, rB]
      rw [integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall hheq), h2_sum μB hμB2, mul_left_comm]
      congr 2
      simp only [← Fintype.sum_prod_type']
      let eR : (Bool × Fin nB × Fin nB × Bool × Fin nC × Fin nC ×
                Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nA × Fin nA) ≃
               (Bool × Bool × Fin nB × Fin nB × Fin nC × Fin nC ×
                Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nA × Fin nA) :=
        { toFun := fun ⟨eB, b₀, b₁, eC, c₀, c₁, r4⟩ => ⟨eB, eC, b₀, b₁, c₀, c₁, r4⟩
          invFun := fun ⟨eB, eC, b₀, b₁, c₀, c₁, r4⟩ => ⟨eB, b₀, b₁, eC, c₀, c₁, r4⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv eR _ _ fun _ => rfl
    have hstepA : (∫ UA, rB UA ∂μA) =
        (∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, gramSq M true false eA eB eC) /
          ((nA : ℂ) * (nA + 1) * ((nB : ℂ) * (nB + 1)) * ((nC : ℂ) * (nC + 1))) := by
      have hheq : ∀ UA, (∑ eB : Bool, ∑ eC : Bool, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁,
          ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄,
            term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₀ (if eB then b₁ else b₀) b₁ (if eB then b₀ else b₁)
              c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁) * wU UA a₁ a₂ a₃ a₄) =
          ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄,
          (∑ eB : Bool, ∑ eC : Bool, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁, ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁,
            term α₀ α₁ β₀ β₁ a₁ a₂ a₃ a₄ b₀ (if eB then b₁ else b₀) b₁ (if eB then b₀ else b₁)
              c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁)) * wU UA a₁ a₂ a₃ a₄ := by
        intro UA; simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
        let e : (Bool × Bool × Fin nB × Fin nB × Fin nC × Fin nC ×
                 Fin r × Fin r × Fin r × Fin r × Fin nA × Fin nA × Fin nA × Fin nA) ≃
                (Fin nA × Fin nA × Fin nA × Fin nA × Bool × Bool × Fin nB × Fin nB × Fin nC × Fin nC ×
                 Fin r × Fin r × Fin r × Fin r) :=
          { toFun := fun ⟨eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄⟩ =>
              ⟨a₁, a₂, a₃, a₄, eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁⟩
            invFun := fun ⟨a₁, a₂, a₃, a₄, eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁⟩ =>
              ⟨eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁, a₁, a₂, a₃, a₄⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      dsimp only [rB]
      rw [integral_const_mul, integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall hheq), h2_sum μA hμA2]
      have hreord : (∑ eA : Bool, ∑ a₀, ∑ a₁, ∑ eB : Bool, ∑ eC : Bool, ∑ b₀, ∑ b₁, ∑ c₀, ∑ c₁,
            ∑ α₀, ∑ α₁, ∑ β₀, ∑ β₁,
              term α₀ α₁ β₀ β₁ a₀ (if eA then a₁ else a₀) a₁ (if eA then a₀ else a₁)
                b₀ (if eB then b₁ else b₀) b₁ (if eB then b₀ else b₁)
                c₀ (if eC then c₁ else c₀) c₁ (if eC then c₀ else c₁)) =
          ∑ eA : Bool, ∑ eB : Bool, ∑ eC : Bool, gramSq M true false eA eB eC := by
        simp only [term, gramSq, Bool.false_eq_true, ↓reduceIte, ← Fintype.sum_prod_type']
        let e : (Bool × Fin nA × Fin nA × Bool × Bool × Fin nB × Fin nB × Fin nC × Fin nC ×
                 Fin r × Fin r × Fin r × Fin r) ≃
                (Bool × Bool × Bool × Fin r × Fin r × Fin r × Fin r ×
                 Fin nA × Fin nA × Fin nB × Fin nB × Fin nC × Fin nC) :=
          { toFun := fun ⟨eA, a₀, a₁, eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁⟩ =>
              ⟨eA, eB, eC, α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩
            invFun := fun ⟨eA, eB, eC, α₀, α₁, β₀, β₁, a₀, a₁, b₀, b₁, c₀, c₁⟩ =>
              ⟨eA, a₀, a₁, eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun ⟨eA, a₀, a₁, eB, eC, b₀, b₁, c₀, c₁, α₀, α₁, β₀, β₁⟩ => by
          dsimp only [e, Equiv.coe_fn_mk]; ring
      rw [hreord]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hcont_wU : ∀ {n : ℕ} [NeZero n] (x₁ x₂ x₃ x₄ : Fin n),
        Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ => wU U x₁ x₂ x₃ x₄) :=
      fun x₁ x₂ x₃ x₄ => (((hcont_u x₁).mul (hcont_u x₂).star).mul (hcont_u x₃)).mul (hcont_u x₄).star
    have hcont_g4 : ∀ UA UB, Continuous (g4 UA UB) := by
      intro UA UB
      have hcM : ∀ α β, Continuous (fun UC : Matrix.unitaryGroup (Fin nC) ℂ => (M_ UA UB UC) α β) := by
        intro α β; simp only [M_, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
          continuous_finset_sum _ fun k _ => ((continuous_const.mul (hcont_u k)).mul continuous_const)
      dsimp only [g4]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun k _ =>
        Continuous.mul (continuous_finset_sum _ fun j _ => (hcM j a).star.mul (hcM j k))
          (continuous_finset_sum _ fun j _ => (hcM j k).star.mul (hcM j a))
    have hcont_rC : ∀ UA, Continuous (rC UA) := fun UA =>
      continuous_const.mul (continuous_finset_sum _ fun eC _ => continuous_finset_sum _ fun c₀ _ =>
        continuous_finset_sum _ fun c₁ _ => continuous_finset_sum _ fun α₀ _ =>
        continuous_finset_sum _ fun α₁ _ => continuous_finset_sum _ fun β₀ _ =>
        continuous_finset_sum _ fun β₁ _ => continuous_finset_sum _ fun a₁ _ =>
        continuous_finset_sum _ fun a₂ _ => continuous_finset_sum _ fun a₃ _ =>
        continuous_finset_sum _ fun a₄ _ => continuous_finset_sum _ fun b₁ _ =>
        continuous_finset_sum _ fun b₂ _ => continuous_finset_sum _ fun b₃ _ =>
        continuous_finset_sum _ fun b₄ _ => continuous_const.mul (hcont_wU b₁ b₂ b₃ b₄))
    have hcont_rB : Continuous rB :=
      continuous_const.mul (continuous_const.mul (continuous_finset_sum _ fun eB _ =>
        continuous_finset_sum _ fun eC _ => continuous_finset_sum _ fun b₀ _ =>
        continuous_finset_sum _ fun b₁ _ => continuous_finset_sum _ fun c₀ _ =>
        continuous_finset_sum _ fun c₁ _ => continuous_finset_sum _ fun α₀ _ =>
        continuous_finset_sum _ fun α₁ _ => continuous_finset_sum _ fun β₀ _ =>
        continuous_finset_sum _ fun β₁ _ => continuous_finset_sum _ fun a₁ _ =>
        continuous_finset_sum _ fun a₂ _ => continuous_finset_sum _ fun a₃ _ =>
        continuous_finset_sum _ fun a₄ _ => continuous_const.mul (hcont_wU a₁ a₂ a₃ a₄)))
    rw [integral_congr_ae (Filter.Eventually.of_forall fun UA =>
      integral_congr_ae (Filter.Eventually.of_forall fun UB =>
        (hre_int μC _ (hcont_g4 UA UB)).trans (congrArg Complex.re (hstepC UA UB))))]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun UA =>
      (hre_int μB _ (hcont_rC UA)).trans (congrArg Complex.re (hstepB UA)))]
    rw [hre_int μA _ hcont_rB, hstepA]
    simp only [← Complex.re_sum]
    have hden : ((nA : ℂ) * (nA + 1) * ((nB : ℂ) * (nB + 1)) * ((nC : ℂ) * (nC + 1))) =
        (((nA : ℝ) * (nA + 1) * (nB * (nB + 1)) * (nC * (nC + 1)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hden, Complex.div_ofReal_re, Complex.re_sum]
  -- `η = 2r` from `H = K = I_r`.
  have hη : (gramSq M true false false false false + gramSq M false true false false false).re = 2 * (r : ℝ) := by
    rw [gramSq_P_eq_r M hH_eq, gramSq_Q_eq_r M hK_eq, Complex.add_re, Complex.natCast_re]; ring
  have ⟨hp000, hp100, hp010, hlam_eq⟩ := proj_inequalities hA hB hC M
  have hlp := lp_dual_lambda_bound (by exact_mod_cast hA) (by exact_mod_cast hB)
    (by exact_mod_cast hC2) (by exact_mod_cast (show nA ≤ nC by omega))
    (by exact_mod_cast hBC) hp000 hp100 hp010
  rw [← hlam_eq] at hlp
  dsimp only at hlp
  rw [hη] at hlp
  set S4 := ∫ UA, ∫ UB, ∫ UC, (((M_ UA UB UC)ᴴ * M_ UA UB UC) * ((M_ UA UB UC)ᴴ * M_ UA UB UC)).trace.re ∂μC ∂μB ∂μA
  set E2 := ∫ UA, ∫ UB, ∫ UC, hsSq (M_ UA UB UC) ∂μC ∂μB ∂μA
  have hcont_M : Continuous (fun p : (Matrix.unitaryGroup (Fin nA) ℂ × Matrix.unitaryGroup (Fin nB) ℂ) × Matrix.unitaryGroup (Fin nC) ℂ => M_ p.1.1 p.1.2 p.2) := by
    refine continuous_pi fun a => continuous_pi fun b => by
      simp only [M_, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun k _ => Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) continuous_const
      · exact (continuous_apply 0).comp ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
      · exact (continuous_apply 0).comp ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
      · exact (continuous_apply 0).comp ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
  -- Apply `sq_integral_le_integral_sq` on the product probability space `U(nA) × U(nB) × U(nC)`.
  have hcs : E2 ^ 2 ≤ (ρ : ℝ) * S4 := by
    let Ω := (Matrix.unitaryGroup (Fin nA) ℂ × Matrix.unitaryGroup (Fin nB) ℂ) × Matrix.unitaryGroup (Fin nC) ℂ
    haveI : BorelSpace Ω :=
      inferInstanceAs (BorelSpace ((Matrix.unitaryGroup (Fin nA) ℂ × Matrix.unitaryGroup (Fin nB) ℂ) × Matrix.unitaryGroup (Fin nC) ℂ))
    haveI : CompactSpace Ω :=
      inferInstanceAs (CompactSpace ((Matrix.unitaryGroup (Fin nA) ℂ × Matrix.unitaryGroup (Fin nB) ℂ) × Matrix.unitaryGroup (Fin nC) ℂ))
    let μAB : Measure (Matrix.unitaryGroup (Fin nA) ℂ × Matrix.unitaryGroup (Fin nB) ℂ) := μA.prod μB
    let μABC : Measure Ω := μAB.prod μC
    let f2 (p : Ω) : ℝ := hsSq (M_ p.1.1 p.1.2 p.2)
    let f4 (p : Ω) : ℝ :=
      (((M_ p.1.1 p.1.2 p.2)ᴴ * M_ p.1.1 p.1.2 p.2) *
       ((M_ p.1.1 p.1.2 p.2)ᴴ * M_ p.1.1 p.1.2 p.2)).trace.re
    have hcont_f2 : Continuous f2 := by
      refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
      exact (continuous_norm.comp ((continuous_apply b).comp ((continuous_apply a).comp hcont_M))).pow 2
    have hcont_mat_mul : ∀ {X Y : Ω → Matrix (Fin r) (Fin r) ℂ},
        Continuous X → Continuous Y → Continuous (fun p => X p * Y p) := by
      intro X Y hX hY
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ fun k _ =>
        ((continuous_apply k).comp ((continuous_apply a).comp hX)).mul
          ((continuous_apply b).comp ((continuous_apply k).comp hY))
    have hcont_Mh : Continuous (fun p : Ω => (M_ p.1.1 p.1.2 p.2)ᴴ) :=
      continuous_pi fun a => continuous_pi fun b =>
        continuous_star.comp ((continuous_apply a).comp ((continuous_apply b).comp hcont_M))
    have hcont_gram : Continuous (fun p : Ω => (M_ p.1.1 p.1.2 p.2)ᴴ * M_ p.1.1 p.1.2 p.2) :=
      hcont_mat_mul hcont_Mh hcont_M
    have hcont_f4 : Continuous f4 := by
      refine Complex.continuous_re.comp <| continuous_finset_sum _ fun a _ => ?_
      exact (continuous_apply a).comp ((continuous_apply a).comp (hcont_mat_mul hcont_gram hcont_gram))
    have hint_f2 : Integrable f2 μABC := hcont_f2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f2)
    have hint_f2sq : Integrable (fun p => (f2 p) ^ 2) μABC :=
      (hcont_f2.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_f4 : Integrable f4 μABC := hcont_f4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f4)
    have hE2_eq : ∫ p, f2 p ∂μABC = E2 := by
      rw [integral_prod f2 hint_f2, integral_prod _ hint_f2.integral_prod_left]
    have hS4_eq : ∫ p, f4 p ∂μABC = S4 := by
      rw [integral_prod f4 hint_f4, integral_prod _ hint_f4.integral_prod_left]
    have hpt : ∀ p : Ω, (f2 p) ^ 2 ≤ (ρ : ℝ) * f4 p := by
      intro p
      have h1 := hsSq_sq_le_rank_mul_s4 (M_ p.1.1 p.1.2 p.2)
      have h2 : ((M_ p.1.1 p.1.2 p.2).rank : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hM_rho _ _ _
      have h3 : 0 ≤ f4 p := by
        have := hsSq_eq_trace_mul_conj ((M_ p.1.1 p.1.2 p.2)ᴴ * M_ p.1.1 p.1.2 p.2)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
        linarith [hsSq_nonneg ((M_ p.1.1 p.1.2 p.2)ᴴ * M_ p.1.1 p.1.2 p.2)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    rw [← hE2_eq, ← hS4_eq, ← integral_const_mul]
    exact (sq_integral_le_integral_sq μABC hint_f2 hint_f2sq).trans
      (integral_mono hint_f2sq (hint_f4.const_mul _) hpt)
  have hS4_le : S4 ≤ 2 * (r : ℝ) / ((nA : ℝ) * nB * nC * (nA * nB + nC)) := by
    rw [hEM4]
    have hd1 : (0 : ℝ) < (nA : ℝ) * (nA + 1) * (nB * (nB + 1)) * (nC * (nC + 1)) := by positivity
    have hd2 : (0 : ℝ) < (nA : ℝ) * nB * nC * (nA * nB + nC) := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hpos_abc : (0 : ℝ) < (nA : ℝ) * nB * nC := by positivity
    have := mul_le_mul_of_nonneg_left hlp hpos_abc.le
    linarith
  have hd_abc : (0 : ℝ) < (nA : ℝ) * nB * nC := by positivity
  have hd_sum : (0 : ℝ) < (nA : ℝ) * nB + nC := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcomb : ((r : ℝ) / ((nA : ℝ) * nB * nC)) ^ 2 ≤
      (ρ : ℝ) * (2 * (r : ℝ) / ((nA : ℝ) * nB * nC * (nA * nB + nC))) := by
    rw [← hEM2]; exact hcs.trans (mul_le_mul_of_nonneg_left hS4_le (Nat.cast_nonneg ρ))
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hd_abc)] at hcomb
  rw [mul_div_assoc', le_div_iff₀ hd_sum]
  have hmul := mul_le_mul_of_nonneg_right hcomb hd_sum.le
  have hsimp : (ρ : ℝ) * (2 * (r : ℝ) / ((nA : ℝ) * nB * nC * (nA * nB + nC))) *
      ((nA : ℝ) * nB * nC) ^ 2 * (nA * nB + nC) =
      (r : ℝ) * ((ρ : ℝ) * (2 * nA * nB * nC)) := by
    field_simp [hd_abc.ne', hd_sum.ne']
  rw [hsimp] at hmul
  nlinarith

/-- Theorem 1.1(1) tightness in the flat regime `nC ≥ nA * nB`: the ordinary flattening
`(ℂ^{nA} ⊗ ℂ^{nB})^* → ℂ^{nC}` has rank-one bound `ρ = 1` and attains rank `nA * nB`. -/
theorem theorem11_flat_tight {nA nB nC : ℕ} (hflat : nA * nB ≤ nC) :
    let L : Fin nA → Fin nB → Fin nC → Matrix (Fin nC) (Fin nA × Fin nB) ℂ :=
      fun i j k c ab => if ab = (i, j) ∧ c = k then 1 else 0
    (∀ (x : Fin nA → ℂ) (y : Fin nB → ℂ) (z : Fin nC → ℂ),
      (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k).rank ≤ 1) ∧
    ∃ T : Tensor3 nA nB nC, (∑ i, ∑ j, ∑ k, T i j k • L i j k).rank = nA * nB := by
  classical
  intro L
  have heval : ∀ (T : Tensor3 nA nB nC) (c : Fin nC) (ab : Fin nA × Fin nB),
      (∑ i, ∑ j, ∑ k, T i j k • L i j k) c ab = T ab.1 ab.2 c := by
    intro T c ⟨a, b⟩
    simp only [L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi.symm]) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single b (fun j _ hj => by simp [hj.symm]) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single c (fun k _ hk => by simp [hk.symm]) (fun h => absurd (mem_univ _) h)]
    simp
  constructor
  · intro x y z
    have hvec : (∑ i, ∑ j, ∑ k, (x i * y j * z k) • L i j k) =
        Matrix.vecMulVec z (fun ab => x ab.1 * y ab.2) := by
      ext c ab; rw [heval (fun i j k => x i * y j * z k)]; simp [Matrix.vecMulVec_apply]; ring
    rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
  · let T : Tensor3 nA nB nC := fun i j k =>
      if k.1 = finProdFinEquiv (i, j) then 1 else 0
    refine ⟨T, le_antisymm ?_ ?_⟩
    · exact (Matrix.rank_le_card_width _).trans (by simp [Fintype.card_prod])
    · let rowEmb : Fin nA × Fin nB ↪ Fin nC :=
        ⟨fun ab => ⟨(finProdFinEquiv ab).1, lt_of_lt_of_le (finProdFinEquiv ab).2 hflat⟩,
         fun p q h => finProdFinEquiv.injective (Fin.ext (congrArg (fun z : Fin nC => z.1) h))⟩
      have hsub : (∑ i, ∑ j, ∑ k, T i j k • L i j k).submatrix rowEmb id = 1 := by
        ext p q
        simp only [Matrix.submatrix_apply, id_eq, heval, T, rowEmb, Function.Embedding.coeFn_mk,
          Matrix.one_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne' : (finProdFinEquiv p).1 ≠ (finProdFinEquiv (q.1, q.2)).1 :=
            fun h => hpq (finProdFinEquiv.injective (Fin.ext h))
          rw [if_neg hne', if_neg hpq]
      have h1 := rank_submatrix_le_any (∑ i, ∑ j, ∑ k, T i j k • L i j k) rowEmb (Function.Embedding.refl _)
      rw [show (∑ i, ∑ j, ∑ k, T i j k • L i j k).submatrix rowEmb (Function.Embedding.refl _) = 1 from hsub,
        Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      exact h1

/-! ## Section 4: Theorem 1.1(2) odd-`q` sharpness -/

/-- Theorem 1.1(2): given Lovitz's invertible `U_q` (`n = p + 1`) and `S_q` (`n = 2p + 1`)
for `q = 2p + 1`, every `n` with `n = q`, `n = q + 1`, or `n ≥ 2p^2` admits a tensor
`T ∈ ℂ^q ⊗ ℂ^n ⊗ ℂ^n` with `(𝒦_p(T)).rank = n * C(q, p)` (attaining potency `2q/(q+1) * n`). -/
theorem theorem11_odd_sharp (p : ℕ)
    (Uq : Tensor3 (2 * p + 1) (p + 1) (p + 1))
    (Sq : Tensor3 (2 * p + 1) (2 * p + 1) (2 * p + 1))
    (hUq : (p + 1) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p Uq).rank)
    (hSq : (2 * p + 1) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p Sq).rank)
    (n : ℕ) (hn : n = 2 * p + 1 ∨ n = 2 * p + 2 ∨ 2 * p ^ 2 ≤ n) :
    ∃ T : Tensor3 (2 * p + 1) n n, n * Nat.choose (2 * p + 1) p ≤ (koszulFlat p T).rank := by
  obtain ⟨α, β, rfl⟩ := sylvester_semigroup_odd p n hn
  have hrep : ∀ {m : ℕ} (A : Tensor3 (2 * p + 1) m m),
      m * Nat.choose (2 * p + 1) p ≤ (koszulFlat p A).rank →
      ∀ t : ℕ, ∃ B : Tensor3 (2 * p + 1) (t * m) (t * m),
        (t * m) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p B).rank := by
    intro m A hA t
    induction t with
    | zero => exact ⟨fun _ i _ => Fin.elim0 (Fin.cast (Nat.zero_mul m) i), by simp⟩
    | succ t ih =>
      obtain ⟨B, hB⟩ := ih
      have heq : (t + 1) * m = t * m + m := by ring
      refine ⟨fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k), ?_⟩
      have h1 := koszul_sharedADirectSum_rank (p := p) B A
      have h2 : (koszulFlat p (sharedADirectSum B A)).rank ≤
          (koszulFlat p (fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k))).rank := by
        let e1 : SubFin (2 * p + 1) (p + 1) × Fin (t * m + m) ↪
            SubFin (2 * p + 1) (p + 1) × Fin ((t + 1) * m) :=
          (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
        let e2 : SubFin (2 * p + 1) p × Fin (t * m + m) ↪
            SubFin (2 * p + 1) p × Fin ((t + 1) * m) :=
          (Equiv.prodCongrRight fun _ => finCongr heq.symm).toEmbedding
        have hmat : koszulFlat p (sharedADirectSum B A) =
            (koszulFlat p (fun i j k => sharedADirectSum B A i (Fin.cast heq j) (Fin.cast heq k))).submatrix
              e1 e2 := by
          ext ⟨I, j⟩ ⟨J, k⟩
          simp [koszulFlat, e1, e2]
        rw [hmat]
        exact rank_submatrix_le_any _ e1 e2
      have h3 : (t + 1) * m * Nat.choose (2 * p + 1) p =
          t * m * Nat.choose (2 * p + 1) p + m * Nat.choose (2 * p + 1) p := by ring
      omega
  obtain ⟨TA, hTA⟩ := hrep Uq hUq α
  obtain ⟨TB, hTB⟩ := hrep Sq hSq β
  refine ⟨sharedADirectSum TA TB, ?_⟩
  have h1 := koszul_sharedADirectSum_rank (p := p) TA TB
  have h2 : (α * (p + 1) + β * (2 * p + 1)) * Nat.choose (2 * p + 1) p =
      α * (p + 1) * Nat.choose (2 * p + 1) p + β * (2 * p + 1) * Nat.choose (2 * p + 1) p := by ring
  omega

end

end FlatteningBarriers
