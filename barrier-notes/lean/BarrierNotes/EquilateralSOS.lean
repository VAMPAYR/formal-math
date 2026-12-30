import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Observation 4.3: Ravi-Variable Sum-of-Squares Equilateral Maximality and
# Conditional `3`-Site Euclidean Spectral Ceiling

This module formalizes Observation 4.3 of
*Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank*:
- Exact Ravi-variable sum-of-squares polynomial identity (`ravi_sos_identity`, Eq. (4.7))
  and strict nonnegativity / equality characterization `x = y = z` (`ravi_sos_nonneg_iff`);
- Complete **unconditional** proof in an arbitrary real inner product space `E` of the
  Fermat--Torricelli bound `F(S) ≤ (2 / √3) δ(S)` with strict equality iff `S` is a
  nondegenerate equilateral triangle:
  - Case 1 (`fermat_le_two_over_sqrt3_case1`): all angles `< 120°`, via exact orthonormal
    plane reduction, `60°` complex rotation, explicit Fermat point attainment, Heron's formula,
    and the Ravi SOS identity;
  - Case 2 (`fermat_le_two_over_sqrt3_case2`): largest angle `≥ 120°` (including collinear
    and two-coincident triples), via Cauchy--Schwarz unit-vector duality and strict inequality
    `(2√3 - 3)(s_1 - s_2)^2 + (8√3 - 13) s_1 s_2 > 0`;
  - Global theorem (`observation_4_3_equilateral_iff`);
- Clean conditional spectral-price wrapper (`observation_4_3_spectral_cap`) taking the
  external Euclidean spectral price bound of `OpenAI2026Euclid` Theorem 1.1 as an explicit
  hypothesis and deducing `F_S(T) ≤ N^{2 / √3}`.
-/

namespace BarrierNotes

/-! ## Exact Ravi-Variable Sum-of-Squares Identity (Eq. (4.7)) -/

/-- Exact polynomial sum-of-squares identity (Eq. (4.7)). -/
theorem ravi_sos_identity (x y z : ℝ) :
    let u := x + y + z
    let q := x * y + y * z + z * x
    let r := x * y * z
    (u ^ 2 + 3 * q) ^ 2 - 108 * u * r =
      (u ^ 2 - 3 * q) ^ 2 + 12 * q * (u ^ 2 - 3 * q) + 36 * (q ^ 2 - 3 * u * r) ∧
    u ^ 2 - 3 * q = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 ∧
    q ^ 2 - 3 * u * r = ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) / 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Nonnegativity and strict equality characterization of Eq. (4.7) for `x, y, z ≥ 0`. -/
theorem ravi_sos_nonneg_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let u := x + y + z
    let q := x * y + y * z + z * x
    let r := x * y * z
    108 * u * r ≤ (u ^ 2 + 3 * q) ^ 2 ∧
    ((u ^ 2 + 3 * q) ^ 2 = 108 * u * r ↔ x = y ∧ y = z) := by
  intro u q r
  have hid := ravi_sos_identity x y z
  have h1 : 0 ≤ u ^ 2 - 3 * q := by rw [hid.2.1]; positivity
  have h2 : 0 ≤ q ^ 2 - 3 * u * r := by rw [hid.2.2]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hdiff_nn : 0 ≤ (u ^ 2 + 3 * q) ^ 2 - 108 * u * r := by
    rw [hid.1]; positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : (u ^ 2 - 3 * q) ^ 2 + 12 * q * (u ^ 2 - 3 * q) + 36 * (q ^ 2 - 3 * u * r) = 0 := by
      linarith [hid.1]
    have hsq0 : (u ^ 2 - 3 * q) ^ 2 = 0 := by nlinarith
    have huq0 : u ^ 2 - 3 * q = 0 := sq_eq_zero_iff.mp hsq0
    rw [hid.2.1] at huq0
    have hxy : (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hyz : (y - z) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hxy), sub_eq_zero.mp (sq_eq_zero_iff.mp hyz)⟩
  · rintro ⟨rfl, rfl⟩
    dsimp [u, q, r]; ring

/-! ## Fermat--Torricelli Sum and Half-Perimeter in Any Real Inner Product Space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half-perimeter `δ(S) = (‖x_2 - x_3‖ + ‖x_3 - x_1‖ + ‖x_1 - x_2‖) / 2`. -/
noncomputable def halfPerim (x₁ x₂ x₃ : E) : ℝ :=
  (‖x₂ - x₃‖ + ‖x₃ - x₁‖ + ‖x₁ - x₂‖) / 2

/-- Fermat--Torricelli sum `F(S) = inf_{p ∈ E} ∑_{i=1}^3 ‖x_i - p‖`. -/
noncomputable def fermatSum (x₁ x₂ x₃ : E) : ℝ :=
  sInf {s : ℝ | ∃ p : E, s = ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖}

omit [InnerProductSpace ℝ E] in
lemma bddBelow_fermatSet (x₁ x₂ x₃ : E) :
    BddBelow {s : ℝ | ∃ p : E, s = ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖} := by
  refine ⟨0, ?_⟩
  rintro s ⟨p, rfl⟩
  positivity

omit [InnerProductSpace ℝ E] in
lemma fermatSum_le (x₁ x₂ x₃ p : E) :
    fermatSum x₁ x₂ x₃ ≤ ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖ :=
  csInf_le (bddBelow_fermatSet x₁ x₂ x₃) ⟨p, rfl⟩

omit [InnerProductSpace ℝ E] in
lemma le_fermatSum {x₁ x₂ x₃ : E} {c : ℝ}
    (h : ∀ p : E, c ≤ ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖) :
    c ≤ fermatSum x₁ x₂ x₃ := by
  have hne : {s : ℝ | ∃ p : E, s = ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖}.Nonempty :=
    ⟨‖x₁ - x₃‖ + ‖x₂ - x₃‖ + ‖x₃ - x₃‖, x₃, rfl⟩
  apply le_csInf hne
  rintro s ⟨p, rfl⟩
  exact h p

omit [InnerProductSpace ℝ E] in
lemma fermatSum_perm12 (x₁ x₂ x₃ : E) : fermatSum x₁ x₂ x₃ = fermatSum x₂ x₁ x₃ := by
  unfold fermatSum
  congr 1; ext s
  constructor <;> rintro ⟨p, rfl⟩ <;> exact ⟨p, by ring⟩

omit [InnerProductSpace ℝ E] in
lemma fermatSum_perm23 (x₁ x₂ x₃ : E) : fermatSum x₁ x₂ x₃ = fermatSum x₁ x₃ x₂ := by
  unfold fermatSum
  congr 1; ext s
  constructor <;> rintro ⟨p, rfl⟩ <;> exact ⟨p, by ring⟩

omit [InnerProductSpace ℝ E] in
lemma halfPerim_perm12 (x₁ x₂ x₃ : E) : halfPerim x₁ x₂ x₃ = halfPerim x₂ x₁ x₃ := by
  unfold halfPerim
  rw [norm_sub_rev x₁ x₂, norm_sub_rev x₃ x₁, norm_sub_rev x₂ x₃]
  ring

omit [InnerProductSpace ℝ E] in
lemma halfPerim_perm23 (x₁ x₂ x₃ : E) : halfPerim x₁ x₂ x₃ = halfPerim x₁ x₃ x₂ := by
  unfold halfPerim
  rw [norm_sub_rev x₂ x₃, norm_sub_rev x₃ x₁, norm_sub_rev x₁ x₂]
  ring

/-! ## Case 1: All Angles Strictly Less Than `120°` -/

private noncomputable def rot60 : ℂ := ⟨1 / 2, -Real.sqrt 3 / 2⟩

private lemma rot60_norm : ‖rot60‖ = 1 := by
  have hsq : ‖rot60‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [rot60]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hs3
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma one_sub_rot60_norm : ‖(1 : ℂ) - rot60‖ = 1 := by
  have hsq : ‖(1 : ℂ) - rot60‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, rot60]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hs3
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma rot60_mul_one_sub : rot60 * ((1 : ℂ) - rot60) = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, rot60]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hs3
  · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, rot60]
    ring

private lemma complex_fermat_point {a b c α β Area : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hArea_pos : 0 < Area)
    (h1 : a ^ 2 < b ^ 2 + c ^ 2 + b * c)
    (h2 : b ^ 2 < c ^ 2 + a ^ 2 + c * a)
    (h3 : c ^ 2 < a ^ 2 + b ^ 2 + a * b)
    (hα2β2 : α ^ 2 + β ^ 2 = a ^ 2)
    (hbα : 2 * b * α = a ^ 2 + b ^ 2 - c ^ 2)
    (hbβ : b * β = 2 * Area)
    (hher_c : 16 * Area ^ 2 = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2) :
    let z₁ : ℂ := (b : ℂ)
    let z₂ : ℂ := ⟨α, β⟩
    let F : ℝ := ‖z₂ - rot60 * z₁‖
    F ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / 2 + 2 * Real.sqrt 3 * Area ∧
    (∀ zp : ℂ, F ≤ ‖z₁ - zp‖ + ‖z₂ - zp‖ + ‖(0 : ℂ) - zp‖) ∧
    (∃ pC : ℂ, ‖z₁ - pC‖ + ‖z₂ - pC‖ + ‖(0 : ℂ) - pC‖ = F) := by
  intro z₁ z₂ F
  let z₁' : ℂ := rot60 * z₁
  have hF_sq : F ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / 2 + 2 * Real.sqrt 3 * Area := by
    dsimp [F, z₁, z₂, rot60]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination hα2β2 - (1 / 2 : ℝ) * hbα + Real.sqrt 3 * hbβ + (b ^ 2 / 4) * hs3
  have hF_pos : 0 < F := by
    have hsq_pos : 0 < F ^ 2 := by rw [hF_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq_pos; norm_num at hsq_pos)
  have hlower : ∀ zp : ℂ, F ≤ ‖z₁ - zp‖ + ‖z₂ - zp‖ + ‖(0 : ℂ) - zp‖ := by
    intro zp
    have hrot1 : ‖z₁ - zp‖ = ‖z₁' - rot60 * zp‖ := by
      rw [show z₁' - rot60 * zp = rot60 * (z₁ - zp) by dsimp [z₁']; ring,
        norm_mul, rot60_norm, one_mul]
    have hrot3 : ‖(0 : ℂ) - zp‖ = ‖rot60 * zp - zp‖ := by
      rw [zero_sub, norm_neg, show rot60 * zp - zp = -(((1 : ℂ) - rot60) * zp) by ring,
        norm_neg, norm_mul, one_sub_rot60_norm, one_mul]
    have htri : F ≤ ‖z₁' - rot60 * zp‖ + ‖rot60 * zp - zp‖ + ‖zp - z₂‖ := by
      have hsum : (z₁' - rot60 * zp) + (rot60 * zp - zp) + (zp - z₂) = z₁' - z₂ := by ring
      calc F = ‖z₁' - z₂‖ := norm_sub_rev z₂ z₁'
        _ = ‖((z₁' - rot60 * zp) + (rot60 * zp - zp)) + (zp - z₂)‖ := by rw [hsum]
        _ ≤ ‖(z₁' - rot60 * zp) + (rot60 * zp - zp)‖ + ‖zp - z₂‖ := norm_add_le _ _
        _ ≤ ‖z₁' - rot60 * zp‖ + ‖rot60 * zp - zp‖ + ‖zp - z₂‖ := by
            linarith [norm_add_le (z₁' - rot60 * zp) (rot60 * zp - zp)]
    rw [norm_sub_rev zp z₂] at htri
    linarith
  have h120_pos : ∀ p₁ p₂ p₃ : ℝ, 0 < p₁ → 0 < p₂ → 0 < p₃ →
      p₃ ^ 2 < p₁ ^ 2 + p₂ ^ 2 + p₁ * p₂ →
      16 * Area ^ 2 = 4 * p₁ ^ 2 * p₂ ^ 2 - (p₁ ^ 2 + p₂ ^ 2 - p₃ ^ 2) ^ 2 →
      0 < (p₁ ^ 2 + p₂ ^ 2 - p₃ ^ 2) / 2 + (2 / Real.sqrt 3) * Area := by
    intro p₁ p₂ p₃ hp₁ hp₂ _ hlt hher
    by_cases hsign : 0 ≤ p₁ ^ 2 + p₂ ^ 2 - p₃ ^ 2
    · positivity
    · push_neg at hsign
      have hsq_lt : ((p₃ ^ 2 - p₁ ^ 2 - p₂ ^ 2) / 2) ^ 2 < ((2 / Real.sqrt 3) * Area) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hgap : p₃ ^ 2 - p₁ ^ 2 - p₂ ^ 2 < p₁ * p₂ := by linarith only [hlt]
        have hgap_pos : 0 < p₃ ^ 2 - p₁ ^ 2 - p₂ ^ 2 := by linarith only [hsign]
        have hsq_p : (p₃ ^ 2 - p₁ ^ 2 - p₂ ^ 2) ^ 2 < p₁ ^ 2 * p₂ ^ 2 := by
          nlinarith only [hgap, hgap_pos, hp₁, hp₂]
        nlinarith only [hsq_p, hher]
      have hlt_abs : (p₃ ^ 2 - p₁ ^ 2 - p₂ ^ 2) / 2 < (2 / Real.sqrt 3) * Area :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
      linarith only [hlt_abs]
  have hher_a : 16 * Area ^ 2 = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    linear_combination hher_c
  have hher_b : 16 * Area ^ 2 = 4 * c ^ 2 * a ^ 2 - (c ^ 2 + a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination hher_c
  let tW : ℝ := ((a ^ 2 + b ^ 2 - c ^ 2) / 2 + (2 / Real.sqrt 3) * Area) / F ^ 2
  let uW : ℝ := ((b ^ 2 + c ^ 2 - a ^ 2) / 2 + (2 / Real.sqrt 3) * Area) / F ^ 2
  let sW : ℝ := ((c ^ 2 + a ^ 2 - b ^ 2) / 2 + (2 / Real.sqrt 3) * Area) / F ^ 2
  have htW_pos : 0 < tW := div_pos (h120_pos a b c ha_pos hb_pos hc_pos h3 hher_c) (sq_pos_of_pos hF_pos)
  have huW_pos : 0 < uW := div_pos (h120_pos b c a hb_pos hc_pos ha_pos h1 hher_a) (sq_pos_of_pos hF_pos)
  have hsW_pos : 0 < sW := div_pos (h120_pos c a b hc_pos ha_pos hb_pos h2 hher_b) (sq_pos_of_pos hF_pos)
  have hsum_weights : tW + uW + sW = 1 := by
    dsimp [tW, uW, sW]
    have h6 : 3 * (2 / Real.sqrt 3) = 2 * Real.sqrt 3 := by
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hs3]; nlinarith only [hs3_sq]
    rw [← add_div, ← add_div, div_eq_one_iff_eq (sq_pos_of_pos hF_pos).ne', hF_sq]
    linear_combination Area * h6
  let pC : ℂ := (tW : ℂ) * rot60 * (z₂ - z₁')
  have hpC_sub : pC - rot60 * pC = (tW : ℂ) * (z₂ - z₁') := by
    calc pC - rot60 * pC = (tW : ℂ) * (rot60 * ((1 : ℂ) - rot60)) * (z₂ - z₁') := by
          dsimp [pC]; ring
      _ = (tW : ℂ) * (z₂ - z₁') := by rw [rot60_mul_one_sub, mul_one]
  have hz2_sub_pC : z₂ - pC = (sW : ℂ) * (z₂ - z₁') := by
    have hne : starRingEnd ℂ (z₂ - z₁') ≠ 0 := by
      intro h0
      have := congrArg norm h0
      simp only [Complex.norm_conj, norm_zero] at this
      exact hF_pos.ne' this
    apply mul_right_cancel₀ hne
    have hprod_norm : (z₂ - z₁') * starRingEnd ℂ (z₂ - z₁') = ((F ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
    have hts : tW * F ^ 2 = b * α + (1 / Real.sqrt 3) * (b * β) := by
      dsimp [tW]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hF_pos).ne']
      linear_combination -(1 / 2 : ℝ) * hbα - (1 / Real.sqrt 3) * hbβ
    have hss : sW * F ^ 2 = (α ^ 2 + β ^ 2) - b * α + (1 / Real.sqrt 3) * (b * β) := by
      dsimp [sW]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hF_pos).ne']
      linear_combination -hα2β2 + (1 / 2 : ℝ) * hbα - (1 / Real.sqrt 3) * hbβ
    have hs3_pos : 0 < Real.sqrt 3 := by positivity
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1s3 : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := mul_one_div_cancel hs3_pos.ne'
    calc (z₂ - pC) * starRingEnd ℂ (z₂ - z₁')
        = z₂ * starRingEnd ℂ (z₂ - z₁') -
            (tW : ℂ) * rot60 * ((z₂ - z₁') * starRingEnd ℂ (z₂ - z₁')) := by
          dsimp [pC]; ring
      _ = z₂ * starRingEnd ℂ (z₂ - z₁') - ((tW * F ^ 2 : ℝ) : ℂ) * rot60 := by
          rw [hprod_norm]; push_cast; ring
      _ = ((sW * F ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext
          · dsimp only [z₂, z₁', z₁, rot60]
            simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
            rw [hts, hss]
            have h3half : Real.sqrt 3 / 2 - 1 / Real.sqrt 3 / 2 = 1 / Real.sqrt 3 := by
              field_simp [hs3_pos.ne']; nlinarith only [hs3_sq]
            linear_combination (b * β) * h3half
          · dsimp only [z₂, z₁', z₁, rot60]
            simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
            rw [hts]
            linear_combination (b * β / 2) * h1s3
      _ = (sW : ℂ) * (z₂ - z₁') * starRingEnd ℂ (z₂ - z₁') := by
          rw [mul_assoc, hprod_norm]; push_cast; ring
  have hωpC_sub : rot60 * pC - z₁' = (uW : ℂ) * (z₂ - z₁') := by
    have h1 : (rot60 * pC - z₁') + (pC - rot60 * pC) + (z₂ - pC) = z₂ - z₁' := by ring
    have h2 : (uW : ℂ) + (tW : ℂ) + (sW : ℂ) = 1 := by
      exact_mod_cast (by linarith only [hsum_weights] : uW + tW + sW = 1)
    rw [hpC_sub, hz2_sub_pC] at h1
    linear_combination h1 - h2 * (z₂ - z₁')
  refine ⟨hF_sq, hlower, pC, ?_⟩
  have h1' : ‖z₁ - pC‖ = uW * F := by
    calc ‖z₁ - pC‖ = ‖rot60 * (z₁ - pC)‖ := by rw [norm_mul, rot60_norm, one_mul]
      _ = ‖-(rot60 * pC - z₁')‖ := by congr 1; dsimp [z₁']; ring
      _ = ‖(uW : ℂ) * (z₂ - z₁')‖ := by rw [norm_neg, hωpC_sub]
      _ = uW * F := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg huW_pos.le]
  have h2' : ‖z₂ - pC‖ = sW * F := by
    rw [hz2_sub_pC, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsW_pos.le]
  have h3' : ‖(0 : ℂ) - pC‖ = tW * F := by
    rw [zero_sub, norm_neg]
    dsimp [pC]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg htW_pos.le, rot60_norm, mul_one]
  rw [h1', h2', h3']
  calc uW * F + sW * F + tW * F = (tW + uW + sW) * F := by ring
    _ = F := by rw [hsum_weights, one_mul]

private lemma ravi_fermat_bound {x y z F Area : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hF_nn : 0 ≤ F) (hA_nn : 0 ≤ Area)
    (hA_sq : Area ^ 2 = (x + y + z) * (x * y * z))
    (hF_sq : F ^ 2 = (x + y + z) ^ 2 - (x * y + y * z + z * x) + 2 * Real.sqrt 3 * Area) :
    F ≤ (2 / Real.sqrt 3) * (x + y + z) ∧
    (F = (2 / Real.sqrt 3) * (x + y + z) ↔ x = y ∧ y = z) := by
  have hsos := ravi_sos_nonneg_iff hx.le hy.le hz.le
  have huq_nn : 0 ≤ (x + y + z) ^ 2 + 3 * (x * y + y * z + z * x) := by positivity
  have hu_nn : 0 ≤ (2 / Real.sqrt 3) * (x + y + z) := by positivity
  have h6_le : 6 * Real.sqrt 3 * Area ≤ (x + y + z) ^ 2 + 3 * (x * y + y * z + z * x) := by
    have hsq : (6 * Real.sqrt 3 * Area) ^ 2 ≤ ((x + y + z) ^ 2 + 3 * (x * y + y * z + z * x)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hA_sq]
      linarith only [hsos.1]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) huq_nn hsq
  have hF_le : F ≤ (2 / Real.sqrt 3) * (x + y + z) := by
    have hsq : F ^ 2 ≤ ((2 / Real.sqrt 3) * (x + y + z)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hF_sq]
      linarith only [h6_le]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hu_nn hsq
  refine ⟨hF_le, ?_⟩
  constructor
  · intro heq
    have hsq_eq : F ^ 2 = (4 / 3 : ℝ) * (x + y + z) ^ 2 := by
      rw [heq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have h6_eq : 6 * Real.sqrt 3 * Area = (x + y + z) ^ 2 + 3 * (x * y + y * z + z * x) := by
      linarith only [hF_sq, hsq_eq]
    have h108_eq : ((x + y + z) ^ 2 + 3 * (x * y + y * z + z * x)) ^ 2 =
        108 * (x + y + z) * (x * y * z) := by
      rw [← h6_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hA_sq]; ring
    exact hsos.2.mp h108_eq
  · intro hxyz
    have h108_eq := hsos.2.mpr hxyz
    have h6_eq : 6 * Real.sqrt 3 * Area = (x + y + z) ^ 2 + 3 * (x * y + y * z + z * x) := by
      have hsq : (6 * Real.sqrt 3 * Area) ^ 2 = ((x + y + z) ^ 2 + 3 * (x * y + y * z + z * x)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hA_sq]
        linear_combination -h108_eq
      exact (sq_eq_sq₀ (by positivity) huq_nn).mp hsq
    have hsq_eq : F ^ 2 = ((2 / Real.sqrt 3) * (x + y + z)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hF_sq]
      linarith only [h6_eq]
    exact (sq_eq_sq₀ hF_nn hu_nn).mp hsq_eq

/-- Case 1 of Observation 4.3: when all three angles are strictly `< 120°`,
`F(S)^2 = (a^2 + b^2 + c^2)/2 + 2√3 · Area(S)`, `F(S) ≤ (2 / √3) δ(S)`, and
equality holds iff `a = b = c`. -/
theorem fermat_le_two_over_sqrt3_case1 (x₁ x₂ x₃ : E)
    (h1 : ‖x₂ - x₃‖ ^ 2 < ‖x₃ - x₁‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖x₃ - x₁‖ * ‖x₁ - x₂‖)
    (h2 : ‖x₃ - x₁‖ ^ 2 < ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₁ - x₂‖ * ‖x₂ - x₃‖)
    (h3 : ‖x₁ - x₂‖ ^ 2 < ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₁‖ ^ 2 + ‖x₂ - x₃‖ * ‖x₃ - x₁‖) :
    let a := ‖x₂ - x₃‖
    let b := ‖x₃ - x₁‖
    let c := ‖x₁ - x₂‖
    fermatSum x₁ x₂ x₃ ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2) / 2 +
        2 * Real.sqrt 3 *
          Real.sqrt (halfPerim x₁ x₂ x₃ * (halfPerim x₁ x₂ x₃ - a) *
            (halfPerim x₁ x₂ x₃ - b) * (halfPerim x₁ x₂ x₃ - c)) ∧
    fermatSum x₁ x₂ x₃ ≤ (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ ∧
    (fermatSum x₁ x₂ x₃ = (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ ↔ a = b ∧ b = c) := by
  intro a b c
  change a ^ 2 < b ^ 2 + c ^ 2 + b * c at h1
  change b ^ 2 < c ^ 2 + a ^ 2 + c * a at h2
  change c ^ 2 < a ^ 2 + b ^ 2 + a * b at h3
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hc_nn : 0 ≤ c := norm_nonneg _
  -- Triangle inequalities in `E`.
  have htri_a : a ≤ b + c := by
    have h : x₂ - x₃ = (x₂ - x₁) + (x₁ - x₃) := by abel
    have hle := norm_add_le (x₂ - x₁) (x₁ - x₃)
    rw [← h, norm_sub_rev x₂ x₁, norm_sub_rev x₁ x₃] at hle
    dsimp [a, b, c]; linarith
  have htri_b : b ≤ c + a := by
    have h : x₃ - x₁ = (x₃ - x₂) + (x₂ - x₁) := by abel
    have hle := norm_add_le (x₃ - x₂) (x₂ - x₁)
    rw [← h, norm_sub_rev x₃ x₂, norm_sub_rev x₂ x₁] at hle
    dsimp [a, b, c]; linarith
  have htri_c : c ≤ a + b := by
    have h : x₁ - x₂ = (x₁ - x₃) + (x₃ - x₂) := by abel
    have hle := norm_add_le (x₁ - x₃) (x₃ - x₂)
    rw [← h, norm_sub_rev x₁ x₃, norm_sub_rev x₃ x₂] at hle
    dsimp [a, b, c]; linarith
  -- Strict positivity of all side lengths.
  have ha_pos : 0 < a := by
    by_contra h; have ha0 : a = 0 := le_antisymm (not_lt.mp h) ha_nn
    have hbc : b = c := le_antisymm (by linarith) (by linarith)
    rw [ha0, hbc] at h2; linarith
  have hb_pos : 0 < b := by
    by_contra h; have hb0 : b = 0 := le_antisymm (not_lt.mp h) hb_nn
    have hca : c = a := le_antisymm (by linarith) (by linarith)
    rw [hb0, hca] at h3; linarith
  have hc_pos : 0 < c := by
    by_contra h; have hc0 : c = 0 := le_antisymm (not_lt.mp h) hc_nn
    have hab : a = b := le_antisymm (by linarith) (by linarith)
    rw [hc0, hab] at h1; linarith
  -- Strict triangle inequalities from `< 120°` conditions.
  have hstri_a : a < b + c := by nlinarith only [h1, ha_pos, hb_pos, hc_pos]
  have hstri_b : b < c + a := by nlinarith only [h2, ha_pos, hb_pos, hc_pos]
  have hstri_c : c < a + b := by nlinarith only [h3, ha_pos, hb_pos, hc_pos]
  -- Ravi variables `x, y, z > 0`.
  let x : ℝ := (b + c - a) / 2
  let y : ℝ := (c + a - b) / 2
  let z : ℝ := (a + b - c) / 2
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hz_pos : 0 < z := by dsimp [z]; linarith
  have hu_eq : x + y + z = halfPerim x₁ x₂ x₃ := by dsimp [x, y, z, halfPerim, a, b, c]; ring
  have hheron_eq : halfPerim x₁ x₂ x₃ * (halfPerim x₁ x₂ x₃ - a) *
      (halfPerim x₁ x₂ x₃ - b) * (halfPerim x₁ x₂ x₃ - c) = (x + y + z) * (x * y * z) := by
    dsimp [x, y, z, halfPerim, a, b, c]; ring
  have hur_pos : 0 < (x + y + z) * (x * y * z) := by positivity
  let Area : ℝ := Real.sqrt ((x + y + z) * (x * y * z))
  have hArea_pos : 0 < Area := Real.sqrt_pos.mpr hur_pos
  have hArea_sq : Area ^ 2 = (x + y + z) * (x * y * z) := Real.sq_sqrt hur_pos.le
  -- Law of cosines and orthonormal basis `e₁, e₂` of `span {x₁ - x₃, x₂ - x₃}` inside `E`.
  have hinner_eq : @inner ℝ E _ (x₁ - x₃) (x₂ - x₃) = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by
    have hsub : (x₁ - x₃) - (x₂ - x₃) = x₁ - x₂ := by abel
    have hnsq := norm_sub_sq_real (x₁ - x₃) (x₂ - x₃)
    rw [hsub, norm_sub_rev x₁ x₃] at hnsq
    dsimp [a, b, c]
    linarith
  let e₁ : E := (1 / b) • (x₁ - x₃)
  have he₁_norm : ‖e₁‖ = 1 := by
    simp only [e₁, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hb_pos),
      norm_sub_rev x₁ x₃]
    exact one_div_mul_cancel hb_pos.ne'
  have he₁_inner : @inner ℝ E _ e₁ e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  let α : ℝ := @inner ℝ E _ (x₂ - x₃) e₁
  have hα_eq : α = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * b) := by
    simp only [α, e₁, inner_smul_right]
    rw [real_inner_comm (x₁ - x₃) (x₂ - x₃), hinner_eq]
    field_simp [hb_pos.ne']
  let v_perp : E := (x₂ - x₃) - α • e₁
  have hv_orth : @inner ℝ E _ v_perp e₁ = 0 := by
    simp only [v_perp, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he₁_inner, mul_one,
      α, sub_self]
  have hα2β2 : α ^ 2 + ‖v_perp‖ ^ 2 = a ^ 2 := by
    have hns := norm_sub_sq_real (x₂ - x₃) (α • e₁)
    simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs] at hns
    dsimp [v_perp, α, a] at hns ⊢
    linarith
  have hβ_sq : ‖v_perp‖ ^ 2 = (2 * Area / b) ^ 2 := by
    have h1' : ‖v_perp‖ ^ 2 = a ^ 2 - α ^ 2 := by linarith only [hα2β2]
    rw [h1', hα_eq, div_pow, div_pow, mul_pow, mul_pow, hArea_sq]
    field_simp [hb_pos.ne']
    dsimp [x, y, z, a, b, c]; ring
  let β : ℝ := ‖v_perp‖
  have hβ_eq : β = 2 * Area / b :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hβ_sq
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  let e₂ : E := (1 / β) • v_perp
  have he₂_norm : ‖e₂‖ = 1 := by
    simp only [e₂, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hβ_pos)]
    exact one_div_mul_cancel hβ_pos.ne'
  have he₂_inner : @inner ℝ E _ e₂ e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have he₁₂_orth : @inner ℝ E _ e₁ e₂ = 0 := by
    simp only [e₂, inner_smul_right]
    rw [real_inner_comm v_perp e₁, hv_orth, mul_zero]
  have he₂₁_orth : @inner ℝ E _ e₂ e₁ = 0 := by
    rw [real_inner_comm, he₁₂_orth]
  let ι : ℂ → E := fun w => w.re • e₁ + w.im • e₂
  have hι_norm : ∀ w : ℂ, ‖ι w‖ = ‖w‖ := by
    intro w
    have hsq : ‖ι w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hn1 : ‖w.re • e₁‖ = |w.re| := by rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      have hn2 : ‖w.im • e₂‖ = |w.im| := by rw [norm_smul, Real.norm_eq_abs, he₂_norm, mul_one]
      have hin : @inner ℝ E _ (w.re • e₁) (w.im • e₂) = 0 := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₁₂_orth, mul_zero, mul_zero]
      dsimp only [ι]
      rw [norm_add_sq_real, hn1, hn2, hin, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hι_sub : ∀ w₁ w₂ : ℂ, ι w₁ - ι w₂ = ι (w₁ - w₂) := by
    intro w₁ w₂; dsimp [ι]; simp [sub_smul]; abel
  have hx₁_rep : x₁ - x₃ = ι (b : ℂ) := by
    simp only [ι, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, e₁, smul_smul]
    rw [mul_one_div_cancel hb_pos.ne', one_smul]
  have hx₂_rep : x₂ - x₃ = ι ⟨α, β⟩ := by
    simp only [ι, e₂, smul_smul, mul_one_div_cancel hβ_pos.ne', one_smul, v_perp]
    abel
  -- Invoke complex Fermat--Torricelli lemma.
  have hbα : 2 * b * α = a ^ 2 + b ^ 2 - c ^ 2 := by rw [hα_eq]; field_simp [hb_pos.ne']
  have hbβ : b * β = 2 * Area := by rw [hβ_eq]; field_simp [hb_pos.ne']
  have hher_c : 16 * Area ^ 2 = 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by
    rw [hArea_sq]; dsimp [x, y, z, a, b, c]; ring
  obtain ⟨hF_sq, hC_lower, pC, hC_att⟩ :=
    complex_fermat_point ha_pos hb_pos hc_pos hArea_pos h1 h2 h3 hα2β2 hbα hbβ hher_c
  let F : ℝ := ‖(⟨α, β⟩ : ℂ) - rot60 * (b : ℂ)‖
  -- Project any `p ∈ E` onto `span {e₁, e₂}` to obtain `F ≤ ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖`.
  have hF_le_all : ∀ p : E, F ≤ ‖x₁ - p‖ + ‖x₂ - p‖ + ‖x₃ - p‖ := by
    intro p
    let zp : ℂ := ⟨@inner ℝ E _ (p - x₃) e₁, @inner ℝ E _ (p - x₃) e₂⟩
    let r_perp : E := (p - x₃) - ι zp
    have hr1 : @inner ℝ E _ r_perp e₁ = 0 := by
      simp only [r_perp, ι, inner_sub_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, he₁_inner, he₂₁_orth, mul_one, mul_zero, add_zero, zp, sub_self]
    have hr2 : @inner ℝ E _ r_perp e₂ = 0 := by
      simp only [r_perp, ι, inner_sub_left, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, he₂_inner, he₁₂_orth, mul_one, mul_zero, zero_add, zp, sub_self]
    have hproj : ∀ w : ℂ, ‖w - zp‖ ≤ ‖(x₃ + ι w) - p‖ := by
      intro w
      have hdecomp : (x₃ + ι w) - p = ι (w - zp) - r_perp := by
        rw [← hι_sub]; dsimp [r_perp]; abel
      have horth : @inner ℝ E _ (ι (w - zp)) r_perp = 0 := by
        simp only [ι, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rw [real_inner_comm r_perp e₁, real_inner_comm r_perp e₂, hr1, hr2]; ring
      have hsq : ‖(x₃ + ι w) - p‖ ^ 2 = ‖w - zp‖ ^ 2 + ‖r_perp‖ ^ 2 := by
        rw [hdecomp, norm_sub_sq_real, horth, hι_norm]; ring
      have hle : ‖w - zp‖ ^ 2 ≤ ‖(x₃ + ι w) - p‖ ^ 2 := by
        linarith only [hsq, sq_nonneg ‖r_perp‖]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hle
    have hd1 : ‖(b : ℂ) - zp‖ ≤ ‖x₁ - p‖ := by
      have : x₃ + ι (b : ℂ) = x₁ := by rw [← hx₁_rep]; abel
      simpa [this] using hproj (b : ℂ)
    have hd2 : ‖(⟨α, β⟩ : ℂ) - zp‖ ≤ ‖x₂ - p‖ := by
      have : x₃ + ι ⟨α, β⟩ = x₂ := by rw [← hx₂_rep]; abel
      simpa [this] using hproj ⟨α, β⟩
    have hd3 : ‖(0 : ℂ) - zp‖ ≤ ‖x₃ - p‖ := by
      have : x₃ + ι 0 = x₃ := by simp [ι]
      simpa [this] using hproj 0
    linarith only [hC_lower zp, hd1, hd2, hd3]
  -- Exact attainment at `p* = x₃ + ι pC`.
  have hsum_att : ‖x₁ - (x₃ + ι pC)‖ + ‖x₂ - (x₃ + ι pC)‖ + ‖x₃ - (x₃ + ι pC)‖ = F := by
    have h1' : ‖x₁ - (x₃ + ι pC)‖ = ‖(b : ℂ) - pC‖ := by
      rw [show x₁ - (x₃ + ι pC) = ι ((b : ℂ) - pC) by rw [← hι_sub, ← hx₁_rep]; abel, hι_norm]
    have h2' : ‖x₂ - (x₃ + ι pC)‖ = ‖(⟨α, β⟩ : ℂ) - pC‖ := by
      rw [show x₂ - (x₃ + ι pC) = ι (⟨α, β⟩ - pC) by rw [← hι_sub, ← hx₂_rep]; abel, hι_norm]
    have h3' : ‖x₃ - (x₃ + ι pC)‖ = ‖(0 : ℂ) - pC‖ := by
      rw [show x₃ - (x₃ + ι pC) = -(ι pC) by abel, norm_neg, hι_norm, zero_sub, norm_neg]
    rw [h1', h2', h3']; exact hC_att
  have hfermat_eq : fermatSum x₁ x₂ x₃ = F :=
    le_antisymm (hsum_att ▸ fermatSum_le x₁ x₂ x₃ (x₃ + ι pC)) (le_fermatSum hF_le_all)
  -- Apply `ravi_fermat_bound`.
  have hF_sq_ravi : F ^ 2 = (x + y + z) ^ 2 - (x * y + y * z + z * x) + 2 * Real.sqrt 3 * Area := by
    rw [hF_sq]
    have hquad : (a ^ 2 + b ^ 2 + c ^ 2) / 2 = (x + y + z) ^ 2 - (x * y + y * z + z * x) := by
      dsimp [x, y, z, a, b, c]; ring
    linarith only [hquad]
  obtain ⟨hF_le_u, hF_iff⟩ :=
    ravi_fermat_bound hx_pos hy_pos hz_pos (norm_nonneg _) hArea_pos.le hArea_sq hF_sq_ravi
  refine ⟨by rw [hfermat_eq, hF_sq, hheron_eq], by rw [hfermat_eq, ← hu_eq]; exact hF_le_u, ?_⟩
  rw [hfermat_eq, ← hu_eq, hF_iff]
  dsimp [x, y, z]
  exact ⟨fun ⟨hxy, hyz⟩ => ⟨by linarith only [hxy], by linarith only [hyz]⟩,
         fun ⟨hab, hbc⟩ => ⟨by linarith only [hab], by linarith only [hbc]⟩⟩

/-! ## Case 2: Largest Angle At Least `120°` (Including Degenerate Configurations) -/

/-- Case 2 of Observation 4.3: whenever `s_3^2 ≥ s_1^2 + s_2^2 + s_1 s_2` and `δ(S) > 0`,
`F(S) = s_1 + s_2` and strictly `F(S) < (2 / √3) δ(S)`. -/
theorem fermat_le_two_over_sqrt3_case2 (x₁ x₂ x₃ : E)
    (hδ : 0 < halfPerim x₁ x₂ x₃)
    (hobt : ‖x₁ - x₂‖ ^ 2 ≥ ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₁‖ ^ 2 + ‖x₂ - x₃‖ * ‖x₃ - x₁‖) :
    let s₁ := ‖x₃ - x₁‖
    let s₂ := ‖x₂ - x₃‖
    fermatSum x₁ x₂ x₃ = s₁ + s₂ ∧
    fermatSum x₁ x₂ x₃ < (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ := by
  intro s₁ s₂
  let s₃ : ℝ := ‖x₁ - x₂‖
  have hs₁_nn : 0 ≤ s₁ := norm_nonneg _
  have hs₂_nn : 0 ≤ s₂ := norm_nonneg _
  have hs₃_nn : 0 ≤ s₃ := norm_nonneg _
  -- Exact value `F(S) = s₁ + s₂` attained at `p = x₃`.
  have hupper : fermatSum x₁ x₂ x₃ ≤ s₁ + s₂ := by
    have := fermatSum_le x₁ x₂ x₃ x₃
    simpa [s₁, s₂, norm_sub_rev x₁ x₃] using this
  have hlower : s₁ + s₂ ≤ fermatSum x₁ x₂ x₃ := by
    apply le_fermatSum
    intro p
    by_cases hs1 : s₁ = 0
    · have hx13 : x₁ = x₃ := by
        have : x₃ - x₁ = 0 := norm_eq_zero.mp hs1
        exact (sub_eq_zero.mp this).symm
      rw [hs1, zero_add]
      have htri : ‖x₂ - x₃‖ ≤ ‖x₂ - p‖ + ‖x₃ - p‖ := by
        have h : x₂ - x₃ = (x₂ - p) + (p - x₃) := by abel
        have hle := norm_add_le (x₂ - p) (p - x₃)
        rw [← h, norm_sub_rev p x₃] at hle
        exact hle
      dsimp [s₂]; linarith [norm_nonneg (x₁ - p)]
    · by_cases hs2 : s₂ = 0
      · rw [hs2, add_zero]
        have htri : ‖x₃ - x₁‖ ≤ ‖x₁ - p‖ + ‖x₃ - p‖ := by
          have h : x₃ - x₁ = (x₃ - p) + (p - x₁) := by abel
          have hle := norm_add_le (x₃ - p) (p - x₁)
          rw [← h, norm_sub_rev p x₁] at hle
          linarith
        dsimp [s₁]; linarith [norm_nonneg (x₂ - p)]
      · -- Both `s₁ > 0` and `s₂ > 0`: unit-vector Cauchy--Schwarz proof.
        have hs1_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs1)
        have hs2_pos : 0 < s₂ := lt_of_le_of_ne hs₂_nn (Ne.symm hs2)
        let u₁ : E := (1 / s₁) • (x₁ - x₃)
        let u₂ : E := (1 / s₂) • (x₂ - x₃)
        have hu1_norm : ‖u₁‖ = 1 := by
          simp only [u₁, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hs1_pos),
            norm_sub_rev x₁ x₃]
          exact one_div_mul_cancel hs1_pos.ne'
        have hu2_norm : ‖u₂‖ = 1 := by
          simp only [u₂, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hs2_pos)]
          exact one_div_mul_cancel hs2_pos.ne'
        -- Show `⟪u₁, u₂⟫ ≤ -1/2` from `hobt`, so `‖u₁ + u₂‖ ≤ 1`.
        have hinner_cos : @inner ℝ E _ (x₁ - x₃) (x₂ - x₃) ≤ -(s₁ * s₂) / 2 := by
          have hsub : (x₁ - x₃) - (x₂ - x₃) = x₁ - x₂ := by abel
          have hnsq := norm_sub_sq_real (x₁ - x₃) (x₂ - x₃)
          rw [hsub, norm_sub_rev x₁ x₃] at hnsq
          dsimp [s₁, s₂] at hobt ⊢
          linarith
        have hu_inner : @inner ℝ E _ u₁ u₂ ≤ -1 / 2 := by
          simp only [u₁, u₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have hmul : (1 / s₁) * ((1 / s₂) * @inner ℝ E _ (x₁ - x₃) (x₂ - x₃)) ≤
              (1 / s₁) * ((1 / s₂) * (-(s₁ * s₂) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinner_cos (by positivity)) (by positivity)
          have hsimp : (1 / s₁) * ((1 / s₂) * (-(s₁ * s₂) / 2)) = -1 / 2 := by
            field_simp [hs1_pos.ne', hs2_pos.ne']
          linarith
        have hu_sum_norm : ‖u₁ + u₂‖ ≤ 1 := by
          have hsq : ‖u₁ + u₂‖ ^ 2 ≤ 1 ^ 2 := by
            rw [norm_add_sq_real, hu1_norm, hu2_norm]
            linarith
          nlinarith [norm_nonneg (u₁ + u₂)]
        have hcs1 : @inner ℝ E _ u₁ (x₁ - p) ≤ ‖x₁ - p‖ := by
          calc @inner ℝ E _ u₁ (x₁ - p) ≤ |@inner ℝ E _ u₁ (x₁ - p)| := le_abs_self _
            _ ≤ ‖u₁‖ * ‖x₁ - p‖ := abs_real_inner_le_norm u₁ (x₁ - p)
            _ = ‖x₁ - p‖ := by rw [hu1_norm, one_mul]
        have hcs2 : @inner ℝ E _ u₂ (x₂ - p) ≤ ‖x₂ - p‖ := by
          calc @inner ℝ E _ u₂ (x₂ - p) ≤ |@inner ℝ E _ u₂ (x₂ - p)| := le_abs_self _
            _ ≤ ‖u₂‖ * ‖x₂ - p‖ := abs_real_inner_le_norm u₂ (x₂ - p)
            _ = ‖x₂ - p‖ := by rw [hu2_norm, one_mul]
        have hcs3 : @inner ℝ E _ (-(u₁ + u₂)) (x₃ - p) ≤ ‖x₃ - p‖ := by
          calc @inner ℝ E _ (-(u₁ + u₂)) (x₃ - p)
              ≤ |@inner ℝ E _ (-(u₁ + u₂)) (x₃ - p)| := le_abs_self _
            _ ≤ ‖-(u₁ + u₂)‖ * ‖x₃ - p‖ := abs_real_inner_le_norm _ _
            _ = ‖u₁ + u₂‖ * ‖x₃ - p‖ := by rw [norm_neg]
            _ ≤ 1 * ‖x₃ - p‖ := mul_le_mul_of_nonneg_right hu_sum_norm (norm_nonneg _)
            _ = ‖x₃ - p‖ := one_mul _
        have hsum_id : @inner ℝ E _ u₁ (x₁ - p) + @inner ℝ E _ u₂ (x₂ - p) +
            @inner ℝ E _ (-(u₁ + u₂)) (x₃ - p) = s₁ + s₂ := by
          have h1 : x₁ - p = (x₁ - x₃) + (x₃ - p) := by abel
          have h2 : x₂ - p = (x₂ - x₃) + (x₃ - p) := by abel
          rw [h1, h2, inner_add_right, inner_add_right, inner_neg_left, inner_add_left]
          have hv1 : @inner ℝ E _ u₁ (x₁ - x₃) = s₁ := by
            simp only [u₁, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              norm_sub_rev x₁ x₃]
            dsimp [s₁]; field_simp [hs1_pos.ne']
          have hv2 : @inner ℝ E _ u₂ (x₂ - x₃) = s₂ := by
            simp only [u₂, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
            dsimp [s₂]; field_simp [hs2_pos.ne']
          linarith
        linarith
  have hF_eq : fermatSum x₁ x₂ x₃ = s₁ + s₂ := le_antisymm hupper hlower
  -- Strict inequality `s₁ + s₂ < (2 / √3) δ = (s₁ + s₂ + s₃) / √3`.
  have hstrict : s₁ + s₂ < (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ := by
    have hs3_pos_r : 0 < Real.sqrt 3 := by positivity
    have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2s3 : 0 < 2 * Real.sqrt 3 - 3 := by
      have : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by rw [mul_pow, hsqrt3_sq]; norm_num
      linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) this]
    have h8s3 : 0 < 8 * Real.sqrt 3 - 13 := by
      have : (13 : ℝ) ^ 2 < (8 * Real.sqrt 3) ^ 2 := by rw [mul_pow, hsqrt3_sq]; norm_num
      linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) this]
    have hpos_sum : 0 < s₁ + s₂ := by
      by_contra hle
      have h0 : s₁ + s₂ = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      have hs10 : s₁ = 0 := by linarith
      have hs20 : s₂ = 0 := by linarith
      have hs30 : s₃ = 0 := by
        have h : x₁ - x₂ = (x₁ - x₃) + (x₃ - x₂) := by abel
        have hle' := norm_add_le (x₁ - x₃) (x₃ - x₂)
        rw [← h, norm_sub_rev x₁ x₃, norm_sub_rev x₃ x₂] at hle'
        dsimp [s₁, s₂, s₃] at hs10 hs20 hle' ⊢
        linarith [norm_nonneg (x₁ - x₂)]
      unfold halfPerim at hδ
      dsimp [s₁, s₂, s₃] at hs10 hs20 hs30
      linarith
    have hquad_pos : 0 < (2 * Real.sqrt 3 - 3) * (s₁ - s₂) ^ 2 + (8 * Real.sqrt 3 - 13) * (s₁ * s₂) := by
      by_cases heq : s₁ = s₂
      · have hs1_p : 0 < s₁ := by linarith
        have hmul : 0 < (8 * Real.sqrt 3 - 13) * (s₁ * s₂) := by
          rw [← heq]; exact mul_pos h8s3 (mul_pos hs1_p hs1_p)
        nlinarith [sq_nonneg (s₁ - s₂)]
      · have hsq_p : 0 < (s₁ - s₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
        nlinarith [mul_nonneg hs₁_nn hs₂_nn]
    have hs3_sq_gt : ((Real.sqrt 3 - 1) * (s₁ + s₂)) ^ 2 < s₃ ^ 2 := by
      have hid : (s₁ ^ 2 + s₂ ^ 2 + s₁ * s₂) - ((Real.sqrt 3 - 1) * (s₁ + s₂)) ^ 2 =
          (2 * Real.sqrt 3 - 3) * (s₁ - s₂) ^ 2 + (8 * Real.sqrt 3 - 13) * (s₁ * s₂) := by
        nlinarith [hsqrt3_sq]
      dsimp [s₃] at hobt ⊢
      linarith
    have hs3_gt : (Real.sqrt 3 - 1) * (s₁ + s₂) < s₃ := by
      have h1 : 1 < Real.sqrt 3 := by
        have : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsqrt3_sq]; norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      exact lt_of_pow_lt_pow_left₀ 2 hs₃_nn hs3_sq_gt
    have htarget : Real.sqrt 3 * (s₁ + s₂) < s₁ + s₂ + s₃ := by linarith
    unfold halfPerim
    have hsimp : (2 / Real.sqrt 3) * ((s₂ + s₁ + s₃) / 2) = (s₁ + s₂ + s₃) / Real.sqrt 3 := by
      field_simp [hs3_pos_r.ne']; ring
    rw [show ‖x₂ - x₃‖ + ‖x₃ - x₁‖ + ‖x₁ - x₂‖ = s₂ + s₁ + s₃ from rfl, hsimp, lt_div_iff₀ hs3_pos_r]
    linarith
  exact ⟨hF_eq, by rw [hF_eq]; exact hstrict⟩

/-! ## Complete Unconditional Characterization (Observation 4.3) -/

/-- Observation 4.3 (unconditional geometric theorem): for every triple `S = (x₁, x₂, x₃)` in any
real inner product space `E` with `δ(S) > 0`, `F(S) ≤ (2 / √3) δ(S)`, with equality if and only if
`S` forms a nondegenerate equilateral triangle (`‖x₂ - x₃‖ = ‖x₃ - x₁‖ = ‖x₁ - x₂‖`). -/
theorem observation_4_3_equilateral_iff (x₁ x₂ x₃ : E) (hδ : 0 < halfPerim x₁ x₂ x₃) :
    fermatSum x₁ x₂ x₃ ≤ (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ ∧
    (fermatSum x₁ x₂ x₃ = (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ ↔
      ‖x₂ - x₃‖ = ‖x₃ - x₁‖ ∧ ‖x₃ - x₁‖ = ‖x₁ - x₂‖) := by
  by_cases h3 : ‖x₁ - x₂‖ ^ 2 ≥ ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₁‖ ^ 2 + ‖x₂ - x₃‖ * ‖x₃ - x₁‖
  · have hc2 := fermat_le_two_over_sqrt3_case2 x₁ x₂ x₃ hδ h3
    refine ⟨hc2.2.le, ⟨fun heq => absurd heq hc2.2.ne, ?_⟩⟩
    rintro ⟨hab, hbc⟩
    exfalso
    have hpos : 0 < ‖x₁ - x₂‖ := by
      unfold halfPerim at hδ; linarith
    rw [hab, hbc] at h3
    nlinarith
  · by_cases h1 : ‖x₂ - x₃‖ ^ 2 ≥ ‖x₃ - x₁‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖x₃ - x₁‖ * ‖x₁ - x₂‖
    · -- Permute `(x₁, x₂, x₃) ↦ (x₂, x₃, x₁)` so `x₂ - x₃` is in the `s₃` slot.
      have hδ' : 0 < halfPerim x₂ x₃ x₁ := by
        rw [halfPerim_perm12, halfPerim_perm23] at hδ; exact hδ
      have hobt' : ‖x₂ - x₃‖ ^ 2 ≥ ‖x₃ - x₁‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖x₃ - x₁‖ * ‖x₁ - x₂‖ := h1
      have hc2 := fermat_le_two_over_sqrt3_case2 x₂ x₃ x₁ hδ' hobt'
      have hF_eq : fermatSum x₁ x₂ x₃ = fermatSum x₂ x₃ x₁ := by
        rw [fermatSum_perm12, fermatSum_perm23]
      have hP_eq : halfPerim x₁ x₂ x₃ = halfPerim x₂ x₃ x₁ := by
        rw [halfPerim_perm12, halfPerim_perm23]
      rw [← hF_eq, ← hP_eq] at hc2
      refine ⟨hc2.2.le, ⟨fun heq => absurd heq hc2.2.ne, ?_⟩⟩
      rintro ⟨hab, hbc⟩
      exfalso
      have hpos : 0 < ‖x₁ - x₂‖ := by unfold halfPerim at hδ; linarith
      rw [hab, hbc] at h1
      nlinarith
    · by_cases h2 : ‖x₃ - x₁‖ ^ 2 ≥ ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₁ - x₂‖ * ‖x₂ - x₃‖
      · -- Permute `(x₁, x₂, x₃) ↦ (x₃, x₁, x₂)` so `x₃ - x₁` is in the `s₃` slot.
        have hδ' : 0 < halfPerim x₃ x₁ x₂ := by
          rw [halfPerim_perm23, halfPerim_perm12] at hδ; exact hδ
        have hobt' : ‖x₃ - x₁‖ ^ 2 ≥ ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₁ - x₂‖ * ‖x₂ - x₃‖ := h2
        have hc2 := fermat_le_two_over_sqrt3_case2 x₃ x₁ x₂ hδ' hobt'
        have hF_eq : fermatSum x₁ x₂ x₃ = fermatSum x₃ x₁ x₂ := by
          rw [fermatSum_perm23, fermatSum_perm12]
        have hP_eq : halfPerim x₁ x₂ x₃ = halfPerim x₃ x₁ x₂ := by
          rw [halfPerim_perm23, halfPerim_perm12]
        rw [← hF_eq, ← hP_eq] at hc2
        refine ⟨hc2.2.le, ⟨fun heq => absurd heq hc2.2.ne, ?_⟩⟩
        rintro ⟨hab, hbc⟩
        exfalso
        have hpos : 0 < ‖x₁ - x₂‖ := by unfold halfPerim at hδ; linarith
        rw [hab, hbc] at h2
        nlinarith
      · push_neg at h1 h2 h3
        have hc1 := fermat_le_two_over_sqrt3_case1 x₁ x₂ x₃ h1 h2 h3
        exact ⟨hc1.2.1, hc1.2.2⟩

/-! ## Conditional `3`-Site Euclidean Spectral Ceiling (Eq. (4.6)) -/

/-- Observation 4.3 (conditional spectral wrapper, Eq. (4.6)): given the external
Euclidean spectral price capacity bound `H(T; S) ≤ F(S) log_2 N` (from `OpenAI2026Euclid`
Theorem 1.1 / Liu Lemma 2.1), every normalized `3`-site Euclidean spectral point satisfies
`F_S(T) = 2^{H(T; S) / δ(S)} ≤ N^{2 / √3}`. -/
theorem observation_4_3_spectral_cap {N : ℕ} (hN : 1 ≤ N)
    (x₁ x₂ x₃ : E) (hδ : 0 < halfPerim x₁ x₂ x₃)
    (H_TS : ℝ) (hprice : H_TS ≤ fermatSum x₁ x₂ x₃ * Real.logb 2 (N : ℝ)) :
    H_TS ≤ (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ * Real.logb 2 (N : ℝ) ∧
    (2 : ℝ) ^ (H_TS / halfPerim x₁ x₂ x₃) ≤ (N : ℝ) ^ (2 / Real.sqrt 3) := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) hN_ge1
  have hF_le : fermatSum x₁ x₂ x₃ ≤ (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ :=
    (observation_4_3_equilateral_iff x₁ x₂ x₃ hδ).1
  have hH_le : H_TS ≤ (2 / Real.sqrt 3) * halfPerim x₁ x₂ x₃ * Real.logb 2 (N : ℝ) :=
    hprice.trans (mul_le_mul_of_nonneg_right hF_le hlog_nn)
  refine ⟨hH_le, ?_⟩
  have hdiv : H_TS / halfPerim x₁ x₂ x₃ ≤ (2 / Real.sqrt 3) * Real.logb 2 (N : ℝ) := by
    rw [div_le_iff₀ hδ]
    linarith
  calc (2 : ℝ) ^ (H_TS / halfPerim x₁ x₂ x₃)
      ≤ (2 : ℝ) ^ ((2 / Real.sqrt 3) * Real.logb 2 (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = ((2 : ℝ) ^ (Real.logb 2 (N : ℝ))) ^ (2 / Real.sqrt 3) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (N : ℝ) ^ (2 / Real.sqrt 3) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hN_pos]

end BarrierNotes
