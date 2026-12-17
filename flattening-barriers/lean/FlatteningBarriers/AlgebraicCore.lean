import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Algebraic Core for *Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors*

This file proves, without `sorry` or custom axioms, the exact algebraic and
elementary inequality results appearing in:
- Theorem 1.1 (LP dual weights, primal optimality witness, Koszul potency,
  harmonic-mean specialization, and Sylvester's Frobenius semigroup `2p^2`);
- Remark 3.2 (small-`q` semigroup closures for `q = 5, 7, 9`);
- Corollary 1.3 (single-factor and three-factor border-substitution bounds,
  both rounded `<= 4n - 4` and unrounded);
- Proposition 1.2 (polynomial expansion, final `2n + q - (9/2) n^{3/4} - 6 q n^{-1/4}`
  bound, exponent bound `m_B e < (3/2) n^{3/4}`, and thresholds `n = 12156`, `20736`).
-/

namespace FlatteningBarriers

/-! ## Section 1: Theorem 1.1 LP algebra and primal optimality -/

section Theorem11LP

variable {R : Type*} [CommRing R]

def c000 (nA nB nC : R) : R := nA * nB * (nC - 1) + nA * nC + nB * nC
def c100 (nA nB nC : R) : R := nB * (nA + 1) * (nC - nA)
def c010 (nA nB nC : R) : R := nA * (nB + 1) * (nC - nB)
def W0 (nA nB nC : R) : R := nA * nB * (nC - 1) * (nA * nB + nC)

/-- Right-hand sides of equations (3.7)--(3.12). -/
def rhsP000 (nA nB nC η XA XB XC : R) : R :=
  (nA * nB * nC - 1) * η - (nB * nC - nA) * XA - (nA * nC - nB) * XB - (nA * nB - nC) * XC

def rhsP100 (nB nC η XA XB XC : R) : R :=
  η + nB * nC * XA - nB * XB - nC * XC

def rhsP010 (nA nC η XA XB XC : R) : R :=
  η - nA * XA + nA * nC * XB - nC * XC

def rhsP001 (nA nB η XA XB XC : R) : R :=
  η - nA * XA - nB * XB + nA * nB * XC

/-- Equalized weights of `-X_A`, `-X_B`, `-X_C` in the proof of Theorem 1.1(1). -/
lemma coeff_W0_A (nA nB nC : R) :
    c000 nA nB nC * (nB * nC - nA) - c100 nA nB nC * (nB * nC) + c010 nA nB nC * nA =
      W0 nA nB nC := by
  simp only [c000, c100, c010, W0]; ring

lemma coeff_W0_B (nA nB nC : R) :
    c000 nA nB nC * (nA * nC - nB) + c100 nA nB nC * nB - c010 nA nB nC * (nA * nC) =
      W0 nA nB nC := by
  simp only [c000, c100, c010, W0]; ring

lemma coeff_W0_C (nA nB nC : R) :
    c000 nA nB nC * (nA * nB - nC) + c100 nA nB nC * nC + c010 nA nB nC * nC =
      W0 nA nB nC := by
  simp only [c000, c100, c010, W0]; ring

/-- Master dual identity combining `Q_0 = c_000 P_000 + c_100 P_100 + c_010 P_010`. -/
theorem Q0_master_identity (nA nB nC η XA XB XC : R) :
    c000 nA nB nC * rhsP000 nA nB nC η XA XB XC +
      c100 nA nB nC * rhsP100 nB nC η XA XB XC +
      c010 nA nB nC * rhsP010 nA nC η XA XB XC =
      nA * nB * (nC - 1) *
        ((nA + 1) * (nB + 1) * (nC + 1) * η - (nA * nB + nC) * (η + XA + XB + XC)) := by
  simp only [c000, c100, c010, rhsP000, rhsP100, rhsP010]; ring

end Theorem11LP

section Theorem11Real

lemma c000_pos {nA nB nC : ℝ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 2 ≤ nC) :
    0 < c000 nA nB nC := by
  unfold c000
  have : 0 < nA * nB * (nC - 1) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  nlinarith

lemma c100_nonneg {nA nB nC : ℝ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hAC : nA ≤ nC) :
    0 ≤ c100 nA nB nC :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma c010_nonneg {nA nB nC : ℝ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hBC : nB ≤ nC) :
    0 ≤ c010 nA nB nC :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Dual LP conclusion: nonnegativity of `P_000, P_100, P_010` yields the `Λ` bound. -/
theorem lp_dual_lambda_bound {nA nB nC η XA XB XC : ℝ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 2 ≤ nC) (hAC : nA ≤ nC) (hBC : nB ≤ nC)
    (hp000 : 0 ≤ rhsP000 nA nB nC η XA XB XC)
    (hp100 : 0 ≤ rhsP100 nB nC η XA XB XC)
    (hp010 : 0 ≤ rhsP010 nA nC η XA XB XC) :
    (nA * nB + nC) * (η + XA + XB + XC) ≤ (nA + 1) * (nB + 1) * (nC + 1) * η := by
  have hQ : 0 ≤ c000 nA nB nC * rhsP000 nA nB nC η XA XB XC +
      c100 nA nB nC * rhsP100 nB nC η XA XB XC +
      c010 nA nB nC * rhsP010 nA nC η XA XB XC := by
    have h1 := c000_pos hA hB hC
    have h2 := c100_nonneg hA hB hAC
    have h3 := c010_nonneg hA hB hBC
    nlinarith
  rw [Q0_master_identity] at hQ
  have hfac : 0 < nA * nB * (nC - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  nlinarith

/-- Primal LP optimality witness `(X_A^*, X_B^*, X_C^*)` in the proof of Theorem 1.1(1). -/
theorem lp_primal_witness {nA nB nC η : ℝ}
    (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 2 ≤ nC) (hη : 0 ≤ η) :
    let d := nA * nB + nC
    let XA := (nA * nC + nB) / d * η
    let XB := (nB * nC + nA) / d * η
    let XC := (nA * nB * nC + 1) / d * η
    η + XA + XB + XC = (nA + 1) * (nB + 1) * (nC + 1) / d * η ∧
    rhsP000 nA nB nC η XA XB XC = 0 ∧
    rhsP100 nB nC η XA XB XC = 0 ∧
    rhsP010 nA nC η XA XB XC = 0 ∧
    0 ≤ rhsP001 nA nB η XA XB XC ∧
    0 ≤ nA * XA - η ∧
    0 ≤ nB * XB - η ∧
    0 ≤ nC * XC - η := by
  have hd : 0 < nA * nB + nC := by nlinarith
  have hdn : nA * nB + nC ≠ 0 := ne_of_gt hd
  dsimp only [rhsP000, rhsP100, rhsP010, rhsP001]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hdn]; ring
  · field_simp [hdn]; ring
  · field_simp [hdn]; ring
  · field_simp [hdn]; ring
  · have heq : η - nA * ((nA * nC + nB) / (nA * nB + nC) * η) -
        nB * ((nB * nC + nA) / (nA * nB + nC) * η) +
        nA * nB * ((nA * nB * nC + 1) / (nA * nB + nC) * η) =
        nC * (nA ^ 2 - 1) * (nB ^ 2 - 1) / (nA * nB + nC) * η := by
      field_simp [hdn]; ring
    rw [heq]
    have hA2 : 0 ≤ nA ^ 2 - 1 := by nlinarith
    have hB2 : 0 ≤ nB ^ 2 - 1 := by nlinarith
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hA2) hB2) hd.le) hη
  · have heq : nA * ((nA * nC + nB) / (nA * nB + nC) * η) - η =
        nC * (nA ^ 2 - 1) / (nA * nB + nC) * η := by field_simp [hdn]; ring
    rw [heq]
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hd.le) hη
  · have heq : nB * ((nB * nC + nA) / (nA * nB + nC) * η) - η =
        nC * (nB ^ 2 - 1) / (nA * nB + nC) * η := by field_simp [hdn]; ring
    rw [heq]
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hd.le) hη
  · have heq : nC * ((nA * nB * nC + 1) / (nA * nB + nC) * η) - η =
        nA * nB * (nC ^ 2 - 1) / (nA * nB + nC) * η := by field_simp [hdn]; ring
    rw [heq]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)) hd.le) hη

/-- Specialization of equation (1.1) to `q × n × n` gives equation (1.2). -/
lemma harmonic_qnn {q n : ℝ} (hq : 1 ≤ q) (hn : q ≤ n) :
    min (q * n) (2 * q * n * n / (q * n + n)) = 2 * q / (q + 1) * n ∧
    2 * q / (q + 1) * n = 2 * n - 2 * n / (q + 1) := by
  have h1 : q + 1 ≠ 0 := by linarith
  have h2 : q * n + n ≠ 0 := by nlinarith
  have h3 : 2 * q * n * n / (q * n + n) = 2 * q / (q + 1) * n := by
    field_simp [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [h3, min_eq_right_iff]
    have hdiff : q * n - 2 * q / (q + 1) * n = q * (q - 1) * n / (q + 1) := by
      field_simp [h1]; ring
    have hnn : 0 ≤ q * (q - 1) * n / (q + 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  · field_simp [h1]; ring

/-- Exact additive gap over uniform factorizable scaling (companion note, Section 2.2). -/
lemma factorizable_gap {nA nB nC : ℝ} (hA : 1 ≤ nA) (hB : 1 ≤ nB) (hC : 1 ≤ nC) :
    2 * nA * nB * (nC + 1) / ((nA + 1) * (nB + 1)) -
      2 * nA * nB * nC / (nA * nB + nC) =
      2 * nA * nB * (nC - nA) * (nC - nB) /
        ((nA + 1) * (nB + 1) * (nA * nB + nC)) := by
  have h1 : nA + 1 ≠ 0 := by linarith
  have h2 : nB + 1 ≠ 0 := by linarith
  have h3 : nA * nB + nC ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]; ring

/-- Equation (2.1): potency of an invertible central Koszul flattening at `q = 2p + 1`. -/
lemma koszul_potency_odd (p n : ℕ) :
    (n * Nat.choose (2 * p + 1) p : ℝ) / (Nat.choose (2 * p) p : ℝ) =
      (2 * (2 * p + 1 : ℝ)) / ((2 * p + 1 : ℝ) + 1) * n := by
  have hchoose : Nat.choose (2 * p + 1) p * (p + 1) = Nat.choose (2 * p) p * (2 * p + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * p) p
    have hsym : Nat.choose (2 * p + 1) (p + 1) = Nat.choose (2 * p + 1) p := by
      rw [← Nat.choose_symm (by omega : p ≤ 2 * p + 1)]
      congr 1; omega
    rw [hsym] at h
    have h' : (2 * p + 1) * Nat.choose (2 * p) p = Nat.choose (2 * p + 1) p * (p + 1) := by
      linarith
    linarith
  have hpos : (0 : ℝ) < (Nat.choose (2 * p) p : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : p ≤ 2 * p)
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hq1 : (2 * (p : ℝ) + 1) + 1 ≠ 0 := by positivity
  have hcast : ((Nat.choose (2 * p + 1) p : ℝ)) * ((p : ℝ) + 1) =
      (Nat.choose (2 * p) p : ℝ) * (2 * (p : ℝ) + 1) := by
    exact_mod_cast hchoose
  field_simp [ne_of_gt hpos, hq1]
  nlinarith

end Theorem11Real

/-! ## Section 2: Sylvester Frobenius semigroup and Remark 3.2 closures -/

/-- For every `p`, the semigroup `ℤ_{≥0}(p + 1) + ℤ_{≥0}(2p + 1)` contains `2p + 1`,
`2p + 2`, and every integer `n ≥ 2 p^2`. -/
theorem sylvester_semigroup_odd (p n : ℕ)
    (hn : n = 2 * p + 1 ∨ n = 2 * p + 2 ∨ 2 * p ^ 2 ≤ n) :
    ∃ α β : ℕ, n = α * (p + 1) + β * (2 * p + 1) := by
  rcases hn with rfl | rfl | hn
  · exact ⟨0, 1, by omega⟩
  · exact ⟨2, 0, by omega⟩
  · set q := n / (p + 1)
    set r := n % (p + 1)
    have hdiv : n = q * (p + 1) + r := by
      rw [mul_comm]; exact (Nat.div_add_mod n (p + 1)).symm
    have hr : r < p + 1 := Nat.mod_lt n (Nat.succ_pos p)
    by_cases hr0 : r = 0
    · exact ⟨q, 0, by omega⟩
    · set β := p + 1 - r
      have hq_ge : 2 * β - 1 ≤ q := by
        by_contra hlt
        have hle : q + 2 * r ≤ 2 * p := by omega
        have h1 : (q : ℤ) ≤ 2 * (p : ℤ) - 2 * (r : ℤ) := by omega
        have h2 : 1 ≤ (r : ℤ) := by omega
        have h3 : (0 : ℤ) ≤ (p : ℤ) := by omega
        have h4 : (n : ℤ) = (q : ℤ) * ((p : ℤ) + 1) + (r : ℤ) := by exact_mod_cast hdiv
        have h5 : 2 * (p : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hn
        nlinarith
      refine ⟨q - (2 * β - 1), β, ?_⟩
      have hq_i : ((q - (2 * β - 1) : ℕ) : ℤ) = (q : ℤ) - (2 * (β : ℤ) - 1) := by omega
      have hβ_i : (β : ℤ) = (p : ℤ) + 1 - (r : ℤ) := by omega
      have hn_i : (n : ℤ) = (q : ℤ) * ((p : ℤ) + 1) + (r : ℤ) := by exact_mod_cast hdiv
      zify; rw [hq_i]; nlinarith

/-- Remark 3.2(2) semigroup closures with the `S_{q,1}` block added. -/
lemma semigroup_q5 {n : ℕ} (hn : 5 ≤ n) : ∃ a b c : ℕ, n = 3 * a + 4 * b + 5 * c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  on_goal 1 => exact if n % 3 = 0 then n / 3 else if n % 3 = 1 then (n - 4) / 3 else (n - 5) / 3
  on_goal 1 => exact if n % 3 = 1 then 1 else 0
  on_goal 1 => exact if n % 3 = 2 then 1 else 0
  split_ifs <;> omega

lemma semigroup_q7 {n : ℕ} (hn : 7 ≤ n) : ∃ a b c : ℕ, n = 4 * a + 5 * b + 7 * c := by
  by_cases h1 : n = 7
  · exact ⟨0, 0, 1, by omega⟩
  · match h : n % 4 with
    | 0 => exact ⟨n / 4, 0, 0, by omega⟩
    | 1 => exact ⟨(n - 5) / 4, 1, 0, by omega⟩
    | 2 => exact ⟨(n - 10) / 4, 2, 0, by omega⟩
    | 3 => exact ⟨(n - 7) / 4, 0, 1, by omega⟩
    | _ + 4 => omega

lemma semigroup_q9 {n : ℕ} (hn : 9 ≤ n) (hne : n ≠ 13) :
    ∃ a b c : ℕ, n = 5 * a + 6 * b + 9 * c := by
  match h : n % 5 with
  | 0 => exact ⟨n / 5, 0, 0, by omega⟩
  | 1 => exact ⟨(n - 6) / 5, 1, 0, by omega⟩
  | 2 => exact ⟨(n - 12) / 5, 2, 0, by omega⟩
  | 3 => exact ⟨(n - 18) / 5, 3, 0, by omega⟩
  | 4 => exact ⟨(n - 9) / 5, 0, 1, by omega⟩
  | _ + 5 => omega

/-! ## Section 3: Corollary 1.3 (border substitution + linear flattenings) -/

/-- Corollary 1.3(1), equation (1.4): single-factor border substitution bound. -/
theorem cor13_single_factor {n q q' : ℝ} (hn : 2 ≤ n) (hq' : 1 ≤ q') (hqq : q' ≤ q) :
    (q - q') + 2 * q' / (q' + 1) * n ≤
      if q ≤ Real.sqrt (2 * n) - 1 then 2 * q / (q + 1) * n
      else 2 * n + q - 2 * Real.sqrt (2 * n) + 1 := by
  have hx : 0 < q' + 1 := by linarith
  have hqp : 0 < q + 1 := by linarith
  have hsq : Real.sqrt (2 * n) ^ 2 = 2 * n := Real.sq_sqrt (by linarith)
  have hsq_nn : 0 ≤ Real.sqrt (2 * n) := Real.sqrt_nonneg _
  split_ifs with hle
  · have hq2 : (q + 1) ^ 2 ≤ 2 * n := by nlinarith
    have hdiff : 2 * q / (q + 1) * n - ((q - q') + 2 * q' / (q' + 1) * n) =
        (q - q') * (2 * n - (q + 1) * (q' + 1)) / ((q + 1) * (q' + 1)) := by
      field_simp [hx.ne', hqp.ne']; ring
    have hnn : 0 ≤ (q - q') * (2 * n - (q + 1) * (q' + 1)) / ((q + 1) * (q' + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hqp hx).le
    linarith
  · have hdiff : (2 * n + q - 2 * Real.sqrt (2 * n) + 1) - ((q - q') + 2 * q' / (q' + 1) * n) =
        (q' + 1 - Real.sqrt (2 * n)) ^ 2 / (q' + 1) := by
      field_simp [hx.ne']; nlinarith
    have hnn : 0 ≤ (q' + 1 - Real.sqrt (2 * n)) ^ 2 / (q' + 1) :=
      div_nonneg (sq_nonneg _) hx.le
    linarith

/-- Corollary 1.3(2), equation (1.5): rounded three-factor reduction is at most `4n - 4`. -/
theorem cor13_three_factor_ceil {n qA qB qC : ℕ}
    (hn : 2 ≤ n) (hA : 1 ≤ qA) (hAB : qA ≤ qB) (hBC : qB ≤ qC) (hCn : qC ≤ n)
    {pi : ℝ}
    (hpi : pi ≤ min ((qA : ℝ) * qB) (2 * qA * qB * qC / (qA * qB + qC))) :
    ((n - qA : ℤ) + (n - qB) + (n - qC) + ⌈pi⌉) ≤ 4 * (n : ℤ) - 4 := by
  by_cases hA1 : qA = 1
  · subst hA1
    have hle : pi ≤ (qB : ℝ) := by
      have := hpi.trans (min_le_left _ _); simpa using this
    have hceil : ⌈pi⌉ ≤ (qB : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hle)
    omega
  · have hA2 : 2 ≤ qA := by omega
    have hC2 : 2 ≤ qC := by omega
    have hlt : pi < (2 * qC : ℝ) := by
      have h1 := hpi.trans (min_le_right _ _)
      have hd : (0 : ℝ) < (qA : ℝ) * qB + qC := by positivity
      have h2 : 2 * (qA : ℝ) * qB * qC / (qA * qB + qC) < 2 * qC := by
        rw [div_lt_iff₀ hd]
        have hCp : (0 : ℝ) < (qC : ℝ) := by positivity
        nlinarith
      linarith
    have hceil : ⌈pi⌉ ≤ (2 * (qC : ℤ)) := Int.ceil_le.mpr (by exact_mod_cast hlt.le)
    omega

/-- Corollary 1.3(2), equation (1.6): unrounded three-factor reduction bound. -/
theorem cor13_three_factor_real {n qA qB qC : ℝ}
    (hA : 1 ≤ qA) (hB : 1 ≤ qB) (hC : 1 ≤ qC) :
    (n - qA) + (n - qB) + (n - qC) + 2 * qA * qB * qC / (qA * qB + qC) ≤
      3 * n + qC - 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * qC ^ ((2 : ℝ) / 3) + 2 * Real.sqrt qC := by
  set P := qA * qB
  set x := Real.sqrt (P + qC)
  have hP : 0 < P := by positivity
  have hPC : 0 < P + qC := by linarith
  have hx : 0 < x := Real.sqrt_pos.mpr hPC
  have hx2 : x ^ 2 = P + qC := Real.sq_sqrt hPC.le
  have hsqrtP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
  have hsqrtC : Real.sqrt qC ^ 2 = qC := Real.sq_sqrt (by linarith)
  have hx_le : x ≤ Real.sqrt P + Real.sqrt qC := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : 0 ≤ Real.sqrt P * Real.sqrt qC := by positivity
    nlinarith
  have hab : 2 * Real.sqrt P ≤ qA + qB := by
    nlinarith [sq_nonneg (Real.sqrt qA - Real.sqrt qB), Real.sq_sqrt (by linarith : 0 ≤ qA),
      Real.sq_sqrt (by linarith : 0 ≤ qB),
      Real.mul_self_sqrt (by linarith : 0 ≤ qA),
      show Real.sqrt qA * Real.sqrt qB = Real.sqrt P by rw [← Real.sqrt_mul (by linarith)]]
  have ham3 : x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) * (2 * qC ^ 2 / x ^ 2) ^ ((1 : ℝ) / 3) ≤
      (1 : ℝ) / 3 * x + (1 : ℝ) / 3 * x + (1 : ℝ) / 3 * (2 * qC ^ 2 / x ^ 2) :=
    Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num) (by norm_num)
      hx.le hx.le (by positivity) (by norm_num)
  have hlhs : x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) * (2 * qC ^ 2 / x ^ 2) ^ ((1 : ℝ) / 3) =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * qC ^ ((2 : ℝ) / 3) := by
    rw [← Real.mul_rpow hx.le hx.le, ← Real.mul_rpow (by positivity) (by positivity)]
    have hsimp : x * x * (2 * qC ^ 2 / x ^ 2) = 2 * qC ^ 2 := by
      field_simp [hx.ne']
    rw [hsimp, Real.mul_rpow (by norm_num) (by positivity),
      show (qC ^ 2 : ℝ) = qC ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul (by linarith : 0 ≤ qC)]
    norm_num
  rw [hlhs] at ham3
  have hrewrite : (n - qA) + (n - qB) + (n - qC) + 2 * qA * qB * qC / (P + qC) =
      3 * n + qC - (qA + qB) - 2 * qC ^ 2 / x ^ 2 := by
    rw [hx2]; simp only [P]; field_simp [show qA * qB + qC ≠ 0 from hPC.ne']; ring
  linarith

/-! ## Section 4: Proposition 1.2 algebraic bounds and thresholds -/

/-- Exact polynomial expansion in equation (4.2) of Proposition 1.2. -/
lemma prop12_poly_expand {R : Type*} [CommRing R] (mA mB e : R) :
    let s := 2 * e - 1
    mA * e ^ 2 - mA * s + s * (mB * e - mA - e ^ 2) =
      mA * e ^ 2 + 2 * mB * e ^ 2 - mB * e - 4 * mA * e + 2 * mA - 2 * e ^ 3 + e ^ 2 := by
  dsimp only; ring

/-- Exponent bound `m_B e < (3/2) n^{3/4}` for all `n ≥ 16` with `e = ⌊n^{1/4}⌋`. -/
lemma prop12_mBe_bound {n e mB : ℕ} (hn : 16 ≤ n) (he4 : e ^ 4 ≤ n) (hnlt : n < (e + 1) ^ 4)
    (hmB : mB = n / e ^ 2) :
    ((mB * e : ℕ) : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have he2 : 2 ≤ e := by
    by_contra hlt; have : e + 1 ≤ 2 := by omega
    have : (e + 1) ^ 4 ≤ 16 := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have h14 : (n : ℝ) ^ ((1 : ℝ) / 4) < (e : ℝ) + 1 := by
    have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) < ((e : ℝ) + 1) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
      norm_num; exact_mod_cast hnlt
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
  have hinv : (n : ℝ) ^ ((1 : ℝ) / 4) < (3 / 2 : ℝ) * (e : ℝ) := by
    have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
    linarith
  have hmBe_le : ((mB * e : ℕ) : ℝ) ≤ (n : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    have : mB * e ^ 2 ≤ n := by rw [hmB]; exact Nat.div_mul_le_self n (e ^ 2)
    have : ((mB * e ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; nlinarith
  have hmul : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h34_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  have hdiv_lt : (n : ℝ) / (e : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [div_lt_iff₀ he_pos]
    calc (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := hmul
      _ < ((3 / 2 : ℝ) * (e : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) := mul_lt_mul_of_pos_right hinv h34_pos
      _ = (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * (e : ℝ) := by ring
  linarith

/-- Full final inequality chain in the proof of Proposition 1.2 (equation (1.3)). -/
theorem prop12_final_ineq {n q e mA mB : ℕ}
    (hn : 16 ≤ n) (he4 : e ^ 4 ≤ n) (hnlt : n < (e + 1) ^ 4)
    (hq_lo : e ^ 2 ≤ q) (hq_hi : q ≤ n)
    (hmA : mA = q / e ^ 2) (hmB : mB = n / e ^ 2)
    (_hconc : (2 * e - 1) ≤ e ^ 2 ∧ mA + e ^ 2 ≤ mB * e) :
    let s := 2 * e - 1
    let lb : ℝ := (mA * e ^ 2 : ℝ) - mA * s + s * ((mB * e : ℝ) - mA - e ^ 2)
    lb > 2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
        6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) ∧
    2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
        6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) ≥
      2 * (n : ℝ) + q - (21 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have he2 : 2 ≤ e := by
    by_contra hlt; have : e + 1 ≤ 2 := by omega
    have : (e + 1) ^ 4 ≤ 16 := by nlinarith
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have he2_r : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he2
  have h14_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  have he_le_14 : (e : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 : (e : ℝ) ^ (4 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num; exact_mod_cast he4
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _) h4
  have he3_le : (e : ℝ) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h3 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    rw [← h3]
    exact pow_le_pow_left₀ he_pos.le he_le_14 3
  have h14_lt : (n : ℝ) ^ ((1 : ℝ) / 4) < (3 / 2 : ℝ) * (e : ℝ) := by
    have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) < ((e : ℝ) + 1) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num; exact_mod_cast hnlt
    have h1 := lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
    linarith
  have hmA_pos : (0 : ℝ) < (mA : ℝ) := by
    have : 1 ≤ mA := by rw [hmA]; exact Nat.div_pos hq_lo (by positivity)
    exact_mod_cast this
  have hmA_lo : (q : ℝ) - (e : ℝ) ^ 2 < (mA : ℝ) * (e : ℝ) ^ 2 := by
    have : q < (mA + 1) * e ^ 2 := by
      rw [hmA]; have := Nat.lt_div_mul_add (a := q) (b := e ^ 2) (by positivity); nlinarith
    have : (q : ℝ) < ((mA : ℝ) + 1) * (e : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  have hmB_lo : (n : ℝ) - (e : ℝ) ^ 2 < (mB : ℝ) * (e : ℝ) ^ 2 := by
    have : n < (mB + 1) * e ^ 2 := by
      rw [hmB]; have := Nat.lt_div_mul_add (a := n) (b := e ^ 2) (by positivity); nlinarith
    have : (n : ℝ) < ((mB : ℝ) + 1) * (e : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  have hmAe_le : (mA : ℝ) * (e : ℝ) ≤ (q : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    have : mA * e ^ 2 ≤ q := by rw [hmA]; exact Nat.div_mul_le_self q (e ^ 2)
    have : (mA : ℝ) * (e : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast this
    nlinarith
  have hmBe_le : (mB : ℝ) * (e : ℝ) ≤ (n : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    have : mB * e ^ 2 ≤ n := by rw [hmB]; exact Nat.div_mul_le_self n (e ^ 2)
    have : (mB : ℝ) * (e : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast this
    nlinarith
  have hinv_lt : (1 : ℝ) / (e : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le]
    rw [div_lt_iff₀ he_pos]
    have := mul_lt_mul_of_pos_right h14_lt (inv_pos.mpr h14_pos)
    rw [mul_inv_cancel₀ h14_pos.ne'] at this
    linarith
  have hn_m14 : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 4)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  have hq_r : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_hi
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hm14_pos : (0 : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  dsimp only
  have hs_cast : ((2 * e - 1 : ℕ) : ℝ) = 2 * (e : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [hs_cast]
    have hexp := prop12_poly_expand (mA : ℝ) (mB : ℝ) (e : ℝ)
    dsimp only at hexp
    rw [hexp]
    have hn_div : (n : ℝ) / (e : ℝ) < (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [div_eq_mul_one_div]
      calc (n : ℝ) * (1 / (e : ℝ))
          < (n : ℝ) * ((3 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)) := mul_lt_mul_of_pos_left hinv_lt hn_pos
        _ = (3 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
        _ = (3 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by rw [hn_m14]
    have hq_div : (q : ℝ) / (e : ℝ) ≤ (3 / 2 : ℝ) * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [div_eq_mul_one_div]
      calc (q : ℝ) * (1 / (e : ℝ))
          ≤ (q : ℝ) * ((3 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hinv_lt.le hq_nn
        _ = (3 / 2 : ℝ) * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by ring
    have he2_e3 : 2 * (e : ℝ) ^ 2 ≤ (e : ℝ) ^ 3 := by nlinarith
    linarith
  · have : (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hq_r hm14_pos.le
    linarith

/-- Nonemptiness threshold `n ≥ 12156` (`⌈10.5^4⌉`) for Proposition 1.2's regime with `q ≤ n`. -/
lemma prop12_threshold_12156 : 2 ^ 4 * 12155 < 21 ^ 4 ∧ 21 ^ 4 ≤ 2 ^ 4 * 12156 := by norm_num

/-- Threshold `n ≥ 20736 = 12^4` implies `q = 9 n^{3/4}` satisfies `q(1 - 6 n^{-1/4}) ≥ (9/2) n^{3/4}`. -/
lemma prop12_threshold_20736 {n q : ℝ} (hn : 20736 ≤ n) (hq : 9 * n ^ ((3 : ℝ) / 4) ≤ q) :
    q * (1 - 6 * n ^ (-(1 : ℝ) / 4)) ≥ (9 / 2 : ℝ) * n ^ ((3 : ℝ) / 4) := by
  have hn_pos : 0 < n := by linarith
  have h14 : 12 ≤ n ^ ((1 : ℝ) / 4) := by
    have h4 : (12 : ℝ) ^ (4 : ℕ) ≤ (n ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn_pos.le]; norm_num; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _) h4
  have hm14 : n ^ (-(1 : ℝ) / 4) ≤ 1 / 12 := by
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_pos.le]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h14)
  have hq_nn : 0 ≤ q := le_trans (by positivity) hq
  nlinarith

end FlatteningBarriers
