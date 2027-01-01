import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# All-`k` Sperner Bounds, Rank-1 Forcing Ceilings, and Higher-`k` Complex Rigidity (`D_8`)

This module proves, with zero `sorry` and zero custom axioms, nine reusable theorems
supporting Corollary 3.4, Theorem 4.6, and Remark 4.8:

1. Elementary central-binomial upper bounds (`central_binom_sq_bound_even`,
   `central_binom_sq_bound`) and strict all-`k` Sperner separation (`sperner_strict_gt_k`):
   `C(r, ⌊r/2⌋)^2 * (r + 1) ≤ 2^(2r)` for all `r : ℕ`, forcing `r > k` whenever
   `2^k - 1 ≤ C(r, ⌊r/2⌋)` and `k ≥ 2`.
2. Exact zero-column rank-1 forcing ceilings across the non-dimensional regime of `M_k`
   (`rank1_forcing_exact_ceiling_R`, `rank1_forcing_exact_ceiling_C`):
   Lemma 4.1 admits an integer `k` with `2k + 1 ≤ C(r + 1, 2)` over `ℝ` iff `2 ≤ r ≤ 5`
   (`k ≤ 7`, codimension `0` at `r = 5, k = 7`), and with `2k + 1 ≤ r^2` over `ℂ` iff
   `2 ≤ r ≤ 6` (`k ≤ 17`, codimension `1` at `r = 6, k = 17` and codimension `0` up to `r = 5, k = 12`).
3. General-`s` complex 2-face Schur rigidity (`d_general_two_face_schur_identity`,
   `d_general_quad_form_det`, `d_general_quad_form_forces_collinear_C`,
   `d8_no_four_nonzero_complex_solutions`), closing `rk_psd^ℂ(D_8) ≥ 4` via linear-algebraic
   negative-inertia contradiction with zero spectral-theory imports.
-/

namespace ShiftedHamming

open Matrix BigOperators

/-- Exact central-binomial identity `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`. -/
private lemma central_binom_succ_mul (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) =
      (2 * m + 2) * Nat.choose (2 * m + 1) m := by
    have := Nat.add_one_mul_choose_eq (2 * m + 1) m
    linarith
  have h2 : Nat.choose (2 * m + 1) m * (m + 1) =
      (2 * m + 1) * Nat.choose (2 * m) m := by
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      have heq : 2 * m + 1 - m = m + 1 := by omega
      rw [heq] at this
      exact this
    have := Nat.add_one_mul_choose_eq (2 * m) m
    rw [hsym] at this
    linarith
  have h3 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
    calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
        = (m + 1) * (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) := by ring
      _ = (m + 1) * ((2 * m + 2) * Nat.choose (2 * m + 1) m) := by rw [h1]
      _ = (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by ring
      _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
      _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h3

/-- Elementary squared central-binomial bound `C(2m, m)^2 * (2m + 1) ≤ 4^(2m)` for all `m`. -/
theorem central_binom_sq_bound_even (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ)) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec : ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m + 2) (m + 1) : ℝ) =
        2 * ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast central_binom_succ_mul m
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hstep :
        ((m + 1 : ℕ) : ℝ) ^ 2 *
          ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 * ((2 * (m + 1) + 1 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ (2 * (m + 1)) := by
      have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq1]
      have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m + 2) (m + 1) : ℝ) ^ 2 =
          4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 := by
        calc ((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m + 2) (m + 1) : ℝ) ^ 2
            = (((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m + 2) (m + 1) : ℝ)) ^ 2 := by ring
          _ = (2 * ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ)) ^ 2 := by rw [hrec]
          _ = 4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 := by ring
      have hmul :
          ((m + 1 : ℕ) : ℝ) ^ 2 *
            ((Nat.choose (2 * m + 2) (m + 1) : ℝ) ^ 2 * ((2 * m + 2 + 1 : ℕ) : ℝ)) =
          4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) *
            ((Nat.choose (2 * m) m : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) := by
        calc ((m + 1 : ℕ) : ℝ) ^ 2 *
              ((Nat.choose (2 * m + 2) (m + 1) : ℝ) ^ 2 * ((2 * m + 2 + 1 : ℕ) : ℝ))
            = (((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m + 2) (m + 1) : ℝ) ^ 2) *
                ((2 * m + 2 + 1 : ℕ) : ℝ) := by ring
          _ = (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2) *
                ((2 * m + 2 + 1 : ℕ) : ℝ) := by rw [hsq]
          _ = 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) *
                ((Nat.choose (2 * m) m : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) := by ring
      rw [hmul]
      have hcoef : 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) ≤
          16 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hpow : (4 : ℝ) ^ (2 * m + 2) = 16 * (4 : ℝ) ^ (2 * m) := by ring
      rw [hpow]
      have hnonneg1 : (0 : ℝ) ≤ 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) := by
        positivity
      have hnonneg2 : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * m) := by positivity
      calc 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) *
              ((Nat.choose (2 * m) m : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ))
          ≤ 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * m) := by
              exact mul_le_mul_of_nonneg_left ih hnonneg1
        _ ≤ (16 * ((m + 1 : ℕ) : ℝ) ^ 2) * (4 : ℝ) ^ (2 * m) := by
              exact mul_le_mul_of_nonneg_right hcoef hnonneg2
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (16 * (4 : ℝ) ^ (2 * m)) := by ring
    exact le_of_mul_le_mul_left hstep hpos

/-- Elementary central-binomial upper bound `C(r, ⌊r/2⌋)^2 * (r + 1) ≤ 2^(2r)` for all `r : ℕ`. -/
theorem central_binom_sq_bound (r : ℕ) :
    ((Nat.choose r (r / 2) : ℝ)) ^ 2 * ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    have hpow : (2 : ℝ) ^ (2 * (2 * m)) = (4 : ℝ) ^ (2 * m) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [hpow]
    exact central_binom_sq_bound_even m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hdoub : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        have heq : 2 * m + 1 - m = m + 1 := by omega
        rw [heq] at this
        exact this
      have hsucc : Nat.choose (2 * m + 1) m.succ = Nat.choose (2 * m + 1) m := hsym
      omega
    have hdoubR : (2 : ℝ) * (Nat.choose (2 * m + 1) m : ℝ) =
        (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
      exact_mod_cast hdoub
    have heven := central_binom_sq_bound_even (m + 1)
    have hpow : (4 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * (2 * m + 1)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul]
      have he : 2 * (2 * (m + 1)) = 2 * (2 * m + 1) + 2 := by omega
      rw [he, pow_add]; ring
    rw [hpow] at heven
    have hle : ((2 * m + 1 + 1 : ℕ) : ℝ) ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hsq : ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) ^ 2 =
        4 * ((Nat.choose (2 * m + 1) m : ℝ)) ^ 2 := by
      rw [← hdoubR]; ring
    rw [hsq] at heven
    have hnonneg : (0 : ℝ) ≤ ((Nat.choose (2 * m + 1) m : ℝ)) ^ 2 := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hle hnonneg
    linarith

/-- Monotonicity of central binomial coefficients: `a ≤ b → C(a, ⌊a/2⌋) ≤ C(b, ⌊b/2⌋)`. -/
private lemma central_binom_mono {a b : ℕ} (h : a ≤ b) :
    Nat.choose a (a / 2) ≤ Nat.choose b (b / 2) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hab : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep : Nat.choose b (b / 2) ≤ Nat.choose (b + 1) ((b + 1) / 2) := by
        rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h2 : m + m = 2 * m := by omega
          rw [h2]
          have h1 : (2 * m) / 2 = m := by omega
          have h3 : (2 * m + 1) / 2 = m := by omega
          rw [h1, h3]
          exact Nat.choose_le_choose m (Nat.le_succ _)
        · have h1 : (2 * m + 1) / 2 = m := by omega
          have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [h1, h3, Nat.choose_succ_succ]
          omega
      exact le_trans (ih hab) hstep

/-- For every `k ≥ 2`, Sperner's inequality `2^k - 1 ≤ C(r, ⌊r/2⌋)` forces `r ≥ k + 1 > k`,
proving `rk_+(D_k) > k ≥ rk_psd^ℝ(D_k)` strictly for all `k ≥ 2`. -/
theorem sperner_strict_gt_k {k r : ℕ} (hk : 2 ≤ k)
    (hsp : 2 ^ k - 1 ≤ Nat.choose r (r / 2)) : k < r := by
  by_contra hle
  push_neg at hle
  have hmono : Nat.choose r (r / 2) ≤ Nat.choose k (k / 2) := central_binom_mono hle
  have hle_k : 2 ^ k - 1 ≤ Nat.choose k (k / 2) := le_trans hsp hmono
  have hpow4 : (4 : ℕ) ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h1 : ((2 : ℝ) ^ k - 1) ≤ (Nat.choose k (k / 2) : ℝ) := by
    have hge1 : 1 ≤ 2 ^ k := by omega
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub hge1]; norm_num
    rw [← hcast]
    exact_mod_cast hle_k
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow4
    linarith
  have hsq : ((2 : ℝ) ^ k - 1) ^ 2 ≤ ((Nat.choose k (k / 2) : ℝ)) ^ 2 := by nlinarith
  have hcb := central_binom_sq_bound k
  have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hub : ((2 : ℝ) ^ k - 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    calc ((2 : ℝ) ^ k - 1) ^ 2 * ((k + 1 : ℕ) : ℝ)
        ≤ ((Nat.choose k (k / 2) : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hkpos
      _ ≤ (2 : ℝ) ^ (2 * k) := hcb
  have h2k : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [h2k] at hub
  have h4R : (4 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow4
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast at hub
  have hbig : 2 * (k : ℝ) + 2 < (k : ℝ) * (2 : ℝ) ^ k := by nlinarith
  have hdiff : ((2 : ℝ) ^ k - 1) ^ 2 * ((k : ℝ) + 1) - ((2 : ℝ) ^ k) ^ 2 =
      (2 : ℝ) ^ k * ((k : ℝ) * (2 : ℝ) ^ k - 2 * (k : ℝ) - 2) + ((k : ℝ) + 1) := by ring
  have hterm_pos : 0 < (2 : ℝ) ^ k * ((k : ℝ) * (2 : ℝ) ^ k - 2 * (k : ℝ) - 2) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Exact real rank-1 forcing ceiling across the entire non-dimensional regime for `M_k`
(`2k + 1 ≤ C(r + 1, 2)`): there exists `k : ℕ` with `2k + 1 ≤ C(r + 1, 2)` and
`C(r - 1, 2) < k` if and only if `2 ≤ r ≤ 5` (attaining `k ≤ 7`, with `r = 5, k = 7` at
codimension `0`). -/
theorem rank1_forcing_exact_ceiling_R (r : ℕ) :
    (∃ k : ℕ, 2 * k + 1 ≤ Nat.choose (r + 1) 2 ∧ Nat.choose (r - 1) 2 < k) ↔
      2 ≤ r ∧ r ≤ 5 := by
  have hchoose : ∀ n : ℕ, 2 * Nat.choose n 2 = n * (n - 1) := by
    intro n
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by
          have : 2 * m + 1 - 1 = 2 * m := by omega
          rw [this]; ring⟩
    exact Nat.mul_div_cancel' heven
  have h1 := hchoose (r + 1)
  have h2 := hchoose (r - 1)
  constructor
  · rintro ⟨k, hnd, hlt⟩
    by_contra hnot
    have hcases : r ≤ 1 ∨ 6 ≤ r := by omega
    rcases hcases with hr1 | hr6
    · rcases r with _ | _ | r
      · have h0 : Nat.choose 1 2 = 0 := by decide
        omega
      · have h0 : Nat.choose 2 2 = 1 := by decide
        have h0' : Nat.choose 0 2 = 0 := by decide
        omega
      · omega
    · have hge1 : 1 ≤ r := by omega
      have hge2 : 2 ≤ r := by omega
      have hsub1 : (r + 1) - 1 = r := by omega
      have hsub2 : (r - 1) - 1 = r - 2 := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hquad : (r + 1) * r ≤ 2 * ((r - 1) * (r - 2)) + 2 := by
        zify [hge1, hge2]
        nlinarith
      rw [← h1, ← h2] at hquad
      omega
  · rintro ⟨hr2, hr5⟩
    rcases r with _ | _ | _ | _ | _ | _ | r
    · omega
    · omega
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨7, by decide⟩
    · omega

/-- Exact complex rank-1 forcing ceiling across the entire non-dimensional regime for `M_k`
(`2k + 1 ≤ r^2`): there exists `k : ℕ` with `2k + 1 ≤ r^2` and `(r - 2)^2 < k` if and only
if `2 ≤ r ≤ 6` (attaining `k ≤ 17`, with `r = 6, k = 17` at codimension `1` and `r = 5, k = 12`
at codimension `0`). -/
theorem rank1_forcing_exact_ceiling_C (r : ℕ) :
    (∃ k : ℕ, 2 * k + 1 ≤ r * r ∧ (r - 2) * (r - 2) < k) ↔
      2 ≤ r ∧ r ≤ 6 := by
  constructor
  · rintro ⟨k, hnd, hlt⟩
    by_contra hnot
    have hcases : r ≤ 1 ∨ 7 ≤ r := by omega
    rcases hcases with hr1 | hr7
    · rcases r with _ | _ | r <;> omega
    · have hge2 : 2 ≤ r := by omega
      have hquad : r * r ≤ 2 * ((r - 2) * (r - 2)) + 1 := by
        zify [hge2]
        nlinarith
      omega
  · rintro ⟨hr2, hr6⟩
    rcases r with _ | _ | _ | _ | _ | _ | _ | r
    · omega
    · omega
    · exact ⟨1, by omega⟩
    · exact ⟨4, by omega⟩
    · exact ⟨7, by omega⟩
    · exact ⟨12, by omega⟩
    · exact ⟨17, by omega⟩
    · omega

/-- Complex `2 × 2` Hermitian outer product `u u^*`. -/
def outer2C (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => u a * star (u b)

/-- Complex `2 × 2` symmetrized outer product `u v^* + v u^*`. -/
def symOuter2C (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => u a * star (v b) + v a * star (u b)

/-- All-`s` complex 2-face Schur-complement identity used in Theorem 4.6 (`D_8` complex `r = 3`,
covering both `s = 1` and `s = 2`, and generalizing Theorem 4.4's `s = 2` identity). -/
theorem d_general_two_face_schur_identity (s : ℝ) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0)
    (W xi xj : Fin 2 → ℂ) :
    let wi : Fin 2 → ℂ := fun t => ((1 / s : ℝ) : ℂ) * W t + xi t
    let wj : Fin 2 → ℂ := fun t => ((1 / s : ℝ) : ℂ) * W t + xj t
    (((s + 1) * (s + 2) : ℝ) : ℂ) •
      ((((1 / (s + 1) : ℝ) : ℂ) • outer2C (W + wi) +
        ((1 / (s + 1) : ℝ) : ℂ) • outer2C (W + wj) -
        ((1 / s : ℝ) : ℂ) • outer2C W -
        ((1 / (s + 2) : ℝ) : ℂ) • outer2C (W + wi + wj))) =
    outer2C xi + outer2C xj - ((s + 1 : ℝ) : ℂ) • symOuter2C xi xj := by
  have hs0C : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hs1C : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast hs1
  have hs2C : (s : ℂ) + 2 ≠ 0 := by exact_mod_cast hs2
  ext a b
  simp only [outer2C, symOuter2C, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Pi.add_apply, smul_eq_mul, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp [hs0C, hs1C, hs2C]
  ring

/-- Exact determinant `-s(s + 2)` of the general `2 × 2` Hermitian quadratic form
`[[1, -(s + 1)], [-(s + 1), 1]]`. -/
theorem d_general_quad_form_det (s : ℂ) :
    (!![(1 : ℂ), -(s + 1); -(s + 1), 1]).det = -s * (s + 2) := by
  simp [Matrix.det_fin_two]
  ring

/-- For every `s > 0`, the complex 2-face matrix equation
`x_i x_i^* + x_j x_j^* - (s + 1)(x_i x_j^* + x_j x_i^*) = 0` forces `x_i, x_j ∈ ℂ^2` to be
`ℂ`-collinear (`det [x_i, x_j] = 0`). -/
theorem d_general_quad_form_forces_collinear_C (s : ℝ) (hs : 0 < s) (xi xj : Fin 2 → ℂ)
    (heq : outer2C xi + outer2C xj - ((s + 1 : ℝ) : ℂ) • symOuter2C xi xj = 0) :
    xi 0 * xj 1 - xi 1 * xj 0 = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![xi 0, xj 0; xi 1, xj 1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, -((s : ℂ) + 1); -((s : ℂ) + 1), 1]
  have hprod : X * Q * Xᴴ =
      outer2C xi + outer2C xj - ((s + 1 : ℝ) : ℂ) • symOuter2C xi xj := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [X, Q, outer2C, symOuter2C, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;> ring
  have hdet0 : (X * Q * Xᴴ).det = 0 := by
    rw [hprod, heq]
    simp [Matrix.det_fin_two]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, d_general_quad_form_det] at hdet0
  have hXdet : X.det = xi 0 * xj 1 - xi 1 * xj 0 := by
    simp [X, Matrix.det_fin_two]; ring
  rw [hXdet] at hdet0
  have hqne : -(s : ℂ) * ((s : ℂ) + 2) ≠ 0 := by
    have h1 : (-(s : ℝ) * (s + 2)) ≠ 0 := by nlinarith
    exact_mod_cast h1
  have hmul0 : (xi 0 * xj 1 - xi 1 * xj 0) * star (xi 0 * xj 1 - xi 1 * xj 0) = 0 := by
    have hreord : (-(s : ℂ) * ((s : ℂ) + 2)) *
        ((xi 0 * xj 1 - xi 1 * xj 0) * star (xi 0 * xj 1 - xi 1 * xj 0)) = 0 := by
      calc (-(s : ℂ) * ((s : ℂ) + 2)) *
            ((xi 0 * xj 1 - xi 1 * xj 0) * star (xi 0 * xj 1 - xi 1 * xj 0))
          = (xi 0 * xj 1 - xi 1 * xj 0) * (-(s : ℂ) * ((s : ℂ) + 2)) *
              star (xi 0 * xj 1 - xi 1 * xj 0) := by ring
        _ = 0 := hdet0
    exact (mul_eq_zero.mp hreord).resolve_left hqne
  rcases mul_eq_zero.mp hmul0 with h0 | h0
  · exact h0
  · simpa using congr_arg star h0

/-- Linear-algebraic negative-inertia endgame for Theorem 4.6 (`D_8` complex `r = 3`):
for every `s > 0`, no four nonzero complex numbers `z_0, z_1, z_2, z_3 ∈ ℂ \ {0}` can satisfy
`|z_a|^2 + |z_b|^2 - 2(s + 1) Re(z_a \bar{z}_b) = 0` for all `a ≠ b`. -/
theorem d8_no_four_nonzero_complex_solutions (s : ℝ) (hs : 0 < s) (z : Fin 4 → ℂ)
    (hz : ∀ a, z a ≠ 0)
    (hpair : ∀ a b, a ≠ b →
      Complex.normSq (z a) + Complex.normSq (z b) -
        2 * (s + 1) * (z a * star (z b)).re = 0) :
    False := by
  -- Explicitly construct a nonzero c : Fin 4 → ℝ orthogonal to (1, Re z, Im z) via 2x2 determinants
  have hex_c : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧
      (∑ a : Fin 4, c a = 0) ∧
      (∑ a : Fin 4, c a * (z a).re = 0) ∧
      (∑ a : Fin 4, c a * (z a).im = 0) := by
    let u1 : ℝ := (z 1).re - (z 0).re
    let u2 : ℝ := (z 2).re - (z 0).re
    let u3 : ℝ := (z 3).re - (z 0).re
    let v1 : ℝ := (z 1).im - (z 0).im
    let v2 : ℝ := (z 2).im - (z 0).im
    let v3 : ℝ := (z 3).im - (z 0).im
    let d1 : ℝ := u2 * v3 - u3 * v2
    let d2 : ℝ := u3 * v1 - u1 * v3
    let d3 : ℝ := u1 * v2 - u2 * v1
    by_cases hdet : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0
    · refine ⟨![-(d1 + d2 + d3), d1, d2, d3], ?_, ?_, ?_, ?_⟩
      · intro h0
        rcases hdet with h1 | h2 | h3
        · exact h1 (by simpa using congr_fun h0 1)
        · exact h2 (by simpa using congr_fun h0 2)
        · exact h3 (by simpa using congr_fun h0 3)
      · simp [Fin.sum_univ_four]; ring
      · simp [Fin.sum_univ_four, d1, d2, d3, u1, u2, u3, v1, v2, v3]; ring
      · simp [Fin.sum_univ_four, d1, d2, d3, u1, u2, u3, v1, v2, v3]; ring
    · push_neg at hdet
      rcases hdet with ⟨_, _, hd3⟩
      by_cases hu1 : u1 ≠ 0
      · refine ⟨![u2 - u1, -u2, u1, 0], ?_, ?_, ?_, ?_⟩
        · intro h0; exact hu1 (by simpa using congr_fun h0 2)
        · simp [Fin.sum_univ_four]; ring
        · simp [Fin.sum_univ_four, u1, u2]; ring
        · simp [Fin.sum_univ_four]
          have : (u2 - u1) * (z 0).im + (-u2) * (z 1).im + u1 * (z 2).im = d3 := by
            simp [d3, u1, u2, v1, v2]; ring
          linarith
      · push_neg at hu1
        by_cases hv1 : v1 ≠ 0
        · refine ⟨![v2 - v1, -v2, v1, 0], ?_, ?_, ?_, ?_⟩
          · intro h0; exact hv1 (by simpa using congr_fun h0 2)
          · simp [Fin.sum_univ_four]; ring
          · simp [Fin.sum_univ_four]
            have : (v2 - v1) * (z 0).re + (-v2) * (z 1).re + v1 * (z 2).re = -d3 := by
              simp [d3, u1, u2, v1, v2]; ring
            linarith
          · simp [Fin.sum_univ_four, v1, v2]; ring
        · push_neg at hv1
          refine ⟨![1, -1, 0, 0], ?_, ?_, ?_, ?_⟩
          · intro h0
            have : (1 : ℝ) = 0 := by simpa using congr_fun h0 0
            norm_num at this
          · simp [Fin.sum_univ_four]
          · simp [Fin.sum_univ_four]
            have : (z 1).re = (z 0).re := by linarith [show (z 1).re - (z 0).re = 0 from hu1]
            linarith
          · simp [Fin.sum_univ_four]
            have : (z 1).im = (z 0).im := by linarith [show (z 1).im - (z 0).im = 0 from hv1]
            linarith
  obtain ⟨c, hc_ne, hc_sum, hc_re, hc_im⟩ := hex_c
  have hmul_split : ∀ (f g : Fin 4 → ℝ),
      ∑ a : Fin 4, ∑ b : Fin 4, f a * g b = (∑ a : Fin 4, f a) * (∑ b : Fin 4, g b) := by
    intro f g
    calc ∑ a : Fin 4, ∑ b : Fin 4, f a * g b
        = ∑ a : Fin 4, f a * (∑ b : Fin 4, g b) := by
            congr 1; ext a; rw [Finset.mul_sum]
      _ = (∑ a : Fin 4, f a) * (∑ b : Fin 4, g b) := by rw [Finset.sum_mul]
  have hway1 :
      ∑ a : Fin 4, ∑ b : Fin 4,
        c a * c b * (Complex.normSq (z a) + Complex.normSq (z b) -
          2 * (s + 1) * (z a * star (z b)).re) = 0 := by
    have hterm : ∀ a b : Fin 4,
        c a * c b * (Complex.normSq (z a) + Complex.normSq (z b) -
          2 * (s + 1) * (z a * star (z b)).re) =
        ((c a * Complex.normSq (z a)) * c b + c a * (c b * Complex.normSq (z b))) -
        (2 * (s + 1) * ((c a * (z a).re) * (c b * (z b).re)) +
          2 * (s + 1) * ((c a * (z a).im) * (c b * (z b).im))) := by
      intro a b
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 := hmul_split (fun a => c a * Complex.normSq (z a)) c
    have h2 := hmul_split c (fun b => c b * Complex.normSq (z b))
    have h3 := hmul_split (fun a => c a * (z a).re) (fun b => c b * (z b).re)
    have h4 := hmul_split (fun a => c a * (z a).im) (fun b => c b * (z b).im)
    have h3s : ∑ a : Fin 4, ∑ b : Fin 4, 2 * (s + 1) * ((c a * (z a).re) * (c b * (z b).re)) =
        2 * (s + 1) * ((∑ a : Fin 4, c a * (z a).re) * (∑ b : Fin 4, c b * (z b).re)) := by
      rw [← h3, Finset.mul_sum]; congr 1; ext a; rw [Finset.mul_sum]
    have h4s : ∑ a : Fin 4, ∑ b : Fin 4, 2 * (s + 1) * ((c a * (z a).im) * (c b * (z b).im)) =
        2 * (s + 1) * ((∑ a : Fin 4, c a * (z a).im) * (∑ b : Fin 4, c b * (z b).im)) := by
      rw [← h4, Finset.mul_sum]; congr 1; ext a; rw [Finset.mul_sum]
    rw [h1, h2, h3s, h4s, hc_sum, hc_re, hc_im]
    ring
  have hway2 :
      ∑ a : Fin 4, ∑ b : Fin 4,
        c a * c b * (Complex.normSq (z a) + Complex.normSq (z b) -
          2 * (s + 1) * (z a * star (z b)).re) =
      -2 * s * ∑ a : Fin 4, (c a) ^ 2 * Complex.normSq (z a) := by
    have hdiag : ∀ a : Fin 4,
        ∑ b : Fin 4,
          c a * c b * (Complex.normSq (z a) + Complex.normSq (z b) -
            2 * (s + 1) * (z a * star (z b)).re) =
        -2 * s * ((c a) ^ 2 * Complex.normSq (z a)) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      · intro b _ hba
        rw [hpair a b (Ne.symm hba), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    simp_rw [hdiag, ← Finset.mul_sum]
  have hpos_sum : 0 < ∑ a : Fin 4, (c a) ^ 2 * Complex.normSq (z a) := by
    have hex : ∃ a : Fin 4, c a ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hc_ne (funext hall)
    obtain ⟨a0, ha0⟩ := hex
    apply Finset.sum_pos'
    · intro a _
      exact mul_nonneg (sq_nonneg (c a)) (Complex.normSq_nonneg (z a))
    · refine ⟨a0, Finset.mem_univ a0, mul_pos (sq_pos_of_ne_zero ha0) ?_⟩
      exact Complex.normSq_pos.mpr (hz a0)
  nlinarith

end ShiftedHamming
