import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cone Duality and Rank-1 `{0, 1/2}` Chvatal-Gomory Cut Soundness

This module proves two unconditional foundational theorems supporting Section 5
(Nonnegative Rank of `M_3` Across the Projective Pencil `W_8(t)` and `K_9^*`):

1. **Rank-1 3-row `{0, 1/2}`-CG soundness (`cg_3row_half_sound`)** and its
   general odd-row generalization (`cg_odd_half_sound`): for any nonnegative
   integer vector `x : Fin n -> ℕ`, if three nonnegative integer inequalities
   `r_a^T x >= 1`, `r_b^T x >= 1`, `r_c^T x >= 1` hold, then the rounded
   inequality `ceil((r_a + r_b + r_c) / 2)^T x >= 2` holds unconditionally.
2. **Exact arbitrary-precision integer Farkas weak duality
   (`integer_farkas_weak_duality_Q`, `integer_farkas_weak_duality_Nat`)**:
   given `A : Fin m -> Fin n -> ℕ`, `b : Fin m -> ℕ`, dual multipliers
   `y : Fin m -> ℕ`, and `D > 0` satisfying `∀ j, ∑ i, y i * A i j ≤ D`,
   every primal feasible `x ≥ 0` with `A x ≥ b` obeys `∑ j, x j ≥ (∑ i, b i * y i) / D`.
-/

open scoped BigOperators
open Finset

namespace ShiftedHamming

/-- Ceiling of `s / 2` in natural-number arithmetic: `(s + 1) / 2`. -/
def ceilHalf (s : ℕ) : ℕ := (s + 1) / 2

lemma two_mul_ceilHalf_ge (s : ℕ) : s ≤ 2 * ceilHalf s := by
  unfold ceilHalf
  omega

/-- Unconditional soundness of Rank-1 3-row `{0, 1/2}` Chvatal-Gomory cuts over `ℕ^n`.
If `r_a^T x ≥ 1`, `r_b^T x ≥ 1`, and `r_c^T x ≥ 1` for `x : Fin n → ℕ`, then
`∑ j, ceil((r_a j + r_b j + r_c j) / 2) * x j ≥ 2`. -/
theorem cg_3row_half_sound {n : ℕ} (ra rb rc x : Fin n → ℕ)
    (ha : 1 ≤ ∑ j : Fin n, ra j * x j)
    (hb : 1 ≤ ∑ j : Fin n, rb j * x j)
    (hc : 1 ≤ ∑ j : Fin n, rc j * x j) :
    2 ≤ ∑ j : Fin n, ceilHalf (ra j + rb j + rc j) * x j := by
  have hsum : 3 ≤ ∑ j : Fin n, (ra j + rb j + rc j) * x j := by
    calc 3 = 1 + 1 + 1 := by norm_num
      _ ≤ (∑ j : Fin n, ra j * x j) + (∑ j : Fin n, rb j * x j) +
            (∑ j : Fin n, rc j * x j) := by omega
      _ = ∑ j : Fin n, (ra j * x j + rb j * x j + rc j * x j) := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ j : Fin n, (ra j + rb j + rc j) * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  have h2 : ∑ j : Fin n, (ra j + rb j + rc j) * x j ≤
      2 * ∑ j : Fin n, ceilHalf (ra j + rb j + rc j) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hce := two_mul_ceilHalf_ge (ra j + rb j + rc j)
    calc (ra j + rb j + rc j) * x j
        ≤ (2 * ceilHalf (ra j + rb j + rc j)) * x j := Nat.mul_le_mul_right (x j) hce
      _ = 2 * (ceilHalf (ra j + rb j + rc j) * x j) := by ring
  omega

/-- General odd-row `{0, 1/2}`-CG cut soundness: combining `2 * m - 1` rows each
having LHS `≥ 1` on `x : Fin n → ℕ` yields `∑ j, ceil((∑ t, R t j) / 2) * x j ≥ m`. -/
theorem cg_odd_half_sound {n m : ℕ} (hm : 1 ≤ m)
    (R : Fin (2 * m - 1) → Fin n → ℕ) (x : Fin n → ℕ)
    (hR : ∀ t : Fin (2 * m - 1), 1 ≤ ∑ j : Fin n, R t j * x j) :
    m ≤ ∑ j : Fin n, ceilHalf (∑ t : Fin (2 * m - 1), R t j) * x j := by
  have hsum : 2 * m - 1 ≤ ∑ j : Fin n, (∑ t : Fin (2 * m - 1), R t j) * x j := by
    have h1 : 2 * m - 1 ≤ ∑ t : Fin (2 * m - 1), ∑ j : Fin n, R t j * x j := by
      calc 2 * m - 1
          = ∑ _t : Fin (2 * m - 1), (1 : ℕ) := by simp
        _ ≤ ∑ t : Fin (2 * m - 1), ∑ j : Fin n, R t j * x j :=
            Finset.sum_le_sum fun t _ => hR t
    rw [Finset.sum_comm] at h1
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have h2 : ∑ j : Fin n, (∑ t : Fin (2 * m - 1), R t j) * x j ≤
      2 * ∑ j : Fin n, ceilHalf (∑ t : Fin (2 * m - 1), R t j) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hce := two_mul_ceilHalf_ge (∑ t : Fin (2 * m - 1), R t j)
    calc (∑ t : Fin (2 * m - 1), R t j) * x j
        ≤ (2 * ceilHalf (∑ t : Fin (2 * m - 1), R t j)) * x j := Nat.mul_le_mul_right (x j) hce
      _ = 2 * (ceilHalf (∑ t : Fin (2 * m - 1), R t j) * x j) := by ring
  omega

/-- Exact integer Farkas weak duality over `ℚ`: if `y : Fin m → ℕ` and `D > 0`
satisfy `∑ i, y i * A i j ≤ D` for every column `j`, then every `x : Fin n → ℚ`
with `x ≥ 0` and `A x ≥ b` obeys `∑ j, x j ≥ (∑ i, b i * y i) / D`. -/
theorem integer_farkas_weak_duality_Q {m n : ℕ}
    (A : Fin m → Fin n → ℕ) (b y : Fin m → ℕ) (D : ℕ) (hD : 0 < D)
    (hdual : ∀ j : Fin n, ∑ i : Fin m, y i * A i j ≤ D)
    (x : Fin n → ℚ) (hx_nonneg : ∀ j : Fin n, 0 ≤ x j)
    (hprimal : ∀ i : Fin m, (b i : ℚ) ≤ ∑ j : Fin n, (A i j : ℚ) * x j) :
    ((∑ i : Fin m, b i * y i : ℕ) : ℚ) / (D : ℚ) ≤ ∑ j : Fin n, x j := by
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  rw [div_le_iff₀ hD_pos]
  have h_left : ((∑ i : Fin m, b i * y i : ℕ) : ℚ) ≤
      ∑ i : Fin m, ∑ j : Fin n, (y i : ℚ) * (A i j : ℚ) * x j := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_mul]
    refine Finset.sum_le_sum (f := fun i => (b i : ℚ) * (y i : ℚ)) fun i _ => ?_
    have hy0 : (0 : ℚ) ≤ (y i : ℚ) := Nat.cast_nonneg _
    calc (b i : ℚ) * (y i : ℚ)
        = (y i : ℚ) * (b i : ℚ) := by ring
      _ ≤ (y i : ℚ) * ∑ j : Fin n, (A i j : ℚ) * x j :=
            mul_le_mul_of_nonneg_left (hprimal i) hy0
      _ = ∑ j : Fin n, (y i : ℚ) * ((A i j : ℚ) * x j) := Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, (y i : ℚ) * (A i j : ℚ) * x j := by
            refine Finset.sum_congr rfl fun j _ => by ring
  have h_right : ∑ j : Fin n, ∑ i : Fin m, (y i : ℚ) * (A i j : ℚ) * x j ≤
      (∑ j : Fin n, x j) * (D : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hd_q : ∑ i : Fin m, (y i : ℚ) * (A i j : ℚ) ≤ (D : ℚ) := by
      have hcast : ((∑ i : Fin m, y i * A i j : ℕ) : ℚ) ≤ (D : ℚ) :=
        Nat.cast_le.mpr (hdual j)
      simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    calc ∑ i : Fin m, (y i : ℚ) * (A i j : ℚ) * x j
        = (∑ i : Fin m, (y i : ℚ) * (A i j : ℚ)) * x j := (Finset.sum_mul _ _ _).symm
      _ ≤ (D : ℚ) * x j := mul_le_mul_of_nonneg_right hd_q (hx_nonneg j)
      _ = x j * (D : ℚ) := by ring
  rw [Finset.sum_comm] at h_left
  exact le_trans h_left h_right

/-- Integer cardinality corollary of Farkas weak duality: if `x : Fin n → ℕ` satisfies
`A x ≥ b` and `y, D` satisfy `A^T y ≤ D · 1`, then `∑ i, b i * y i ≤ D * ∑ j, x j`,
and if `D * L < ∑ i, b i * y i`, then `L + 1 ≤ ∑ j, x j`. -/
theorem integer_farkas_weak_duality_Nat {m n : ℕ}
    (A : Fin m → Fin n → ℕ) (b y : Fin m → ℕ) (D : ℕ)
    (hdual : ∀ j : Fin n, ∑ i : Fin m, y i * A i j ≤ D)
    (x : Fin n → ℕ) (hprimal : ∀ i : Fin m, b i ≤ ∑ j : Fin n, A i j * x j) :
    ∑ i : Fin m, b i * y i ≤ D * ∑ j : Fin n, x j := by
  have h1 : ∑ i : Fin m, b i * y i ≤ ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc b i * y i
        = y i * b i := by ring
      _ ≤ y i * ∑ j : Fin n, A i j * x j := Nat.mul_le_mul_left (y i) (hprimal i)
      _ = ∑ j : Fin n, y i * (A i j * x j) := Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, y i * A i j * x j := by
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_comm] at h1
  have h2 : ∑ j : Fin n, ∑ i : Fin m, y i * A i j * x j ≤ D * ∑ j : Fin n, x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i : Fin m, y i * A i j * x j
        = (∑ i : Fin m, y i * A i j) * x j := (Finset.sum_mul _ _ _).symm
      _ ≤ D * x j := Nat.mul_le_mul_right (x j) (hdual j)
  exact le_trans h1 h2

theorem integer_farkas_strict_ceil_lb {m n L : ℕ}
    (A : Fin m → Fin n → ℕ) (b y : Fin m → ℕ) (D : ℕ)
    (hdual : ∀ j : Fin n, ∑ i : Fin m, y i * A i j ≤ D)
    (hstrict : D * L < ∑ i : Fin m, b i * y i)
    (x : Fin n → ℕ) (hprimal : ∀ i : Fin m, b i ≤ ∑ j : Fin n, A i j * x j) :
    L + 1 ≤ ∑ j : Fin n, x j := by
  have h := integer_farkas_weak_duality_Nat A b y D hdual x hprimal
  have hlt : D * L < D * ∑ j : Fin n, x j := lt_of_lt_of_le hstrict h
  have hD_pos : 0 < D := by
    cases D with
    | zero => simp at hlt
    | succ d => exact Nat.succ_pos d
  have hlt2 : L < ∑ j : Fin n, x j := (Nat.mul_lt_mul_left hD_pos).mp hlt
  omega

end ShiftedHamming
