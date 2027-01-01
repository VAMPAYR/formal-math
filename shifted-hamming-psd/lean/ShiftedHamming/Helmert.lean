import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rational Helmert PSD Factorizations and One-Half Extension (All `k ≥ 2`)

This module formalizes for every integer `k ≥ 2`:
- The punctured hypercube `U k = {0, 1}^k \ {1_k}`, Hamming weight `weightQ`,
  Hamming distance `hammingDist`, the one-half matrix `Dk_entry`, and the
  two-half shifted Hamming slack matrix `Mk_entry`.
- The integer Helmert orthogonal basis `H` of `{v ∈ ℚ^k : ∑ v_j = 0}` with
  squared norms `D_t = t (t + 1)` and exact telescoping Gram identity
  `∑_t H_{t,i} H_{t,j} / D_t = δ_{ij} - 1/k`, implying the exact Parseval
  identity `h(v)^T D^{-1} h(v) = w(v) (k - w(v)) / k`.
- **Theorem 3.1 (`helmert_Dk_psd_A`, `helmert_Dk_psd_B`, `helmert_Dk_trace`,
  `helmert_Mk_schur_nonneg`, `helmert_Mk_psd_A`, `helmert_Mk_psd_B`,
  `helmert_Mk_trace`):** Exact radical-free rational symmetric PSD factorizations
  of size `k × k` for `D_k` and `(k + 1) × (k + 1)` for `M_k`, certifying both
  quadratic-form PSDness (`0 ≤ z^T X z`) and exact trace reconstruction.
- **Proposition 3.3 (`onehalf_C_const_psd`, `onehalf_C_const_trace`, `onehalf_B_E_psd`,
  `onehalf_Mk_E_trace_non1`, `onehalf_Mk_E_trace_ones`):** Exact rational `C_const^R` constant-trace identity
  `Tr(A_D(a) C_const^R) = 1` and exact `k × k` rational PSD factorization of
  the entire `E`-half `M_k|_E` (including the all-ones row `1_{2k}`).
-/

open scoped BigOperators
open Finset Matrix

namespace ShiftedHamming

/-! ## Section 1: Punctured Hypercube `U_k`, `D_k`, and `M_k` -/

/-- Rational indicator `{0, 1}` of a Boolean coordinate. -/
def bitVal (b : Bool) : ℚ := if b then 1 else 0

lemma bitVal_sq (b : Bool) : bitVal b * bitVal b = bitVal b := by
  cases b <;> simp [bitVal]

/-- Hamming weight as a natural number. -/
def weightNat {k : ℕ} (v : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => v i = true)).card

/-- Hamming weight over `ℚ`. -/
def weightQ {k : ℕ} (v : Fin k → Bool) : ℚ :=
  ∑ i : Fin k, bitVal (v i)

lemma weightQ_eq_cast_weightNat {k : ℕ} (v : Fin k → Bool) :
    weightQ v = (weightNat v : ℚ) := by
  unfold weightQ weightNat bitVal
  rw [Finset.sum_boole]

/-- Punctured Boolean hypercube `U_k = {0, 1}^k \ {1_k}`. -/
def U (k : ℕ) : Type := { v : Fin k → Bool // ∃ i : Fin k, v i = false }

lemma weightNat_lt_k {k : ℕ} (a : U k) : weightNat a.1 < k := by
  obtain ⟨i₀, hi₀⟩ := a.2
  have hss : Finset.univ.filter (fun i : Fin k => a.1 i = true) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k => a.1 i = true) := by
      rw [heq]; exact Finset.mem_univ i₀
    simp [hi₀] at hmem
  simpa [weightNat] using Finset.card_lt_card hss

lemma weightNat_le_k_sub_one {k : ℕ} (a : U k) : weightNat a.1 ≤ k - 1 := by
  have := weightNat_lt_k a
  omega

lemma k_sub_weightQ_pos {k : ℕ} (a : U k) : (0 : ℚ) < (k : ℚ) - weightQ a.1 := by
  rw [weightQ_eq_cast_weightNat]
  have hlt : (weightNat a.1 : ℚ) < (k : ℚ) := Nat.cast_lt.mpr (weightNat_lt_k a)
  linarith

lemma k_sub_one_sub_weightQ_nonneg {k : ℕ} (a : U k) :
    (0 : ℚ) ≤ (k : ℚ) - 1 - weightQ a.1 := by
  rw [weightQ_eq_cast_weightNat]
  have hle : weightNat a.1 + 1 ≤ k := weightNat_lt_k a
  have hq : (weightNat a.1 : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hle
  linarith

lemma weightQ_nonneg {k : ℕ} (v : Fin k → Bool) : (0 : ℚ) ≤ weightQ v := by
  rw [weightQ_eq_cast_weightNat]
  exact Nat.cast_nonneg _

/-- Hamming distance `d_H(u, v)` over `ℚ`. -/
def hammingDist {k : ℕ} (u v : Fin k → Bool) : ℚ :=
  ∑ i : Fin k, if u i = v i then (0 : ℚ) else 1

lemma hammingDist_eq_weights_sub_dot {k : ℕ} (u v : Fin k → Bool) :
    hammingDist u v =
      weightQ u + weightQ v - 2 * ∑ i : Fin k, bitVal (u i) * bitVal (v i) := by
  unfold hammingDist weightQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases u i <;> cases v i <;> norm_num [bitVal]

lemma hammingDist_ones_left {k : ℕ} (v : Fin k → Bool) :
    hammingDist (fun _ => true) v = (k : ℚ) - weightQ v := by
  unfold hammingDist weightQ
  have hk : (k : ℚ) = ∑ _i : Fin k, (1 : ℚ) := by simp
  rw [hk, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp [bitVal]

/-- One-half punctured hypercube Hamming distance matrix `D_k[a, b] = d_H(a, b)`. -/
def Dk_entry {k : ℕ} (a b : U k) : ℚ := hammingDist a.1 b.1

/-- Row index type of `M_k = M(HAM_k) - J` of cardinality `2 * 2^k - 1`. -/
inductive MkRow (k : ℕ) where
  | E_row (a : U k)
  | O_row (b : U k)
  | ones

/-- Entry of the two-half shifted Hamming slack matrix `M_k = M(HAM_k) - J`. -/
def Mk_entry {k : ℕ} (x : MkRow k) (y : U k × U k) : ℚ :=
  match x with
  | MkRow.E_row a => ((k : ℚ) - weightQ y.1.1) + hammingDist a.1 y.2.1 - 1
  | MkRow.O_row b => hammingDist b.1 y.1.1 + ((k : ℚ) - weightQ y.2.1) - 1
  | MkRow.ones    => ((k : ℚ) - weightQ y.1.1) + ((k : ℚ) - weightQ y.2.1) - 1

/-! ## Section 2: Rational Helmert Orthogonal Basis and Telescoping Identity -/

/-- Entry `(t, j)` of the `(k - 1) × k` integer Helmert matrix `H`, where `t : Fin (k - 1)`
indexes row `t' = t + 1 ∈ {1, ..., k - 1}` equal to `(1, ..., 1 [t' times], -t', 0, ..., 0)`. -/
def helmertH {k : ℕ} (t : Fin (k - 1)) (j : Fin k) : ℚ :=
  if j.1 < t.1 + 1 then 1
  else if j.1 = t.1 + 1 then -((t.1 + 1 : ℕ) : ℚ)
  else 0

/-- Squared Euclidean norm `D_t = (t + 1)(t + 2)` of row `t` of `H`. -/
def helmertD {k : ℕ} (t : Fin (k - 1)) : ℚ :=
  ((t.1 + 1 : ℕ) : ℚ) * ((t.1 + 2 : ℕ) : ℚ)

lemma helmertD_pos {k : ℕ} (t : Fin (k - 1)) : (0 : ℚ) < helmertD t := by
  unfold helmertD
  positivity

/-- Telescoping rational sum `∑_{t = a}^{b - 1} 1 / ((t + 1)(t + 2)) = 1/(a + 1) - 1/(b + 1)`. -/
lemma sum_inv_t_mul_t_succ (a b : ℕ) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 : ℚ) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) =
      1 / ((a + 1 : ℕ) : ℚ) - 1 / ((b + 1 : ℕ) : ℚ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hm_cast : ((m + 1 + 1 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by norm_cast
    rw [hm_cast]
    field_simp
    push_cast
    ring

/-- Core Helmert Gram identity: for all `k ≥ 2` and `i, j : Fin k`,
`∑ t, H_{t, i} * H_{t, j} / D_t = δ_{ij} - 1 / k`. -/
theorem helmert_gram_identity {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    ∑ t : Fin (k - 1), helmertH t i * helmertH t j / helmertD t =
      (if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ) := by
  have hk_eq : k - 1 + 1 = k := by omega
  have hk_pos : (k : ℚ) ≠ 0 := by positivity
  -- Rewrite Fin (k - 1) sum as Finset.Ico 0 (k - 1) sum
  have hsum_eq : ∀ f : ℕ → ℚ,
      ∑ t : Fin (k - 1), f t.1 = ∑ t ∈ Finset.Ico 0 (k - 1), f t := by
    intro f
    rw [Fin.sum_univ_eq_sum_range, Nat.Ico_zero_eq_range]
  -- Define term function over ℕ
  let term : ℕ → ℚ := fun t =>
    (if i.1 < t + 1 then (1 : ℚ) else if i.1 = t + 1 then -((t + 1 : ℕ) : ℚ) else 0) *
    (if j.1 < t + 1 then (1 : ℚ) else if j.1 = t + 1 then -((t + 1 : ℕ) : ℚ) else 0) /
    (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ))
  have hLHS : ∑ t : Fin (k - 1), helmertH t i * helmertH t j / helmertD t =
      ∑ t ∈ Finset.Ico 0 (k - 1), term t := by
    simpa [helmertH, helmertD, term] using hsum_eq term
  rw [hLHS]
  -- Case split on max(i.1, j.1) = 0 vs > 0, and i vs j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hi0 : i.1 = 0
    · have hterm_eq : ∀ t ∈ Finset.Ico 0 (k - 1),
          term t = 1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) := by
        intro t _
        simp only [term, hi0]
        have hlt : 0 < t + 1 := Nat.succ_pos t
        simp [hlt]
      rw [Finset.sum_congr rfl hterm_eq, sum_inv_t_mul_t_succ 0 (k - 1) (Nat.zero_le _), hk_eq]
      norm_num
    · have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      have hi_le : i.1 - 1 < k - 1 := by omega
      have hsplit1 : Finset.Ico 0 (k - 1) =
          Finset.Ico 0 (i.1 - 1) ∪ Finset.Ico (i.1 - 1) (k - 1) :=
        (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (le_of_lt hi_le)).symm
      rw [hsplit1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (i.1 - 1) (k - 1))]
      have hzero : ∑ t ∈ Finset.Ico 0 (i.1 - 1), term t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_Ico] at ht
        have h1 : ¬ (i.1 < t + 1) := by omega
        have h2 : i.1 ≠ t + 1 := by omega
        dsimp only [term]
        rw [if_neg h1, if_neg h2]
        ring
      rw [hzero, zero_add]
      have hsplit2 : Finset.Ico (i.1 - 1) (k - 1) =
          insert (i.1 - 1) (Finset.Ico i.1 (k - 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit2, Finset.sum_insert (by simp; omega)]
      have hdiag : term (i.1 - 1) = 1 - 1 / ((i.1 + 1 : ℕ) : ℚ) := by
        have heq : i.1 - 1 + 1 = i.1 := by omega
        have heq2 : i.1 - 1 + 2 = i.1 + 1 := by omega
        simp only [term, heq, heq2, lt_self_iff_false, ↓reduceIte]
        have hiq : ((i.1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hi1q : ((i.1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
      have htail : ∑ t ∈ Finset.Ico i.1 (k - 1), term t =
          1 / ((i.1 + 1 : ℕ) : ℚ) - 1 / (k : ℚ) := by
        have hteq : ∀ t ∈ Finset.Ico i.1 (k - 1),
            term t = 1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          have hlt : i.1 < t + 1 := by omega
          dsimp only [term]
          rw [if_pos hlt]
          ring
        rw [Finset.sum_congr rfl hteq, sum_inv_t_mul_t_succ i.1 (k - 1) (by omega), hk_eq]
      rw [hdiag, htail]
      ring
  · -- Distinct coordinates `i ≠ j`
    simp only [hij, ↓reduceIte, zero_sub]
    -- Use symmetry via m = max i.1 j.1 ≥ 1
    let m : ℕ := max i.1 j.1
    have hm_pos : 1 ≤ m := by
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    have hm_lt : m - 1 < k - 1 := by omega
    have hsplit1 : Finset.Ico 0 (k - 1) =
        Finset.Ico 0 (m - 1) ∪ Finset.Ico (m - 1) (k - 1) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (le_of_lt hm_lt)).symm
    rw [hsplit1, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (m - 1) (k - 1))]
    have hzero : ∑ t ∈ Finset.Ico 0 (m - 1), term t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      by_cases hle : i.1 ≤ j.1
      · have hjm : m = j.1 := max_eq_right hle
        have h1 : ¬ (j.1 < t + 1) := by omega
        have h2 : j.1 ≠ t + 1 := by omega
        dsimp only [term]
        rw [if_neg h1, if_neg h2]
        ring
      · have him : m = i.1 := max_eq_left (le_of_not_ge hle)
        have h1 : ¬ (i.1 < t + 1) := by omega
        have h2 : i.1 ≠ t + 1 := by omega
        dsimp only [term]
        rw [if_neg h1, if_neg h2]
        ring
    rw [hzero, zero_add]
    have hsplit2 : Finset.Ico (m - 1) (k - 1) =
        insert (m - 1) (Finset.Ico m (k - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit2, Finset.sum_insert (by simp; omega)]
    have hcross : term (m - 1) = -(1 / ((m + 1 : ℕ) : ℚ)) := by
      have heq : m - 1 + 1 = m := by omega
      have heq2 : m - 1 + 2 = m + 1 := by omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hmq : ((m : ℕ) : ℚ) ≠ 0 := by positivity
      have hm1q : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      by_cases hle : i.1 < j.1
      · have hjm : m = j.1 := max_eq_right (le_of_lt hle)
        have hi_lt : i.1 < m := by omega
        dsimp only [term]
        rw [heq, heq2, ← hjm]
        simp only [hi_lt, lt_self_iff_false, ↓reduceIte]
        field_simp [hmq, hm1q]
      · have hj_lt : j.1 < i.1 := by omega
        have him : m = i.1 := max_eq_left (le_of_lt hj_lt)
        have hj_ltm : j.1 < m := by omega
        dsimp only [term]
        rw [heq, heq2, ← him]
        simp only [hj_ltm, lt_self_iff_false, ↓reduceIte]
        field_simp [hmq, hm1q]
    have htail : ∑ t ∈ Finset.Ico m (k - 1), term t =
        1 / ((m + 1 : ℕ) : ℚ) - 1 / (k : ℚ) := by
      have hteq : ∀ t ∈ Finset.Ico m (k - 1),
          term t = 1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        have hi_lt : i.1 < t + 1 := by omega
        have hj_lt : j.1 < t + 1 := by omega
        dsimp only [term]
        rw [if_pos hi_lt, if_pos hj_lt]
        ring
      rw [Finset.sum_congr rfl hteq, sum_inv_t_mul_t_succ m (k - 1) (by omega), hk_eq]
    rw [hcross, htail]
    ring

/-- Helmert coordinate vector `h(v) = H v ∈ ℚ^{k - 1}`. -/
def helmertProj {k : ℕ} (v : Fin k → Bool) (t : Fin (k - 1)) : ℚ :=
  ∑ j : Fin k, helmertH t j * bitVal (v j)

/-- Exact Helmert inner-product identity:
`h(u)^T D^{-1} h(v) = ⟨u, v⟩ - w(u) w(v) / k`. -/
theorem helmert_inner_product {k : ℕ} (hk : 2 ≤ k) (u v : Fin k → Bool) :
    ∑ t : Fin (k - 1), helmertProj u t * helmertProj v t / helmertD t =
      (∑ j : Fin k, bitVal (u j) * bitVal (v j)) - weightQ u * weightQ v / (k : ℚ) := by
  unfold helmertProj
  have hexp :
      ∑ t : Fin (k - 1),
          (∑ i : Fin k, helmertH t i * bitVal (u i)) *
          (∑ j : Fin k, helmertH t j * bitVal (v j)) / helmertD t =
      ∑ i : Fin k, ∑ j : Fin k,
          bitVal (u i) * bitVal (v j) *
          (∑ t : Fin (k - 1), helmertH t i * helmertH t j / helmertD t) := by
    calc ∑ t : Fin (k - 1),
            (∑ i : Fin k, helmertH t i * bitVal (u i)) *
            (∑ j : Fin k, helmertH t j * bitVal (v j)) / helmertD t
        = ∑ t : Fin (k - 1), ∑ i : Fin k, ∑ j : Fin k,
            bitVal (u i) * bitVal (v j) * (helmertH t i * helmertH t j / helmertD t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i : Fin k, ∑ t : Fin (k - 1), ∑ j : Fin k,
            bitVal (u i) * bitVal (v j) * (helmertH t i * helmertH t j / helmertD t) :=
          Finset.sum_comm
      _ = ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin (k - 1),
            bitVal (u i) * bitVal (v j) * (helmertH t i * helmertH t j / helmertD t) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin k, ∑ j : Fin k,
            bitVal (u i) * bitVal (v j) *
            (∑ t : Fin (k - 1), helmertH t i * helmertH t j / helmertD t) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            (Finset.mul_sum _ _ _).symm
  rw [hexp]
  have hsub :
      ∑ i : Fin k, ∑ j : Fin k,
          bitVal (u i) * bitVal (v j) *
          ((if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ)) =
      (∑ j : Fin k, bitVal (u j) * bitVal (v j)) - weightQ u * weightQ v / (k : ℚ) := by
    have hsplit : ∀ i : Fin k,
        ∑ j : Fin k,
            bitVal (u i) * bitVal (v j) * ((if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ)) =
          bitVal (u i) * bitVal (v i) - bitVal (u i) * weightQ v / (k : ℚ) := by
      intro i
      have h1 :
          ∑ j : Fin k,
              bitVal (u i) * bitVal (v j) * ((if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ)) =
          (∑ j : Fin k, if i = j then bitVal (u i) * bitVal (v j) else 0) -
          (∑ j : Fin k, bitVal (u i) * bitVal (v j) / (k : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h] <;> ring
      rw [h1, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      unfold weightQ
      rw [Finset.mul_sum, Finset.sum_div]
    calc ∑ i : Fin k, ∑ j : Fin k,
            bitVal (u i) * bitVal (v j) * ((if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ))
        = ∑ i : Fin k, (bitVal (u i) * bitVal (v i) - bitVal (u i) * weightQ v / (k : ℚ)) :=
          Finset.sum_congr rfl fun i _ => hsplit i
      _ = (∑ i : Fin k, bitVal (u i) * bitVal (v i)) -
          (∑ i : Fin k, bitVal (u i) * weightQ v / (k : ℚ)) := by rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin k, bitVal (u i) * bitVal (v i)) - weightQ u * weightQ v / (k : ℚ) := by
          congr 1
          unfold weightQ
          rw [Finset.sum_mul, Finset.sum_div]
  calc ∑ i : Fin k, ∑ j : Fin k,
          bitVal (u i) * bitVal (v j) *
          (∑ t : Fin (k - 1), helmertH t i * helmertH t j / helmertD t)
      = ∑ i : Fin k, ∑ j : Fin k,
          bitVal (u i) * bitVal (v j) * ((if i = j then (1 : ℚ) else 0) - 1 / (k : ℚ)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [helmert_gram_identity hk i j]
    _ = (∑ j : Fin k, bitVal (u j) * bitVal (v j)) - weightQ u * weightQ v / (k : ℚ) := hsub

/-- Exact Helmert Parseval identity: `h(v)^T D^{-1} h(v) = w(v) (k - w(v)) / k`. -/
theorem helmert_parseval {k : ℕ} (hk : 2 ≤ k) (v : Fin k → Bool) :
    ∑ t : Fin (k - 1), helmertProj v t ^ 2 / helmertD t =
      weightQ v * ((k : ℚ) - weightQ v) / (k : ℚ) := by
  have hip := helmert_inner_product hk v v
  have hsq : ∑ t : Fin (k - 1), helmertProj v t ^ 2 / helmertD t =
      ∑ t : Fin (k - 1), helmertProj v t * helmertProj v t / helmertD t := by
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsq, hip]
  have hdot : ∑ j : Fin k, bitVal (v j) * bitVal (v j) = weightQ v := by
    unfold weightQ
    refine Finset.sum_congr rfl fun j _ => bitVal_sq (v j)
  rw [hdot]
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  field_simp

/-! ## Section 3: Theorem 3.1 (Rational Real PSD Factorization of `D_k` and `M_k`) -/

/-- Quadratic-form PSD predicate over `ℚ` for a symmetric matrix on any finite index set. -/
def IsSymPSD {ι : Type*} [Fintype ι] (X : Matrix ι ι ℚ) : Prop :=
  X.transpose = X ∧ ∀ z : ι → ℚ, 0 ≤ ∑ p : ι, ∑ q : ι, z p * X p q * z q

/-- Index type for `k × k` matrices (`Unit ⊕ Fin (k - 1)` has cardinality `k` for `k ≥ 1`). -/
abbrev IdxD (k : ℕ) := Unit ⊕ Fin (k - 1)

/-- Index type for `(k + 1) × (k + 1)` matrices (`Bool ⊕ Fin (k - 1)` has cardinality `k + 1`). -/
abbrev IdxM (k : ℕ) := Bool ⊕ Fin (k - 1)

lemma card_IdxD {k : ℕ} (hk : 1 ≤ k) : Fintype.card (IdxD k) = k := by
  simp [IdxD]; omega

lemma card_IdxM {k : ℕ} (hk : 1 ≤ k) : Fintype.card (IdxM k) = k + 1 := by
  simp [IdxM]; omega

/-- Rank-1 Helmert vector `φ_D(a) = (k - w(a), h(a))` for `D_k`. -/
def phiD {k : ℕ} (a : U k) : IdxD k → ℚ
  | Sum.inl () => (k : ℚ) - weightQ a.1
  | Sum.inr t  => helmertProj a.1 t

/-- Row factor `A_D(a) = (1 / (k - w(a))) φ_D(a) φ_D(a)^T` of size `k × k`. -/
def A_D {k : ℕ} (a : U k) : Matrix (IdxD k) (IdxD k) ℚ :=
  fun p q => phiD a p * phiD a q / ((k : ℚ) - weightQ a.1)

/-- Column factor `B_D(b)` of size `k × k`. -/
def B_D {k : ℕ} (b : U k) : Matrix (IdxD k) (IdxD k) ℚ
  | Sum.inl (), Sum.inl () => weightQ b.1 / (k : ℚ)
  | Sum.inl (), Sum.inr t  => -helmertProj b.1 t / helmertD t
  | Sum.inr t,  Sum.inl () => -helmertProj b.1 t / helmertD t
  | Sum.inr t,  Sum.inr s  => if t = s then ((k : ℚ) - weightQ b.1) / helmertD t else 0

theorem helmert_Dk_psd_A {k : ℕ} (a : U k) : IsSymPSD (A_D a) := by
  refine ⟨?_, ?_⟩
  · ext p q; simp [A_D]; ring
  · intro z
    have hden : (0 : ℚ) < (k : ℚ) - weightQ a.1 := k_sub_weightQ_pos a
    have hrew : ∑ p : IdxD k, ∑ q : IdxD k, z p * A_D a p q * z q =
        (∑ p : IdxD k, z p * phiD a p) ^ 2 / ((k : ℚ) - weightQ a.1) := by
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [A_D]; ring
    rw [hrew]
    exact div_nonneg (sq_nonneg _) (le_of_lt hden)

theorem helmert_Dk_psd_B {k : ℕ} (hk : 2 ≤ k) (b : U k) : IsSymPSD (B_D b) := by
  refine ⟨?_, ?_⟩
  · ext p q
    cases p <;> cases q <;> simp [B_D]
    · rename_i t s
      by_cases h : s = t
      · subst h; simp
      · simp [h, Ne.symm h]
  · intro z
    have hkw : (0 : ℚ) < (k : ℚ) - weightQ b.1 := k_sub_weightQ_pos b
    have hkw0 : (k : ℚ) - weightQ b.1 ≠ 0 := ne_of_gt hkw
    have hparse := helmert_parseval hk b.1
    have hquad :
        ∑ p : IdxD k, ∑ q : IdxD k, z p * B_D b p q * z q =
        ((k : ℚ) - weightQ b.1) *
          ∑ t : Fin (k - 1),
            (z (Sum.inr t) - helmertProj b.1 t / ((k : ℚ) - weightQ b.1) * z (Sum.inl ())) ^ 2 /
              helmertD t := by
      -- Expand LHS over Unit ⊕ Fin (k - 1)
      have hu : ∀ f : Unit → ℚ, ∑ x : Unit, f x = f () := fun f => by rw [Fintype.sum_unique]
      simp only [Fintype.sum_sum_type, hu, Finset.sum_add_distrib]
      have hdiag :
          ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
              z (Sum.inr t) * B_D b (Sum.inr t) (Sum.inr s) * z (Sum.inr s) =
          ∑ t : Fin (k - 1),
              ((k : ℚ) - weightQ b.1) * z (Sum.inr t) ^ 2 / helmertD t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have : ∑ s : Fin (k - 1),
            z (Sum.inr t) * B_D b (Sum.inr t) (Sum.inr s) * z (Sum.inr s) =
            ∑ s : Fin (k - 1),
            if t = s then ((k : ℚ) - weightQ b.1) * z (Sum.inr t) ^ 2 / helmertD t else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hts : t = s
          · subst hts; simp [B_D]; ring
          · simp [B_D, hts]
        rw [this, Finset.sum_ite_eq]
        simp
      rw [hdiag]
      -- Expand RHS sum of squares
      have hrhs :
          ((k : ℚ) - weightQ b.1) *
            ∑ t : Fin (k - 1),
              (z (Sum.inr t) - helmertProj b.1 t / ((k : ℚ) - weightQ b.1) * z (Sum.inl ())) ^ 2 /
                helmertD t =
          (∑ t : Fin (k - 1), ((k : ℚ) - weightQ b.1) * z (Sum.inr t) ^ 2 / helmertD t) -
          2 * (∑ t : Fin (k - 1), z (Sum.inl ()) * helmertProj b.1 t * z (Sum.inr t) / helmertD t) +
          z (Sum.inl ()) ^ 2 / ((k : ℚ) - weightQ b.1) *
            (∑ t : Fin (k - 1), helmertProj b.1 t ^ 2 / helmertD t) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hDt : helmertD t ≠ 0 := ne_of_gt (helmertD_pos t)
        field_simp
        ring
      rw [hrhs, hparse]
      have hmid :
          z (Sum.inl ()) ^ 2 / ((k : ℚ) - weightQ b.1) *
            (weightQ b.1 * ((k : ℚ) - weightQ b.1) / (k : ℚ)) =
          z (Sum.inl ()) * (weightQ b.1 / (k : ℚ)) * z (Sum.inl ()) := by
        field_simp
      rw [hmid]
      have hcross :
          (∑ t : Fin (k - 1), z (Sum.inl ()) * B_D b (Sum.inl ()) (Sum.inr t) * z (Sum.inr t)) +
          (∑ t : Fin (k - 1), z (Sum.inr t) * B_D b (Sum.inr t) (Sum.inl ()) * z (Sum.inl ())) =
          -(2 * ∑ t : Fin (k - 1),
              z (Sum.inl ()) * helmertProj b.1 t * z (Sum.inr t) / helmertD t) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [B_D]; ring
      simp only [B_D] at hcross ⊢
      linarith
    rw [hquad]
    refine mul_nonneg (le_of_lt hkw) ?_
    refine Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (le_of_lt (helmertD_pos t))

/-- Theorem 3.1 (one-half `D_k`): exact rational trace `Tr(A_D(a) B_D(b)) = d_H(a, b)`. -/
theorem helmert_Dk_trace {k : ℕ} (hk : 2 ≤ k) (a b : U k) :
    (A_D a * B_D b).trace = Dk_entry a b := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hwa0 : (k : ℚ) - weightQ a.1 ≠ 0 := ne_of_gt (k_sub_weightQ_pos a)
  have hu : ∀ f : Unit → ℚ, ∑ x : Unit, f x = f () := fun f => by rw [Fintype.sum_unique]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, hu,
    Finset.sum_add_distrib]
  have hdiag :
      ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
          A_D a (Sum.inr t) (Sum.inr s) * B_D b (Sum.inr s) (Sum.inr t) =
      ((k : ℚ) - weightQ b.1) / ((k : ℚ) - weightQ a.1) *
        ∑ t : Fin (k - 1), helmertProj a.1 t ^ 2 / helmertD t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner :
        ∑ s : Fin (k - 1),
            A_D a (Sum.inr t) (Sum.inr s) * B_D b (Sum.inr s) (Sum.inr t) =
        ∑ s : Fin (k - 1),
            if s = t then
              ((k : ℚ) - weightQ b.1) / ((k : ℚ) - weightQ a.1) *
                (helmertProj a.1 t ^ 2 / helmertD t)
            else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hst : s = t
      · subst hst; simp [A_D, B_D, phiD]; ring
      · simp [B_D, hst]
    rw [hinner, Finset.sum_ite_eq']
    simp
  rw [hdiag, helmert_parseval hk a.1]
  have hcross :
      (∑ t : Fin (k - 1), A_D a (Sum.inl ()) (Sum.inr t) * B_D b (Sum.inr t) (Sum.inl ())) +
      (∑ t : Fin (k - 1), A_D a (Sum.inr t) (Sum.inl ()) * B_D b (Sum.inl ()) (Sum.inr t)) =
      -2 * ∑ t : Fin (k - 1), helmertProj a.1 t * helmertProj b.1 t / helmertD t := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [A_D, B_D, phiD]
    have hDt : helmertD t ≠ 0 := ne_of_gt (helmertD_pos t)
    field_simp
    ring
  have h00 : A_D a (Sum.inl ()) (Sum.inl ()) * B_D b (Sum.inl ()) (Sum.inl ()) =
      ((k : ℚ) - weightQ a.1) * (weightQ b.1 / (k : ℚ)) := by
    simp [A_D, B_D, phiD]
  have hip := helmert_inner_product hk a.1 b.1
  have hdh := hammingDist_eq_weights_sub_dot a.1 b.1
  unfold Dk_entry
  rw [hdh]
  have hcombine :
      A_D a (Sum.inl ()) (Sum.inl ()) * B_D b (Sum.inl ()) (Sum.inl ()) +
      ∑ t : Fin (k - 1), A_D a (Sum.inr t) (Sum.inl ()) * B_D b (Sum.inl ()) (Sum.inr t) +
      (∑ t : Fin (k - 1), A_D a (Sum.inl ()) (Sum.inr t) * B_D b (Sum.inr t) (Sum.inl ()) +
        ((k : ℚ) - weightQ b.1) / ((k : ℚ) - weightQ a.1) *
          (weightQ a.1 * ((k : ℚ) - weightQ a.1) / (k : ℚ))) =
      ((k : ℚ) - weightQ a.1) * (weightQ b.1 / (k : ℚ)) +
      (-2 * ((∑ j : Fin k, bitVal (a.1 j) * bitVal (b.1 j)) -
        weightQ a.1 * weightQ b.1 / (k : ℚ))) +
      ((k : ℚ) - weightQ b.1) / ((k : ℚ) - weightQ a.1) *
        (weightQ a.1 * ((k : ℚ) - weightQ a.1) / (k : ℚ)) := by
    rw [h00, ← hip]
    linarith [hcross]
  rw [hcombine]
  field_simp
  ring

/-! ### Full Two-Half `M_k` Rational Helmert Factorization (`(k + 1) × (k + 1)`) -/

/-- Column scalar `c(y) = (2k - 1 - w_E - w_O) / k > 0`. -/
def c_col {k : ℕ} (y : U k × U k) : ℚ :=
  (2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1) / (k : ℚ)

lemma c_col_pos {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) : (0 : ℚ) < c_col y := by
  unfold c_col
  have h1 := k_sub_one_sub_weightQ_nonneg y.1
  have h2 := k_sub_weightQ_pos y.2
  have hkpos : (0 : ℚ) < (k : ℚ) := by positivity
  exact div_pos (by linarith) hkpos

def b0_col {k : ℕ} (y : U k × U k) : ℚ :=
  ((k : ℚ) - 1 - weightQ y.1.1 + weightQ y.2.1) / (k : ℚ)

def b1_col {k : ℕ} (y : U k × U k) : ℚ :=
  ((k : ℚ) - 1 + weightQ y.1.1 - weightQ y.2.1) / (k : ℚ)

def beta_col {k : ℕ} (y : U k × U k) : ℚ :=
  (∑ t : Fin (k - 1), helmertProj y.2.1 t * helmertProj y.1.1 t / helmertD t) /
    ((k : ℚ) * c_col y)

/-- Diagonal Schur pivots `s_{00}(y)` and `s_{11}(y)` of `B_M(y)`. -/
def s00_col {k : ℕ} (y : U k × U k) : ℚ :=
  ((k : ℚ) - 1 - weightQ y.1.1) * (2 * (k : ℚ) - 1 - weightQ y.1.1) /
    ((k : ℚ) * (2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1))

def s11_col {k : ℕ} (y : U k × U k) : ℚ :=
  ((k : ℚ) - 1 - weightQ y.2.1) * (2 * (k : ℚ) - 1 - weightQ y.2.1) /
    ((k : ℚ) * (2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1))

/-- Exact nonnegativity of the diagonal Schur pivots `s_{00}(y), s_{11}(y) ≥ 0`. -/
theorem helmert_Mk_schur_nonneg {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) :
    0 ≤ s00_col y ∧ 0 ≤ s11_col y := by
  have hE1 := k_sub_one_sub_weightQ_nonneg y.1
  have hO1 := k_sub_one_sub_weightQ_nonneg y.2
  have hE2 := k_sub_weightQ_pos y.1
  have hO2 := k_sub_weightQ_pos y.2
  have hkpos : (0 : ℚ) < (k : ℚ) := by positivity
  have hden : (0 : ℚ) < (k : ℚ) * (2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1) :=
    mul_pos hkpos (by linarith)
  constructor
  · unfold s00_col
    exact div_nonneg (mul_nonneg hE1 (by linarith)) (le_of_lt hden)
  · unfold s11_col
    exact div_nonneg (mul_nonneg hO1 (by linarith)) (le_of_lt hden)

/-- Exact algebraic Schur-complement identities for `s_{00}(y)` and `s_{11}(y)`. -/
lemma schur_s00_eq {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) :
    b0_col y - (∑ t : Fin (k - 1), helmertProj y.2.1 t ^ 2 / helmertD t) /
      ((k : ℚ) * c_col y) = s00_col y := by
  rw [helmert_parseval hk y.2.1]
  unfold b0_col c_col s00_col
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have h1 := k_sub_one_sub_weightQ_nonneg y.1
  have h2 := k_sub_weightQ_pos y.2
  have hd : 2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1 ≠ 0 := by linarith
  have hkc : (k : ℚ) * ((2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1) / (k : ℚ)) =
      2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1 := mul_div_cancel₀ _ hk0
  rw [hkc, div_div, div_sub_div _ _ hk0 (mul_ne_zero hk0 hd),
    div_eq_div_iff (mul_ne_zero hk0 (mul_ne_zero hk0 hd)) (mul_ne_zero hk0 hd)]
  ring

lemma schur_s11_eq {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) :
    b1_col y - (∑ t : Fin (k - 1), helmertProj y.1.1 t ^ 2 / helmertD t) /
      ((k : ℚ) * c_col y) = s11_col y := by
  rw [helmert_parseval hk y.1.1]
  unfold b1_col c_col s11_col
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have h1 := k_sub_one_sub_weightQ_nonneg y.2
  have h2 := k_sub_weightQ_pos y.1
  have hd : 2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1 ≠ 0 := by linarith
  have hkc : (k : ℚ) * ((2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1) / (k : ℚ)) =
      2 * (k : ℚ) - 1 - weightQ y.1.1 - weightQ y.2.1 := mul_div_cancel₀ _ hk0
  rw [hkc, div_div, div_sub_div _ _ hk0 (mul_ne_zero hk0 hd),
    div_eq_div_iff (mul_ne_zero hk0 (mul_ne_zero hk0 hd)) (mul_ne_zero hk0 hd)]
  ring

/-- Row vectors `ψ_E(a)` and `ψ_O(b)` in `ℚ^{k + 1}` (`Bool ⊕ Fin (k - 1)`). -/
def psiE {k : ℕ} (a : U k) : IdxM k → ℚ
  | Sum.inl false => (k : ℚ) - weightQ a.1
  | Sum.inl true  => 0
  | Sum.inr t     => helmertProj a.1 t

def psiO {k : ℕ} (b : U k) : IdxM k → ℚ
  | Sum.inl false => 0
  | Sum.inl true  => (k : ℚ) - weightQ b.1
  | Sum.inr t     => helmertProj b.1 t

/-- Row factor `A_M(x)` of size `(k + 1) × (k + 1)` (rank 1). -/
def A_M {k : ℕ} (hk : 2 ≤ k) (x : MkRow k) : Matrix (IdxM k) (IdxM k) ℚ :=
  match x with
  | MkRow.E_row a => fun p q => psiE a p * psiE a q / ((k : ℚ) - weightQ a.1)
  | MkRow.O_row b => fun p q => psiO b p * psiO b q / ((k : ℚ) - weightQ b.1)
  | MkRow.ones    =>
      let t0 : Fin (k - 1) := ⟨0, by omega⟩
      fun p q => if p = Sum.inr t0 ∧ q = Sum.inr t0 then helmertD t0 else 0

/-- Column factor `B_M(y)` of size `(k + 1) × (k + 1)`. -/
def B_M {k : ℕ} (y : U k × U k) : Matrix (IdxM k) (IdxM k) ℚ
  | Sum.inl false, Sum.inl false => b0_col y
  | Sum.inl false, Sum.inl true  => beta_col y
  | Sum.inl true,  Sum.inl false => beta_col y
  | Sum.inl true,  Sum.inl true  => b1_col y
  | Sum.inl false, Sum.inr t     => -helmertProj y.2.1 t / helmertD t
  | Sum.inr t,     Sum.inl false => -helmertProj y.2.1 t / helmertD t
  | Sum.inl true,  Sum.inr t     => -helmertProj y.1.1 t / helmertD t
  | Sum.inr t,     Sum.inl true  => -helmertProj y.1.1 t / helmertD t
  | Sum.inr t,     Sum.inr s     => if t = s then (k : ℚ) * c_col y / helmertD t else 0

theorem helmert_Mk_psd_A {k : ℕ} (hk : 2 ≤ k) (x : MkRow k) : IsSymPSD (A_M hk x) := by
  cases x with
  | E_row a =>
    refine ⟨by ext p q; simp [A_M]; ring, ?_⟩
    intro z
    have hden := k_sub_weightQ_pos a
    have hrew : ∑ p : IdxM k, ∑ q : IdxM k, z p * A_M hk (MkRow.E_row a) p q * z q =
        (∑ p : IdxM k, z p * psiE a p) ^ 2 / ((k : ℚ) - weightQ a.1) := by
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [A_M]; ring
    rw [hrew]; exact div_nonneg (sq_nonneg _) (le_of_lt hden)
  | O_row b =>
    refine ⟨by ext p q; simp [A_M]; ring, ?_⟩
    intro z
    have hden := k_sub_weightQ_pos b
    have hrew : ∑ p : IdxM k, ∑ q : IdxM k, z p * A_M hk (MkRow.O_row b) p q * z q =
        (∑ p : IdxM k, z p * psiO b p) ^ 2 / ((k : ℚ) - weightQ b.1) := by
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [A_M]; ring
    rw [hrew]; exact div_nonneg (sq_nonneg _) (le_of_lt hden)
  | ones =>
    let t0 : Fin (k - 1) := ⟨0, by omega⟩
    refine ⟨?_, ?_⟩
    · ext p q
      dsimp only [A_M, Matrix.transpose_apply]
      by_cases hp : p = Sum.inr ⟨0, by omega⟩ <;> by_cases hq : q = Sum.inr ⟨0, by omega⟩ <;>
        simp [hp, hq]
    · intro z
      have hrew : ∑ p : IdxM k, ∑ q : IdxM k, z p * A_M hk MkRow.ones p q * z q =
          helmertD t0 * z (Sum.inr t0) ^ 2 := by
        have h1 : ∀ p : IdxM k,
            ∑ q : IdxM k, z p * A_M hk MkRow.ones p q * z q =
            if p = Sum.inr t0 then helmertD t0 * z (Sum.inr t0) ^ 2 else 0 := by
          intro p
          by_cases hp : p = Sum.inr t0
          · subst hp
            have hq : ∀ q : IdxM k,
                z (Sum.inr t0) * A_M hk MkRow.ones (Sum.inr t0) q * z q =
                if q = Sum.inr t0 then helmertD t0 * z (Sum.inr t0) ^ 2 else 0 := by
              intro q
              by_cases hq' : q = Sum.inr t0
              · subst hq'; simp [A_M, t0]; ring
              · simp [A_M, t0, hq']
            rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_ite_eq']
            simp
          · simp [A_M, t0, hp]
        rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_ite_eq']
        simp
      rw [hrew]
      exact mul_nonneg (le_of_lt (helmertD_pos t0)) (sq_nonneg _)

/-- Exact sum-of-squares Schur decomposition proving `B_M(y) ∈ Sym_{k + 1}^+(ℚ)`. -/
theorem helmert_Mk_psd_B {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) : IsSymPSD (B_M y) := by
  refine ⟨?_, ?_⟩
  · ext p q
    cases p with
    | inl bp =>
      cases q with
      | inl bq => cases bp <;> cases bq <;> simp [B_M]
      | inr s  => cases bp <;> simp [B_M]
    | inr t =>
      cases q with
      | inl bq => cases bq <;> simp [B_M]
      | inr s  =>
        simp only [Matrix.transpose_apply, B_M]
        by_cases h : s = t
        · subst h; simp
        · simp [h, Ne.symm h]
  · intro z
    have hkc : (0 : ℚ) < (k : ℚ) * c_col y := mul_pos (by positivity) (c_col_pos hk y)
    have hkc0 : (k : ℚ) * c_col y ≠ 0 := ne_of_gt hkc
    have hs := helmert_Mk_schur_nonneg hk y
    have hs00 := schur_s00_eq hk y
    have hs11 := schur_s11_eq hk y
    let z0 := z (Sum.inl false)
    let z1 := z (Sum.inl true)
    have hquad :
        ∑ p : IdxM k, ∑ q : IdxM k, z p * B_M y p q * z q =
        s00_col y * z0 ^ 2 + s11_col y * z1 ^ 2 +
        ((k : ℚ) * c_col y) *
          ∑ t : Fin (k - 1),
            (z (Sum.inr t) -
              (helmertProj y.2.1 t * z0 + helmertProj y.1.1 t * z1) /
                ((k : ℚ) * c_col y)) ^ 2 / helmertD t := by
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, Finset.sum_add_distrib]
      have hdiag :
          ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
              z (Sum.inr t) * B_M y (Sum.inr t) (Sum.inr s) * z (Sum.inr s) =
          ∑ t : Fin (k - 1),
              ((k : ℚ) * c_col y) * z (Sum.inr t) ^ 2 / helmertD t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : ∀ s : Fin (k - 1),
            z (Sum.inr t) * B_M y (Sum.inr t) (Sum.inr s) * z (Sum.inr s) =
            if t = s then ((k : ℚ) * c_col y) * z (Sum.inr t) ^ 2 / helmertD t else 0 := by
          intro s
          by_cases hts : t = s
          · subst hts; simp [B_M]; ring
          · simp [B_M, hts]
        rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_ite_eq]
        simp
      rw [hdiag]
      -- Expand the completed-square sum on the RHS
      have hcomp :
          ((k : ℚ) * c_col y) *
            ∑ t : Fin (k - 1),
              (z (Sum.inr t) -
                (helmertProj y.2.1 t * z0 + helmertProj y.1.1 t * z1) /
                  ((k : ℚ) * c_col y)) ^ 2 / helmertD t =
          (∑ t : Fin (k - 1), ((k : ℚ) * c_col y) * z (Sum.inr t) ^ 2 / helmertD t) -
          2 * (∑ t : Fin (k - 1), z0 * helmertProj y.2.1 t * z (Sum.inr t) / helmertD t) -
          2 * (∑ t : Fin (k - 1), z1 * helmertProj y.1.1 t * z (Sum.inr t) / helmertD t) +
          z0 ^ 2 * ((∑ t : Fin (k - 1), helmertProj y.2.1 t ^ 2 / helmertD t) / ((k : ℚ) * c_col y)) +
          z1 ^ 2 * ((∑ t : Fin (k - 1), helmertProj y.1.1 t ^ 2 / helmertD t) / ((k : ℚ) * c_col y)) +
          2 * z0 * z1 * beta_col y := by
        unfold beta_col
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hDt : helmertD t ≠ 0 := ne_of_gt (helmertD_pos t)
        have hk0 : (k : ℚ) ≠ 0 := by positivity
        have hc0 : c_col y ≠ 0 := ne_of_gt (c_col_pos hk y)
        field_simp [hk0, hc0, hDt]
        ring
      rw [hcomp, ← hs00, ← hs11]
      have hc0 :
          (∑ t : Fin (k - 1), z (Sum.inl false) * B_M y (Sum.inl false) (Sum.inr t) * z (Sum.inr t)) +
          (∑ t : Fin (k - 1), z (Sum.inr t) * B_M y (Sum.inr t) (Sum.inl false) * z (Sum.inl false)) =
          -(2 * ∑ t : Fin (k - 1), z (Sum.inl false) * helmertProj y.2.1 t * z (Sum.inr t) / helmertD t) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [B_M]; ring
      have hc1 :
          (∑ t : Fin (k - 1), z (Sum.inl true) * B_M y (Sum.inl true) (Sum.inr t) * z (Sum.inr t)) +
          (∑ t : Fin (k - 1), z (Sum.inr t) * B_M y (Sum.inr t) (Sum.inl true) * z (Sum.inl true)) =
          -(2 * ∑ t : Fin (k - 1), z (Sum.inl true) * helmertProj y.1.1 t * z (Sum.inr t) / helmertD t) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [B_M]; ring
      have hcross_sym :
          z (Sum.inl false) * beta_col y * z (Sum.inl true) =
          z (Sum.inl true) * beta_col y * z (Sum.inl false) := by ring
      have hsq0 : z (Sum.inl false) * b0_col y * z (Sum.inl false) =
          b0_col y * z (Sum.inl false) ^ 2 := by ring
      have hsq1 : z (Sum.inl true) * b1_col y * z (Sum.inl true) =
          b1_col y * z (Sum.inl true) ^ 2 := by ring
      have h2beta : 2 * z (Sum.inl false) * z (Sum.inl true) * beta_col y =
          z (Sum.inl false) * beta_col y * z (Sum.inl true) +
          z (Sum.inl true) * beta_col y * z (Sum.inl false) := by ring
      simp only [B_M] at hc0 hc1 ⊢
      dsimp only [z0, z1]
      linarith [hc0, hc1, hsq0, hsq1, h2beta]
    rw [hquad]
    have h1 : 0 ≤ s00_col y * z0 ^ 2 := mul_nonneg hs.1 (sq_nonneg _)
    have h2 : 0 ≤ s11_col y * z1 ^ 2 := mul_nonneg hs.2 (sq_nonneg _)
    have h3 : 0 ≤ ((k : ℚ) * c_col y) *
        ∑ t : Fin (k - 1),
          (z (Sum.inr t) -
            (helmertProj y.2.1 t * z0 + helmertProj y.1.1 t * z1) /
              ((k : ℚ) * c_col y)) ^ 2 / helmertD t :=
      mul_nonneg (le_of_lt hkc)
        (Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (le_of_lt (helmertD_pos t)))
    linarith

/-- Theorem 3.1 (two-half `M_k`): exact rational trace `Tr(A_M(x) B_M(y)) = M_k[x, y]`. -/
theorem helmert_Mk_trace {k : ℕ} (hk : 2 ≤ k) (x : MkRow k) (y : U k × U k) :
    (A_M hk x * B_M y).trace = Mk_entry x y := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  cases x with
  | E_row a =>
    have hwa0 : (k : ℚ) - weightQ a.1 ≠ 0 := ne_of_gt (k_sub_weightQ_pos a)
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, Finset.sum_add_distrib]
    have hdiag :
        ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
            A_M hk (MkRow.E_row a) (Sum.inr t) (Sum.inr s) * B_M y (Sum.inr s) (Sum.inr t) =
        ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ a.1) *
          ∑ t : Fin (k - 1), helmertProj a.1 t ^ 2 / helmertD t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : ∀ s : Fin (k - 1),
          A_M hk (MkRow.E_row a) (Sum.inr t) (Sum.inr s) * B_M y (Sum.inr s) (Sum.inr t) =
          if s = t then
            ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ a.1) * (helmertProj a.1 t ^ 2 / helmertD t)
          else 0 := by
        intro s
        by_cases hst : s = t
        · subst hst; simp [A_M, B_M, psiE]; ring
        · simp [B_M, hst]
      rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_ite_eq']
      simp
    rw [hdiag, helmert_parseval hk a.1]
    have hcross :
        (∑ t : Fin (k - 1),
            A_M hk (MkRow.E_row a) (Sum.inl false) (Sum.inr t) *
            B_M y (Sum.inr t) (Sum.inl false)) +
        (∑ t : Fin (k - 1),
            A_M hk (MkRow.E_row a) (Sum.inr t) (Sum.inl false) *
            B_M y (Sum.inl false) (Sum.inr t)) =
        -2 * ∑ t : Fin (k - 1), helmertProj a.1 t * helmertProj y.2.1 t / helmertD t := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [A_M, B_M, psiE]
      have hDt : helmertD t ≠ 0 := ne_of_gt (helmertD_pos t)
      field_simp
      ring
    have hz1 : ∀ q : IdxM k, A_M hk (MkRow.E_row a) (Sum.inl true) q = 0 := by
      intro q; simp [A_M, psiE]
    have hz2 : ∀ p : IdxM k, A_M hk (MkRow.E_row a) p (Sum.inl true) = 0 := by
      intro p; simp [A_M, psiE]
    simp only [hz1, hz2, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h00 : A_M hk (MkRow.E_row a) (Sum.inl false) (Sum.inl false) *
        B_M y (Sum.inl false) (Sum.inl false) =
        ((k : ℚ) - weightQ a.1) * b0_col y := by
      simp [A_M, B_M, psiE]
    have hip := helmert_inner_product hk a.1 y.2.1
    have hdh := hammingDist_eq_weights_sub_dot a.1 y.2.1
    simp only [Mk_entry, hdh]
    have hcomb :
        A_M hk (MkRow.E_row a) (Sum.inl false) (Sum.inl false) *
          B_M y (Sum.inl false) (Sum.inl false) +
        (∑ t : Fin (k - 1),
          A_M hk (MkRow.E_row a) (Sum.inr t) (Sum.inl false) *
          B_M y (Sum.inl false) (Sum.inr t)) +
        ((∑ t : Fin (k - 1),
          A_M hk (MkRow.E_row a) (Sum.inl false) (Sum.inr t) *
          B_M y (Sum.inr t) (Sum.inl false)) +
          ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ a.1) *
            (weightQ a.1 * ((k : ℚ) - weightQ a.1) / (k : ℚ))) =
        ((k : ℚ) - weightQ a.1) * b0_col y +
        (-2 * ((∑ j : Fin k, bitVal (a.1 j) * bitVal (y.2.1 j)) -
          weightQ a.1 * weightQ y.2.1 / (k : ℚ))) +
        ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ a.1) *
          (weightQ a.1 * ((k : ℚ) - weightQ a.1) / (k : ℚ)) := by
      rw [h00, ← hip]; linarith [hcross]
    rw [hcomb]
    unfold b0_col c_col
    field_simp
    ring
  | O_row b =>
    have hwb0 : (k : ℚ) - weightQ b.1 ≠ 0 := ne_of_gt (k_sub_weightQ_pos b)
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, Finset.sum_add_distrib]
    have hdiag :
        ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
            A_M hk (MkRow.O_row b) (Sum.inr t) (Sum.inr s) * B_M y (Sum.inr s) (Sum.inr t) =
        ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ b.1) *
          ∑ t : Fin (k - 1), helmertProj b.1 t ^ 2 / helmertD t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : ∀ s : Fin (k - 1),
          A_M hk (MkRow.O_row b) (Sum.inr t) (Sum.inr s) * B_M y (Sum.inr s) (Sum.inr t) =
          if s = t then
            ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ b.1) * (helmertProj b.1 t ^ 2 / helmertD t)
          else 0 := by
        intro s
        by_cases hst : s = t
        · subst hst; simp [A_M, B_M, psiO]; ring
        · simp [B_M, hst]
      rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_ite_eq']
      simp
    rw [hdiag, helmert_parseval hk b.1]
    have hcross :
        (∑ t : Fin (k - 1),
            A_M hk (MkRow.O_row b) (Sum.inl true) (Sum.inr t) *
            B_M y (Sum.inr t) (Sum.inl true)) +
        (∑ t : Fin (k - 1),
            A_M hk (MkRow.O_row b) (Sum.inr t) (Sum.inl true) *
            B_M y (Sum.inl true) (Sum.inr t)) =
        -2 * ∑ t : Fin (k - 1), helmertProj b.1 t * helmertProj y.1.1 t / helmertD t := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [A_M, B_M, psiO]
      have hDt : helmertD t ≠ 0 := ne_of_gt (helmertD_pos t)
      field_simp
      ring
    have hz1 : ∀ q : IdxM k, A_M hk (MkRow.O_row b) (Sum.inl false) q = 0 := by
      intro q; simp [A_M, psiO]
    have hz2 : ∀ p : IdxM k, A_M hk (MkRow.O_row b) p (Sum.inl false) = 0 := by
      intro p; simp [A_M, psiO]
    simp only [hz1, hz2, zero_mul, Finset.sum_const_zero, add_zero]
    have h11 : A_M hk (MkRow.O_row b) (Sum.inl true) (Sum.inl true) *
        B_M y (Sum.inl true) (Sum.inl true) =
        ((k : ℚ) - weightQ b.1) * b1_col y := by
      simp [A_M, B_M, psiO]
    have hip := helmert_inner_product hk b.1 y.1.1
    have hdh := hammingDist_eq_weights_sub_dot b.1 y.1.1
    simp only [Mk_entry, hdh]
    have hcomb :
        A_M hk (MkRow.O_row b) (Sum.inl true) (Sum.inl true) *
          B_M y (Sum.inl true) (Sum.inl true) +
        (∑ t : Fin (k - 1),
          A_M hk (MkRow.O_row b) (Sum.inr t) (Sum.inl true) *
          B_M y (Sum.inl true) (Sum.inr t)) +
        ((∑ t : Fin (k - 1),
          A_M hk (MkRow.O_row b) (Sum.inl true) (Sum.inr t) *
          B_M y (Sum.inr t) (Sum.inl true)) +
          ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ b.1) *
            (weightQ b.1 * ((k : ℚ) - weightQ b.1) / (k : ℚ))) =
        ((k : ℚ) - weightQ b.1) * b1_col y +
        (-2 * ((∑ j : Fin k, bitVal (b.1 j) * bitVal (y.1.1 j)) -
          weightQ b.1 * weightQ y.1.1 / (k : ℚ))) +
        ((k : ℚ) * c_col y) / ((k : ℚ) - weightQ b.1) *
          (weightQ b.1 * ((k : ℚ) - weightQ b.1) / (k : ℚ)) := by
      rw [h11, ← hip]; linarith [hcross]
    rw [hcomb]
    unfold b1_col c_col
    field_simp
    ring
  | ones =>
    let t0 : Fin (k - 1) := ⟨0, by omega⟩
    have h1 : ∀ p : IdxM k,
        ∑ q : IdxM k, A_M hk MkRow.ones p q * B_M y q p =
        if p = Sum.inr t0 then (k : ℚ) * c_col y else 0 := by
      intro p
      by_cases hp : p = Sum.inr t0
      · subst hp
        have hq : ∀ q : IdxM k,
            A_M hk MkRow.ones (Sum.inr t0) q * B_M y q (Sum.inr t0) =
            if q = Sum.inr t0 then (k : ℚ) * c_col y else 0 := by
          intro q
          by_cases hq' : q = Sum.inr t0
          · subst hq'
            simp [A_M, B_M, t0]
            have hDt : helmertD t0 ≠ 0 := ne_of_gt (helmertD_pos t0)
            field_simp [t0]
          · simp [A_M, t0, hq']
        rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_ite_eq']
        simp
      · simp [A_M, t0, hp]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Mk_entry, c_col]
    field_simp
    ring

/-! ## Section 4: Proposition 3.3 (Exact One-Half Extension Theorem for `M_k|_E`) -/

/-- Strictly positive definite diagonal constant-trace operator `C_const^R ∈ Sym_k^+(ℚ)`. -/
def C_const_R (k : ℕ) : Matrix (IdxD k) (IdxD k) ℚ
  | Sum.inl (), Sum.inl () => 1 / (k : ℚ)
  | Sum.inr t,  Sum.inr s  => if t = s then 1 / helmertD t else 0
  | _,          _          => 0

theorem onehalf_C_const_psd {k : ℕ} (hk : 2 ≤ k) : IsSymPSD (C_const_R k) := by
  refine ⟨?_, ?_⟩
  · ext p q
    cases p <;> cases q <;> simp [C_const_R]
    · rename_i t s
      by_cases h : s = t
      · subst h; simp
      · simp [h, Ne.symm h]
  · intro z
    have hu : ∀ f : Unit → ℚ, ∑ x : Unit, f x = f () := fun f => by rw [Fintype.sum_unique]
    simp only [Fintype.sum_sum_type, hu, Finset.sum_add_distrib, C_const_R,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hdiag :
        ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
            z (Sum.inr t) * (if t = s then 1 / helmertD t else 0) * z (Sum.inr s) =
        ∑ t : Fin (k - 1), z (Sum.inr t) ^ 2 / helmertD t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : ∀ s : Fin (k - 1),
          z (Sum.inr t) * (if t = s then 1 / helmertD t else 0) * z (Sum.inr s) =
          if t = s then z (Sum.inr t) ^ 2 / helmertD t else 0 := by
        intro s
        by_cases hts : t = s
        · subst hts; simp; ring
        · simp [hts]
      rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_ite_eq]; simp
    rw [hdiag]
    have h0 : 0 ≤ z (Sum.inl ()) * (1 / (k : ℚ)) * z (Sum.inl ()) := by
      have : z (Sum.inl ()) * (1 / (k : ℚ)) * z (Sum.inl ()) =
          z (Sum.inl ()) ^ 2 / (k : ℚ) := by ring
      rw [this]; exact div_nonneg (sq_nonneg _) (by positivity)
    have h1 : 0 ≤ ∑ t : Fin (k - 1), z (Sum.inr t) ^ 2 / helmertD t :=
      Finset.sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (le_of_lt (helmertD_pos t))
    linarith

/-- Proposition 3.3 core identity: `Tr(A_D(a) C_const^R) = 1` for every `a ∈ U_k`. -/
theorem onehalf_C_const_trace {k : ℕ} (hk : 2 ≤ k) (a : U k) :
    (A_D a * C_const_R k).trace = 1 := by
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hwa0 : (k : ℚ) - weightQ a.1 ≠ 0 := ne_of_gt (k_sub_weightQ_pos a)
  have hu : ∀ f : Unit → ℚ, ∑ x : Unit, f x = f () := fun f => by rw [Fintype.sum_unique]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, hu,
    Finset.sum_add_distrib, C_const_R, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hdiag :
      ∑ t : Fin (k - 1), ∑ s : Fin (k - 1),
          A_D a (Sum.inr t) (Sum.inr s) * (if s = t then 1 / helmertD s else 0) =
      (∑ t : Fin (k - 1), helmertProj a.1 t ^ 2 / helmertD t) / ((k : ℚ) - weightQ a.1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ∀ s : Fin (k - 1),
        A_D a (Sum.inr t) (Sum.inr s) * (if s = t then 1 / helmertD s else 0) =
        if s = t then helmertProj a.1 t ^ 2 / helmertD t / ((k : ℚ) - weightQ a.1) else 0 := by
      intro s
      by_cases hst : s = t
      · subst hst; simp [A_D, phiD]; ring
      · simp [hst]
    rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_ite_eq']
    simp
  rw [hdiag, helmert_parseval hk a.1]
  simp [A_D, phiD]
  field_simp
  ring

/-- One-half `E`-block column factor `B_E(y_E, y_O) = B_D(y_O) + (k - 1 - w(y_E)) C_const^R`. -/
def B_E {k : ℕ} (y : U k × U k) : Matrix (IdxD k) (IdxD k) ℚ :=
  B_D y.2 + ((k : ℚ) - 1 - weightQ y.1.1) • C_const_R k

/-- One-half `E`-block row factor (including the all-ones row `1_{2k}`). -/
def A_E_ones (k : ℕ) (hk : 2 ≤ k) : Matrix (IdxD k) (IdxD k) ℚ :=
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  fun p q => if p = Sum.inr t0 ∧ q = Sum.inr t0 then helmertD t0 else 0

theorem onehalf_B_E_psd {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) : IsSymPSD (B_E y) := by
  have hB := helmert_Dk_psd_B hk y.2
  have hC := onehalf_C_const_psd hk
  have hs := k_sub_one_sub_weightQ_nonneg y.1
  refine ⟨?_, ?_⟩
  · unfold B_E
    rw [Matrix.transpose_add, Matrix.transpose_smul, hB.1, hC.1]
  · intro z
    have hsplit :
        ∑ p : IdxD k, ∑ q : IdxD k, z p * B_E y p q * z q =
        (∑ p : IdxD k, ∑ q : IdxD k, z p * B_D y.2 p q * z q) +
        ((k : ℚ) - 1 - weightQ y.1.1) *
          (∑ p : IdxD k, ∑ q : IdxD k, z p * C_const_R k p q * z q) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [B_E]; ring
    rw [hsplit]
    exact add_nonneg (hB.2 z) (mul_nonneg hs (hC.2 z))

/-- Proposition 3.3 full `E`-half reconstruction: exact trace on all `E`-rows and `1_{2k}`. -/
theorem onehalf_Mk_E_trace_non1 {k : ℕ} (hk : 2 ≤ k) (a : U k) (y : U k × U k) :
    (A_D a * B_E y).trace = Mk_entry (MkRow.E_row a) y := by
  unfold B_E
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    helmert_Dk_trace hk a y.2, onehalf_C_const_trace hk a]
  simp [Dk_entry, Mk_entry]
  ring

theorem onehalf_Mk_E_trace_ones {k : ℕ} (hk : 2 ≤ k) (y : U k × U k) :
    (A_E_ones k hk * B_E y).trace = Mk_entry MkRow.ones y := by
  let t0 : Fin (k - 1) := ⟨0, by omega⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h1 : ∀ p : IdxD k,
      ∑ q : IdxD k, A_E_ones k hk p q * B_E y q p =
      if p = Sum.inr t0 then ((k : ℚ) - weightQ y.2.1) + ((k : ℚ) - 1 - weightQ y.1.1) else 0 := by
    intro p
    by_cases hp : p = Sum.inr t0
    · subst hp
      have hq : ∀ q : IdxD k,
          A_E_ones k hk (Sum.inr t0) q * B_E y q (Sum.inr t0) =
          if q = Sum.inr t0 then ((k : ℚ) - weightQ y.2.1) + ((k : ℚ) - 1 - weightQ y.1.1)
          else 0 := by
        intro q
        by_cases hq' : q = Sum.inr t0
        · subst hq'
          dsimp only [A_E_ones, B_E, B_D, C_const_R, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, t0]
          simp only [↓reduceIte, and_self]
          have hDt : helmertD (⟨0, by omega⟩ : Fin (k - 1)) ≠ 0 := ne_of_gt (helmertD_pos _)
          field_simp [hDt]
        · simp [A_E_ones, t0, hq']
      rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_ite_eq']
      simp
    · simp [A_E_ones, t0, hp]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_ite_eq']
  simp [Mk_entry]
  ring

end ShiftedHamming
