import FlatteningBarriers.HigherJetDuality
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Tropical Koszul Powers, Exact Catalan-Power Determinants, and Log-Derivative Bounds

This module formalizes Subsection 3.2 of *Barriers for Linear and Kronecker--Koszul
Flattenings of 3-Tensors* (version 3, `flattening_barriers.tex`) unconditionally from
Mathlib v4.28.0 and the existing `FlatteningBarriers` modules (zero `sorry`, zero
`admit`, zero `native_decide`, zero custom axioms):

- `tropicalBs`, `rFoldPower`, `tropical_rFoldPower_signless`, `tropical_rFoldPower_signed`
  (Lemma 3.8: closed-form `r`-fold powers of `B_s(N, k)`);
- `det_tropicalBs_signed`, `det_tropicalBs_signless`, `det_tropicalBs_lex_eq_colex`
  (Theorem 3.9: exact Catalan-power determinants of `B_s(2k + 1, k)` in both colexicographic
  and lexicographic subset orders);
- `tropicalBs_full_rank_C`, `tropicalBs_full_rank_ZMod`
  (Theorem 3.10: unconditional full rank of `B_s(N, k)` over `ℂ` and exact prime-field
  thresholds `P > m + 1` signed and `P > 2m + 1` signless at `s = 1`);
- `logDerivMat`, `complementOp`, `theorem_3_11_generic_upper`,
  `theorem_3_11_hermite_iso`, `theorem_3_11_residue_master`, `theorem_3_11_shuffle_bound`
  (Theorem 3.11: Zariski-generic Catalan upper bound, 1-jet Hermite--Vandermonde transpose
  isomorphism, Cauchy-residue master identity, and `Δ^2`-shuffle partition-number bound).
-/

open scoped BigOperators Matrix Polynomial
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Ballot Numbers, Dyck-Suffix Weights, and Anti-Diagonal Identity -/

/-- Ballot number `f(b, a) = C(a + b, a) - C(a + b, a - 1)` for `a ≤ b` (and `0` for `a > b`). -/
def ballotNum (b a : ℕ) : ℕ :=
  if a ≤ b then
    match a with
    | 0 => 1
    | a' + 1 => Nat.choose (a' + 1 + b) (a' + 1) - Nat.choose (a' + 1 + b) a'
  else 0

lemma ballotNum_zero (b : ℕ) : ballotNum b 0 = 1 := by
  simp [ballotNum]

lemma ballotNum_of_gt {b a : ℕ} (h : b < a) : ballotNum b a = 0 := by
  simp [ballotNum, Nat.not_le.mpr h]

lemma choose_le_choose_of_le {b a : ℕ} (h : a ≤ b) :
    Nat.choose (a + 1 + b) a ≤ Nat.choose (a + 1 + b) (a + 1) := by
  have hmul : Nat.choose (a + 1 + b) (a + 1) * (a + 1) =
      Nat.choose (a + 1 + b) a * (b + 1) := by
    have h1 := Nat.choose_succ_right_eq (a + 1 + b) a
    have hsub : a + 1 + b - a = b + 1 := by omega
    rw [hsub] at h1
    linarith
  nlinarith

lemma ballotNum_succ_eq {b a : ℕ} (h : a + 1 ≤ b) :
    ballotNum b (a + 1) = Nat.choose (a + 1 + b) (a + 1) - Nat.choose (a + 1 + b) a := by
  simp [ballotNum, h]

lemma ballotNum_rec {b a : ℕ} (h : a + 1 ≤ b) :
    ballotNum b (a + 1) = ballotNum (b - 1) (a + 1) + ballotNum b a := by
  cases b with
  | zero => omega
  | succ b' =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : a + 1 ≤ b'
    · cases a with
      | zero =>
        rw [ballotNum_succ_eq (by omega), ballotNum_succ_eq hlt, ballotNum_zero]
        have h1 : Nat.choose (1 + (b' + 1)) 1 = b' + 2 := by
          rw [show 1 + (b' + 1) = b' + 2 by omega]; exact Nat.choose_one_right _
        have h2 : Nat.choose (1 + b') 1 = b' + 1 := by
          rw [show 1 + b' = b' + 1 by omega]; exact Nat.choose_one_right _
        simp [h1, h2]
      | succ a' =>
        rw [ballotNum_succ_eq (by omega), ballotNum_succ_eq hlt, ballotNum_succ_eq (by omega)]
        have hp1 : Nat.choose (a' + 1 + 1 + (b' + 1)) (a' + 1 + 1) =
            Nat.choose (a' + 1 + 1 + b') (a' + 1 + 1) + Nat.choose (a' + 1 + (b' + 1)) (a' + 1) := by
          rw [show a' + 1 + 1 + (b' + 1) = (a' + 1 + 1 + b') + 1 by omega,
              show a' + 1 + (b' + 1) = a' + 1 + 1 + b' by omega,
              Nat.choose_succ_succ, add_comm]
        have hp2 : Nat.choose (a' + 1 + 1 + (b' + 1)) (a' + 1) =
            Nat.choose (a' + 1 + 1 + b') (a' + 1) + Nat.choose (a' + 1 + (b' + 1)) a' := by
          rw [show a' + 1 + 1 + (b' + 1) = (a' + 1 + 1 + b') + 1 by omega,
              show a' + 1 + (b' + 1) = a' + 1 + 1 + b' by omega,
              Nat.choose_succ_succ, add_comm]
        have hle1 : Nat.choose (a' + 1 + 1 + b') (a' + 1) ≤ Nat.choose (a' + 1 + 1 + b') (a' + 1 + 1) :=
          choose_le_choose_of_le (by omega)
        have hle2 : Nat.choose (a' + 1 + (b' + 1)) a' ≤ Nat.choose (a' + 1 + (b' + 1)) (a' + 1) :=
          choose_le_choose_of_le (by omega)
        omega
    · have heq : b' = a := by omega
      subst heq
      rw [ballotNum_of_gt (b := b') (a := b' + 1) (by omega), zero_add]
      cases b' with
      | zero =>
        rw [ballotNum_succ_eq (by omega), ballotNum_zero]
        decide
      | succ a' =>
        rw [ballotNum_succ_eq (by omega), ballotNum_succ_eq (by omega)]
        have hp1 : Nat.choose (a' + 1 + 1 + (a' + 1 + 1)) (a' + 1 + 1) =
            Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1 + 1) + Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1) := by
          rw [show a' + 1 + 1 + (a' + 1 + 1) = (a' + 1 + 1 + (a' + 1)) + 1 by omega,
              Nat.choose_succ_succ, add_comm]
        have hsym : Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1 + 1) =
            Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1) := by
          rw [← Nat.choose_symm (by omega : a' + 1 + 1 ≤ a' + 1 + 1 + (a' + 1))]
          congr 1; omega
        have hp2 : Nat.choose (a' + 1 + 1 + (a' + 1 + 1)) (a' + 1) =
            Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1) + Nat.choose (a' + 1 + 1 + (a' + 1)) a' := by
          rw [show a' + 1 + 1 + (a' + 1 + 1) = (a' + 1 + 1 + (a' + 1)) + 1 by omega,
              Nat.choose_succ_succ, add_comm]
        have hle : Nat.choose (a' + 1 + 1 + (a' + 1)) a' ≤ Nat.choose (a' + 1 + 1 + (a' + 1)) (a' + 1) := by
          rw [show a' + 1 + 1 + (a' + 1) = a' + 1 + (a' + 1 + 1) by omega]
          exact choose_le_choose_of_le (by omega)
        rw [show a' + 1 + (a' + 1 + 1) = a' + 1 + 1 + (a' + 1) by omega]
        omega

lemma ballotNum_diag_eq_catalan (k : ℕ) : ballotNum k k = catalan k := by
  have hmul : ballotNum k k * (k + 1) = Nat.choose (2 * k) k := by
    cases k with
    | zero => simp [ballotNum]
    | succ k' =>
      rw [ballotNum_succ_eq (le_refl _)]
      have h1 : Nat.choose (2 * (k' + 1)) (k' + 1) * (k' + 1) =
          Nat.choose (2 * (k' + 1)) k' * (k' + 2) := by
        have := Nat.choose_succ_right_eq (2 * (k' + 1)) k'
        have hsub : 2 * (k' + 1) - k' = k' + 2 := by omega
        rw [hsub] at this; linarith
      have hle : Nat.choose (k' + 1 + (k' + 1)) k' ≤ Nat.choose (k' + 1 + (k' + 1)) (k' + 1) :=
        choose_le_choose_of_le (by omega)
      rw [show k' + 1 + (k' + 1) = 2 * (k' + 1) by omega] at hle ⊢
      have hsub : (Nat.choose (2 * (k' + 1)) (k' + 1) - Nat.choose (2 * (k' + 1)) k') * (k' + 2) =
          Nat.choose (2 * (k' + 1)) (k' + 1) * (k' + 2) - Nat.choose (2 * (k' + 1)) k' * (k' + 2) :=
        Nat.sub_mul _ _ _
      rw [show k' + 1 + 1 = k' + 2 by omega, hsub, ← h1, ← Nat.mul_sub]
      simp
  have hcat := catalan_eq_centralBinom_div k
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  rw [hcat, ← hmul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Dyck-suffix weight `g_k(y, x) = f(k - x, k - y)` for `0 ≤ x ≤ y ≤ k`. -/
def dyckSuffix (k y x : ℕ) : ℕ :=
  if x ≤ y ∧ y ≤ k then ballotNum (k - x) (k - y) else 0

lemma dyckSuffix_diag (k : ℕ) : dyckSuffix k k k = 1 := by
  simp [dyckSuffix, ballotNum_zero]

lemma dyckSuffix_origin (k : ℕ) : dyckSuffix k 0 0 = catalan k := by
  simp [dyckSuffix, ballotNum_diag_eq_catalan]

lemma dyckSuffix_rec {k y x : ℕ} (hxy : x ≤ y) (hyk : y ≤ k) (hneq : ¬ (y = k ∧ x = k)) :
    dyckSuffix k y x = dyckSuffix k (y + 1) x + dyckSuffix k y (x + 1) := by
  have hy_lt : y < k ∨ x < y := by omega
  by_cases hy : y < k
  · have h1 : k - y = (k - (y + 1)) + 1 := by omega
    have hrec := ballotNum_rec (b := k - x) (a := k - (y + 1)) (by omega)
    rw [← h1] at hrec
    have hsub : k - x - 1 = k - (x + 1) := by omega
    rw [hsub] at hrec
    simp only [dyckSuffix, hxy, hyk, and_self, ↓reduceIte,
      show x ≤ y + 1 ∧ y + 1 ≤ k by omega]
    by_cases hxy' : x + 1 ≤ y
    · simp only [hxy', and_self, ↓reduceIte]
      rw [hrec, add_comm]
    · have hxeq : x = y := by omega
      subst hxeq
      simp only [show ¬ (x + 1 ≤ x) by omega, false_and, ↓reduceIte, add_zero]
      rw [hrec, ballotNum_of_gt (b := k - (x + 1)) (a := k - x) (by omega), zero_add]
  · have hyeq : y = k := by omega
    subst y
    have hxl : x < k := by omega
    have hneg : ¬ (x ≤ k + 1 ∧ k + 1 ≤ k) := by omega
    have hpos : x + 1 ≤ k ∧ k ≤ k := by omega
    simp only [dyckSuffix, hxy, le_refl, and_self, ↓reduceIte, hneg, hpos, zero_add, Nat.sub_self, ballotNum_zero]

/-- Anti-diagonal Catalan identity: `∑_{x + y = u, 0 ≤ x ≤ y ≤ k} f(y, x) g_k(y, x) = C_k`. -/
theorem antidiagonal_catalan_sum (k u : ℕ) (hu : u ≤ 2 * k) :
    ∑ x ∈ Finset.range (k + 1),
      (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
        ballotNum (u - x) x * dyckSuffix k (u - x) x else 0) = catalan k := by
  induction u with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [ballotNum_zero, dyckSuffix_origin]
    · intro x _ hx; simp [show ¬ (x ≤ 0) by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  | succ u ih =>
    have hu' : u ≤ 2 * k := by omega
    rw [← ih hu']
    -- Replace `dyckSuffix k (u - x) x` by `dyckSuffix k (u - x + 1) x + dyckSuffix k (u - x) (x + 1)`.
    have hstep : ∀ x ∈ Finset.range (k + 1),
        (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
          ballotNum (u - x) x * dyckSuffix k (u - x) x else 0) =
        (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
          ballotNum (u - x) x * dyckSuffix k (u - x + 1) x else 0) +
        (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
          ballotNum (u - x) x * dyckSuffix k (u - x) (x + 1) else 0) := by
      intro x _
      split_ifs with h
      · have hneq : ¬ (u - x = k ∧ x = k) := by omega
        rw [dyckSuffix_rec h.2.1 h.2.2 hneq, mul_add]
      · simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    -- Rewrite the first sum by `x ↦ x` (matching `ballotNum (u - x) x * dyckSuffix k (u + 1 - x) x`),
    -- and the second sum by shifting `x ↦ x' - 1` (matching `ballotNum (u + 1 - x') (x' - 1) * dyckSuffix k (u + 1 - x') x'`).
    have hsum1 : ∑ x ∈ Finset.range (k + 1),
        (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
          ballotNum (u - x) x * dyckSuffix k (u - x + 1) x else 0) =
        ∑ x ∈ Finset.range (k + 1),
          (if x ≤ u + 1 ∧ x ≤ u + 1 - x ∧ u + 1 - x ≤ k then
            ballotNum (u + 1 - x - 1) x * dyckSuffix k (u + 1 - x) x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hA : x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k
      · by_cases hB : x ≤ u + 1 ∧ x ≤ u + 1 - x ∧ u + 1 - x ≤ k
        · rw [if_pos hA, if_pos hB]
          have h1 : u - x + 1 = u + 1 - x := by omega
          have h2 : u + 1 - x - 1 = u - x := by omega
          rw [h1, h2]
        · rw [if_pos hA, if_neg hB]
          have hneg : ¬ (x ≤ u - x + 1 ∧ u - x + 1 ≤ k) := by omega
          rw [dyckSuffix, if_neg hneg, mul_zero]
      · by_cases hB : x ≤ u + 1 ∧ x ≤ u + 1 - x ∧ u + 1 - x ≤ k
        · rw [if_neg hA, if_pos hB]
          have hgt : u + 1 - x - 1 < x := by omega
          rw [ballotNum_of_gt hgt, zero_mul]
        · rw [if_neg hA, if_neg hB]
    have hsum2 : ∑ x ∈ Finset.range (k + 1),
        (if x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k then
          ballotNum (u - x) x * dyckSuffix k (u - x) (x + 1) else 0) =
        ∑ x ∈ Finset.range (k + 1),
          (if x ≤ u + 1 ∧ x ≤ u + 1 - x ∧ u + 1 - x ≤ k then
            (if 1 ≤ x then ballotNum (u + 1 - x) (x - 1) else 0) * dyckSuffix k (u + 1 - x) x else 0) := by
      -- Shift index `x ↦ x + 1` on `range k`.
      have hlast : (if k ≤ u ∧ k ≤ u - k ∧ u - k ≤ k then
          ballotNum (u - k) k * dyckSuffix k (u - k) (k + 1) else 0) = 0 := by
        split_ifs with h
        · have hneg : ¬ (k + 1 ≤ u - k ∧ u - k ≤ k) := by omega
          rw [dyckSuffix, if_neg hneg, mul_zero]
        · rfl
      rw [Finset.sum_range_succ, hlast, add_zero]
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, ite_self, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      by_cases hA : x ≤ u ∧ x ≤ u - x ∧ u - x ≤ k
      · by_cases hB : x + 1 ≤ u + 1 ∧ x + 1 ≤ u + 1 - (x + 1) ∧ u + 1 - (x + 1) ≤ k
        · rw [if_pos hA, if_pos hB, if_pos (by omega)]
          have h1 : u + 1 - (x + 1) = u - x := by omega
          have h2 : x + 1 - 1 = x := by omega
          rw [h1, h2]
        · rw [if_pos hA, if_neg hB]
          have hneg : ¬ (x + 1 ≤ u - x ∧ u - x ≤ k) := by omega
          rw [dyckSuffix, if_neg hneg, mul_zero]
      · by_cases hB : x + 1 ≤ u + 1 ∧ x + 1 ≤ u + 1 - (x + 1) ∧ u + 1 - (x + 1) ≤ k
        · exfalso; omega
        · rw [if_neg hA, if_neg hB]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hB hx1
    · rw [← add_mul]
      congr 1
      cases x with
      | zero => omega
      | succ x' =>
        have hrec := ballotNum_rec (b := u + 1 - (x' + 1)) (a := x') hB.2.1
        rw [show x' + 1 - 1 = x' by omega]
        exact hrec
    · have hx0 : x = 0 := by omega
      subst hx0
      simp [ballotNum_zero]
    · simp

/-- Hockey-stick cokernel sum: `1 + ∑_{j=1}^{r-1} (C(r + j - 1, j) - C(r + j - 1, j - 1)) = C_r`. -/
theorem hockey_stick_catalan (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r, ballotNum (r - 1) j = catalan r := by
  have hgen : ∀ m : ℕ, m ≤ r →
      ∑ j ∈ Finset.range m, ballotNum (r - 1) j =
        match m with
        | 0 => 0
        | m' + 1 => ballotNum r m' := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      cases m' with
      | zero => simp [ballotNum_zero]
      | succ m'' =>
        have hrec := ballotNum_rec (b := r) (a := m'') (by omega)
        dsimp only
        omega
  have h := hgen r (le_refl r)
  cases r with
  | zero => omega
  | succ r' =>
    rw [h]
    dsimp only
    have hrec := ballotNum_rec (b := r' + 1) (a := r') (le_refl _)
    rw [Nat.add_sub_cancel, ballotNum_of_gt (b := r') (a := r' + 1) (Nat.lt_succ_self r'), zero_add] at hrec
    rw [← hrec, ballotNum_diag_eq_catalan]

/-! ## Section 2: Tropical Koszul Matrices `B_s(N, k)` and Exact `r`-Fold Powers -/

/-- Count `n(a; J) = |{c ∈ [N] \ J : c < a}|`. -/
def missingBelow {N : ℕ} (J : Finset (Fin N)) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun c : Fin N => c ∉ J ∧ c < a).card

/-- Position `pos(a, J) = |{b ∈ J : b < a}|`. -/
def posIn {N : ℕ} (J : Finset (Fin N)) (a : Fin N) : ℕ :=
  (J.filter fun b : Fin N => b < a).card

/-- Inversion parity sign `σ(L, I)` for disjoint sets `D = L \ I` and `I`:
`(-1) ^ #{(d, x) ∈ D × I : x < d}`. -/
def extSign {N : ℕ} {R : Type*} [CommRing R] (D I : Finset (Fin N)) : R :=
  (-1 : R) ^ ((D ×ˢ I).filter fun p => p.2 < p.1).card

/-- Tropical Koszul leading block `B_s(N, k)` over any commutative ring `R`. -/
def tropicalBs {R : Type*} [CommRing R] (signed : Bool) (N k : ℕ) (s : R) :
    Matrix (SubFin N (k + 1)) (SubFin N k) R :=
  fun J I =>
    if h : I.1 ⊆ J.1 then
      ∑ a ∈ J.1 \ I.1,
        (if signed then (-1 : R) ^ posIn J.1 a else 1) * (s + (missingBelow J.1 a : R))
    else 0

lemma sdiff_singleton_of_subset {N k : ℕ} {J : SubFin N (k + 1)} {I : SubFin N k}
    (h : I.1 ⊆ J.1) : ∃ a ∈ J.1, a ∉ I.1 ∧ J.1 \ I.1 = {a} ∧ J.1 = insert a I.1 := by
  have hcard : (J.1 \ I.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset h, J.2, I.2]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha_mem : a ∈ J.1 \ I.1 := ha ▸ Finset.mem_singleton_self a
  obtain ⟨haJ, haI⟩ := Finset.mem_sdiff.mp ha_mem
  refine ⟨a, haJ, haI, ha, ?_⟩
  ext x
  by_cases hx : x = a
  · subst hx; simp [haJ]
  · simp only [Finset.mem_insert, hx, false_or]
    constructor
    · intro hxJ
      by_contra hxI
      have : x ∈ J.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩
      rw [ha, Finset.mem_singleton] at this
      exact hx this
    · exact fun hxI => h hxI

lemma tropicalBs_apply_insert {R : Type*} [CommRing R] (signed : Bool) {N k : ℕ} (s : R)
    (I : SubFin N k) (a : Fin N) (ha : a ∉ I.1) :
    let J : SubFin N (k + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
    tropicalBs signed N k s J I =
      (if signed then (-1 : R) ^ posIn J.1 a else 1) * (s + (missingBelow J.1 a : R)) := by
  intro J
  have hsub : I.1 ⊆ J.1 := Finset.subset_insert a I.1
  have hsdiff : J.1 \ I.1 = {a} := by
    ext x; simp [J, Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hx, hnot⟩ => hx.resolve_right hnot, fun hx => ⟨Or.inl hx, hx ▸ ha⟩⟩
  simp [tropicalBs, hsub, hsdiff]

lemma tropicalBs_apply_erase {R : Type*} [CommRing R] (signed : Bool) {N k : ℕ} (s : R)
    (J : SubFin N (k + 1)) (a : Fin N) (ha : a ∈ J.1) :
    let I : SubFin N k := ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩
    tropicalBs signed N k s J I =
      (if signed then (-1 : R) ^ posIn J.1 a else 1) * (s + (missingBelow J.1 a : R)) := by
  intro I
  have hsub : I.1 ⊆ J.1 := Finset.erase_subset a J.1
  have hsdiff : J.1 \ I.1 = {a} := by
    ext x; simp only [I, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hxJ, hnot⟩ => by by_contra hne; exact hnot hne hxJ,
           fun hx => ⟨hx ▸ ha, fun hne _ => hne hx⟩⟩
  simp [tropicalBs, hsub, hsdiff]

/-- `r`-fold tropical Koszul product `P_s^{(r)}(N, m + r - 1) = B_s(N, m+r-1) ⋯ B_s(N, m)`. -/
def rFoldPower {R : Type*} [CommRing R] (signed : Bool) (N : ℕ) (s : R) (m : ℕ) :
    (r : ℕ) → Matrix (SubFin N (m + r)) (SubFin N m) R
  | 0 => fun L I => if L.1 = I.1 then 1 else 0
  | r + 1 => tropicalBs signed N (m + r) s * rFoldPower signed N s m r

lemma rFoldPower_zero {R : Type*} [CommRing R] (signed : Bool) (N m : ℕ) (s : R)
    (L : SubFin N (m + 0)) (I : SubFin N m) :
    rFoldPower signed N s m 0 L I = if L.1 = I.1 then 1 else 0 := rfl

lemma rFoldPower_succ_apply {R : Type*} [CommRing R] (signed : Bool) (N m r : ℕ) (s : R)
    (L : SubFin N (m + (r + 1))) (I : SubFin N m) :
    rFoldPower signed N s m (r + 1) L I =
      ∑ K : SubFin N (m + r),
        tropicalBs signed N (m + r) s ⟨L.1, by rw [L.2]; omega⟩ K * rFoldPower signed N s m r K I := rfl

lemma rFoldPower_one {R : Type*} [CommRing R] (signed : Bool) (N m : ℕ) (s : R) :
    rFoldPower signed N s m 1 = tropicalBs signed N m s := by
  ext L I
  change ∑ K : SubFin N (m + 0), tropicalBs signed N (m + 0) s L K * (if K.1 = I.1 then 1 else 0) =
    tropicalBs signed N m s L I
  rw [Finset.sum_eq_single (⟨I.1, I.2⟩ : SubFin N (m + 0))]
  · simp
  · intro K _ hne
    have hne' : K.1 ≠ I.1 := fun h => hne (Subtype.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rFoldPower_eq_zero_of_not_subset {R : Type*} [CommRing R] (signed : Bool)
    {N m r : ℕ} (s : R) (L : SubFin N (m + r)) (I : SubFin N m) (h : ¬ I.1 ⊆ L.1) :
    rFoldPower signed N s m r L I = 0 := by
  induction r with
  | zero =>
    have hne : L.1 ≠ I.1 := fun heq => h (heq ▸ subset_refl _)
    simp [rFoldPower, hne]
  | succ r ih =>
    simp only [rFoldPower, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun K _ => ?_
    by_cases hKL : K.1 ⊆ L.1
    · have hIK : ¬ I.1 ⊆ K.1 := fun hsub => h (hsub.trans hKL)
      rw [ih K hIK, mul_zero]
    · simp [tropicalBs, hKL]

lemma missingBelow_erase {N : ℕ} (L : Finset (Fin N)) (a b : Fin N) (ha : a ∈ L) :
    missingBelow (L.erase a) b = missingBelow L b + (if a < b then 1 else 0) := by
  have heq : (Finset.univ.filter fun c : Fin N => c ∉ L.erase a ∧ c < b) =
      (Finset.univ.filter fun c : Fin N => c ∉ L ∧ c < b) ∪
        (if a < b then {a} else ∅) := by
    ext c
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, not_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, hcb⟩
        by_cases hca : c = a
        · exact Or.inr hca
        · exact Or.inl ⟨h1 hca, hcb⟩
      · rintro (⟨hcL, hcb⟩ | rfl)
        · exact ⟨fun _ => hcL, hcb⟩
        · exact ⟨fun h => absurd rfl h, hab⟩
    · simp only [hab, ↓reduceIte, Finset.union_empty, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, not_and]
      constructor
      · rintro ⟨h1, hcb⟩
        have hne : c ≠ a := fun h => hab (h ▸ hcb)
        exact ⟨h1 hne, hcb⟩
      · rintro ⟨hcL, hcb⟩
        exact ⟨fun _ => hcL, hcb⟩
  rw [missingBelow, heq, Finset.card_union_of_disjoint]
  · split_ifs <;> simp [missingBelow]
  · split_ifs with hab
    · rw [Finset.disjoint_singleton_right]
      simp [ha]
    · exact Finset.disjoint_empty_right _

lemma extSign_erase_step {N : ℕ} {R : Type*} [CommRing R]
    {L I : Finset (Fin N)} (hIL : I ⊆ L) {a : Fin N} (haL : a ∈ L) (haI : a ∉ I) :
    let D := L \ I
    (-1 : R) ^ posIn L a * extSign (D.erase a) I =
      (-1 : R) ^ (D.filter fun x => x < a).card * extSign D I := by
  intro D
  have hDa : a ∈ D := Finset.mem_sdiff.mpr ⟨haL, haI⟩
  have hpos_split : posIn L a = (D.filter fun x => x < a).card + (I.filter fun x => x < a).card := by
    have hun : L.filter (fun x => x < a) = D.filter (fun x => x < a) ∪ I.filter (fun x => x < a) := by
      ext x; simp only [D, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hxL, hlt⟩ => by by_cases hxI : x ∈ I <;> [exact Or.inr ⟨hxI, hlt⟩; exact Or.inl ⟨⟨hxL, hxI⟩, hlt⟩],
             fun h => h.elim (fun ⟨⟨hxL, _⟩, hlt⟩ => ⟨hxL, hlt⟩) (fun ⟨hxI, hlt⟩ => ⟨hIL hxI, hlt⟩)⟩
    have hdisj : Disjoint (D.filter fun x => x < a) (I.filter fun x => x < a) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [posIn, hun, Finset.card_union_of_disjoint hdisj]
  have hinv_split : ((D ×ˢ I).filter fun p => p.2 < p.1).card =
      (((D.erase a) ×ˢ I).filter fun p => p.2 < p.1).card + (I.filter fun x => x < a).card := by
    have hun : (D ×ˢ I).filter (fun p => p.2 < p.1) =
        ((D.erase a) ×ˢ I).filter (fun p => p.2 < p.1) ∪
          (I.filter fun x => x < a).image (fun x => (a, x)) := by
      ext ⟨d, x⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_erase,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hdD, hxI⟩, hlt⟩
        by_cases hda : d = a
        · subst hda; exact Or.inr ⟨x, ⟨hxI, hlt⟩, rfl, rfl⟩
        · exact Or.inl ⟨⟨⟨hda, hdD⟩, hxI⟩, hlt⟩
      · rintro (⟨⟨⟨_, hdD⟩, hxI⟩, hlt⟩ | ⟨y, ⟨hyI, hlt⟩, rfl, rfl⟩)
        · exact ⟨⟨hdD, hxI⟩, hlt⟩
        · exact ⟨⟨hDa, hyI⟩, hlt⟩
    have hdisj : Disjoint (((D.erase a) ×ˢ I).filter fun p => p.2 < p.1)
        ((I.filter fun x => x < a).image fun x => (a, x)) :=
      Finset.disjoint_left.mpr fun ⟨d, x⟩ h1 h2 => by
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1 (Prod.mk.inj heq).1.symm
    rw [hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp only [extSign]
  rw [hpos_split, hinv_split, pow_add, pow_add]
  have hsq : ((-1 : R) ^ (I.filter fun x => x < a).card) * ((-1 : R) ^ (I.filter fun x => x < a).card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : R) ^ (D.filter fun x => x < a).card * (-1 : R) ^ (I.filter fun x => x < a).card *
        (-1 : R) ^ (((D.erase a) ×ˢ I).filter fun p => p.2 < p.1).card
      = (-1 : R) ^ (D.filter fun x => x < a).card *
          (-1 : R) ^ (((D.erase a) ×ˢ I).filter fun p => p.2 < p.1).card *
          (-1 : R) ^ (I.filter fun x => x < a).card := by ring
    _ = (-1 : R) ^ (D.filter fun x => x < a).card *
          ((-1 : R) ^ (((D.erase a) ×ˢ I).filter fun p => p.2 < p.1).card *
          (-1 : R) ^ (I.filter fun x => x < a).card) := by ring

lemma extSign_erase_step' {N : ℕ} {R : Type*} [CommRing R]
    {L I : Finset (Fin N)} (hIL : I ⊆ L) {a : Fin N} (haL : a ∈ L) (haI : a ∉ I) :
    let D := L \ I
    (-1 : R) ^ posIn L a * extSign (D.erase a) I =
      (-1 : R) ^ (D.filter fun x => x < a).card * extSign D I :=
  extSign_erase_step hIL haL haI

lemma card_filter_lt_orderEmb {N r : ℕ} (D : Finset (Fin N)) (hD : D.card = r) (t : Fin r) :
    (D.filter fun x => x < D.orderEmbOfFin hD t).card = t.1 := by
  have himg : D.filter (fun x => x < D.orderEmbOfFin hD t) =
      (Finset.univ.filter fun s : Fin r => s < t).image (D.orderEmbOfFin hD) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxD, hlt⟩
      have hmem : x ∈ Set.range (D.orderEmbOfFin hD) := by
        rw [Finset.range_orderEmbOfFin]; exact hxD
      obtain ⟨s, rfl⟩ := hmem
      exact ⟨s, (D.orderEmbOfFin hD).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem D hD s, (D.orderEmbOfFin hD).lt_iff_lt.mpr hs⟩
  rw [himg, Finset.card_image_of_injective _ (D.orderEmbOfFin hD).injective]
  have hfin : (Finset.univ.filter fun s : Fin r => s < t) = (Finset.range t.1).attach.image
      (fun u => ⟨u.1, lt_trans (Finset.mem_range.mp u.2) t.2⟩) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hs => ⟨s.1, hs, Fin.ext rfl⟩, fun ⟨u, hu, hsu⟩ => hsu ▸ hu⟩
  rw [hfin, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

lemma orderEmb_erase {N r : ℕ} (D : Finset (Fin N)) (hD : D.card = r + 1) (t : Fin (r + 1)) :
    let a := D.orderEmbOfFin hD t
    let hDe : (D.erase a).card = r := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem D hD t), hD]; omega
    ∀ j : Fin r, (D.erase a).orderEmbOfFin hDe j =
      D.orderEmbOfFin hD (t.succAbove j) := by
  intro a hDe
  have hstrict : StrictMono (fun j : Fin r => D.orderEmbOfFin hD (t.succAbove j)) :=
    (D.orderEmbOfFin hD).strictMono.comp (Fin.strictMono_succAbove t)
  have hrange : Set.range (fun j : Fin r => D.orderEmbOfFin hD (t.succAbove j)) = ↑(D.erase a) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(D.orderEmbOfFin hD).injective.ne (Fin.succAbove_ne t j),
             Finset.orderEmbOfFin_mem D hD _⟩
    · rintro ⟨hne, hxD⟩
      have hmem : x ∈ Set.range (D.orderEmbOfFin hD) := by
        rw [Finset.range_orderEmbOfFin]; exact hxD
      obtain ⟨s, rfl⟩ := hmem
      have hst : s ≠ t := fun h => hne (h ▸ rfl)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hst
      exact ⟨j, rfl⟩
  have heq := Finset.orderEmbOfFin_unique hDe (fun j => by
    have : D.orderEmbOfFin hD (t.succAbove j) ∈ (↑(D.erase a) : Set (Fin N)) :=
      hrange ▸ Set.mem_range_self j
    exact this) hstrict
  intro j
  exact (congrFun heq j).symm

/-- Algebraic telescoping identity for the signless `r`-fold power induction. -/
private lemma signless_telescope {R : Type*} [CommRing R] (r : ℕ) (X : Fin (r + 1) → R) :
    let f : ℕ → R → R := fun j x => ((j + 1 : ℕ) : R) * x + (((j * (j + 1)) / 2 : ℕ) : R)
    ∑ t : Fin (r + 1),
      X t * ∏ j : Fin r, f j.1 (X (t.succAbove j) + if t.1 ≤ j.1 then 1 else 0) =
      ∏ j : Fin (r + 1), f j.1 (X j) := by
  intro f
  have hf_step : ∀ (q : ℕ) (x : R), f q (x + 1) + x = f (q + 1) x := by
    intro q x
    simp only [f]
    have htri : ((q + 1) * (q + 2)) / 2 = (q * (q + 1)) / 2 + (q + 1) := by
      have h2 : 2 ∣ q * (q + 1) := Nat.even_mul_succ_self q |>.two_dvd
      obtain ⟨c, hc⟩ := h2
      have h2' : (q + 1) * (q + 2) = 2 * (c + (q + 1)) := by linarith
      rw [hc, h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    rw [htri]; push_cast; ring
  have hf0 : ∀ x : R, f 0 x = x := by intro x; simp [f]
  -- Prove partial sums `S(m) = (∏_{j < m} f_j(X_j)) * (∏_{j ≥ m} f_j(X_{j+1} + 1))` for `1 ≤ m ≤ r + 1`.
  have hpart : ∀ (m : ℕ) (hm : m ≤ r + 1),
      ∑ t ∈ Finset.univ.filter (fun t : Fin (r + 1) => t.1 < m),
        X t * ∏ j : Fin r, f j.1 (X (t.succAbove j) + if t.1 ≤ j.1 then 1 else 0) =
      if m = 0 then 0 else
        (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m), f j.1 (X j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin r => m - 1 ≤ j.1), f j.1 (X j.succ + 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      have hfil : Finset.univ.filter (fun t : Fin (r + 1) => t.1 < m' + 1) =
          insert ⟨m', hm⟩ (Finset.univ.filter (fun t : Fin (r + 1) => t.1 < m')) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => by by_cases heq : t.1 = m' <;> [exact Or.inl (Fin.ext heq); exact Or.inr (by omega)],
               fun h => h.elim (fun heq => by rw [heq]; simp) (fun hlt => by omega)⟩
      conv_lhs => rw [hfil]
      rw [Finset.sum_insert (by simp), ih (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases m' with
      | zero =>
        rw [if_pos rfl, add_zero]
        have h1 : Finset.univ.filter (fun j : Fin (r + 1) => j.1 < 0 + 1) = {0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (by simp only [Fin.val_zero]; omega), fun h => by rw [h]; simp⟩
        have h2 : Finset.univ.filter (fun j : Fin r => 0 ≤ j.1) = Finset.univ := by
          ext j; simp
        rw [h1, Finset.prod_singleton, h2, Fin.val_zero, hf0]
        change X 0 * ∏ j : Fin r, f j.1 (X ((0 : Fin (r + 1)).succAbove j) + if 0 ≤ j.1 then 1 else 0) = _
        simp [Fin.succAbove_zero]
      | succ m'' =>
        rw [if_neg (Nat.succ_ne_zero m''), Nat.add_sub_cancel]
        have hsplit_right :
            ∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' ≤ j.1), f j.1 (X j.succ + 1) =
            f m'' (X ⟨m'' + 1, hm⟩ + 1) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1), f j.1 (X j.succ + 1) := by
          have hm''r : m'' < r := by omega
          have hfil2 : Finset.univ.filter (fun j : Fin r => m'' ≤ j.1) =
              insert ⟨m'', hm''r⟩ (Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => by by_cases heq : j.1 = m'' <;> [exact Or.inl (Fin.ext heq); exact Or.inr (by omega)],
                   fun h => h.elim (fun heq => by rw [heq]) (fun hle => by omega)⟩
          rw [hfil2, Finset.prod_insert (by simp)]
          rfl
        have hsplit_left :
            ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1 + 1), f j.1 (X j) =
            f (m'' + 1) (X ⟨m'' + 1, hm⟩) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1), f j.1 (X j) := by
          have hfil3 : Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1 + 1) =
              insert ⟨m'' + 1, hm⟩ (Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => by by_cases heq : j.1 = m'' + 1 <;> [exact Or.inl (Fin.ext heq); exact Or.inr (by omega)],
                   fun h => h.elim (fun heq => by rw [heq]; simp) (fun hlt => by omega)⟩
          rw [hfil3, Finset.prod_insert (by simp)]
        have hterm :
            ∏ j : Fin r, f j.1 (X ((⟨m'' + 1, hm⟩ : Fin (r + 1)).succAbove j) + if m'' + 1 ≤ j.1 then 1 else 0) =
            (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1), f j.1 (X j)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1), f j.1 (X j.succ + 1)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => j.1 < m'' + 1)]
          congr 1
          · refine Finset.prod_bij (fun (j : Fin r) _ => j.castSucc) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro a _ b _ hab; exact Fin.castSucc_injective r hab
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, Fin.ext rfl⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hlt : j.castSucc < ⟨m'' + 1, hm⟩ := hj
              have hsa : (⟨m'' + 1, hm⟩ : Fin (r + 1)).succAbove j = j.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ hlt
              rw [hsa, if_neg (by omega), add_zero]; rfl
          · have hnot : Finset.univ.filter (fun j : Fin r => ¬ j.1 < m'' + 1) =
                Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1) := by
              ext j; simp [Nat.not_lt]
            rw [hnot]
            refine Finset.prod_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hle : (⟨m'' + 1, hm⟩ : Fin (r + 1)) ≤ j.castSucc := hj
            have hsa : (⟨m'' + 1, hm⟩ : Fin (r + 1)).succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ hle
            rw [hsa, if_pos hj]
        rw [hsplit_right, hsplit_left, hterm]
        have hstep := hf_step m'' (X ⟨m'' + 1, hm⟩)
        calc X ⟨m'' + 1, hm⟩ *
                ((∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1), f j.1 (X j)) *
                 ∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1), f j.1 (X j.succ + 1)) +
              (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1), f j.1 (X j)) *
                (f m'' (X ⟨m'' + 1, hm⟩ + 1) *
                 ∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1), f j.1 (X j.succ + 1))
            = (f m'' (X ⟨m'' + 1, hm⟩ + 1) + X ⟨m'' + 1, hm⟩) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.1 < m'' + 1), f j.1 (X j)) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin r => m'' + 1 ≤ j.1), f j.1 (X j.succ + 1)) := by ring
          _ = _ := by rw [hstep]
  have hfull := hpart (r + 1) (le_refl _)
  have h1 : Finset.univ.filter (fun t : Fin (r + 1) => t.1 < r + 1) = Finset.univ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact t.2
  have h2 : Finset.univ.filter (fun j : Fin r => r ≤ j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.2; omega
  have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rw [h1, if_neg (Nat.succ_ne_zero r), hsub, h2, Finset.prod_empty, mul_one] at hfull
  exact hfull

/-- Partial-sum telescoping lemma unifying both parities of the signed `r`-fold power induction. -/
private lemma signed_partial_sum {R : Type*} [CommRing R] (r m : ℕ) (hm : 2 * m ≤ r + 1)
    (X : Fin (r + 1) → R) :
    ∀ q : ℕ, (hq : q ≤ m) →
      (∑ t ∈ Finset.univ.filter (fun t : Fin (r + 1) => t.1 < 2 * q),
        (-1 : R) ^ t.1 * X t *
          ∏ j : Fin m,
            (X (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R))) =
      (q : R) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < q), (X ⟨2 * j.1, by omega⟩ + (j.1 : R))) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin m => q ≤ j.1), (X ⟨2 * j.1 + 1, by omega⟩ + 1 + (j.1 : R))) := by
  intro q hq
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_lt : q < m := by omega
    have h2q_lt : 2 * q < r + 1 := by omega
    have h2q1_lt : 2 * q + 1 < r + 1 := by omega
    have hfil : Finset.univ.filter (fun t : Fin (r + 1) => t.1 < 2 * (q + 1)) =
        insert ⟨2 * q + 1, h2q1_lt⟩ (insert ⟨2 * q, h2q_lt⟩
          (Finset.univ.filter (fun t : Fin (r + 1) => t.1 < 2 * q))) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ht
        by_cases h1 : t.1 = 2 * q + 1
        · exact Or.inl (Fin.ext h1)
        · by_cases h0 : t.1 = 2 * q
          · exact Or.inr (Or.inl (Fin.ext h0))
          · exact Or.inr (Or.inr (by omega))
      · rintro (rfl | rfl | ht)
        · simp; omega
        · simp
        · omega
    have hnot1 : (⟨2 * q + 1, h2q1_lt⟩ : Fin (r + 1)) ∉
        insert ⟨2 * q, h2q_lt⟩ (Finset.univ.filter (fun t : Fin (r + 1) => t.1 < 2 * q)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have hnot0 : (⟨2 * q, h2q_lt⟩ : Fin (r + 1)) ∉
        Finset.univ.filter (fun t : Fin (r + 1) => t.1 < 2 * q) := by
      simp
    rw [hfil, Finset.sum_insert hnot1, Finset.sum_insert hnot0, ih (by omega)]
    set Lq : R := ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < q), (X ⟨2 * j.1, by omega⟩ + (j.1 : R))
    set Rqp1 : R := ∏ j ∈ Finset.univ.filter (fun j : Fin m => q + 1 ≤ j.1), (X ⟨2 * j.1 + 1, by omega⟩ + 1 + (j.1 : R))
    have hRq : ∏ j ∈ Finset.univ.filter (fun j : Fin m => q ≤ j.1), (X ⟨2 * j.1 + 1, by omega⟩ + 1 + (j.1 : R)) =
        (X ⟨2 * q + 1, h2q1_lt⟩ + 1 + (q : R)) * Rqp1 := by
      have hf : Finset.univ.filter (fun j : Fin m => q ≤ j.1) =
          insert ⟨q, hq_lt⟩ (Finset.univ.filter (fun j : Fin m => q + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => by by_cases he : j.1 = q <;> [exact Or.inl (Fin.ext he); exact Or.inr (by omega)],
               fun h => h.elim (fun he => by rw [he]) (fun hle => by omega)⟩
      rw [hf, Finset.prod_insert (by simp)]
    have hLqp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < q + 1), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) =
        (X ⟨2 * q, h2q_lt⟩ + (q : R)) * Lq := by
      have hf : Finset.univ.filter (fun j : Fin m => j.1 < q + 1) =
          insert ⟨q, hq_lt⟩ (Finset.univ.filter (fun j : Fin m => j.1 < q)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => by by_cases he : j.1 = q <;> [exact Or.inl (Fin.ext he); exact Or.inr (by omega)],
               fun h => h.elim (fun he => by rw [he]; simp) (fun hlt => by omega)⟩
      rw [hf, Finset.prod_insert (by simp)]
    -- Evaluate the product at `t = 2*q`.
    have hp0 : ∏ j : Fin m,
        (X ((⟨2 * q, h2q_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩) +
          (if 2 * q ≤ 2 * j.1 then 1 else 0) + (j.1 : R)) =
        Lq * ((X ⟨2 * q + 1, h2q1_lt⟩ + 1 + (q : R)) * Rqp1) := by
      rw [← hRq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j.1 < q)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjlt : j.1 < q := (Finset.mem_filter.mp hj).2
        have hsa : (⟨2 * q, h2q_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩ = ⟨2 * j.1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨2 * j.1, by omega⟩ : Fin r).castSucc < ⟨2 * q, h2q_lt⟩ from by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
          rfl
        rw [hsa, if_neg (by omega), add_zero]
      · have hnot : Finset.univ.filter (fun j : Fin m => ¬ j.1 < q) =
            Finset.univ.filter (fun j : Fin m => q ≤ j.1) := by ext j; simp [Nat.not_lt]
        rw [hnot]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjle : q ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hsa : (⟨2 * q, h2q_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show (⟨2 * q, h2q_lt⟩ : Fin (r + 1)) ≤ (⟨2 * j.1, by omega⟩ : Fin r).castSucc from by
            simp only [Fin.le_def, Fin.val_castSucc]; omega)]
          rfl
        rw [hsa, if_pos (by omega)]
    -- Evaluate the product at `t = 2*q + 1`.
    have hp1 : ∏ j : Fin m,
        (X ((⟨2 * q + 1, h2q1_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩) +
          (if 2 * q + 1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R)) =
        ((X ⟨2 * q, h2q_lt⟩ + (q : R)) * Lq) * Rqp1 := by
      rw [← hLqp1, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j.1 < q + 1)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjlt : j.1 < q + 1 := (Finset.mem_filter.mp hj).2
        have hsa : (⟨2 * q + 1, h2q1_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩ = ⟨2 * j.1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨2 * j.1, by omega⟩ : Fin r).castSucc < ⟨2 * q + 1, h2q1_lt⟩ from by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
          rfl
        rw [hsa, if_neg (by omega), add_zero]
      · have hnot : Finset.univ.filter (fun j : Fin m => ¬ j.1 < q + 1) =
            Finset.univ.filter (fun j : Fin m => q + 1 ≤ j.1) := by ext j; simp [Nat.not_lt]
        rw [hnot]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjle : q + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hsa : (⟨2 * q + 1, h2q1_lt⟩ : Fin (r + 1)).succAbove ⟨2 * j.1, by omega⟩ = ⟨2 * j.1 + 1, by omega⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (show (⟨2 * q + 1, h2q1_lt⟩ : Fin (r + 1)) ≤ (⟨2 * j.1, by omega⟩ : Fin r).castSucc from by
            simp only [Fin.le_def, Fin.val_castSucc]; omega)]
          rfl
        rw [hsa, if_pos (by omega)]
    have hpow0 : (-1 : R) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
    have hpow1 : (-1 : R) ^ (2 * q + 1) = -1 := by rw [pow_succ, hpow0]; ring
    rw [hp0, hp1, hRq, hLqp1, hpow0, hpow1]
    push_cast
    ring

/-- Algebraic telescoping identity for the signed `r`-fold power induction. -/
private lemma signed_telescope {R : Type*} [CommRing R] (r : ℕ) (X : Fin (r + 1) → R) :
    ∑ t : Fin (r + 1),
      (-1 : R) ^ t.1 * X t *
        (((r / 2).factorial : R) *
          ∏ j : Fin ((r + 1) / 2),
            (X (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R))) =
      ((((r + 1) / 2).factorial : R) *
        ∏ j : Fin ((r + 2) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R))) := by
  have hfactor : ∀ (f : Fin (r + 1) → R),
      ∑ t : Fin (r + 1), (-1 : R) ^ t.1 * X t * (((r / 2).factorial : R) * f t) =
      ((r / 2).factorial : R) * ∑ t : Fin (r + 1), (-1 : R) ^ t.1 * X t * f t := by
    intro f; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [hfactor]
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Case `r = m + m`: `r / 2 = m`, `(r + 1) / 2 = m`, `(r + 2) / 2 = m + 1`.
    have hm1 : (m + m) / 2 = m := by omega
    have hm2 : (m + m + 1) / 2 = m := by omega
    have hm3 : (m + m + 2) / 2 = m + 1 := by omega
    -- Split off the last term `t = 2 * m`.
    have hsplit : (Finset.univ : Finset (Fin (m + m + 1))) =
        insert ⟨2 * m, by omega⟩ (Finset.univ.filter fun t : Fin (m + m + 1) => t.1 < 2 * m) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases h : t.1 = 2 * m
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    rw [hsplit, Finset.sum_insert (by simp)]
    have hps := signed_partial_sum (m + m) ((m + m + 1) / 2) (by omega) X ((m + m + 1) / 2) (le_refl _)
    have hfil_eq : Finset.univ.filter (fun t : Fin (m + m + 1) => t.1 < 2 * ((m + m + 1) / 2)) =
        Finset.univ.filter (fun t : Fin (m + m + 1) => t.1 < 2 * m) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← hfil_eq, hps]
    have hfil_all : Finset.univ.filter (fun j : Fin ((m + m + 1) / 2) => j.1 < (m + m + 1) / 2) = Finset.univ := by
      ext j; simp [j.2]
    have hfil_empty : Finset.univ.filter (fun j : Fin ((m + m + 1) / 2) => (m + m + 1) / 2 ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_le.mpr j.2
    rw [hfil_all, hfil_empty, Finset.prod_empty, mul_one]
    have hlast_prod :
        ∏ j : Fin ((m + m + 1) / 2),
          (X ((⟨2 * m, by omega⟩ : Fin (m + m + 1)).succAbove ⟨2 * j.1, by omega⟩) +
            (if 2 * m ≤ 2 * j.1 then 1 else 0) + (j.1 : R)) =
        ∏ j : Fin ((m + m + 1) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : 2 * j.1 < 2 * m := by omega
      have hsa : (⟨2 * m, by omega⟩ : Fin (m + m + 1)).succAbove ⟨2 * j.1, by omega⟩ = ⟨2 * j.1, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨2 * j.1, by omega⟩ : Fin (m + m)).castSucc < ⟨2 * m, by omega⟩ from by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
        rfl
      rw [hsa, if_neg (by omega), add_zero]
    rw [hlast_prod]
    have hpow : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul, hm1]
    have hcast2 : (((m + m + 1) / 2 : ℕ) : R) = (m : R) := by rw [hm2]
    have hfac2 : (((m + m + 1) / 2).factorial : R) = (m.factorial : R) := by rw [hm2]
    -- Reindex `∏ j : Fin ((m + m + 2) / 2)` as `(X (2*m) + m) * ∏ j : Fin m`.
    have hrhs : ∏ j : Fin ((m + m + 2) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) =
        (X ⟨2 * m, by omega⟩ + (m : R)) * ∏ j : Fin ((m + m + 1) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) := by
      have hcard : (Finset.univ : Finset (Fin ((m + m + 2) / 2))) =
          insert ⟨m, by omega⟩ (Finset.univ.filter fun j : Fin ((m + m + 2) / 2) => j.1 < m) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases h : j.1 = m
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (by omega)
      rw [hcard, Finset.prod_insert (by simp)]
      congr 1
      refine Finset.prod_bij (fun (j : Fin ((m + m + 2) / 2)) hj => (⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin ((m + m + 1) / 2)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ?_ (fun _ _ => rfl)
      intro j _
      exact ⟨⟨j.1, by omega⟩, by simp [show j.1 < m by omega], Fin.ext rfl⟩
    rw [hrhs, hcast2, hfac2]; ring
  · -- Case `r = 2 * m + 1`: `r + 1 = 2 * (m + 1)`, `r / 2 = m`, `(r + 1) / 2 = m + 1`, `(r + 2) / 2 = m + 1`.
    have hm1 : (2 * m + 1) / 2 = m := by omega
    have hm2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hm3 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    have hps := signed_partial_sum (2 * m + 1) ((2 * m + 1 + 1) / 2) (by omega) X ((2 * m + 1 + 1) / 2) (le_refl _)
    have hfil_t : Finset.univ.filter (fun t : Fin (2 * m + 1 + 1) => t.1 < 2 * ((2 * m + 1 + 1) / 2)) = Finset.univ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hfil_all : Finset.univ.filter (fun j : Fin ((2 * m + 1 + 1) / 2) => j.1 < (2 * m + 1 + 1) / 2) = Finset.univ := by
      ext j; simp [j.2]
    have hfil_empty : Finset.univ.filter (fun j : Fin ((2 * m + 1 + 1) / 2) => (2 * m + 1 + 1) / 2 ≤ j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_le.mpr j.2
    rw [hfil_t, hfil_all, hfil_empty, Finset.prod_empty, mul_one] at hps
    have hcast2 : (((2 * m + 1 + 1) / 2 : ℕ) : R) = ((m + 1 : ℕ) : R) := by rw [hm2]
    have hfac2 : (((2 * m + 1 + 1) / 2).factorial : R) = ((m + 1).factorial : R) := by rw [hm2]
    rw [hps, hm1, hcast2, hfac2]
    have hprod_eq : ∏ j : Fin ((2 * m + 1 + 1) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) =
        ∏ j : Fin ((2 * m + 1 + 2) / 2), (X ⟨2 * j.1, by omega⟩ + (j.1 : R)) := by
      refine Finset.prod_bij (fun (j : Fin ((2 * m + 1 + 1) / 2)) _ => (⟨j.1, by omega⟩ : Fin ((2 * m + 1 + 2) / 2)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hprod_eq, Nat.factorial_succ]; push_cast; ring

/-- Helper reducing the matrix product `(B_s * P_s^{(r)}) L I` to a sum over `t : Fin (r + 1)`. -/
private lemma rFoldPower_succ_sum {R : Type*} [CommRing R] (signed : Bool) {N m r : ℕ} (s : R)
    (L : SubFin N (m + r + 1)) (I : SubFin N m) (hIL : I.1 ⊆ L.1) :
    let D := L.1 \ I.1
    let hD : D.card = r + 1 := by rw [Finset.card_sdiff_of_subset hIL, L.2, I.2]; omega
    rFoldPower signed N s m (r + 1) L I =
      ∑ t : Fin (r + 1),
        let a := D.orderEmbOfFin hD t
        let haL : a ∈ L.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).1
        let K : SubFin N (m + r) := ⟨L.1.erase a, by rw [Finset.card_erase_of_mem haL, L.2]; omega⟩
        tropicalBs signed N (m + r) s L K * rFoldPower signed N s m r K I := by
  intro D hD
  simp only [rFoldPower, Matrix.mul_apply]
  let S : Finset (SubFin N (m + r)) :=
    Finset.univ.filter fun K : SubFin N (m + r) => I.1 ⊆ K.1 ∧ K.1 ⊆ L.1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · symm
    refine Finset.sum_bij (fun (t : Fin (r + 1)) _ =>
        let a := D.orderEmbOfFin hD t
        let haL : a ∈ L.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).1
        (⟨L.1.erase a, by rw [Finset.card_erase_of_mem haL, L.2]; omega⟩ : SubFin N (m + r)))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have haD := Finset.orderEmbOfFin_mem D hD t
      have haI : D.orderEmbOfFin hD t ∉ I.1 := (Finset.mem_sdiff.mp haD).2
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hx), hIL hx⟩, Finset.erase_subset _ _⟩
    · intro t₁ _ t₂ _ heq
      have h1 : L.1.erase (D.orderEmbOfFin hD t₁) = L.1.erase (D.orderEmbOfFin hD t₂) :=
        congrArg Subtype.val heq
      have hm1 : D.orderEmbOfFin hD t₁ ∈ L.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t₁)).1
      by_contra hne
      have ha_ne : D.orderEmbOfFin hD t₁ ≠ D.orderEmbOfFin hD t₂ := (D.orderEmbOfFin hD).injective.ne hne
      have : D.orderEmbOfFin hD t₁ ∈ L.1.erase (D.orderEmbOfFin hD t₂) := Finset.mem_erase.mpr ⟨ha_ne, hm1⟩
      rw [← h1] at this
      exact Finset.notMem_erase _ _ this
    · intro K hK
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hK
      obtain ⟨a, haL, haK, _, hLins⟩ := sdiff_singleton_of_subset hK.2
      have haI : a ∉ I.1 := fun h => haK (hK.1 h)
      have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨haL, haI⟩
      have hmem : a ∈ Set.range (D.orderEmbOfFin hD) := by
        rw [Finset.range_orderEmbOfFin]; exact haD
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, Finset.mem_univ t, Subtype.ext ?_⟩
      change L.1.erase (D.orderEmbOfFin hD t) = K.1
      rw [ht, hLins, Finset.erase_insert haK]
  · intro K _ hK
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hK
    by_cases hIK : I.1 ⊆ K.1
    · have hKL : ¬ K.1 ⊆ L.1 := hK hIK
      simp [tropicalBs, hKL]
    · rw [rFoldPower_eq_zero_of_not_subset signed s K I hIK, mul_zero]

/-- **Lemma 3.8(1) (Closed-form `r`-fold powers of `B_s^{signless}(N, k)`).** -/
theorem tropical_rFoldPower_signless {R : Type*} [CommRing R] {N m r : ℕ} (s : R)
    (L : SubFin N (m + r)) (I : SubFin N m) (hIL : I.1 ⊆ L.1) :
    let D := L.1 \ I.1
    let hD : D.card = r := by rw [Finset.card_sdiff_of_subset hIL, L.2, I.2]; omega
    rFoldPower false N s m r L I =
      ∏ j : Fin r,
        (((j.1 + 1 : ℕ) : R) * (s + (missingBelow L.1 (D.orderEmbOfFin hD j) : R)) +
          (((j.1 * (j.1 + 1)) / 2 : ℕ) : R)) := by
  induction r with
  | zero =>
    have hEq : L.1 = I.1 := (Finset.eq_of_subset_of_card_le hIL (by rw [L.2, I.2]; omega)).symm
    simp [rFoldPower, hEq]
  | succ r ih =>
    intro D hD
    rw [rFoldPower_succ_sum false s L I hIL]
    let xv : Fin (r + 1) → R := fun t => s + (missingBelow L.1 (D.orderEmbOfFin hD t) : R)
    have hrewrite : ∀ t : Fin (r + 1),
        let a := D.orderEmbOfFin hD t
        let haL : a ∈ L.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).1
        let K : SubFin N (m + r) := ⟨L.1.erase a, by rw [Finset.card_erase_of_mem haL, L.2]; omega⟩
        tropicalBs false N (m + r) s L K * rFoldPower false N s m r K I =
          xv t * ∏ j : Fin r,
            (((j.1 + 1 : ℕ) : R) * (xv (t.succAbove j) + if t.1 ≤ j.1 then 1 else 0) +
              (((j.1 * (j.1 + 1)) / 2 : ℕ) : R)) := by
      intro t a haL K
      have haI : a ∉ I.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).2
      have hIK : I.1 ⊆ K.1 := fun x hx => Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hx), hIL hx⟩
      have hB := tropicalBs_apply_erase false s L a haL
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hB
      change tropicalBs false N (m + r) s L K * rFoldPower false N s m r K I = _
      have hBeq : tropicalBs false N (m + r) s L K = s + (missingBelow L.1 a : R) := hB
      rw [hBeq, ih K hIK]
      congr 1
      have hDs : K.1 \ I.1 = D.erase a := by
        ext x; simp only [K, D, Finset.mem_sdiff, Finset.mem_erase]
        tauto
      refine Finset.prod_congr rfl fun j _ => ?_
      have hemb : (K.1 \ I.1).orderEmbOfFin (by rw [Finset.card_sdiff_of_subset hIK, K.2, I.2]; omega) j =
          D.orderEmbOfFin hD (t.succAbove j) := by
        have h1 := orderEmb_erase D hD t j
        have h2 : ∀ (S₁ S₂ : Finset (Fin N)) (h : S₁ = S₂) (h1' : S₁.card = r) (h2' : S₂.card = r),
            S₁.orderEmbOfFin h1' j = S₂.orderEmbOfFin h2' j := by
          intro S₁ S₂ h; subst h; intro _ _; rfl
        exact (h2 _ _ hDs _ _).trans h1
      rw [hemb]
      have hmiss := missingBelow_erase L.1 a (D.orderEmbOfFin hD (t.succAbove j)) haL
      have hlt_iff : a < D.orderEmbOfFin hD (t.succAbove j) ↔ t.1 ≤ j.1 := by
        rw [show a = D.orderEmbOfFin hD t from rfl, (D.orderEmbOfFin hD).lt_iff_lt]
        by_cases hle : t.1 ≤ j.1
        · rw [Fin.succAbove_of_le_castSucc _ _ (show t ≤ j.castSucc from hle)]
          simp only [Fin.lt_def, Fin.val_succ]; omega
        · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < t from by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
      rw [hmiss, if_congr hlt_iff rfl rfl]
      dsimp only [xv]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl fun t _ => hrewrite t]
    exact signless_telescope r xv

/-- **Lemma 3.8(2) (Closed-form `r`-fold powers of `B_s^{signed}(N, k)`).** -/
theorem tropical_rFoldPower_signed {R : Type*} [CommRing R] {N m r : ℕ} (s : R)
    (L : SubFin N (m + r)) (I : SubFin N m) (hIL : I.1 ⊆ L.1) :
    let D := L.1 \ I.1
    let hD : D.card = r := by rw [Finset.card_sdiff_of_subset hIL, L.2, I.2]; omega
    rFoldPower true N s m r L I =
      extSign D I.1 * ((r / 2).factorial : R) *
        ∏ j : Fin ((r + 1) / 2),
          (s + (missingBelow L.1 (D.orderEmbOfFin hD ⟨2 * j.1, by omega⟩) : R) + (j.1 : R)) := by
  induction r with
  | zero =>
    have hEq : L.1 = I.1 := (Finset.eq_of_subset_of_card_le hIL (by rw [L.2, I.2]; omega)).symm
    simp [rFoldPower, extSign, hEq]
  | succ r ih =>
    intro D hD
    rw [rFoldPower_succ_sum true s L I hIL]
    let xv : Fin (r + 1) → R := fun t => s + (missingBelow L.1 (D.orderEmbOfFin hD t) : R)
    have hrewrite : ∀ t : Fin (r + 1),
        let a := D.orderEmbOfFin hD t
        let haL : a ∈ L.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).1
        let K : SubFin N (m + r) := ⟨L.1.erase a, by rw [Finset.card_erase_of_mem haL, L.2]; omega⟩
        tropicalBs true N (m + r) s L K * rFoldPower true N s m r K I =
          extSign D I.1 * ((-1 : R) ^ t.1 * xv t *
            (((r / 2).factorial : R) *
              ∏ j : Fin ((r + 1) / 2),
                (xv (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R)))) := by
      intro t a haL K
      have haI : a ∉ I.1 := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem D hD t)).2
      have hIK : I.1 ⊆ K.1 := fun x hx => Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hx), hIL hx⟩
      have hB := tropicalBs_apply_erase true s L a haL
      simp only [↓reduceIte] at hB
      have hBeq : tropicalBs true N (m + r) s L K = (-1 : R) ^ posIn L.1 a * (s + (missingBelow L.1 a : R)) := hB
      rw [hBeq, ih K hIK]
      have hDs : K.1 \ I.1 = D.erase a := by
        ext x; simp only [K, D, Finset.mem_sdiff, Finset.mem_erase]
        tauto
      have hsign : (-1 : R) ^ posIn L.1 a * extSign (K.1 \ I.1) I.1 =
          (-1 : R) ^ t.1 * extSign D I.1 := by
        rw [hDs, extSign_erase_step hIL haL haI, card_filter_lt_orderEmb D hD t]
      have hprod :
          (∏ j : Fin ((r + 1) / 2),
            (s + (missingBelow K.1 ((K.1 \ I.1).orderEmbOfFin (k := r)
              (by rw [Finset.card_sdiff_of_subset hIK, K.2, I.2]; omega) ⟨2 * j.1, by omega⟩) : R) + (j.1 : R))) =
          ∏ j : Fin ((r + 1) / 2),
            (xv (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hemb : (K.1 \ I.1).orderEmbOfFin (k := r) (by rw [Finset.card_sdiff_of_subset hIK, K.2, I.2]; omega)
            ⟨2 * j.1, by omega⟩ = D.orderEmbOfFin hD (t.succAbove ⟨2 * j.1, by omega⟩) := by
          have h1 := orderEmb_erase D hD t ⟨2 * j.1, by omega⟩
          have h2 : ∀ (S₁ S₂ : Finset (Fin N)) (h : S₁ = S₂) (h1' : S₁.card = r) (h2' : S₂.card = r),
              S₁.orderEmbOfFin h1' ⟨2 * j.1, by omega⟩ = S₂.orderEmbOfFin h2' ⟨2 * j.1, by omega⟩ := by
            intro S₁ S₂ h; subst h; intro _ _; rfl
          exact (h2 _ _ hDs _ _).trans h1
        rw [hemb]
        have hmiss := missingBelow_erase L.1 a (D.orderEmbOfFin hD (t.succAbove ⟨2 * j.1, by omega⟩)) haL
        have hlt_iff : a < D.orderEmbOfFin hD (t.succAbove ⟨2 * j.1, by omega⟩) ↔ t.1 ≤ 2 * j.1 := by
          rw [show a = D.orderEmbOfFin hD t from rfl, (D.orderEmbOfFin hD).lt_iff_lt]
          by_cases hle : t.1 ≤ 2 * j.1
          · rw [Fin.succAbove_of_le_castSucc _ _ (show t ≤ (⟨2 * j.1, by omega⟩ : Fin r).castSucc from hle)]
            simp only [Fin.lt_def, Fin.val_succ]; omega
          · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨2 * j.1, by omega⟩ : Fin r).castSucc < t from by
              simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
        rw [hmiss, if_congr hlt_iff rfl rfl]
        dsimp only [xv]
        split_ifs <;> push_cast <;> ring
      rw [hprod]
      calc (-1 : R) ^ posIn L.1 a * (s + (missingBelow L.1 a : R)) *
            (extSign (K.1 \ I.1) I.1 * ((r / 2).factorial : R) *
              ∏ j : Fin ((r + 1) / 2), (xv (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R)))
          = ((-1 : R) ^ posIn L.1 a * extSign (K.1 \ I.1) I.1) * xv t *
              (((r / 2).factorial : R) *
                ∏ j : Fin ((r + 1) / 2), (xv (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R))) := by
              dsimp only [xv]; ring
        _ = extSign D I.1 * ((-1 : R) ^ t.1 * xv t *
              (((r / 2).factorial : R) *
                ∏ j : Fin ((r + 1) / 2), (xv (t.succAbove ⟨2 * j.1, by omega⟩) + (if t.1 ≤ 2 * j.1 then 1 else 0) + (j.1 : R)))) := by
              rw [hsign]; ring
    rw [Finset.sum_congr rfl fun t _ => hrewrite t, ← Finset.mul_sum, signed_telescope r xv]
    ring

/-! ## Section 3: Subset Orderings and Exact Catalan-Power Determinants (Theorem 3.9) -/

/-- Binary colexicographic key `∑_{x ∈ S} 2^x` on `Finset (Fin N)`. -/
def colexKey {N : ℕ} (S : Finset (Fin N)) : ℕ :=
  ∑ x ∈ S, 2 ^ x.1

lemma colexKey_lt_two_pow {N : ℕ} (S : Finset (Fin N)) (m : ℕ) (h : ∀ x ∈ S, x.1 < m) :
    colexKey S < 2 ^ m := by
  induction m generalizing S with
  | zero =>
    have hE : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by have := h x hx; omega
    subst hE; simp [colexKey]
  | succ m ih =>
    have hsplit : S = S.filter (fun x => x.1 < m) ∪ S.filter (fun x => x.1 = m) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx => by have := h x hx; by_cases hlt : x.1 < m <;> [exact Or.inl ⟨hx, hlt⟩; exact Or.inr ⟨hx, by omega⟩],
             fun hx => hx.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
    have hdisj : Disjoint (S.filter fun x => x.1 < m) (S.filter fun x => x.1 = m) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hlt1 : colexKey (S.filter fun x => x.1 < m) < 2 ^ m :=
      ih _ fun x hx => (Finset.mem_filter.mp hx).2
    have hle2 : colexKey (S.filter fun x => x.1 = m) ≤ 2 ^ m := by
      have hcard : (S.filter fun x => x.1 = m).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hsum : colexKey (S.filter fun x => x.1 = m) = (S.filter fun x => x.1 = m).card * 2 ^ m := by
        rw [colexKey, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hsum]; nlinarith
    rw [colexKey, hsplit, Finset.sum_union hdisj]
    change colexKey (S.filter fun x => x.1 < m) + colexKey (S.filter fun x => x.1 = m) < 2 ^ (m + 1)
    rw [pow_succ]; omega

lemma colexKey_injective {N : ℕ} : Function.Injective (colexKey (N := N)) := by
  intro S T hEq
  by_contra hne
  have hsym_ne : (symmDiff S T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  let m := (symmDiff S T).max' hsym_ne
  have hm_mem : m ∈ symmDiff S T := Finset.max'_mem _ hsym_ne
  have hge_agree : ∀ x : Fin N, m < x → (x ∈ S ↔ x ∈ T) := by
    intro x hlt
    by_contra hiff
    have hmem : x ∈ symmDiff S T := by
      rw [Finset.mem_symmDiff]; tauto
    have hle := Finset.le_max' (symmDiff S T) x hmem
    exact not_lt_of_ge hle hlt
  have hsplit : ∀ U : Finset (Fin N),
      colexKey U = colexKey (U.filter fun x => x < m) +
        (if m ∈ U then 2 ^ m.1 else 0) + colexKey (U.filter fun x => m < x) := by
    intro U
    have h1 : U = (U.filter fun x => x < m) ∪ ((U.filter fun x => x = m) ∪ (U.filter fun x => m < x)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy x m with hlt | rfl | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr (Or.inl ⟨hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (U.filter fun x => x < m) ((U.filter fun x => x = m) ∪ (U.filter fun x => m < x)) :=
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h1 h2,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_gt h1 h2⟩
    have hd2 : Disjoint (U.filter fun x => x = m) (U.filter fun x => m < x) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h2 h1.symm
    have hmid : colexKey (U.filter fun x => x = m) = if m ∈ U then 2 ^ m.1 else 0 := by
      by_cases hmU : m ∈ U
      · have hsing : U.filter (fun x => x = m) = {m} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmU, h⟩⟩
        rw [if_pos hmU, hsing, colexKey, Finset.sum_singleton]
      · have hemp : U.filter (fun x => x = m) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro hx rfl; exact hmU hx
        rw [if_neg hmU, hemp, colexKey, Finset.sum_empty]
    conv_lhs => rw [colexKey, h1, Finset.sum_union hd1, Finset.sum_union hd2]
    change colexKey (U.filter fun x => x < m) + (colexKey (U.filter fun x => x = m) + colexKey (U.filter fun x => m < x)) = _
    rw [hmid, ← add_assoc]
  have htop_eq : S.filter (fun x => m < x) = T.filter (fun x => m < x) := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hgt⟩ => ⟨(hge_agree x hgt).mp hx, hgt⟩, fun ⟨hx, hgt⟩ => ⟨(hge_agree x hgt).mpr hx, hgt⟩⟩
  have hSlt : colexKey (S.filter fun x => x < m) < 2 ^ m.1 :=
    colexKey_lt_two_pow _ m.1 fun x hx => (Finset.mem_filter.mp hx).2
  have hTlt : colexKey (T.filter fun x => x < m) < 2 ^ m.1 :=
    colexKey_lt_two_pow _ m.1 fun x hx => (Finset.mem_filter.mp hx).2
  rw [hsplit S, hsplit T, htop_eq] at hEq
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨hmS, hmT⟩ | ⟨hmT, hmS⟩
  · rw [if_pos hmS, if_neg hmT] at hEq; omega
  · rw [if_neg hmS, if_pos hmT] at hEq; omega

lemma colexKey_compl {N : ℕ} (S : Finset (Fin N)) :
    colexKey S + colexKey Sᶜ = 2 ^ N - 1 := by
  have htot : ∑ x : Fin N, 2 ^ x.1 = 2 ^ N - 1 := by
    clear S
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
  rw [← htot, colexKey, colexKey, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

/-- Canonical colexicographic enumeration `Fin (choose N k) ≃ SubFin N k`. -/
def colexEquiv (N k : ℕ) : Fin (Nat.choose N k) ≃ SubFin N k := by
  classical
  let keys : Finset ℕ := Finset.univ.image (fun S : SubFin N k => colexKey S.1)
  have hinj : Function.Injective (fun S : SubFin N k => colexKey S.1) :=
    fun _ _ h => Subtype.ext (colexKey_injective h)
  have hcard : keys.card = Nat.choose N k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have heq : SubFin N k ≃ Finset.powersetCard k (univ : Finset (Fin N)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let emb := keys.orderEmbOfFin hcard
  have hex : ∀ i : Fin (Nat.choose N k), ∃ S : SubFin N k, colexKey S.1 = emb i := fun i => by
    have hmem : emb i ∈ keys := Finset.orderEmbOfFin_mem keys hcard i
    obtain ⟨S, _, hS⟩ := Finset.mem_image.mp hmem
    exact ⟨S, hS⟩
  refine Equiv.ofBijective (fun i => (hex i).choose) ⟨?_, ?_⟩
  · intro i j h
    dsimp only at h
    have h1 := (hex i).choose_spec
    have h2 := (hex j).choose_spec
    rw [h] at h1
    exact emb.injective (h1.symm.trans h2)
  · intro S
    have hmem : colexKey S.1 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem (fun T : SubFin N k => colexKey T.1) (Finset.mem_univ S)
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hinj ((hex i).choose_spec.trans hi)⟩

lemma colexEquiv_strictMono (N k : ℕ) :
    StrictMono (fun i : Fin (Nat.choose N k) => colexKey (colexEquiv N k i).1) := by
  classical
  intro i j hij
  let keys : Finset ℕ := Finset.univ.image (fun S : SubFin N k => colexKey S.1)
  have hinj : Function.Injective (fun S : SubFin N k => colexKey S.1) :=
    fun _ _ h => Subtype.ext (colexKey_injective h)
  have hcard : keys.card = Nat.choose N k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have heq : SubFin N k ≃ Finset.powersetCard k (univ : Finset (Fin N)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hspec : ∀ t : Fin (Nat.choose N k), colexKey (colexEquiv N k t).1 = keys.orderEmbOfFin hcard t := by
    intro t
    exact (Classical.choose_spec (show ∃ S : SubFin N k, colexKey S.1 = keys.orderEmbOfFin hcard t from by
      obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem keys hcard t)
      exact ⟨S, hS⟩))
  dsimp only
  rw [hspec i, hspec j]
  exact (keys.orderEmbOfFin hcard).strictMono hij

/-- Canonical lexicographic enumeration `Fin (choose N k) ≃ SubFin N k` via reverse-bit key `∑_{x ∈ S} 2^(N - 1 - x)`. -/
def lexKey {N : ℕ} (S : Finset (Fin N)) : ℕ :=
  ∑ x ∈ S, 2 ^ (N - 1 - x.1)

lemma lexKey_eq_colexKey_rev {N : ℕ} (S : Finset (Fin N)) :
    lexKey S = colexKey (S.map Fin.revPerm.toEmbedding) := by
  simp only [lexKey, colexKey, Finset.sum_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.val_rev]
  congr 1; omega

lemma lexKey_injective {N : ℕ} : Function.Injective (lexKey (N := N)) := by
  intro S T hEq
  rw [lexKey_eq_colexKey_rev, lexKey_eq_colexKey_rev] at hEq
  have hmap := colexKey_injective hEq
  ext x
  have := Finset.ext_iff.mp hmap (Fin.revPerm x)
  simpa using this

lemma lexKey_compl {N : ℕ} (S : Finset (Fin N)) :
    lexKey S + lexKey Sᶜ = 2 ^ N - 1 := by
  rw [lexKey_eq_colexKey_rev, lexKey_eq_colexKey_rev]
  have hc : Sᶜ.map Fin.revPerm.toEmbedding = (S.map Fin.revPerm.toEmbedding)ᶜ := by
    ext y; simp only [Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
      exact hx (Fin.revPerm.injective heq.symm ▸ hz)
    · intro h
      refine ⟨Fin.revPerm.symm y, fun hx => h ⟨Fin.revPerm.symm y, hx, by simp⟩, by simp⟩
  rw [hc]
  exact colexKey_compl _

/-- Lexicographic order on `SubFin N k`: `S <_{lex} T ↔ lexKey T < lexKey S` (largest bit at smallest index `0`). -/
def lexEquiv (N k : ℕ) : Fin (Nat.choose N k) ≃ SubFin N k := by
  classical
  let keys : Finset ℕ := Finset.univ.image (fun S : SubFin N k => (2 ^ N - 1) - lexKey S.1)
  have hle : ∀ S : Finset (Fin N), lexKey S ≤ 2 ^ N - 1 := fun S => by
    have := lexKey_compl S; omega
  have hinj : Function.Injective (fun S : SubFin N k => (2 ^ N - 1) - lexKey S.1) := by
    intro S T hEq
    dsimp only at hEq
    have h1 := hle S.1; have h2 := hle T.1
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
    exact Subtype.ext (lexKey_injective (by omega))
  have hcard : keys.card = Nat.choose N k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have heq : SubFin N k ≃ Finset.powersetCard k (univ : Finset (Fin N)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let emb := keys.orderEmbOfFin hcard
  have hex : ∀ i : Fin (Nat.choose N k), ∃ S : SubFin N k, (2 ^ N - 1) - lexKey S.1 = emb i := fun i => by
    obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem keys hcard i)
    exact ⟨S, hS⟩
  refine Equiv.ofBijective (fun i => (hex i).choose) ⟨?_, ?_⟩
  · intro i j h
    dsimp only at h
    have h1 := (hex i).choose_spec
    have h2 := (hex j).choose_spec
    rw [h] at h1
    exact emb.injective (h1.symm.trans h2)
  · intro S
    have hmem : (2 ^ N - 1) - lexKey S.1 ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem (fun T : SubFin N k => (2 ^ N - 1) - lexKey T.1) (Finset.mem_univ S)
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hinj ((hex i).choose_spec.trans hi)⟩

lemma lexEquiv_strictAnti (N k : ℕ) :
    StrictAnti (fun i : Fin (Nat.choose N k) => lexKey (lexEquiv N k i).1) := by
  classical
  intro i j hij
  let keys : Finset ℕ := Finset.univ.image (fun S : SubFin N k => (2 ^ N - 1) - lexKey S.1)
  have hle : ∀ S : Finset (Fin N), lexKey S ≤ 2 ^ N - 1 := fun S => by
    have := lexKey_compl S; omega
  have hinj : Function.Injective (fun S : SubFin N k => (2 ^ N - 1) - lexKey S.1) := by
    intro S T hEq; dsimp only at hEq; have h1 := hle S.1; have h2 := hle T.1
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
    exact Subtype.ext (lexKey_injective (by omega))
  have hcard : keys.card = Nat.choose N k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have heq : SubFin N k ≃ Finset.powersetCard k (univ : Finset (Fin N)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hspec : ∀ t : Fin (Nat.choose N k), (2 ^ N - 1) - lexKey (lexEquiv N k t).1 = keys.orderEmbOfFin hcard t := by
    intro t
    exact Classical.choose_spec (show ∃ S : SubFin N k, (2 ^ N - 1) - lexKey S.1 = keys.orderEmbOfFin hcard t from by
      obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem keys hcard t)
      exact ⟨S, hS⟩)
  have hlt := (keys.orderEmbOfFin hcard).strictMono hij
  rw [← hspec i, ← hspec j] at hlt
  have h1 := hle (lexEquiv N k i).1
  have h2 := hle (lexEquiv N k j).1
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by omega)
  dsimp only
  omega

/-- Square matrix family `Q(b, a) = P_s^{(b - a + 1)}(a + b + 1, b)` in colexicographic order (`a ≤ b`). -/
def tropicalQ {R : Type*} [CommRing R] (signed : Bool) (b a : ℕ) (h : a ≤ b) (s : R) :
    Matrix (Fin (Nat.choose (a + b + 1) a)) (Fin (Nat.choose (a + b + 1) a)) R :=
  let hch : Nat.choose (a + b + 1) (b + 1) = Nat.choose (a + b + 1) a := by
    rw [← Nat.choose_symm (by omega : b + 1 ≤ a + b + 1)]; congr 1; omega
  let hadd : a + (b - a + 1) = b + 1 := by omega
  fun i j =>
    let L0 := colexEquiv (a + b + 1) (b + 1) (Fin.cast hch.symm i)
    let L : SubFin (a + b + 1) (a + (b - a + 1)) := ⟨L0.1, L0.2.trans hadd.symm⟩
    let I := colexEquiv (a + b + 1) a j
    rFoldPower signed (a + b + 1) s a (b - a + 1) L I

/-- `B_s(2k + 1, k)` in colexicographic order. -/
def tropicalBsColex {R : Type*} [CommRing R] (signed : Bool) (k : ℕ) (s : R) :
    Matrix (Fin (Nat.choose (2 * k + 1) k)) (Fin (Nat.choose (2 * k + 1) k)) R :=
  let hch : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
  fun i j => tropicalBs signed (2 * k + 1) k s
    (colexEquiv (2 * k + 1) (k + 1) (Fin.cast hch.symm i))
    (colexEquiv (2 * k + 1) k j)

/-- `B_s(2k + 1, k)` in lexicographic order. -/
def tropicalBsLex {R : Type*} [CommRing R] (signed : Bool) (k : ℕ) (s : R) :
    Matrix (Fin (Nat.choose (2 * k + 1) k)) (Fin (Nat.choose (2 * k + 1) k)) R :=
  let hch : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
  fun i j => tropicalBs signed (2 * k + 1) k s
    (lexEquiv (2 * k + 1) (k + 1) (Fin.cast hch.symm i))
    (lexEquiv (2 * k + 1) k j)

lemma tropicalQ_diag_eq_BsColex {R : Type*} [CommRing R] (signed : Bool) (k : ℕ) (s : R) :
    (tropicalQ signed k k (le_refl k) s).det = (tropicalBsColex signed k s).det := by
  have h2k : k + k + 1 = 2 * k + 1 := by omega
  have hM : ∀ (n1 n2 : ℕ) (h1 : n1 = 2 * k + 1) (h2 : n2 = 2 * k + 1),
      let hch1 : Nat.choose n1 (k + 1) = Nat.choose n1 k := by
        subst h1; rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
      let hch2 : Nat.choose n2 (k + 1) = Nat.choose n2 k := by
        subst h2; rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
      Matrix.det (fun i j : Fin (Nat.choose n1 k) =>
        tropicalBs signed n1 k s (colexEquiv n1 (k + 1) (Fin.cast hch1.symm i)) (colexEquiv n1 k j)) =
      Matrix.det (fun i j : Fin (Nat.choose n2 k) =>
        tropicalBs signed n2 k s (colexEquiv n2 (k + 1) (Fin.cast hch2.symm i)) (colexEquiv n2 k j)) := by
    intro n1 n2 h1 h2; subst h1; subst h2; rfl
  have hQ : tropicalQ signed k k (le_refl k) s =
      (fun i j : Fin (Nat.choose (k + k + 1) k) =>
        let hch : Nat.choose (k + k + 1) (k + 1) = Nat.choose (k + k + 1) k := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ k + k + 1)]; congr 1; omega
        tropicalBs signed (k + k + 1) k s
          (colexEquiv (k + k + 1) (k + 1) (Fin.cast hch.symm i))
          (colexEquiv (k + k + 1) k j)) := by
    ext i j
    simp only [tropicalQ]
    have hr := rFoldPower_one signed (k + k + 1) k s
    have hkk : k - k + 1 = 1 := by omega
    have hrf : ∀ (r0 : ℕ) (hr0 : r0 = 1) (L : SubFin (k + k + 1) (k + r0)) (I : SubFin (k + k + 1) k),
        rFoldPower signed (k + k + 1) s k r0 L I =
          tropicalBs signed (k + k + 1) k s ⟨L.1, by rw [L.2, hr0]⟩ I := by
      intro r0 hr0; subst hr0; intro L I; exact congrFun (congrFun hr L) I
    exact hrf (k - k + 1) hkk _ _
  rw [hQ]
  exact hM (k + k + 1) (2 * k + 1) h2k rfl

/-- Lexicographic and colexicographic determinants of `B_s(2k + 1, k)` agree identically. -/
theorem det_tropicalBs_lex_eq_colex {R : Type*} [CommRing R] (signed : Bool) (k : ℕ) (s : R) :
    (tropicalBsLex signed k s).det = (tropicalBsColex signed k s).det := by
  let N := 2 * k + 1
  let n := Nat.choose N k
  have hch : Nat.choose N (k + 1) = n := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ N)]; congr 1; omega
  let complE : SubFin N (k + 1) ≃ SubFin N k :=
    { toFun := fun S => ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
      invFun := fun T => ⟨T.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, T.2]; omega⟩
      left_inv := fun S => Subtype.ext (compl_compl S.1)
      right_inv := fun T => Subtype.ext (compl_compl T.1) }
  let eCol_R : Fin n ≃ SubFin N (k + 1) := (finCongr hch.symm).trans (colexEquiv N (k + 1))
  let eLex_R : Fin n ≃ SubFin N (k + 1) := (finCongr hch.symm).trans (lexEquiv N (k + 1))
  let eCol_C : Fin n ≃ SubFin N k := colexEquiv N k
  let eLex_C : Fin n ≃ SubFin N k := lexEquiv N k
  have hrev_col : ∀ i : Fin n, eCol_C (Fin.revPerm i) = complE (eCol_R i) := by
    have h2 : StrictAnti (fun i : Fin n => colexKey (complE (eCol_R i)).1) := fun i j hij => by
      have hlt : colexKey (eCol_R i).1 < colexKey (eCol_R j).1 :=
        colexEquiv_strictMono N (k + 1) (show finCongr hch.symm i < finCongr hch.symm j from hij)
      have hc1 := colexKey_compl (eCol_R i).1
      have hc2 := colexKey_compl (eCol_R j).1
      change colexKey (eCol_R j).1ᶜ < colexKey (eCol_R i).1ᶜ
      omega
    have hrev1 : StrictMono (fun t : Fin n => colexKey (eCol_C t).1) := colexEquiv_strictMono N k
    have hrev2 : StrictMono (fun t : Fin n => colexKey (complE (eCol_R (Fin.revPerm t))).1) :=
      fun a b hab => h2 (Fin.rev_lt_rev.mpr hab)
    have hS : (Finset.univ.image fun t : Fin n => colexKey (eCol_C t).1).card = n := by
      rw [Finset.card_image_of_injective _ hrev1.injective, Finset.card_univ, Fintype.card_fin]
    have he1 := Finset.orderEmbOfFin_unique hS
      (fun t => Finset.mem_image_of_mem (fun s : Fin n => colexKey (eCol_C s).1) (Finset.mem_univ t)) hrev1
    have he2 := Finset.orderEmbOfFin_unique hS (fun t =>
      Finset.mem_image.mpr ⟨eCol_C.symm (complE (eCol_R (Fin.revPerm t))), Finset.mem_univ _, by simp⟩) hrev2
    intro i
    have hkey := congrFun (he1.trans he2.symm) (Fin.revPerm i)
    simp only [Fin.revPerm_apply, Fin.rev_rev] at hkey
    exact Subtype.ext (colexKey_injective hkey)
  have hrev_lex : ∀ i : Fin n, eLex_C (Fin.revPerm i) = complE (eLex_R i) := by
    have hrev1 : StrictMono (fun t : Fin n => lexKey (eLex_C (Fin.revPerm t)).1) := fun a b hab =>
      lexEquiv_strictAnti N k (Fin.rev_lt_rev.mpr hab)
    have hrev2 : StrictMono (fun t : Fin n => lexKey (complE (eLex_R t)).1) := fun a b hab => by
      have hlt : lexKey (eLex_R b).1 < lexKey (eLex_R a).1 :=
        lexEquiv_strictAnti N (k + 1) (show finCongr hch.symm a < finCongr hch.symm b from hab)
      have hc1 := lexKey_compl (eLex_R a).1
      have hc2 := lexKey_compl (eLex_R b).1
      change lexKey (eLex_R a).1ᶜ < lexKey (eLex_R b).1ᶜ
      omega
    have hS : (Finset.univ.image fun t : Fin n => lexKey (eLex_C (Fin.revPerm t)).1).card = n := by
      rw [Finset.card_image_of_injective _ hrev1.injective, Finset.card_univ, Fintype.card_fin]
    have he1 := Finset.orderEmbOfFin_unique hS
      (fun t => Finset.mem_image_of_mem (fun s : Fin n => lexKey (eLex_C (Fin.revPerm s)).1) (Finset.mem_univ t)) hrev1
    have he2 := Finset.orderEmbOfFin_unique hS (fun t =>
      Finset.mem_image.mpr ⟨Fin.revPerm.symm (eLex_C.symm (complE (eLex_R t))), Finset.mem_univ _, by simp⟩) hrev2
    intro i
    have hkey := congrFun (he1.trans he2.symm) i
    exact Subtype.ext (lexKey_injective hkey)
  let σR : Equiv.Perm (Fin n) := eLex_R.trans eCol_R.symm
  let σC : Equiv.Perm (Fin n) := eLex_C.trans eCol_C.symm
  have hconj : σC = (Fin.revPerm.trans σR).trans Fin.revPerm := by
    refine Equiv.ext fun i => eCol_C.injective ?_
    have h1 := hrev_col (σR (Fin.revPerm i))
    have h2 := hrev_lex (Fin.revPerm i)
    simp only [Equiv.trans_apply, σC, σR, Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.rev_rev] at h1 h2 ⊢
    rw [h1]
    exact h2
  have hmat : tropicalBsLex signed k s = ((tropicalBsColex signed k s).submatrix σR id).submatrix id σC := by
    ext i j
    simp only [tropicalBsLex, tropicalBsColex, Matrix.submatrix_apply, id_eq, σR, σC, Equiv.trans_apply]
    change tropicalBs signed N k s (eLex_R i) (eLex_C j) =
      tropicalBs signed N k s (eCol_R (eCol_R.symm (eLex_R i))) (eCol_C (eCol_C.symm (eLex_C j)))
    rw [eCol_R.apply_symm_apply, eCol_C.apply_symm_apply]
  have hsign_conj : Equiv.Perm.sign σC =
      Equiv.Perm.sign (Fin.revPerm (n := n)) * Equiv.Perm.sign σR * Equiv.Perm.sign (Fin.revPerm (n := n)) := by
    have hm : σC = Fin.revPerm (n := n) * (σR * Fin.revPerm (n := n)) := by
      rw [hconj]; rfl
    rw [hm, map_mul, map_mul, mul_assoc]
  rw [hmat, Matrix.det_permute', Matrix.det_permute, hsign_conj]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  have hsign_sq : ∀ u : ℤˣ, ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := fun u => by
    have hu : ((u : ℤ) : R) = 1 ∨ ((u : ℤ) : R) = -1 :=
      (Int.units_eq_one_or u).imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    rcases hu with h | h <;> rw [h] <;> ring
  have h1 := hsign_sq (Equiv.Perm.sign (Fin.revPerm (n := n)))
  have h2 := hsign_sq (Equiv.Perm.sign σR)
  calc (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) * ((Equiv.Perm.sign σR : ℤ) : R) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R)) *
        (((Equiv.Perm.sign σR : ℤ) : R) * (tropicalBsColex signed k s).det)
      = (((Equiv.Perm.sign σR : ℤ) : R) * ((Equiv.Perm.sign σR : ℤ) : R)) *
        (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) * ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R)) *
        (tropicalBsColex signed k s).det := by ring
    _ = (tropicalBsColex signed k s).det := by rw [h2, h1, one_mul, one_mul]

/-- The scalar factor `c(b, a)` in `ℤ[X]` for the Catalan-triangle Schur reduction of `Q(b, a)`. -/
def tropicalFactorPoly (signed : Bool) (b a : ℕ) : ℤ[X] :=
  if signed then
    (-1 : ℤ[X]) ^ a *
      (if (b - a) % 2 = 0 then
        Polynomial.X + Polynomial.C (((a + b) / 2 : ℕ) : ℤ)
      else
        Polynomial.C (((b - a + 1) / 2 : ℕ) : ℤ))
  else
    Polynomial.C ((b - a + 1 : ℕ) : ℤ) * Polynomial.X +
      Polynomial.C ((((b - a + 1) * (a + b)) / 2 : ℕ) : ℤ)

lemma tropicalFactorPoly_ne_zero (signed : Bool) {b a : ℕ} (h : a ≤ b) :
    tropicalFactorPoly signed b a ≠ 0 := by
  unfold tropicalFactorPoly
  split_ifs with hs hpar
  · apply mul_ne_zero (pow_ne_zero a (by norm_num))
    intro h0
    have := congrArg (fun P : ℤ[X] => P.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C,
      Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, add_zero] at this
  · apply mul_ne_zero (pow_ne_zero a (by norm_num))
    rw [Polynomial.C_ne_zero]
    have hpos : 0 < (b - a + 1) / 2 := by omega
    exact_mod_cast hpos.ne'
  · intro h0
    have := congrArg (fun P : ℤ[X] => P.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C, Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, add_zero] at this
    have h0' : b - a + 1 = 0 := by exact_mod_cast this
    omega

/-- Helper: `finSumFinEquiv` composed with `Equiv.sumComm` has permutation sign `(-1)^(p * q)`. -/
private lemma det_fromBlocks_anti_upper {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) R) (C : Matrix (Fin q) (Fin q) R) (D : Matrix (Fin q) (Fin p) R) :
    ((Matrix.fromBlocks (0 : Matrix (Fin p) (Fin q) R) A C D).reindex
      (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q))
      ((finSumFinEquiv : Fin q ⊕ Fin p ≃ Fin (q + p)).trans (finCongr (add_comm q p)))).det =
      (-1 : R) ^ (p * q) * C.det * A.det := by
  let eR : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let eC : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (add_comm q p))
  let σ : Equiv.Perm (Fin (p + q)) :=
    eR.symm.trans ((Equiv.sumComm (Fin p) (Fin q)).trans eC)
  -- `M.reindex eR eC = (fromBlocks C D 0 A).reindex eC eC` composed with row permutation `σ`!
  have hsub : (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin q) R) A C D).reindex eR eC =
      ((Matrix.fromBlocks C D (0 : Matrix (Fin p) (Fin q) R) A).reindex eC eC).submatrix σ id := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, σ, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    cases h1 : eR.symm i <;> cases h2 : eC.symm j <;> simp
  rw [hsub, Matrix.det_permute, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  -- Compute `Equiv.Perm.sign σ = (-1)^(p * q)` by induction on `p` (each `Fin p` element crosses `q` elements).
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ (p * q) := by
    -- Compute `Equiv.Perm.sign σ` as parity of inversions `{(i, j) : i < j ∧ σ j < σ i}` = `p * q`.
    have hσ_val : ∀ i : Fin (p + q), (σ i).1 = if i.1 < p then i.1 + q else i.1 - p := by
      intro i
      simp only [σ, Equiv.trans_apply, eR, eC]
      cases h : finSumFinEquiv.symm i with
      | inl a =>
        have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← h]; simp
        have hival : i.1 = a.1 := by rw [hi]; simp
        simp [hival, a.2]
      | inr b =>
        have hi : i = finSumFinEquiv (Sum.inr b) := by rw [← h]; simp
        have hival : i.1 = p + b.1 := by rw [hi]; simp
        simp [hival]
    have hsign_int : ∀ (a b : ℕ),
        let τ : Equiv.Perm (Fin (a + b)) :=
          finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans (finSumFinEquiv.trans (finCongr (add_comm b a))))
        (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ (a * b) := by
      intro a b
      induction a with
      | zero =>
        intro τ
        have h1 : τ = 1 := by
          ext i
          simp only [τ, Equiv.trans_apply, Equiv.Perm.coe_one, id_eq]
          cases h : finSumFinEquiv.symm i with
          | inl x => exact Fin.elim0 x
          | inr y =>
            have hi : i = finSumFinEquiv (Sum.inr y) := by rw [← h]; simp
            rw [hi]; simp only [Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr, finCongr_apply, Fin.val_cast]
            rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]; simp
        rw [h1, map_one]; simp
      | succ a ih =>
        intro τ
        let τ' : Equiv.Perm (Fin (a + b)) :=
          finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans (finSumFinEquiv.trans (finCongr (add_comm b a))))
        have hstep : ∀ (n : ℕ) (k : Fin (n + 1)),
            ∃ κ : Equiv.Perm (Fin (n + 1)),
              (Equiv.Perm.sign κ : ℤ) = (-1 : ℤ) ^ (n - k.1) ∧
              ∀ i : Fin (n + 1), (κ i).1 =
                if i.1 < k.1 then i.1 else if i.1 = k.1 then n else i.1 - 1 := by
          intro n k
          have haux : ∀ d (k : Fin (n + 1)), n - k.1 = d →
              ∃ κ : Equiv.Perm (Fin (n + 1)),
                (Equiv.Perm.sign κ : ℤ) = (-1 : ℤ) ^ d ∧
                ∀ i : Fin (n + 1), (κ i).1 =
                  if i.1 < k.1 then i.1 else if i.1 = k.1 then n else i.1 - 1 := by
            intro d
            induction d with
            | zero =>
              intro k hk
              refine ⟨1, by simp, fun i => ?_⟩
              have hkn : k.1 = n := by omega
              simp only [Equiv.Perm.coe_one, id_eq, hkn]
              have hi := i.2; split_ifs <;> omega
            | succ d ihd =>
              intro k hk
              have hk1 : k.1 + 1 < n + 1 := by omega
              obtain ⟨κ', hsign', hval'⟩ := ihd ⟨k.1 + 1, hk1⟩ (by simp only [Fin.val_mk]; omega)
              let sw := Equiv.swap k ⟨k.1 + 1, hk1⟩
              refine ⟨κ' * sw, ?_, fun i => ?_⟩
              · rw [map_mul, Units.val_mul, hsign', Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; simp at this)]
                simp [pow_succ]
              · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
                by_cases hlt : i.1 < k.1
                · have hne1 : i ≠ k := fun h => by subst h; omega
                  have hne2 : i ≠ ⟨k.1 + 1, hk1⟩ := fun h => by rw [h] at hlt; simp at hlt
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hval' i]
                  simp [hlt, show i.1 < k.1 + 1 by omega]
                · by_cases heq : i.1 = k.1
                  · have hik : i = k := Fin.ext heq
                    rw [hik, Equiv.swap_apply_left, hval' ⟨k.1 + 1, hk1⟩]
                    simp [heq]
                  · by_cases heq1 : i.1 = k.1 + 1
                    · have hik1 : i = ⟨k.1 + 1, hk1⟩ := Fin.ext heq1
                      rw [hik1, Equiv.swap_apply_right, hval' k]
                      simp [heq1, show k.1 < k.1 + 1 by omega]
                    · have hne1 : i ≠ k := fun h => heq (congrArg Fin.val h)
                      have hne2 : i ≠ ⟨k.1 + 1, hk1⟩ := fun h => heq1 (congrArg Fin.val h)
                      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hval' i]
                      simp [hlt, heq, show ¬ (i.1 < k.1 + 1) by omega, show i.1 ≠ k.1 + 1 by omega]
          exact haux (n - k.1) k rfl
        have hsum_eq : a + 1 + b = (a + b) + 1 := by omega
        let eN : Fin (a + 1 + b) ≃ Fin ((a + b) + 1) := finCongr hsum_eq
        obtain ⟨κ0, hκ_sign, hκ_val⟩ := hstep (a + b) ⟨a, by omega⟩
        let κ : Equiv.Perm (Fin (a + 1 + b)) := eN.trans (κ0.trans eN.symm)
        let π0' : Equiv.Perm (Fin ((a + b) + 1)) :=
          { toFun := fun i => if h : i.1 < a + b then (τ' ⟨i.1, h⟩).castSucc else Fin.last (a + b)
            invFun := fun i => if h : i.1 < a + b then (τ'.symm ⟨i.1, h⟩).castSucc else Fin.last (a + b)
            left_inv := fun i => by
              by_cases h : i.1 < a + b
              · simp [h]
              · have hi : i = Fin.last (a + b) := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
                simp [hi]
            right_inv := fun i => by
              by_cases h : i.1 < a + b
              · simp [h]
              · have hi : i = Fin.last (a + b) := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
                simp [hi] }
        have hπ_sign : (Equiv.Perm.sign π0' : ℤ) = (Equiv.Perm.sign τ' : ℤ) := by
          let emb : Fin (a + b) ↪ Fin ((a + b) + 1) := Fin.castSuccEmb
          have heq_ext : π0' = τ'.extendDomain (Equiv.ofInjective emb emb.injective) := by
            ext x
            by_cases h : x.1 < a + b
            · have hx_eq : x = (Equiv.ofInjective emb emb.injective ⟨x.1, h⟩).1 := rfl
              simp only [π0', Equiv.coe_fn_mk, h, ↓reduceDIte]
              conv_rhs => rw [hx_eq]
              rw [Equiv.Perm.extendDomain_apply_image]
              rfl
            · have hx : x ∉ Set.range emb := by rintro ⟨y, rfl⟩; exact h y.2
              have hxlast : x = Fin.last (a + b) := Fin.ext (by simp only [Fin.val_last]; have := x.2; omega)
              rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
              simp [π0', h, hxlast]
          rw [heq_ext, Equiv.Perm.sign_extendDomain]
        have hsign_fin : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (ρ : Equiv.Perm (Fin n2)),
            Equiv.Perm.sign ((finCongr hn).trans (ρ.trans (finCongr hn).symm)) = Equiv.Perm.sign ρ := by
          intro n1 n2 hn ρ; subst hn; simp
        let π : Equiv.Perm (Fin (a + 1 + b)) := eN.trans (π0'.trans eN.symm)
        have hτ_eq : τ = π * κ := by
          ext i
          have hτ_v : (τ i).1 = if i.1 < a + 1 then i.1 + b else i.1 - (a + 1) := by
            simp only [τ, Equiv.trans_apply]
            cases h : finSumFinEquiv.symm i with
            | inl x =>
              have hi : i = finSumFinEquiv (Sum.inl x) := by rw [← h]; simp
              have hv : i.1 = x.1 := by rw [hi]; simp
              simp [hv, x.2]
            | inr y =>
              have hi : i = finSumFinEquiv (Sum.inr y) := by rw [← h]; simp
              have hv : i.1 = (a + 1) + y.1 := by rw [hi]; simp
              simp [hv, show ¬ (a + 1 + y.1 < a + 1) by omega]
          have hτ'_v : ∀ j : Fin (a + b), (τ' j).1 = if j.1 < a then j.1 + b else j.1 - a := by
            intro j
            simp only [τ', Equiv.trans_apply]
            cases h : finSumFinEquiv.symm j with
            | inl x =>
              have hj : j = finSumFinEquiv (Sum.inl x) := by rw [← h]; simp
              have hv : j.1 = x.1 := by rw [hj]; simp
              simp [hv, x.2]
            | inr y =>
              have hj : j = finSumFinEquiv (Sum.inr y) := by rw [← h]; simp
              have hv : j.1 = a + y.1 := by rw [hj]; simp
              simp [hv]
          rw [hτ_v]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, π, κ, Equiv.trans_apply, Equiv.apply_symm_apply]
          simp only [eN, finCongr_symm, finCongr_apply, Fin.val_cast]
          have hkv := hκ_val (Fin.cast hsum_eq i)
          simp only [Fin.val_cast] at hkv
          by_cases hlt : i.1 < a
          · have hlt2 : (κ0 (Fin.cast hsum_eq i)).1 < a + b := by rw [hkv, if_pos hlt]; omega
            simp only [π0', Equiv.coe_fn_mk, hkv, if_pos hlt, show i.1 < a + 1 by omega, ↓reduceIte]
            rw [dif_pos (by omega : i.1 < a + b)]
            simp only [Fin.val_castSucc, hτ'_v, Fin.val_mk, if_pos hlt]
          · by_cases heq : i.1 = a
            · have hge : ¬ (κ0 (Fin.cast hsum_eq i)).1 < a + b := by rw [hkv, if_neg hlt, if_pos heq]; omega
              simp only [π0', Equiv.coe_fn_mk, hge, ↓reduceDIte, Fin.val_last, heq,
                show a < a + 1 by omega, ↓reduceIte]
            · have hlt2 : (κ0 (Fin.cast hsum_eq i)).1 < a + b := by
                rw [hkv, if_neg hlt, if_neg heq]; have := i.2; omega
              simp only [π0', Equiv.coe_fn_mk, hkv, if_neg hlt, if_neg heq,
                show ¬ (i.1 < a + 1) by omega, ↓reduceIte]
              rw [dif_pos (by omega : i.1 - 1 < a + b)]
              simp only [Fin.val_castSucc, hτ'_v, Fin.val_mk, show ¬ (i.1 - 1 < a) by omega, ↓reduceIte]
              omega
        rw [hτ_eq, map_mul, Units.val_mul]
        have h1 : (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (a * b) := by
          rw [hsign_fin hsum_eq π0', hπ_sign, ih]
        have h2 : (Equiv.Perm.sign κ : ℤ) = (-1 : ℤ) ^ b := by
          rw [hsign_fin hsum_eq κ0, hκ_sign, show a + b - a = b by omega]
        rw [h1, h2, ← pow_add, show a * b + b = (a + 1) * b by ring]
    have h : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (p * q) := hsign_int p q
    rw [h]; push_cast; rfl
  rw [hsign]; ring

/-- Block-split decomposition of `colexEquiv (M + 1) k` into `Fin (choose M k) ⊕ Fin (choose M (k - 1))`. -/
private lemma colexEquiv_succ_split (M k : ℕ) (hk : 1 ≤ k) :
    let hch : Nat.choose M k + Nat.choose M (k - 1) = Nat.choose (M + 1) k := by
      cases k with | zero => omega | succ k' => simp [Nat.choose_succ_succ, add_comm]
    ∀ x : Fin (Nat.choose M k) ⊕ Fin (Nat.choose M (k - 1)),
      let S := colexEquiv (M + 1) k (Fin.cast hch (finSumFinEquiv x))
      match x with
      | Sum.inl i => S.1 = (colexEquiv M k i).1.map Fin.castSuccEmb
      | Sum.inr j => S.1 = insert (Fin.last M) ((colexEquiv M (k - 1) j).1.map Fin.castSuccEmb) := by
  intro hch
  -- Define the explicit bijection `f : Fin (choose M k) ⊕ Fin (choose M (k - 1)) → SubFin (M + 1) k`
  -- and prove `colexKey ∘ f` is strictly monotone in `finSumFinEquiv` order!
  let f : Fin (Nat.choose M k) ⊕ Fin (Nat.choose M (k - 1)) → SubFin (M + 1) k := fun x =>
    match x with
    | Sum.inl i => ⟨(colexEquiv M k i).1.map Fin.castSuccEmb, by rw [Finset.card_map, (colexEquiv M k i).2]⟩
    | Sum.inr j =>
      ⟨insert (Fin.last M) ((colexEquiv M (k - 1) j).1.map Fin.castSuccEmb), by
        rw [Finset.card_insert_of_notMem, Finset.card_map, (colexEquiv M (k - 1) j).2]; omega
        simp⟩
  have hkey_f : ∀ x, colexKey (f x).1 = match x with
      | Sum.inl i => colexKey (colexEquiv M k i).1
      | Sum.inr j => 2 ^ M + colexKey (colexEquiv M (k - 1) j).1 := by
    intro x
    cases x with
    | inl i => simp [f, colexKey, Finset.sum_map]
    | inr j =>
      simp only [f, colexKey]
      rw [Finset.sum_insert (by simp), Finset.sum_map]
      simp
  have hmono : StrictMono (fun t : Fin (Nat.choose (M + 1) k) =>
      colexKey (f (finSumFinEquiv.symm (Fin.cast hch.symm t))).1) := by
    intro t₁ t₂ ht
    dsimp only
    cases hx1 : finSumFinEquiv.symm (Fin.cast hch.symm t₁) with
    | inl i₁ =>
      cases hx2 : finSumFinEquiv.symm (Fin.cast hch.symm t₂) with
      | inl i₂ =>
        rw [hkey_f (Sum.inl i₁), hkey_f (Sum.inl i₂)]
        have hlt : i₁ < i₂ := by
          have ht1 : t₁.1 = i₁.1 := by
            have := congrArg (fun z => (finSumFinEquiv z).1) hx1; simp at this; omega
          have ht2 : t₂.1 = i₂.1 := by
            have := congrArg (fun z => (finSumFinEquiv z).1) hx2; simp at this; omega
          exact Fin.lt_def.mpr (by omega)
        exact colexEquiv_strictMono M k hlt
      | inr j₂ =>
        rw [hkey_f (Sum.inl i₁), hkey_f (Sum.inr j₂)]
        have hlt1 : colexKey (colexEquiv M k i₁).1 < 2 ^ M :=
          colexKey_lt_two_pow _ M fun x _ => x.2
        dsimp only
        omega
    | inr j₁ =>
      cases hx2 : finSumFinEquiv.symm (Fin.cast hch.symm t₂) with
      | inl i₂ =>
        exfalso
        have ht1 : t₁.1 = Nat.choose M k + j₁.1 := by
          have := congrArg (fun z => (finSumFinEquiv z).1) hx1; simp at this; omega
        have ht2 : t₂.1 = i₂.1 := by
          have := congrArg (fun z => (finSumFinEquiv z).1) hx2; simp at this; omega
        have := i₂.2; have : t₁.1 < t₂.1 := ht; omega
      | inr j₂ =>
        rw [hkey_f (Sum.inr j₁), hkey_f (Sum.inr j₂)]
        have hlt : j₁ < j₂ := by
          have ht1 : t₁.1 = Nat.choose M k + j₁.1 := by
            have := congrArg (fun z => (finSumFinEquiv z).1) hx1; simp at this; omega
          have ht2 : t₂.1 = Nat.choose M k + j₂.1 := by
            have := congrArg (fun z => (finSumFinEquiv z).1) hx2; simp at this; omega
          exact Fin.lt_def.mpr (by omega)
        have hst := colexEquiv_strictMono M (k - 1) hlt
        dsimp only at hst ⊢
        omega
  -- Compare `colexKey ∘ colexEquiv (M + 1) k` with `colexKey ∘ f ∘ ...`: same finite image, both strictly monotone!
  have hS : (Finset.univ.image fun t : Fin (Nat.choose (M + 1) k) => colexKey (colexEquiv (M + 1) k t).1).card =
      Nat.choose (M + 1) k := by
    rw [Finset.card_image_of_injective _ (colexEquiv_strictMono (M + 1) k).injective,
      Finset.card_univ, Fintype.card_fin]
  have he1 := Finset.orderEmbOfFin_unique hS
    (fun t => Finset.mem_image_of_mem (fun s : Fin (Nat.choose (M + 1) k) => colexKey (colexEquiv (M + 1) k s).1) (Finset.mem_univ t))
    (colexEquiv_strictMono (M + 1) k)
  have he2 := Finset.orderEmbOfFin_unique hS (fun t =>
    Finset.mem_image.mpr ⟨(colexEquiv (M + 1) k).symm (f (finSumFinEquiv.symm (Fin.cast hch.symm t))),
      Finset.mem_univ _, by simp⟩) hmono
  intro x
  have hkey := congrFun (he1.trans he2.symm) (Fin.cast hch (finSumFinEquiv x))
  have hset := colexKey_injective hkey
  simp only [Fin.cast_trans, Fin.cast_eq_self, Equiv.symm_apply_apply] at hset
  cases x <;> simpa [f] using hset

private lemma missingBelow_map_castSucc {M : ℕ} (S : Finset (Fin M)) (x : Fin M) :
    missingBelow (S.map Fin.castSuccEmb) x.castSucc = missingBelow S x := by
  simp only [missingBelow]
  refine Finset.card_bij (fun (u : Fin (M + 1)) hu => (⟨u.1, by have := (Finset.mem_filter.mp hu).2.2; exact lt_trans this x.2⟩ : Fin M))
    ?_ (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ?_
  · intro u hu
    have ⟨_, huS, hlt⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => huS ?_, hlt⟩
    exact Finset.mem_map.mpr ⟨⟨u.1, lt_trans hlt x.2⟩, hmem, Fin.ext rfl⟩
  · intro v hv
    have ⟨_, hvS, hlt⟩ := Finset.mem_filter.mp hv
    refine ⟨v.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlt⟩, Fin.ext rfl⟩
    intro hmem; obtain ⟨w, hw, hweq⟩ := Finset.mem_map.mp hmem
    exact hvS (Fin.castSucc_injective M hweq ▸ hw)

private lemma missingBelow_insert_last_castSucc {M : ℕ} (S : Finset (Fin M)) (x : Fin M) :
    missingBelow (insert (Fin.last M) (S.map Fin.castSuccEmb)) x.castSucc = missingBelow S x := by
  rw [← missingBelow_map_castSucc S x]
  simp only [missingBelow]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  exact ⟨fun ⟨⟨_, h2⟩, hlt⟩ => ⟨h2, hlt⟩, fun ⟨h2, hlt⟩ => ⟨⟨fun heq => by rw [heq] at hlt; exact not_lt_of_ge (le_of_lt x.2) hlt, h2⟩, hlt⟩⟩

private lemma missingBelow_insert_last_card {M b : ℕ} (S : Finset (Fin M)) (hSc : S.card = b) (hbM : b ≤ M) :
    missingBelow (insert (Fin.last M) (S.map Fin.castSuccEmb)) (Fin.last M) = M - b := by
  have hfil : Finset.univ.filter (fun u : Fin (M + 1) => u ∉ insert (Fin.last M) (S.map Fin.castSuccEmb) ∧ u < Fin.last M) =
      Sᶜ.map Fin.castSuccEmb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
      Finset.mem_map, Finset.mem_compl]
    constructor
    · rintro ⟨⟨hne, hnot⟩, hlt⟩
      refine ⟨⟨u.1, hlt⟩, fun huS => hnot ⟨⟨u.1, hlt⟩, huS, Fin.ext rfl⟩, Fin.ext rfl⟩
    · rintro ⟨v, hvS, rfl⟩
      refine ⟨⟨Fin.castSucc_ne_last v, fun hmem => ?_⟩, v.is_lt⟩
      obtain ⟨w, hw, heq⟩ := hmem
      exact hvS (Fin.castSucc_injective M heq ▸ hw)
  rw [missingBelow, hfil, Finset.card_map, Finset.card_compl, Fintype.card_fin, hSc]

private lemma extSign_map_castSucc {M : ℕ} (D I : Finset (Fin M)) :
    extSign (R := ℤ[X]) (D.map Fin.castSuccEmb) (I.map Fin.castSuccEmb) = extSign D I := by
  simp only [extSign]; congr 1
  refine (Finset.card_bij (fun p _ => (Fin.castSuccEmb p.1, Fin.castSuccEmb p.2))
    (fun p hp => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      have ⟨hd, hi⟩ := Finset.mem_product.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ hd, Finset.mem_map_of_mem _ hi⟩, h2⟩)
    (fun _ _ _ _ h => Prod.ext (Fin.castSucc_injective M (Prod.mk.inj h).1) (Fin.castSucc_injective M (Prod.mk.inj h).2))
    (fun uv hp => by
      rcases uv with ⟨u, v⟩
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      have ⟨hu, hv⟩ := Finset.mem_product.mp h1
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨(d, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, hx⟩, h2⟩, rfl⟩)).symm

private lemma extSign_map_insert_last {M : ℕ} (D I : Finset (Fin M)) :
    extSign (R := ℤ[X]) (D.map Fin.castSuccEmb) (insert (Fin.last M) (I.map Fin.castSuccEmb)) = extSign D I := by
  rw [← extSign_map_castSucc D I]
  simp only [extSign]; congr 2; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨⟨⟨d, hd, rfl⟩, rfl | ⟨x, hx, rfl⟩⟩, hlt⟩
    · exfalso; exact not_lt_of_ge (le_of_lt d.is_lt) hlt
    · exact ⟨⟨⟨d, hd, rfl⟩, ⟨x, hx, rfl⟩⟩, hlt⟩
  · rintro ⟨⟨hd, hx⟩, hlt⟩
    exact ⟨⟨hd, Or.inr hx⟩, hlt⟩

private lemma extSign_insert_last_map {M : ℕ} (D I : Finset (Fin M)) :
    extSign (R := ℤ[X]) (insert (Fin.last M) (D.map Fin.castSuccEmb)) (I.map Fin.castSuccEmb) =
      (-1 : ℤ[X]) ^ I.card * extSign D I := by
  rw [← extSign_map_castSucc D I]
  simp only [extSign, ← pow_add]; congr 2
  have hun : ((insert (Fin.last M) (D.map Fin.castSuccEmb)) ×ˢ (I.map Fin.castSuccEmb)).filter (fun p => p.2 < p.1) =
      ((D.map Fin.castSuccEmb) ×ˢ (I.map Fin.castSuccEmb)).filter (fun p => p.2 < p.1) ∪
      (I.map Fin.castSuccEmb).image (fun v => (Fin.last M, v)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | hu, hv⟩, hlt⟩
      · exact Or.inr ⟨v, hv, rfl, rfl⟩
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨w, hw, rfl, rfl⟩)
      · exact ⟨⟨Or.inr hu, hv⟩, hlt⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
        exact ⟨⟨Or.inl rfl, hw⟩, x.is_lt⟩
  have hdisj : Disjoint (((D.map Fin.castSuccEmb) ×ˢ (I.map Fin.castSuccEmb)).filter fun p => p.2 < p.1)
      ((I.map Fin.castSuccEmb).image fun v => (Fin.last M, v)) :=
    Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => by
      obtain ⟨_, _, rfl, _⟩ := Finset.mem_image.mp h2
      have hu := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hu
      exact Fin.castSucc_ne_last d hd
  rw [hun, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_map, add_comm]

private lemma orderEmbOfFin_map_castSucc {M k : ℕ} (D : Finset (Fin M)) (hD : D.card = k) (j : Fin k) :
    (D.map Fin.castSuccEmb).orderEmbOfFin (by rw [Finset.card_map, hD]) j =
      (D.orderEmbOfFin hD j).castSucc := by
  have hsm : StrictMono (fun j : Fin k => (D.orderEmbOfFin hD j).castSucc) :=
    Fin.strictMono_castSucc.comp (D.orderEmbOfFin hD).strictMono
  have heq := Finset.orderEmbOfFin_unique (by rw [Finset.card_map, hD])
    (fun j => Finset.mem_map_of_mem Fin.castSuccEmb (Finset.orderEmbOfFin_mem D hD j)) hsm
  exact (congrFun heq j).symm

private lemma last_notMem_map_castSucc {M : ℕ} (D : Finset (Fin M)) :
    Fin.last M ∉ D.map Fin.castSuccEmb := by
  intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hm
  exact Fin.castSucc_ne_last x hx

private lemma orderEmbOfFin_insert_last_map {M k : ℕ} (D : Finset (Fin M)) (hD : D.card = k) (j : Fin (k + 1)) :
    (insert (Fin.last M) (D.map Fin.castSuccEmb)).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc D), Finset.card_map, hD]) j =
      if hj : j.1 < k then (D.orderEmbOfFin hD ⟨j.1, hj⟩).castSucc else Fin.last M := by
  let g : Fin (k + 1) → Fin (M + 1) := fun j =>
    if hj : j.1 < k then (D.orderEmbOfFin hD ⟨j.1, hj⟩).castSucc else Fin.last M
  have hsm : StrictMono g := by
    intro j₁ j₂ hlt
    by_cases h1 : j₁.1 < k
    · by_cases h2 : j₂.1 < k
      · simp only [g, h1, h2, ↓reduceDIte]
        exact Fin.strictMono_castSucc ((D.orderEmbOfFin hD).strictMono (Fin.lt_def.mpr hlt))
      · simp only [g, h1, h2, ↓reduceDIte]; exact (D.orderEmbOfFin hD ⟨j₁.1, h1⟩).is_lt
    · exfalso; have := j₂.2; omega
  have heq := Finset.orderEmbOfFin_unique
    (by rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc D), Finset.card_map, hD])
    (fun j => by
      by_cases hj : j.1 < k
      · simp only [g, hj, ↓reduceDIte]
        exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem Fin.castSuccEmb (Finset.orderEmbOfFin_mem D hD _))
      · simp only [g, hj, ↓reduceDIte]; exact Finset.mem_insert_self _ _) hsm
  exact (congrFun heq j).symm

private lemma tropicalQ_block11_entry (signed : Bool) (M a r : ℕ)
    (L_N : SubFin (M + 1) (a + r)) (I_N : SubFin (M + 1) a)
    (L0 : SubFin M (a + r)) (I0 : SubFin M a)
    (hLset : L_N.1 = L0.1.map Fin.castSuccEmb)
    (hIset : I_N.1 = I0.1.map Fin.castSuccEmb) :
    rFoldPower signed (M + 1) (Polynomial.X : ℤ[X]) a r L_N I_N =
      rFoldPower signed M (Polynomial.X : ℤ[X]) a r L0 I0 := by
  have hsub_iff : I_N.1 ⊆ L_N.1 ↔ I0.1 ⊆ L0.1 := by
    rw [hLset, hIset]
    exact ⟨fun h x hx => by
        obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ hx))
        exact Fin.castSucc_injective M heq ▸ hy,
      fun h => Finset.map_subset_map.mpr h⟩
  by_cases hsub : I0.1 ⊆ L0.1
  · have hsub' : I_N.1 ⊆ L_N.1 := hsub_iff.mpr hsub
    have hsdiff : L_N.1 \ I_N.1 = (L0.1 \ I0.1).map Fin.castSuccEmb := by
      rw [hLset, hIset]; ext u; simp only [Finset.mem_sdiff, Finset.mem_map]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
        exact ⟨x, ⟨hx, fun hxI => hnot ⟨x, hxI, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxI⟩, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, fun ⟨y, hyI, heq⟩ => hxI (Fin.castSucc_injective M heq ▸ hyI)⟩
    have hDc : (L0.1 \ I0.1).card = r := by rw [Finset.card_sdiff_of_subset hsub, L0.2, I0.2]; omega
    have hcard_map : ((L0.1 \ I0.1).map Fin.castSuccEmb).card = r := by rw [Finset.card_map, hDc]
    cases signed with
    | false =>
      rw [tropical_rFoldPower_signless _ _ _ hsub', tropical_rFoldPower_signless _ _ _ hsub]
      refine Finset.prod_congr rfl fun t _ => ?_
      have h1 : ∀ (S₁ S₂ : Finset (Fin (M + 1))) (h : S₁ = S₂) (h1' : S₁.card = r) (h2' : S₂.card = r),
          S₁.orderEmbOfFin h1' t = S₂.orderEmbOfFin h2' t := by intro S₁ S₂ h; subst h; intro _ _; rfl
      rw [h1 _ _ hsdiff _ hcard_map, orderEmbOfFin_map_castSucc (L0.1 \ I0.1) hDc, hLset, missingBelow_map_castSucc]
    | true =>
      rw [tropical_rFoldPower_signed _ _ _ hsub', tropical_rFoldPower_signed _ _ _ hsub]
      congr 1
      · congr 1; rw [hsdiff, hIset, extSign_map_castSucc]
      · refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : ∀ (S₁ S₂ : Finset (Fin (M + 1))) (h : S₁ = S₂) (h1' : S₁.card = r) (h2' : S₂.card = r),
            S₁.orderEmbOfFin h1' ⟨2 * t.1, by omega⟩ = S₂.orderEmbOfFin h2' ⟨2 * t.1, by omega⟩ := by
          intro S₁ S₂ h; subst h; intro _ _; rfl
        have hord : ∀ (hc1 : (L_N.1 \ I_N.1).card = r) (hc2 : (L0.1 \ I0.1).card = r),
            ((L_N.1 \ I_N.1).orderEmbOfFin hc1) ⟨2 * t.1, by omega⟩ =
            (((L0.1 \ I0.1).orderEmbOfFin hc2) ⟨2 * t.1, by omega⟩).castSucc := fun hc1 hc2 => by
          rw [h1 _ _ hsdiff hc1 hcard_map, orderEmbOfFin_map_castSucc (L0.1 \ I0.1) hc2]
        rw [hord _ hDc]
        have hm : missingBelow L_N.1 (((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩).castSucc) =
            missingBelow L0.1 ((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩) := by
          rw [hLset, missingBelow_map_castSucc]
        rw [hm]
  · rw [rFoldPower_eq_zero_of_not_subset _ _ _ _ (mt hsub_iff.mp hsub),
        rFoldPower_eq_zero_of_not_subset _ _ _ _ hsub]

private lemma tropicalQ_block21_signless (b a : ℕ) (h : a ≤ b)
    (L_N : SubFin (a + b + 1) (a + (b - a + 1))) (I_N : SubFin (a + b + 1) a)
    (L0 : SubFin (a + b) (a + (b - a))) (I0 : SubFin (a + b) a)
    (hLset : L_N.1 = insert (Fin.last (a + b)) (L0.1.map Fin.castSuccEmb))
    (hIset : I_N.1 = I0.1.map Fin.castSuccEmb)
    (hsub : I0.1 ⊆ L0.1) (hsub' : I_N.1 ⊆ L_N.1)
    (hsdiff : L_N.1 \ I_N.1 = insert (Fin.last (a + b)) ((L0.1 \ I0.1).map Fin.castSuccEmb)) :
    rFoldPower false (a + b + 1) (Polynomial.X : ℤ[X]) a (b - a + 1) L_N I_N =
      tropicalFactorPoly false b a * rFoldPower false (a + b) (Polynomial.X : ℤ[X]) a (b - a) L0 I0 := by
  have hL0c : L0.1.card = b := by rw [L0.2]; omega
  have hI0c : I0.1.card = a := I0.2
  have hDc : (L0.1 \ I0.1).card = b - a := by rw [Finset.card_sdiff_of_subset hsub, hL0c, hI0c]
  have hcard_ins : (insert (Fin.last (a + b)) ((L0.1 \ I0.1).map Fin.castSuccEmb)).card = b - a + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map, hDc]
  have hmiss_last : missingBelow L_N.1 (Fin.last (a + b)) = a := by
    rw [hLset, missingBelow_insert_last_card L0.1 hL0c (by omega)]; omega
  rw [tropical_rFoldPower_signless _ _ _ hsub', tropical_rFoldPower_signless _ _ _ hsub]
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · have h1 : ∀ (S₁ S₂ : Finset (Fin (a + b + 1))) (h : S₁ = S₂) (h1' : S₁.card = b - a + 1) (h2' : S₂.card = b - a + 1),
        S₁.orderEmbOfFin h1' (Fin.last (b - a)) = S₂.orderEmbOfFin h2' (Fin.last (b - a)) := by
      intro S₁ S₂ h; subst h; intro _ _; rfl
    rw [h1 _ _ hsdiff _ hcard_ins, orderEmbOfFin_insert_last_map (L0.1 \ I0.1) hDc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, hmiss_last, tropicalFactorPoly, Bool.false_eq_true, ↓reduceIte]
    have harith : (b - a + 1) * a + ((b - a) * (b - a + 1)) / 2 = ((b - a + 1) * (a + b)) / 2 := by
      have h2 : 2 ∣ (b - a) * (b - a + 1) := Nat.even_mul_succ_self (b - a) |>.two_dvd
      obtain ⟨w, hw⟩ := h2
      have h2' : (b - a + 1) * (a + b) = 2 * ((b - a + 1) * a + w) := by
        have hba : a + b = 2 * a + (b - a) := by omega
        rw [hba, mul_add]; linarith
      rw [hw, h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    have hC : Polynomial.C ((((b - a + 1) * (a + b)) / 2 : ℕ) : ℤ) =
        ((b - a + 1 : ℕ) : ℤ[X]) * (a : ℤ[X]) + ((((b - a) * (b - a + 1)) / 2 : ℕ) : ℤ[X]) := by
      rw [Polynomial.C_eq_natCast, ← harith, Nat.cast_add, Nat.cast_mul]
    rw [hC, Polynomial.C_eq_natCast]; ring
  · refine Finset.prod_congr rfl fun t _ => ?_
    have h1 : ∀ (S₁ S₂ : Finset (Fin (a + b + 1))) (h : S₁ = S₂) (h1' : S₁.card = b - a + 1) (h2' : S₂.card = b - a + 1),
        S₁.orderEmbOfFin h1' t.castSucc = S₂.orderEmbOfFin h2' t.castSucc := by
      intro S₁ S₂ h; subst h; intro _ _; rfl
    rw [h1 _ _ hsdiff _ hcard_ins, orderEmbOfFin_insert_last_map (L0.1 \ I0.1) hDc]
    simp only [Fin.val_castSucc, t.2, ↓reduceDIte, hLset, missingBelow_insert_last_castSucc]

private lemma tropicalQ_block21_signed (b a : ℕ) (h : a ≤ b)
    (L_N : SubFin (a + b + 1) (a + (b - a + 1))) (I_N : SubFin (a + b + 1) a)
    (L0 : SubFin (a + b) (a + (b - a))) (I0 : SubFin (a + b) a)
    (hLset : L_N.1 = insert (Fin.last (a + b)) (L0.1.map Fin.castSuccEmb))
    (hIset : I_N.1 = I0.1.map Fin.castSuccEmb)
    (hsub : I0.1 ⊆ L0.1) (hsub' : I_N.1 ⊆ L_N.1)
    (hsdiff : L_N.1 \ I_N.1 = insert (Fin.last (a + b)) ((L0.1 \ I0.1).map Fin.castSuccEmb)) :
    rFoldPower true (a + b + 1) (Polynomial.X : ℤ[X]) a (b - a + 1) L_N I_N =
      tropicalFactorPoly true b a * rFoldPower true (a + b) (Polynomial.X : ℤ[X]) a (b - a) L0 I0 := by
  have hL0c : L0.1.card = b := by rw [L0.2]; omega
  have hI0c : I0.1.card = a := I0.2
  have hDc : (L0.1 \ I0.1).card = b - a := by rw [Finset.card_sdiff_of_subset hsub, hL0c, hI0c]
  have hcard_ins : (insert (Fin.last (a + b)) ((L0.1 \ I0.1).map Fin.castSuccEmb)).card = b - a + 1 := by
    rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc _), Finset.card_map, hDc]
  have hsdiff_card : (L_N.1 \ I_N.1).card = b - a + 1 := by rw [hsdiff, hcard_ins]
  have hmiss_last : missingBelow L_N.1 (Fin.last (a + b)) = a := by
    rw [hLset, missingBelow_insert_last_card L0.1 hL0c (by omega)]; omega
  have hord_gen : ∀ (hc : (L_N.1 \ I_N.1).card = b - a + 1) (j : Fin (b - a + 1)),
      (L_N.1 \ I_N.1).orderEmbOfFin hc j =
        if hj : j.1 < b - a then ((L0.1 \ I0.1).orderEmbOfFin hDc ⟨j.1, hj⟩).castSucc else Fin.last (a + b) := by
    intro hc j
    have h1' : ∀ (S₁ S₂ : Finset (Fin (a + b + 1))) (heq : S₁ = S₂) (h1 : S₁.card = b - a + 1) (h2 : S₂.card = b - a + 1),
        S₁.orderEmbOfFin h1 j = S₂.orderEmbOfFin h2 j := by intro S₁ S₂ heq; subst heq; intro _ _; rfl
    rw [h1' _ _ hsdiff hc hcard_ins, orderEmbOfFin_insert_last_map (L0.1 \ I0.1) hDc]
  rw [tropical_rFoldPower_signed _ _ _ hsub', tropical_rFoldPower_signed _ _ _ hsub]
  have hext_eq : extSign (R := ℤ[X]) (L_N.1 \ I_N.1) I_N.1 = (-1 : ℤ[X]) ^ a * extSign (L0.1 \ I0.1) I0.1 := by
    rw [hsdiff, hIset, extSign_insert_last_map, hI0c]
  rw [hext_eq]
  simp only [tropicalFactorPoly, ↓reduceIte]
  rcases Nat.even_or_odd (b - a) with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hpar : (b - a) % 2 = 0 := by omega
    rw [if_pos hpar]
    have hfac_eq : ((b - a + 1) / 2).factorial = ((b - a) / 2).factorial := by congr 1; omega
    have hprod :
        ∏ t : Fin ((b - a + 1 + 1) / 2),
          (Polynomial.X + (missingBelow L_N.1
            ((L_N.1 \ I_N.1).orderEmbOfFin hsdiff_card ⟨2 * t.1, by omega⟩) : ℤ[X]) + (t.1 : ℤ[X])) =
        (Polynomial.X + (((a + b) / 2 : ℕ) : ℤ[X])) *
          ∏ t : Fin ((b - a + 1) / 2),
            (Polynomial.X + (missingBelow L0.1 ((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩) : ℤ[X]) + (t.1 : ℤ[X])) := by
      have hc : (Finset.univ : Finset (Fin ((b - a + 1 + 1) / 2))) =
          insert ⟨w, by omega⟩ (Finset.univ.filter fun t : Fin ((b - a + 1 + 1) / 2) => t.1 < w) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases htw : t.1 = w <;> [exact Or.inl (Fin.ext htw); exact Or.inr (by omega)]
      rw [hc, Finset.prod_insert (by simp)]
      congr 1
      · rw [hord_gen hsdiff_card]
        simp only [show ¬ (2 * w < b - a) by omega, ↓reduceDIte, hmiss_last]
        have hab2 : a + w = (a + b) / 2 := by omega
        rw [← hab2, Nat.cast_add]; ring
      · refine Finset.prod_bij (fun t ht => (⟨t.1, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin ((b - a + 1) / 2)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin ((b - a + 1) / 2) → ℕ) h))
          (fun t _ => ⟨⟨t.1, by omega⟩, by simp [show t.1 < w by omega], Fin.ext rfl⟩)
          (fun t ht => by
            have htw : t.1 < w := (Finset.mem_filter.mp ht).2
            rw [hord_gen hsdiff_card]
            simp only [show 2 * t.1 < b - a by omega, ↓reduceDIte, hLset, missingBelow_insert_last_castSucc])
    rw [hprod, hfac_eq, Polynomial.C_eq_natCast]; ring
  · have hpar : ¬ (b - a) % 2 = 0 := by omega
    rw [if_neg hpar]
    have hfac_eq : ((b - a + 1) / 2).factorial = ((b - a + 1) / 2) * ((b - a) / 2).factorial := by
      have h1 : (b - a + 1) / 2 = w + 1 := by omega
      have h2 : (b - a) / 2 = w := by omega
      rw [h1, h2, Nat.factorial_succ]
    have hprod :
        ∏ t : Fin ((b - a + 1 + 1) / 2),
          (Polynomial.X + (missingBelow L_N.1
            ((L_N.1 \ I_N.1).orderEmbOfFin hsdiff_card ⟨2 * t.1, by omega⟩) : ℤ[X]) + (t.1 : ℤ[X])) =
        ∏ t : Fin ((b - a + 1) / 2),
          (Polynomial.X + (missingBelow L0.1 ((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩) : ℤ[X]) + (t.1 : ℤ[X])) := by
      refine Finset.prod_bij (fun t _ => (⟨t.1, by omega⟩ : Fin ((b - a + 1) / 2))) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin ((b - a + 1) / 2) → ℕ) h))
        (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by
          rw [hord_gen hsdiff_card]
          simp only [show 2 * t.1 < b - a by omega, ↓reduceDIte, hLset, missingBelow_insert_last_castSucc])
    rw [hprod, hfac_eq, Nat.cast_mul, Polynomial.C_eq_natCast]; ring

private lemma tropicalQ_block21_entry (signed : Bool) (b a : ℕ) (h : a ≤ b)
    (L_N : SubFin (a + b + 1) (a + (b - a + 1))) (I_N : SubFin (a + b + 1) a)
    (L0 : SubFin (a + b) (a + (b - a))) (I0 : SubFin (a + b) a)
    (hLset : L_N.1 = insert (Fin.last (a + b)) (L0.1.map Fin.castSuccEmb))
    (hIset : I_N.1 = I0.1.map Fin.castSuccEmb) :
    rFoldPower signed (a + b + 1) (Polynomial.X : ℤ[X]) a (b - a + 1) L_N I_N =
      tropicalFactorPoly signed b a * rFoldPower signed (a + b) (Polynomial.X : ℤ[X]) a (b - a) L0 I0 := by
  have hsub_iff : I_N.1 ⊆ L_N.1 ↔ I0.1 ⊆ L0.1 := by
    rw [hLset, hIset]
    constructor
    · intro hs x hx
      rcases Finset.mem_insert.mp (hs (Finset.mem_map_of_mem _ hx)) with hlast | hmap
      · exact absurd hlast (Fin.castSucc_ne_last x)
      · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmap
        exact Fin.castSucc_injective (a + b) heq ▸ hy
    · intro hs u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hs hx))
  by_cases hsub : I0.1 ⊆ L0.1
  · have hsub' : I_N.1 ⊆ L_N.1 := hsub_iff.mpr hsub
    have hsdiff : L_N.1 \ I_N.1 = insert (Fin.last (a + b)) ((L0.1 \ I0.1).map Fin.castSuccEmb) := by
      rw [hLset, hIset]; ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro ⟨rfl | ⟨x, hx, rfl⟩, hnot⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, ⟨hx, fun hxI => hnot ⟨x, hxI, rfl⟩⟩, rfl⟩
      · rintro (rfl | ⟨x, ⟨hxL, hxI⟩, rfl⟩)
        · exact ⟨Or.inl rfl, fun ⟨y, _, hy⟩ => Fin.castSucc_ne_last y hy⟩
        · exact ⟨Or.inr ⟨x, hxL, rfl⟩, fun ⟨y, hyI, heq⟩ => hxI (Fin.castSucc_injective (a + b) heq ▸ hyI)⟩
    cases signed with
    | false => exact tropicalQ_block21_signless b a h L_N I_N L0 I0 hLset hIset hsub hsub' hsdiff
    | true => exact tropicalQ_block21_signed b a h L_N I_N L0 I0 hLset hIset hsub hsub' hsdiff
  · rw [rFoldPower_eq_zero_of_not_subset _ _ _ _ (mt hsub_iff.mp hsub),
        rFoldPower_eq_zero_of_not_subset _ _ _ _ hsub, mul_zero]

private lemma tropicalQ_block22_entry (signed : Bool) (M a r : ℕ) (ha1 : 1 ≤ a)
    (L_N : SubFin (M + 1) (a + r)) (I_N : SubFin (M + 1) a)
    (L0 : SubFin M ((a - 1) + r)) (I0 : SubFin M (a - 1))
    (hLset : L_N.1 = insert (Fin.last M) (L0.1.map Fin.castSuccEmb))
    (hIset : I_N.1 = insert (Fin.last M) (I0.1.map Fin.castSuccEmb)) :
    rFoldPower signed (M + 1) (Polynomial.X : ℤ[X]) a r L_N I_N =
      rFoldPower signed M (Polynomial.X : ℤ[X]) (a - 1) r L0 I0 := by
  have hsub_iff : I_N.1 ⊆ L_N.1 ↔ I0.1 ⊆ L0.1 := by
    rw [hLset, hIset]
    constructor
    · intro hs x hx
      rcases Finset.mem_insert.mp (hs (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))) with hlast | hmap
      · exact absurd hlast (Fin.castSucc_ne_last x)
      · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmap
        exact Fin.castSucc_injective M heq ▸ hy
    · intro hs u hu
      rcases Finset.mem_insert.mp hu with rfl | hmap
      · exact Finset.mem_insert_self _ _
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hmap
        exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hs hx))
  by_cases hsub : I0.1 ⊆ L0.1
  · have hsub' : I_N.1 ⊆ L_N.1 := hsub_iff.mpr hsub
    have hsdiff : L_N.1 \ I_N.1 = (L0.1 \ I0.1).map Fin.castSuccEmb := by
      rw [hLset, hIset]; ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map, not_or]
      constructor
      · rintro ⟨rfl | ⟨x, hx, rfl⟩, hne, hnot⟩
        · exact absurd rfl hne
        · exact ⟨x, ⟨hx, fun hxI => hnot ⟨x, hxI, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxI⟩, rfl⟩
        exact ⟨Or.inr ⟨x, hxL, rfl⟩, Fin.castSucc_ne_last x, fun ⟨y, hyI, heq⟩ => hxI (Fin.castSucc_injective M heq ▸ hyI)⟩
    have hDc : (L0.1 \ I0.1).card = r := by rw [Finset.card_sdiff_of_subset hsub, L0.2, I0.2]; omega
    have hcard_map : ((L0.1 \ I0.1).map Fin.castSuccEmb).card = r := by rw [Finset.card_map, hDc]
    cases signed with
    | false =>
      rw [tropical_rFoldPower_signless _ _ _ hsub', tropical_rFoldPower_signless _ _ _ hsub]
      refine Finset.prod_congr rfl fun t _ => ?_
      have h1' : ∀ (S₁ S₂ : Finset (Fin (M + 1))) (h : S₁ = S₂) (h1 : S₁.card = r) (h2 : S₂.card = r),
          S₁.orderEmbOfFin h1 t = S₂.orderEmbOfFin h2 t := by intro S₁ S₂ h; subst h; intro _ _; rfl
      rw [h1' _ _ hsdiff _ hcard_map, orderEmbOfFin_map_castSucc (L0.1 \ I0.1) hDc, hLset, missingBelow_insert_last_castSucc]
    | true =>
      rw [tropical_rFoldPower_signed _ _ _ hsub', tropical_rFoldPower_signed _ _ _ hsub]
      congr 1
      · congr 1; rw [hsdiff, hIset, extSign_map_insert_last]
      · refine Finset.prod_congr rfl fun t _ => ?_
        have h1' : ∀ (S₁ S₂ : Finset (Fin (M + 1))) (h : S₁ = S₂) (h1 : S₁.card = r) (h2 : S₂.card = r),
            S₁.orderEmbOfFin h1 ⟨2 * t.1, by omega⟩ = S₂.orderEmbOfFin h2 ⟨2 * t.1, by omega⟩ := by
          intro S₁ S₂ h; subst h; intro _ _; rfl
        have hord : ∀ (hc1 : (L_N.1 \ I_N.1).card = r) (hc2 : (L0.1 \ I0.1).card = r),
            ((L_N.1 \ I_N.1).orderEmbOfFin hc1) ⟨2 * t.1, by omega⟩ =
            (((L0.1 \ I0.1).orderEmbOfFin hc2) ⟨2 * t.1, by omega⟩).castSucc := fun hc1 hc2 => by
          rw [h1' _ _ hsdiff hc1 hcard_map, orderEmbOfFin_map_castSucc (L0.1 \ I0.1) hc2]
        rw [hord _ hDc]
        have hm : missingBelow L_N.1 (((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩).castSucc) =
            missingBelow L0.1 ((L0.1 \ I0.1).orderEmbOfFin hDc ⟨2 * t.1, by omega⟩) := by
          rw [hLset, missingBelow_insert_last_castSucc]
        rw [hm]
  · rw [rFoldPower_eq_zero_of_not_subset _ _ _ _ (mt hsub_iff.mp hsub),
        rFoldPower_eq_zero_of_not_subset _ _ _ _ hsub]

/-- Recurrence for `det Q(b, a)` in `ℤ[X]` (Catalan-triangle Schur reduction). -/
theorem det_tropicalQ_rec (signed : Bool) (b a : ℕ) (h : a ≤ b) :
    let p := if a = 0 then 0 else Nat.choose (a + b) (a - 1)
    let q := Nat.choose (a + b) a
    (tropicalQ signed b a h Polynomial.X).det =
      (-1 : ℤ[X]) ^ (p * (q + 1)) *
      (tropicalFactorPoly signed b a) ^ (ballotNum b a) *
      (if hba : a < b then (tropicalQ signed (b - 1) a (by omega) Polynomial.X).det else 1) *
      (if ha0 : 1 ≤ a then (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det else 1) := by
  intro p q
  let M := a + b
  let N := M + 1
  -- Case 1: `a = 0` (`1 × 1` matrix!).
  by_cases ha0 : a = 0
  · subst ha0
    simp only [p, q, Nat.zero_add, Nat.choose_zero_right, ↓reduceIte, zero_mul, pow_zero, one_mul,
      ballotNum_zero, pow_one, show ¬ (1 ≤ 0) by omega, mul_one]
    -- Compute `1 × 1` determinant directly via Lemma 3.8!
    rw [Matrix.det_fin_one]
    -- Wait: when `b = 0`, `Q(0, 0) = [X]`. When `b ≥ 1`, `Q(b, 0)` has single entry `P_X^{(b+1)}(b+1, b)_{univ, ∅}`
    -- = `tropicalFactorPoly signed b 0 * P_X^{(b)}(b, b-1)_{univ, ∅}`!
    have h0_entry : ∀ n : ℕ,
        (tropicalQ signed n 0 (Nat.zero_le n) Polynomial.X) ⟨0, by simp⟩ ⟨0, by simp⟩ =
          tropicalFactorPoly signed n 0 *
            (if h0 : 0 < n then (tropicalQ signed (n - 1) 0 (Nat.zero_le _) Polynomial.X) ⟨0, by simp⟩ ⟨0, by simp⟩ else 1) := by
      intro n
      have huniv : ∀ (m : ℕ) (i : Fin (Nat.choose m m)), (colexEquiv m m i).1 = Finset.univ := fun m i =>
        Finset.eq_univ_of_card _ (by rw [(colexEquiv m m i).2, Fintype.card_fin])
      have hemp : ∀ (m : ℕ) (i : Fin (Nat.choose m 0)), (colexEquiv m 0 i).1 = ∅ := fun m i =>
        Finset.card_eq_zero.mp (colexEquiv m 0 i).2
      have hmiss_univ : ∀ (m : ℕ) (x : Fin m), missingBelow (Finset.univ : Finset (Fin m)) x = 0 := by
        intro m x; simp [missingBelow]
      have hord_univ : ∀ (m : ℕ) (hcard : (Finset.univ : Finset (Fin m)).card = m) (j : Fin m),
          (Finset.univ : Finset (Fin m)).orderEmbOfFin hcard j = j := by
        intro m hcard
        have heq := Finset.orderEmbOfFin_unique hcard (fun j : Fin m => Finset.mem_univ j) strictMono_id
        intro j; exact (congrFun heq j).symm
      have hrf_sl : ∀ (m r : ℕ) (hrm : r = m) (L : SubFin m m) (I : SubFin m 0),
          rFoldPower false m Polynomial.X 0 r ⟨L.1, by rw [L.2]; omega⟩ I =
            ∏ j : Fin r, (((j.1 + 1 : ℕ) : ℤ[X]) * Polynomial.X + (((j.1 * (j.1 + 1)) / 2 : ℕ) : ℤ[X])) := by
        intro m r hrm; subst hrm; intro L I
        have hL : L.1 = Finset.univ := Finset.eq_univ_of_card L.1 (by rw [L.2, Fintype.card_fin])
        have hI : I.1 = ∅ := Finset.card_eq_zero.mp I.2
        have := tropical_rFoldPower_signless (R := ℤ[X]) Polynomial.X ⟨L.1, by rw [L.2, Nat.zero_add]⟩ I
          (by rw [hI]; exact Finset.empty_subset _)
        simpa [hL, hI, Finset.sdiff_empty, hmiss_univ] using this
      have hrf_sg : ∀ (m r : ℕ) (hrm : r = m) (L : SubFin m m) (I : SubFin m 0),
          rFoldPower true m Polynomial.X 0 r ⟨L.1, by rw [L.2]; omega⟩ I =
            ((r / 2).factorial : ℤ[X]) * ∏ j : Fin ((r + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) := by
        intro m r hrm; subst hrm; intro L I
        have hL : L.1 = Finset.univ := Finset.eq_univ_of_card L.1 (by rw [L.2, Fintype.card_fin])
        have hI : I.1 = ∅ := Finset.card_eq_zero.mp I.2
        have := tropical_rFoldPower_signed (R := ℤ[X]) Polynomial.X ⟨L.1, by rw [L.2, Nat.zero_add]⟩ I
          (by rw [hI]; exact Finset.empty_subset _)
        simpa [hL, hI, Finset.sdiff_empty, hmiss_univ, extSign] using this
      cases signed with
      | false =>
        simp only [tropicalQ, Nat.zero_add, Nat.sub_zero, tropicalFactorPoly, Bool.false_eq_true, ↓reduceIte]
        have hEq1 := hrf_sl (0 + n + 1) (n + 1) (by omega)
          ⟨(colexEquiv (0 + n + 1) (n + 1) (Fin.cast (by simp) (⟨0, by simp⟩ : Fin (Nat.choose (0 + n + 1) 0)))).1,
            by rw [(colexEquiv (0 + n + 1) (n + 1) _).2]; omega⟩
          (colexEquiv (0 + n + 1) 0 ⟨0, by simp⟩)
        rw [hEq1]
        cases n with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceDIte, mul_one]
          change ∏ j : Fin 1, (((j.1 + 1 : ℕ) : ℤ[X]) * Polynomial.X + (((j.1 * (j.1 + 1)) / 2 : ℕ) : ℤ[X])) = _
          simp [Fin.prod_univ_one]
        | succ n' =>
          simp only [Nat.succ_pos, ↓reduceDIte]
          have hEq2 := hrf_sl (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1) (by omega)
            ⟨(colexEquiv (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1)
                (Fin.cast (by simp) (⟨0, by simp⟩ : Fin (Nat.choose (0 + (n' + 1 - 1) + 1) 0)))).1,
              by rw [(colexEquiv (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1) _).2]; omega⟩
            (colexEquiv (0 + (n' + 1 - 1) + 1) 0 ⟨0, by simp⟩)
          rw [hEq2]
          change ∏ j : Fin (n' + 2), (((j.1 + 1 : ℕ) : ℤ[X]) * Polynomial.X + (((j.1 * (j.1 + 1)) / 2 : ℕ) : ℤ[X])) =
            (Polynomial.C ((n' + 1 + 1 : ℕ) : ℤ) * Polynomial.X + Polynomial.C (((n' + 1 + 1) * (n' + 1) / 2 : ℕ) : ℤ)) *
              ∏ j : Fin (n' + 1), (((j.1 + 1 : ℕ) : ℤ[X]) * Polynomial.X + (((j.1 * (j.1 + 1)) / 2 : ℕ) : ℤ[X]))
          rw [Fin.prod_univ_castSucc, mul_comm]
          congr 1
          simp only [Fin.val_last, Polynomial.C_eq_natCast]
          have htri : (n' + 1) * (n' + 1 + 1) / 2 = (n' + 1 + 1) * (n' + 1) / 2 := by rw [mul_comm]
          rw [htri]
      | true =>
        simp only [tropicalQ, Nat.zero_add, Nat.sub_zero, tropicalFactorPoly, ↓reduceIte, pow_zero, one_mul]
        have hEq1 := hrf_sg (0 + n + 1) (n + 1) (by omega)
          ⟨(colexEquiv (0 + n + 1) (n + 1) (Fin.cast (by simp) (⟨0, by simp⟩ : Fin (Nat.choose (0 + n + 1) 0)))).1,
            by rw [(colexEquiv (0 + n + 1) (n + 1) _).2]; omega⟩
          (colexEquiv (0 + n + 1) 0 ⟨0, by simp⟩)
        rw [hEq1]
        cases n with
        | zero =>
          simp only [lt_self_iff_false, ↓reduceDIte, mul_one, Nat.zero_mod, ↓reduceIte]
          change (((0 + 1) / 2).factorial : ℤ[X]) * (∏ j : Fin 1, (Polynomial.X + (j.1 : ℤ[X]))) = _
          simp [Fin.prod_univ_one]
        | succ n' =>
          simp only [Nat.succ_pos, ↓reduceDIte]
          have hEq2 := hrf_sg (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1) (by omega)
            ⟨(colexEquiv (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1)
                (Fin.cast (by simp) (⟨0, by simp⟩ : Fin (Nat.choose (0 + (n' + 1 - 1) + 1) 0)))).1,
              by rw [(colexEquiv (0 + (n' + 1 - 1) + 1) (n' + 1 - 1 + 1) _).2]; omega⟩
            (colexEquiv (0 + (n' + 1 - 1) + 1) 0 ⟨0, by simp⟩)
          rw [hEq2]
          change (((n' + 1 + 1) / 2).factorial : ℤ[X]) * ∏ j : Fin ((n' + 1 + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) =
            (if (n' + 1) % 2 = 0 then Polynomial.X + Polynomial.C (((n' + 1) / 2 : ℕ) : ℤ)
              else Polynomial.C (((n' + 1 + 1) / 2 : ℕ) : ℤ)) *
              ((((n' + 1) / 2).factorial : ℤ[X]) * ∏ j : Fin ((n' + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])))
          rcases Nat.even_or_odd (n' + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hpar : (n' + 1) % 2 = 0 := by omega
            rw [if_pos hpar]
            have h1 : (n' + 1 + 1) / 2 = m := by omega
            have h2 : (n' + 1) / 2 = m := by omega
            have h3 : (n' + 1 + 1 + 1) / 2 = m + 1 := by omega
            have hprod : ∏ j : Fin ((n' + 1 + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) =
                (Polynomial.X + (m : ℤ[X])) * ∏ j : Fin ((n' + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) := by
              have hc : (Finset.univ : Finset (Fin ((n' + 1 + 1 + 1) / 2))) =
                  insert ⟨m, by omega⟩ (Finset.univ.filter fun j : Fin ((n' + 1 + 1 + 1) / 2) => j.1 < m) := by
                ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
                by_cases hjm : j.1 = m <;> [exact Or.inl (Fin.ext hjm); exact Or.inr (by omega)]
              rw [hc, Finset.prod_insert (by simp)]
              congr 1
              refine Finset.prod_bij (fun (j : Fin ((n' + 1 + 1 + 1) / 2)) hj => (⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin ((n' + 1 + 1) / 2)))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [show j.1 < m by omega], Fin.ext rfl⟩) (fun _ _ => rfl)
            have hfac1 : (((n' + 1 + 1) / 2).factorial : ℤ[X]) = (m.factorial : ℤ[X]) := by rw [h1]
            have hfac2 : (((n' + 1) / 2).factorial : ℤ[X]) = (m.factorial : ℤ[X]) := by rw [h2]
            have hdiv : (((n' + 1) / 2 : ℕ) : ℤ) = (m : ℤ) := by rw [h2]
            rw [hprod, hfac1, hfac2, hdiv]; simp [Polynomial.C_eq_natCast]; ring
          · have hpar : ¬ (n' + 1) % 2 = 0 := by omega
            rw [if_neg hpar]
            have h1 : (n' + 1 + 1) / 2 = m + 1 := by omega
            have h2 : (n' + 1) / 2 = m := by omega
            have h3 : (n' + 1 + 1 + 1) / 2 = m + 1 := by omega
            have hprod : ∏ j : Fin ((n' + 1 + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) =
                ∏ j : Fin ((n' + 1 + 1) / 2), (Polynomial.X + (j.1 : ℤ[X])) := by
              refine Finset.prod_bij (fun (j : Fin ((n' + 1 + 1 + 1) / 2)) _ => (⟨j.1, by omega⟩ : Fin ((n' + 1 + 1) / 2)))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
            have hfac1 : (((n' + 1 + 1) / 2).factorial : ℤ[X]) = ((m + 1).factorial : ℤ[X]) := by rw [h1]
            have hfac2 : (((n' + 1) / 2).factorial : ℤ[X]) = (m.factorial : ℤ[X]) := by rw [h2]
            have hdiv : (((n' + 1 + 1) / 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by rw [h1]
            rw [hprod, hfac1, hfac2, hdiv, Nat.factorial_succ]
            push_cast; simp [Polynomial.C_eq_natCast]; ring
    have h0b := h0_entry b
    by_cases hb0 : 0 < b
    · rw [dif_pos hb0] at h0b ⊢
      rw [Matrix.det_fin_one]
      simpa using h0b
    · rw [dif_neg hb0] at h0b ⊢
      simpa using h0b
  · -- Case 2: `1 ≤ a ≤ b`. Perform the exact `2 × 2` block Schur reduction in `ℤ[X]`.
    have ha1 : 1 ≤ a := by omega
    simp only [ha0, ↓reduceIte, ha1] at p ⊢
    set c : ℤ[X] := tropicalFactorPoly signed b a
    have hc_ne : c ≠ 0 := tropicalFactorPoly_ne_zero signed h
    have hpq : p + q = Nat.choose N a := by
      have h1 : Nat.choose M a + Nat.choose M (a - 1) = Nat.choose N a := by
        cases a with
        | zero => omega
        | succ a' =>
          change Nat.choose M (a' + 1) + Nat.choose M a' = Nat.choose (M + 1) (a' + 1)
          rw [Nat.choose_succ_succ, add_comm]
      have hp_eq : p = Nat.choose M (a - 1) := if_neg ha0
      have hq_eq : q = Nat.choose M a := rfl
      omega
    have hp_sym : Nat.choose M (b + 1) = p := by
      have hp_eq : p = Nat.choose M (a - 1) := if_neg ha0
      rw [hp_eq, ← Nat.choose_symm (by omega : b + 1 ≤ M)]; congr 1; omega
    have hq_sym : Nat.choose M b = q := by
      rw [← Nat.choose_symm (by omega : b ≤ M)]; congr 1; omega
    have hN_sym : Nat.choose N (b + 1) = Nat.choose N a := by
      rw [← Nat.choose_symm (by omega : b + 1 ≤ N)]; congr 1; omega
    let eR : Fin p ⊕ Fin q ≃ Fin (Nat.choose N a) := finSumFinEquiv.trans (finCongr hpq)
    let eC : Fin q ⊕ Fin p ≃ Fin (Nat.choose N a) :=
      finSumFinEquiv.trans (finCongr (by omega : q + p = Nat.choose N a))
    -- Define the four blocks on `(Fin p ⊕ Fin q) × (Fin q ⊕ Fin p)`:
    let r := b - a + 1
    let Q11 : Matrix (Fin p) (Fin q) ℤ[X] := fun i j =>
      rFoldPower signed M Polynomial.X a r
        ⟨(colexEquiv M (b + 1) (Fin.cast hp_sym.symm i)).1, by rw [(colexEquiv M (b + 1) _).2]; omega⟩
        (colexEquiv M a j)
    let Q21_base : Matrix (Fin q) (Fin q) ℤ[X] := fun i j =>
      rFoldPower signed M Polynomial.X a (b - a)
        ⟨(colexEquiv M b (Fin.cast hq_sym.symm i)).1, by rw [(colexEquiv M b _).2]; omega⟩
        (colexEquiv M a j)
    have hp_eq_sub : p = Nat.choose M (a - 1) := if_neg ha0
    let Q22 : Matrix (Fin q) (Fin p) ℤ[X] := fun i j =>
      rFoldPower signed M Polynomial.X (a - 1) r
        ⟨(colexEquiv M b (Fin.cast hq_sym.symm i)).1, by rw [(colexEquiv M b _).2]; omega⟩
        (colexEquiv M (a - 1) (Fin.cast hp_eq_sub j))
    let Btop : Matrix (Fin p) (Fin q) ℤ[X] := fun i j =>
      tropicalBs signed M b Polynomial.X
        (colexEquiv M (b + 1) (Fin.cast hp_sym.symm i))
        (colexEquiv M b (Fin.cast hq_sym.symm j))
    -- Key block-entry verification: `tropicalQ signed b a h X` reindexed by `eR, eC` equals
    -- `fromBlocks Q11 0 (c • Q21_base) Q22`!
    have hblocks : (tropicalQ signed b a h Polynomial.X).submatrix eR eC =
        Matrix.fromBlocks Q11 (0 : Matrix (Fin p) (Fin p) ℤ[X]) (c • Q21_base) Q22 := by
      have hspR := colexEquiv_succ_split M (b + 1) (by omega)
      have hspC := colexEquiv_succ_split M a ha1
      have hchR : Nat.choose M (b + 1) + Nat.choose M (b + 1 - 1) = Nat.choose (M + 1) (b + 1) := by
        change Nat.choose M (b + 1) + Nat.choose M b = Nat.choose (M + 1) (b + 1)
        rw [Nat.choose_succ_succ, add_comm]
      have hchC : Nat.choose M a + Nat.choose M (a - 1) = Nat.choose (M + 1) a := by
        cases a with | zero => omega | succ a' =>
          change Nat.choose M (a' + 1) + Nat.choose M a' = Nat.choose (M + 1) (a' + 1)
          rw [Nat.choose_succ_succ, add_comm]
      have hL_inl : ∀ i : Fin p,
          (colexEquiv N (b + 1) (Fin.cast hN_sym.symm (eR (Sum.inl i)))).1 =
            (colexEquiv M (b + 1) (Fin.cast hp_sym.symm i)).1.map Fin.castSuccEmb := fun i => by
        have harg : Fin.cast hN_sym.symm (eR (Sum.inl i)) =
            Fin.cast hchR (finSumFinEquiv (Sum.inl (Fin.cast hp_sym.symm i))) :=
          Fin.ext (by simp [eR, finSumFinEquiv_apply_left])
        simpa [harg] using hspR (Sum.inl (Fin.cast hp_sym.symm i))
      have hL_inr : ∀ i : Fin q,
          (colexEquiv N (b + 1) (Fin.cast hN_sym.symm (eR (Sum.inr i)))).1 =
            insert (Fin.last M) ((colexEquiv M b (Fin.cast hq_sym.symm i)).1.map Fin.castSuccEmb) := fun i => by
        have harg : Fin.cast hN_sym.symm (eR (Sum.inr i)) =
            Fin.cast hchR (finSumFinEquiv (Sum.inr (Fin.cast hq_sym.symm i))) :=
          Fin.ext (by simp [eR, finSumFinEquiv_apply_right]; omega)
        simpa [harg] using hspR (Sum.inr (Fin.cast hq_sym.symm i))
      have hI_inl : ∀ j : Fin q,
          (colexEquiv N a (eC (Sum.inl j))).1 = (colexEquiv M a j).1.map Fin.castSuccEmb := fun j => by
        have harg : eC (Sum.inl j) = Fin.cast hchC (finSumFinEquiv (Sum.inl j)) :=
          Fin.ext (by simp [eC, finSumFinEquiv_apply_left])
        simpa [harg] using hspC (Sum.inl j)
      have hI_inr : ∀ j : Fin p,
          (colexEquiv N a (eC (Sum.inr j))).1 =
            insert (Fin.last M) ((colexEquiv M (a - 1) (Fin.cast hp_eq_sub j)).1.map Fin.castSuccEmb) := fun j => by
        have harg : eC (Sum.inr j) = Fin.cast hchC (finSumFinEquiv (Sum.inr (Fin.cast hp_eq_sub j))) :=
          Fin.ext (by simp [eC, finSumFinEquiv_apply_right, q, M])
        simpa [harg] using hspC (Sum.inr (Fin.cast hp_eq_sub j))
      apply Matrix.ext; intro row col
      rcases row with i | i <;> rcases col with j | j
      · -- Block (1, 1)
        simp only [Matrix.submatrix_apply, tropicalQ, Matrix.fromBlocks_apply₁₁, Q11]
        exact tropicalQ_block11_entry signed M a r _ _ _ _ (hL_inl i) (hI_inl j)
      · -- Block (1, 2)
        simp only [Matrix.submatrix_apply, tropicalQ, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        apply rFoldPower_eq_zero_of_not_subset
        intro hsub
        have hmem : Fin.last M ∈ (colexEquiv N (b + 1) (Fin.cast hN_sym.symm (eR (Sum.inl i)))).1 :=
          hsub ((hI_inr j) ▸ Finset.mem_insert_self _ _)
        rw [hL_inl i] at hmem
        exact last_notMem_map_castSucc _ hmem
      · -- Block (2, 1)
        simp only [Matrix.submatrix_apply, tropicalQ, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, Q21_base]
        exact tropicalQ_block21_entry signed b a h _ _ _ _ (hL_inr i) (hI_inl j)
      · -- Block (2, 2)
        simp only [Matrix.submatrix_apply, tropicalQ, Matrix.fromBlocks_apply₂₂, Q22]
        exact tropicalQ_block22_entry signed M a r ha1 _ _ _ _ (hL_inr i) (hI_inr j)
    -- Verify the two matrix products `Btop * Q21_base = Q11` and `Btop * Q22 = Q(b, a - 1)`!
    have hmul1 : Btop * Q21_base = Q11 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Btop, Q21_base, Q11, r]
      rw [rFoldPower_succ_apply]
      let eB : Fin q ≃ SubFin M b := (finCongr hq_sym.symm).trans (colexEquiv M b)
      have hba : a + (b - a) = b := by omega
      refine Finset.sum_bij (fun k _ => (⟨(eB k).1, (eB k).2.trans hba.symm⟩ : SubFin M (a + (b - a)))) (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq => eB.injective (Subtype.ext (congrArg (Subtype.val : SubFin M (a + (b - a)) → Finset (Fin M)) heq)))
        (fun K _ => ⟨eB.symm ⟨K.1, K.2.trans hba⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
        (fun k _ => by congr 1)
    have hch_eq : Nat.choose (a - 1 + b + 1) (a - 1) = p := by
      rw [show a - 1 + b + 1 = M by omega, hp_eq_sub]
    let Qsub : Matrix (Fin p) (Fin p) ℤ[X] :=
      (tropicalQ signed b (a - 1) (by omega) Polynomial.X).reindex (finCongr hch_eq) (finCongr hch_eq)
    have hmul2 : Btop * Q22 = Qsub := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Btop, Q22, Qsub, Matrix.reindex_apply, Matrix.submatrix_apply, tropicalQ]
      let eB : Fin q ≃ SubFin M b := (finCongr hq_sym.symm).trans (colexEquiv M b)
      have hM_eq : a - 1 + b + 1 = M := by omega
      have hba : (a - 1) + r = b := by omega
      have hsum : ∑ k : Fin q,
            tropicalBs signed M b (Polynomial.X : ℤ[X]) (colexEquiv M (b + 1) (Fin.cast hp_sym.symm i)) (eB k) *
            rFoldPower signed M (Polynomial.X : ℤ[X]) (a - 1) r ⟨(eB k).1, by rw [(eB k).2]; omega⟩ (colexEquiv M (a - 1) (Fin.cast hp_eq_sub j)) =
          rFoldPower signed M (Polynomial.X : ℤ[X]) (a - 1) (r + 1)
            ⟨(colexEquiv M (b + 1) (Fin.cast hp_sym.symm i)).1, by rw [(colexEquiv M (b + 1) _).2]; omega⟩
            (colexEquiv M (a - 1) (Fin.cast hp_eq_sub j)) := by
        rw [rFoldPower_succ_apply]
        refine Finset.sum_bij (fun k _ => (⟨(eB k).1, (eB k).2.trans hba.symm⟩ : SubFin M ((a - 1) + r))) (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ heq => eB.injective (Subtype.ext (congrArg (Subtype.val : SubFin M ((a - 1) + r) → Finset (Fin M)) heq)))
          (fun K _ => ⟨eB.symm ⟨K.1, K.2.trans hba⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
          (fun k _ => by congr 1)
      simp only [eB, Equiv.trans_apply, finCongr_apply] at hsum
      rw [hsum]
      have hsub_eq : ∀ (n1 n2 r1 r2 : ℕ) (hn : n1 = n2) (hr : r1 = r2)
          (i1 : Fin (Nat.choose n1 (b + 1))) (j1 : Fin (Nat.choose n1 (a - 1)))
          (h1 : (a - 1) + r1 = b + 1) (h2 : (a - 1) + r2 = b + 1),
          rFoldPower signed n1 (Polynomial.X : ℤ[X]) (a - 1) r1 ⟨(colexEquiv n1 (b + 1) i1).1, by rw [(colexEquiv n1 (b + 1) i1).2, h1]⟩
            (colexEquiv n1 (a - 1) j1) =
          rFoldPower signed n2 (Polynomial.X : ℤ[X]) (a - 1) r2
            ⟨(colexEquiv n2 (b + 1) (Fin.cast (by rw [hn]) i1)).1, by rw [(colexEquiv n2 (b + 1) _).2, h2]⟩
            (colexEquiv n2 (a - 1) (Fin.cast (by rw [hn]) j1)) := by
        intro n1 n2 r1 r2 hn hr; subst hn; subst hr; intro _ _ _ _; rfl
      exact hsub_eq M (a - 1 + b + 1) (r + 1) (b - (a - 1) + 1) hM_eq.symm (by omega)
        (Fin.cast hp_sym.symm i) (Fin.cast hp_eq_sub j) (by omega) (by omega)
    -- Also identify `Q21_base.det` with `if a < b then det Q(b - 1, a) else 1`!
    have hdet21 : Q21_base.det = if hba : a < b then (tropicalQ signed (b - 1) a (by omega) Polynomial.X).det else 1 := by
      by_cases hba : a < b
      · rw [dif_pos hba]
        have hM_eq : a + (b - 1) + 1 = M := by omega
        have heq_mat : ∀ (n1 n2 r1 r2 : ℕ) (hn : n1 = n2) (hr : r1 = r2)
            (hch1 : Nat.choose n1 b = Nat.choose n1 a) (hch2 : Nat.choose n2 b = Nat.choose n2 a)
            (h1 : a + r1 = b) (h2 : a + r2 = b),
            (Matrix.of fun i j : Fin (Nat.choose n1 a) =>
              rFoldPower signed n1 (Polynomial.X : ℤ[X]) a r1
                ⟨(colexEquiv n1 b (Fin.cast hch1.symm i)).1, by rw [(colexEquiv n1 b _).2, h1]⟩
                (colexEquiv n1 a j)).det =
            (Matrix.of fun i j : Fin (Nat.choose n2 a) =>
              rFoldPower signed n2 (Polynomial.X : ℤ[X]) a r2
                ⟨(colexEquiv n2 b (Fin.cast hch2.symm i)).1, by rw [(colexEquiv n2 b _).2, h2]⟩
                (colexEquiv n2 a j)).det := by
          intro n1 n2 r1 r2 hn hr; subst hn; subst hr; intro _ _ _ _; rfl
        have hb1 : b - 1 + 1 = b := by omega
        have hQ21 : Q21_base.det = (Matrix.of fun i j : Fin (Nat.choose M a) =>
            rFoldPower signed M (Polynomial.X : ℤ[X]) a (b - a)
              ⟨(colexEquiv M b (Fin.cast hq_sym.symm i)).1, by rw [(colexEquiv M b _).2]; omega⟩
              (colexEquiv M a j)).det := rfl
        rw [hQ21]
        have htr : (tropicalQ signed (b - 1) a (by omega) Polynomial.X).det =
            (Matrix.of fun i j : Fin (Nat.choose (a + (b - 1) + 1) a) =>
              let hch : Nat.choose (a + (b - 1) + 1) b = Nat.choose (a + (b - 1) + 1) a := by
                rw [← Nat.choose_symm (by omega : b ≤ a + (b - 1) + 1)]; congr 1; omega
              rFoldPower signed (a + (b - 1) + 1) (Polynomial.X : ℤ[X]) a (b - 1 - a + 1)
                ⟨(colexEquiv (a + (b - 1) + 1) b (Fin.cast hch.symm i)).1, by rw [(colexEquiv _ _ _).2]; omega⟩
                (colexEquiv (a + (b - 1) + 1) a j)).det := by
          have hb_gen : ∀ (k1 k2 : ℕ) (hk : k1 = k2)
              (hch1 : Nat.choose (a + (b - 1) + 1) k1 = Nat.choose (a + (b - 1) + 1) a)
              (hch2 : Nat.choose (a + (b - 1) + 1) k2 = Nat.choose (a + (b - 1) + 1) a)
              (h1 : a + (b - 1 - a + 1) = k1) (h2 : a + (b - 1 - a + 1) = k2),
              (Matrix.of fun i j : Fin (Nat.choose (a + (b - 1) + 1) a) =>
                rFoldPower signed (a + (b - 1) + 1) (Polynomial.X : ℤ[X]) a (b - 1 - a + 1)
                  ⟨(colexEquiv (a + (b - 1) + 1) k1 (Fin.cast hch1.symm i)).1, by rw [(colexEquiv _ _ _).2, h1]⟩
                  (colexEquiv (a + (b - 1) + 1) a j)).det =
              (Matrix.of fun i j : Fin (Nat.choose (a + (b - 1) + 1) a) =>
                rFoldPower signed (a + (b - 1) + 1) (Polynomial.X : ℤ[X]) a (b - 1 - a + 1)
                  ⟨(colexEquiv (a + (b - 1) + 1) k2 (Fin.cast hch2.symm i)).1, by rw [(colexEquiv _ _ _).2, h2]⟩
                  (colexEquiv (a + (b - 1) + 1) a j)).det := by
            intro k1 k2 hk; subst hk; intro _ _ _ _; rfl
          exact hb_gen (b - 1 + 1) b hb1
            (by rw [← Nat.choose_symm (by omega : b - 1 + 1 ≤ a + (b - 1) + 1)]; congr 1; omega)
            (by rw [← Nat.choose_symm (by omega : b ≤ a + (b - 1) + 1)]; congr 1; omega)
            (by omega) (by omega)
        rw [htr]
        exact heq_mat M (a + (b - 1) + 1) (b - a) (b - 1 - a + 1) hM_eq.symm (by omega) hq_sym
          (by rw [← Nat.choose_symm (by omega : b ≤ a + (b - 1) + 1)]; congr 1; omega)
          (by omega) (by omega)
      · rw [dif_neg hba]
        have heq_ab : a = b := by omega
        have hI : Q21_base = 1 := by
          apply Matrix.ext; intro i j
          simp only [Q21_base, Matrix.one_apply]
          have hba0 : b - a = 0 := by omega
          have hrf0 : ∀ (r0 : ℕ) (hr0 : r0 = 0) (L : SubFin M (a + r0)) (I : SubFin M a),
              rFoldPower signed M (Polynomial.X : ℤ[X]) a r0 L I = if L.1 = I.1 then 1 else 0 := by
            intro r0 hr0; subst hr0; intro L I; rfl
          rw [hrf0 (b - a) hba0]
          have hiff : (colexEquiv M b (Fin.cast hq_sym.symm i)).1 = (colexEquiv M a j).1 ↔ i = j := by
            subst heq_ab
            simp only [Fin.cast_refl, id_eq]
            exact ⟨fun h => (colexEquiv M a).injective (Subtype.ext h), fun h => by rw [h]⟩
          by_cases hij : i = j
          · rw [if_pos (hiff.mpr hij), if_pos hij]
          · rw [if_neg (mt hiff.mp hij), if_neg hij]
        rw [hI, Matrix.det_one]
    -- Perform the left elimination in `ℤ[X]`!
    let Lmat : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ[X] :=
      Matrix.fromBlocks (c • (1 : Matrix (Fin p) (Fin p) ℤ[X])) (-Btop) 0 1
    have hLdet : Lmat.det = c ^ p := by
      simp [Lmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
    have hprod_blocks : Lmat * Matrix.fromBlocks Q11 (0 : Matrix (Fin p) (Fin p) ℤ[X]) (c • Q21_base) Q22 =
        Matrix.fromBlocks 0 (-Qsub) (c • Q21_base) Q22 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.zero_mul,
        Matrix.mul_smul, zero_add, hmul1, hmul2, smul_neg, add_neg_cancel]
    have hQsub_det : Qsub.det = (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det :=
      Matrix.det_reindex_self _ _
    have hdet_eq : c ^ p * (tropicalQ signed b a h Polynomial.X).det =
        (-1 : ℤ[X]) ^ (p * (q + 1)) * c ^ q * Q21_base.det *
          (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det := by
      have hre_Q : tropicalQ signed b a h Polynomial.X =
          (Matrix.fromBlocks Q11 (0 : Matrix (Fin p) (Fin p) ℤ[X]) (c • Q21_base) Q22).reindex eR eC := by
        rw [← hblocks]; apply Matrix.ext; intro i j; simp
      have hmul_re : (Lmat.reindex eR eR) * (tropicalQ signed b a h Polynomial.X) =
          (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin q) ℤ[X]) (-Qsub) (c • Q21_base) Q22).reindex eR eC := by
        rw [hre_Q, ← hprod_blocks]
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Fintype.sum_equiv eR.symm _ _ fun _ => rfl
      have hdet_mul := congrArg Matrix.det hmul_re
      rw [Matrix.det_mul, Matrix.det_reindex_self, hLdet] at hdet_mul
      let eR0 : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
      let eC0 : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (add_comm q p))
      have hre_rhs : (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin q) ℤ[X]) (-Qsub) (c • Q21_base) Q22).reindex eR eC =
          ((Matrix.fromBlocks (0 : Matrix (Fin p) (Fin q) ℤ[X]) (-Qsub) (c • Q21_base) Q22).reindex eR0 eC0).reindex
            (finCongr hpq) (finCongr hpq) := by
        apply Matrix.ext; intro i j; simp [eR, eC, eR0, eC0]
      rw [hre_rhs, Matrix.det_reindex_self, det_fromBlocks_anti_upper, Matrix.det_smul,
        Matrix.det_neg, hQsub_det] at hdet_mul
      simp only [Fintype.card_fin] at hdet_mul
      rw [hdet_mul]
      have hpq_pow : (-1 : ℤ[X]) ^ (p * q) * (-1 : ℤ[X]) ^ p = (-1 : ℤ[X]) ^ (p * (q + 1)) := by
        rw [← pow_add]; congr 1
      calc (-1 : ℤ[X]) ^ (p * q) * (c ^ q * Q21_base.det) *
            ((-1 : ℤ[X]) ^ p * (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det)
          = ((-1 : ℤ[X]) ^ (p * q) * (-1 : ℤ[X]) ^ p) * c ^ q * Q21_base.det *
            (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det := by ring
        _ = _ := by rw [hpq_pow]
    have hp_le_q : p ≤ q := by
      cases a with | zero => omega | succ a' =>
        simp only [p, q, M, Nat.add_sub_cancel]
        exact choose_le_choose_of_le (by omega)
    have hbal : q - p = ballotNum b a := by
      cases a with | zero => omega | succ a' =>
        rw [ballotNum_succ_eq (by omega)]; rfl
    have hc_pow : c ^ q = c ^ p * c ^ ballotNum b a := by
      rw [← pow_add, ← hbal, Nat.add_sub_cancel' hp_le_q]
    rw [hc_pow, hdet21] at hdet_eq
    have hcancel : c ^ p * (tropicalQ signed b a h Polynomial.X).det =
        c ^ p * ((-1 : ℤ[X]) ^ (p * (q + 1)) * c ^ ballotNum b a *
          (if hba : a < b then (tropicalQ signed (b - 1) a (by omega) Polynomial.X).det else 1) *
          (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det) := by
      rw [hdet_eq]; ring
    exact mul_left_cancel₀ (pow_ne_zero p hc_ne) hcancel

/-- Explicit parity exponent `ε_k^{sg}` for `det B_s^{signed}(2k + 1, k)`. -/
def parityExpSigned (k : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.Icc x k,
    dyckSuffix k y x *
      ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) +
        x * ballotNum y x)

/-- Explicit parity exponent `ε_k^{sl}` for `det B_s^{signless}(2k + 1, k)`. -/
def parityExpSignless (k : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.Icc x k,
    dyckSuffix k y x *
      ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1))

/-- Explicit integer constant factor for `det B_s^{signed}(2k + 1, k)`. -/
def constFactorSigned (k : ℕ) : ℕ :=
  ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
    if (y - x) % 2 = 1 then ((y - x + 1) / 2) ^ (ballotNum y x * dyckSuffix k y x) else 1

/-- Explicit integer constant factor for `det B_s^{signless}(2k + 1, k)`. -/
def constFactorSignless (k : ℕ) : ℕ :=
  ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
    (if (y - x) % 2 = 0 then (y - x + 1) ^ (ballotNum y x * dyckSuffix k y x)
     else ((y - x + 1) / 2) ^ (ballotNum y x * dyckSuffix k y x))

/-- Unrolling lemma: `det Q(b, a)` equals the product over `0 ≤ x ≤ y ≤ b` weighted by `f(b - x, b - y)`?
More precisely, weighted by `w_{b, a}(y, x)` = number of monotone paths from `(y, x)` to `(b, a)` staying in `x' ≤ y'`. -/
def dyckWeight (b a y x : ℕ) : ℕ :=
  if x ≤ y ∧ y ≤ b ∧ x ≤ a then
    -- Count of lattice paths from `(y, x)` to `(b, a)` staying in `x' ≤ y'`:
    -- By reflection principle, `C((b - y) + (a - x), b - y) - C((b - y) + (a - x), a - y - 1)` when `y < a`,
    -- or simply defined recursively from `(b, a)` downward!
    0
  else 0

/-- Direct recursive path count `pathCount (b, a) (y, x)`: number of Catalan-triangle paths from `(y, x)` to `(b, a)`. -/
def pathCount : ℕ → ℕ → ℕ → ℕ → ℕ
  | b, a, y, x =>
    if h : x ≤ y ∧ y ≤ b ∧ x ≤ a then
      if y = b ∧ x = a then 1
      else
        (if y < b then pathCount b a (y + 1) x else 0) +
        (if x < a ∧ x < y then pathCount b a y (x + 1) else 0)
    else 0
termination_by b a y x => (b - y) + (a - x)

lemma pathCount_eq_dyckSuffix (k y x : ℕ) :
    pathCount k k y x = dyckSuffix k y x := by
  -- Induct on `d = (k - y) + (k - x)`.
  suffices h : ∀ d y x, (k - y) + (k - x) = d → pathCount k k y x = dyckSuffix k y x from
    h ((k - y) + (k - x)) y x rfl
  intro d
  induction d with
  | zero =>
    intro y x hd
    unfold pathCount
    by_cases hcond : x ≤ y ∧ y ≤ k ∧ x ≤ k
    · have hyeq : y = k := by omega
      have hxeq : x = k := by omega
      subst hyeq; subst hxeq
      simp [dyckSuffix_diag]
    · simp only [hcond, ↓reduceDIte, dyckSuffix]
      rw [if_neg (by omega)]
  | succ d ih =>
    intro y x hd
    unfold pathCount
    by_cases hcond : x ≤ y ∧ y ≤ k ∧ x ≤ k
    · rw [dif_pos hcond]
      by_cases heq : y = k ∧ x = k
      · exfalso; omega
      · rw [if_neg heq, dyckSuffix_rec hcond.1 hcond.2.1 heq]
        congr 1
        · by_cases hy : y < k
          · rw [if_pos hy, ih (y + 1) x (by omega)]
          · rw [if_neg hy, dyckSuffix, if_neg (by omega)]
        · by_cases hx : x < k ∧ x < y
          · rw [if_pos hx, ih y (x + 1) (by omega)]
          · rw [if_neg hx, dyckSuffix, if_neg (by omega)]
    · rw [dif_neg hcond, dyckSuffix, if_neg (by omega)]

lemma pathCount_top_rec {b a y x : ℕ} (hab : a ≤ b) :
    pathCount b a y x =
      (if y = b ∧ x = a then 1 else 0) +
      (if hba : a < b then pathCount (b - 1) a y x else 0) +
      (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) := by
  suffices h : ∀ d y x, (b - y) + (a - x) = d →
      pathCount b a y x =
        (if y = b ∧ x = a then 1 else 0) +
        (if hba : a < b then pathCount (b - 1) a y x else 0) +
        (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) from
    h ((b - y) + (a - x)) y x rfl
  intro d
  induction d with
  | zero =>
    intro y x hd
    by_cases hcond : x ≤ y ∧ y ≤ b ∧ x ≤ a
    · have hyeq : y = b := by omega
      have hxeq : x = a := by omega
      subst y; subst x
      conv_lhs => unfold pathCount
      simp only [hcond, ↓reduceDIte, and_self, ↓reduceIte]
      have h1 : (if hba : a < b then pathCount (b - 1) a b a else 0) = 0 := by
        split_ifs with hba
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      have h2 : (if ha0 : 1 ≤ a then pathCount b (a - 1) b a else 0) = 0 := by
        split_ifs with ha0
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      rw [h1, h2]
    · conv_lhs => unfold pathCount
      rw [dif_neg hcond, if_neg (by omega)]
      have h1 : (if hba : a < b then pathCount (b - 1) a y x else 0) = 0 := by
        split_ifs with hba
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      have h2 : (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) = 0 := by
        split_ifs with ha0
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      rw [h1, h2]
  | succ d ih =>
    intro y x hd
    by_cases hcond : x ≤ y ∧ y ≤ b ∧ x ≤ a
    · have hneq : ¬ (y = b ∧ x = a) := by omega
      rw [if_neg hneq, zero_add]
      conv_lhs => unfold pathCount
      rw [dif_pos hcond, if_neg hneq]
      have hL1 : (if y < b then pathCount b a (y + 1) x else 0) =
          (if y + 1 = b ∧ x = a then 1 else 0) +
          (if hba : a < b then (if y < b - 1 then pathCount (b - 1) a (y + 1) x else 0) else 0) +
          (if ha0 : 1 ≤ a then (if y < b then pathCount b (a - 1) (y + 1) x else 0) else 0) := by
        by_cases hy : y < b
        · rw [if_pos hy, if_pos hy, ih (y + 1) x (by omega)]
          have hzero_edge : ∀ (hba : a < b), ¬ (y < b - 1) → pathCount (b - 1) a (y + 1) x = 0 := by
            intro hba hny; unfold pathCount; rw [dif_neg (by omega)]
          congr 1; congr 1
          split_ifs with hba hy1
          · rfl
          · exact hzero_edge hba hy1
          · rfl
        · rw [if_neg hy, if_neg (by omega), if_neg hy]
          have h1 : (if hba : a < b then (if y < b - 1 then pathCount (b - 1) a (y + 1) x else 0) else 0) = 0 := by
            split_ifs with hba hy1 <;> [exfalso; rfl; rfl]; omega
          have h2 : (if ha0 : 1 ≤ a then (0 : ℕ) else 0) = 0 := by split_ifs <;> rfl
          rw [h1, h2]
      have hL2 : (if x < a ∧ x < y then pathCount b a y (x + 1) else 0) =
          (if y = b ∧ x + 1 = a then 1 else 0) +
          (if hba : a < b then (if x < a ∧ x < y then pathCount (b - 1) a y (x + 1) else 0) else 0) +
          (if ha0 : 1 ≤ a then (if x < a - 1 ∧ x < y then pathCount b (a - 1) y (x + 1) else 0) else 0) := by
        by_cases hx : x < a ∧ x < y
        · rw [if_pos hx, if_pos hx, ih y (x + 1) (by omega)]
          have hzero_edge : ∀ (ha0 : 1 ≤ a), ¬ (x < a - 1 ∧ x < y) → pathCount b (a - 1) y (x + 1) = 0 := by
            intro ha0 hnx; unfold pathCount; rw [dif_neg (by omega)]
          congr 1
          split_ifs with ha0 hx1
          · rfl
          · exact hzero_edge ha0 hx1
          · rfl
        · rw [if_neg hx, if_neg (by omega), if_neg hx]
          have h1 : (if hba : a < b then (0 : ℕ) else 0) = 0 := by split_ifs <;> rfl
          have h2 : (if ha0 : 1 ≤ a then (if x < a - 1 ∧ x < y then pathCount b (a - 1) y (x + 1) else 0) else 0) = 0 := by
            split_ifs with ha0 hx1 <;> [exfalso; rfl; rfl]; omega
          rw [h1, h2]
      rw [hL1, hL2]
      have hR1 : (if hba : a < b then pathCount (b - 1) a y x else 0) =
          (if y + 1 = b ∧ x = a then 1 else 0) +
          (if hba : a < b then (if y < b - 1 then pathCount (b - 1) a (y + 1) x else 0) else 0) +
          (if hba : a < b then (if x < a ∧ x < y then pathCount (b - 1) a y (x + 1) else 0) else 0) := by
        by_cases hba : a < b
        · rw [dif_pos hba, dif_pos hba, dif_pos hba]
          conv_lhs => unfold pathCount
          by_cases hc1 : x ≤ y ∧ y ≤ b - 1 ∧ x ≤ a
          · rw [dif_pos hc1]
            by_cases he1 : y = b - 1 ∧ x = a
            · have he1' : y + 1 = b ∧ x = a := by omega
              have hylt : ¬ (y < b - 1) := by omega
              have hxlt : ¬ (x < a ∧ x < y) := by omega
              rw [if_pos he1, if_pos he1', if_neg hylt, if_neg hxlt]
            · have he1' : ¬ (y + 1 = b ∧ x = a) := by omega
              rw [if_neg he1, if_neg he1', zero_add]
          · have he1' : ¬ (y + 1 = b ∧ x = a) := by omega
            have hylt : ¬ (y < b - 1) := by omega
            rw [dif_neg hc1, if_neg he1', if_neg hylt, zero_add, zero_add]
            split_ifs with hx
            · symm; unfold pathCount; rw [dif_neg (by omega)]
            · rfl
        · rw [dif_neg hba, dif_neg hba, dif_neg hba, if_neg (by omega)]
      have hR2 : (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) =
          (if y = b ∧ x + 1 = a then 1 else 0) +
          (if ha0 : 1 ≤ a then (if y < b then pathCount b (a - 1) (y + 1) x else 0) else 0) +
          (if ha0 : 1 ≤ a then (if x < a - 1 ∧ x < y then pathCount b (a - 1) y (x + 1) else 0) else 0) := by
        by_cases ha0 : 1 ≤ a
        · rw [dif_pos ha0, dif_pos ha0, dif_pos ha0]
          conv_lhs => unfold pathCount
          by_cases hc2 : x ≤ y ∧ y ≤ b ∧ x ≤ a - 1
          · rw [dif_pos hc2]
            by_cases he2 : y = b ∧ x = a - 1
            · have he2' : y = b ∧ x + 1 = a := by omega
              have hylt : ¬ (y < b) := by omega
              have hxlt : ¬ (x < a - 1 ∧ x < y) := by omega
              rw [if_pos he2, if_pos he2', if_neg hylt, if_neg hxlt]
            · have he2' : ¬ (y = b ∧ x + 1 = a) := by omega
              rw [if_neg he2, if_neg he2', zero_add]
          · have he2' : ¬ (y = b ∧ x + 1 = a) := by omega
            have hxlt : ¬ (x < a - 1 ∧ x < y) := by omega
            rw [dif_neg hc2, if_neg he2', if_neg hxlt, zero_add, add_zero]
            split_ifs with hy
            · symm; unfold pathCount; rw [dif_neg (by omega)]
            · rfl
        · rw [dif_neg ha0, dif_neg ha0, dif_neg ha0, if_neg (by omega)]
      rw [hR1, hR2]; omega
    · conv_lhs => unfold pathCount
      rw [dif_neg hcond, if_neg (by omega), zero_add]
      have h1 : (if hba : a < b then pathCount (b - 1) a y x else 0) = 0 := by
        split_ifs with hba
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      have h2 : (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) = 0 := by
        split_ifs with ha0
        · unfold pathCount; rw [dif_neg (by omega)]
        · rfl
      rw [h1, h2]

/-- General unrolled product formula for `det Q(b, a)` over the Catalan triangle `0 ≤ x ≤ y ≤ b`. -/
theorem det_tropicalQ_unrolled (signed : Bool) (b a : ℕ) (h : a ≤ b) :
    (tropicalQ signed b a h Polynomial.X).det =
      ∏ x ∈ Finset.range (b + 1), ∏ y ∈ Finset.Icc x b,
        ((-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
          (tropicalFactorPoly signed y x) ^ (ballotNum y x)) ^ pathCount b a y x := by
  -- Strong induction on `a + b`!
  suffices hgen : ∀ n b a (h : a ≤ b), a + b = n →
      (tropicalQ signed b a h Polynomial.X).det =
        ∏ x ∈ Finset.range (b + 1), ∏ y ∈ Finset.Icc x b,
          ((-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
            (tropicalFactorPoly signed y x) ^ (ballotNum y x)) ^ pathCount b a y x from
    hgen (a + b) b a h rfl
  intro n
  induction n with
  | zero =>
    intro b a h hab
    have hb0 : b = 0 := by omega
    have ha0 : a = 0 := by omega
    subst hb0; subst ha0
    rw [det_tropicalQ_rec]
    have hp : pathCount 0 0 0 0 = 1 := by unfold pathCount; simp
    simp [ballotNum_zero, hp]
  | succ n ih =>
    intro b a h hab
    let F : ℕ → ℕ → ℤ[X] := fun y x =>
      (-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
        (tropicalFactorPoly signed y x) ^ (ballotNum y x)
    rw [det_tropicalQ_rec signed b a h]
    have hD1 : (if hba : a < b then (tropicalQ signed (b - 1) a (by omega) Polynomial.X).det else 1) =
        ∏ x ∈ Finset.range (b + 1), ∏ y ∈ Finset.Icc x b,
          (F y x) ^ (if hba : a < b then pathCount (b - 1) a y x else 0) := by
      by_cases hba : a < b
      · rw [dif_pos hba, ih (b - 1) a (by omega) (by omega)]
        -- Extend range from `b` to `b + 1` and `Icc x (b - 1)` to `Icc x b`; extra terms have `pathCount = 0`!
        have hb1 : b - 1 + 1 = b := by omega
        rw [hb1, Finset.prod_range_succ]
        have hlast : (∏ y ∈ Finset.Icc b b, (F y b) ^ (if hba : a < b then pathCount (b - 1) a y b else 0)) = 1 := by
          rw [Finset.Icc_self, Finset.prod_singleton, dif_pos hba]
          have : pathCount (b - 1) a b b = 0 := by unfold pathCount; rw [dif_neg (by omega)]
          rw [this, pow_zero]
        rw [hlast, mul_one]
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxb : x < b := Finset.mem_range.mp hx
        have hIcc : Finset.Icc x b = insert b (Finset.Icc x (b - 1)) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp; omega)]
        have h0 : pathCount (b - 1) a b x = 0 := by unfold pathCount; rw [dif_neg (by omega)]
        rw [dif_pos hba, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun y _ => by rw [dif_pos hba]
      · rw [dif_neg hba]; symm
        refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => by rw [dif_neg hba, pow_zero]
    have hD2 : (if ha0 : 1 ≤ a then (tropicalQ signed b (a - 1) (by omega) Polynomial.X).det else 1) =
        ∏ x ∈ Finset.range (b + 1), ∏ y ∈ Finset.Icc x b,
          (F y x) ^ (if ha0 : 1 ≤ a then pathCount b (a - 1) y x else 0) := by
      by_cases ha0 : 1 ≤ a
      · rw [dif_pos ha0, ih b (a - 1) (by omega) (by omega)]
        refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => by rw [dif_pos ha0]
      · rw [dif_neg ha0]; symm
        refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => by rw [dif_neg ha0, pow_zero]
    have hD0 : F b a =
        ∏ x ∈ Finset.range (b + 1), ∏ y ∈ Finset.Icc x b,
          (F y x) ^ (if y = b ∧ x = a then 1 else 0) := by
      rw [Finset.prod_eq_single a]
      · rw [Finset.prod_eq_single b]
        · simp
        · intro y _ hy; simp [hy]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨h, le_refl b⟩) hmem
      · intro x _ hx
        exact Finset.prod_eq_one fun y _ => by simp [hx]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    change F b a * _ * _ = _
    rw [hD0, hD1, hD2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← pow_add, ← pow_add, pathCount_top_rec h]

/-- **Theorem 3.9(1) (Exact Catalan-power determinant of `B_s^{signed}(2k + 1, k)` over any commutative ring `R`).** -/
theorem det_tropicalBs_signed {R : Type*} [CommRing R] (k : ℕ) (s : R) :
    (tropicalBsColex true k s).det =
      (-1 : R) ^ parityExpSigned k * (constFactorSigned k : R) *
        (∏ t ∈ Finset.range (k + 1), (s + (t : R))) ^ catalan k := by
  -- First prove the polynomial identity in `ℤ[X]`, then evaluate via `Polynomial.eval₂RingHom (Int.castRingHom R) s`!
  have hpoly : (tropicalBsColex true k Polynomial.X).det =
      (-1 : ℤ[X]) ^ parityExpSigned k * (constFactorSigned k : ℤ[X]) *
        (∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X]))) ^ catalan k := by
    rw [← tropicalQ_diag_eq_BsColex, det_tropicalQ_unrolled true k k (le_refl k)]
    simp_rw [pathCount_eq_dyckSuffix]
    -- Split each node factor into parity sign, odd-parity constant, and even-parity `(X + (x+y)/2)`.
    have hnode : ∀ x y : ℕ, x ≤ y → y ≤ k →
        ((-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
          (tropicalFactorPoly true y x) ^ ballotNum y x) ^ dyckSuffix k y x =
        ((-1 : ℤ[X]) ^ (dyckSuffix k y x *
            ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) + x * ballotNum y x))) *
        ((if (y - x) % 2 = 1 then (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x) else 1)) *
        ((if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1)) := by
      intro x y hxy hyk
      simp only [tropicalFactorPoly, ↓reduceIte]
      by_cases hpar : (y - x) % 2 = 0
      · have hodd_neg : ¬ (y - x) % 2 = 1 := by omega
        rw [if_pos hpar, if_neg hodd_neg, if_pos hpar, mul_one, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Polynomial.C_eq_natCast]
        have h1 : (-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
            (-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x)) =
            (-1 : ℤ[X]) ^ (dyckSuffix k y x * ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) + x * ballotNum y x)) := by
          rw [← pow_add]; congr 1; ring
        calc (-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
              ((-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x)) *
                (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x))
            = ((-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
                (-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x))) *
                (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) := by ring
          _ = _ := by rw [h1]
      · have hodd : (y - x) % 2 = 1 := by omega
        rw [if_neg hpar, if_pos hodd, if_neg hpar, mul_one, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Polynomial.C_eq_natCast]
        have h1 : (-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
            (-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x)) =
            (-1 : ℤ[X]) ^ (dyckSuffix k y x * ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) + x * ballotNum y x)) := by
          rw [← pow_add]; congr 1; ring
        calc (-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
              ((-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x)) *
                (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x))
            = ((-1 : ℤ[X]) ^ (((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) * dyckSuffix k y x) *
                (-1 : ℤ[X]) ^ (x * (ballotNum y x * dyckSuffix k y x))) *
                (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x) := by ring
          _ = _ := by rw [h1]
    have hcongr : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          ((-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
            (tropicalFactorPoly true y x) ^ ballotNum y x) ^ dyckSuffix k y x =
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (-1 : ℤ[X]) ^ (dyckSuffix k y x *
            ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) + x * ballotNum y x))) *
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 1 then (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x) else 1)) *
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y hy => hnode x y (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2
    rw [hcongr]
    have h1 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (-1 : ℤ[X]) ^ (dyckSuffix k y x *
            ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1) + x * ballotNum y x)) =
        (-1 : ℤ[X]) ^ parityExpSigned k := by
      simp only [parityExpSigned, Finset.prod_pow_eq_pow_sum]
    have h2 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 1 then (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x) else 1) =
        (constFactorSigned k : ℤ[X]) := by
      simp only [constFactorSigned, Nat.cast_prod]
      refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have h3 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) =
        (∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X]))) ^ catalan k := by
      rw [← Finset.prod_pow]
      -- Group pairs `(x, y)` by `t = (x + y) / 2` (equivalently `x + y = 2 * t`, which automatically forces `(y - x) % 2 = 0`!).
      have hgroup : ∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X])) ^ catalan k =
          ∏ t ∈ Finset.range (k + 1), ∏ x ∈ Finset.range (k + 1),
            (Polynomial.X + (t : ℤ[X])) ^
              (if x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k then
                ballotNum (2 * t - x) x * dyckSuffix k (2 * t - x) x else 0) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.prod_pow_eq_pow_sum, antidiagonal_catalan_sum k (2 * t) (by have := Finset.mem_range.mp ht; omega)]
      rw [hgroup, Finset.prod_comm]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
      -- Reindex `y ∈ Icc x k` with `(y - x) % 2 = 0` to `t ∈ range (k + 1)` with `2 * t - x ∈ Icc x k`!
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc x k) (fun y => (y - x) % 2 = 0)]
      have hnot1 : ∏ y ∈ (Finset.Icc x k).filter (fun y => ¬ (y - x) % 2 = 0),
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) = 1 :=
        Finset.prod_eq_one fun y hy => if_neg (Finset.mem_filter.mp hy).2
      rw [hnot1, mul_one]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (k + 1)) (fun t => x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k)]
      have hnot2 : ∏ t ∈ (Finset.range (k + 1)).filter (fun t => ¬ (x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k)),
          (Polynomial.X + (t : ℤ[X])) ^ (if x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k then
            ballotNum (2 * t - x) x * dyckSuffix k (2 * t - x) x else 0) = 1 :=
        Finset.prod_eq_one fun t ht => by rw [if_neg (Finset.mem_filter.mp ht).2, pow_zero]
      rw [hnot2, mul_one]
      refine Finset.prod_bij (fun y _ => (x + y) / 2) ?_ ?_ ?_ ?_
      · intro y hy
        dsimp only
        have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy
        have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1).1
        omega
      · intro t ht
        have ⟨htR, hcond⟩ := Finset.mem_filter.mp ht
        refine ⟨2 * t - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.2.1, hcond.2.2⟩, by omega⟩, by dsimp only; omega⟩
      · intro y hy
        dsimp only
        have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy
        have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        rw [if_pos hpar, if_pos (by omega), show 2 * ((x + y) / 2) - x = y by omega]
    rw [h1, h2, h3]
  -- Evaluate `hpoly` at `s : R` via the ring homomorphism `eval₂ (Int.castRingHom R) s`!
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) s
  have hev_det : ev ((tropicalBsColex true k Polynomial.X).det) = (tropicalBsColex true k s).det := by
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, tropicalBsColex, tropicalBs]
    split_ifs with hsub
    · simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, map_natCast]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [ev]
    · simp only [map_zero]
  rw [← hev_det, hpoly]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_prod, map_add]
  simp [ev]

/-- **Theorem 3.9(2) (Exact Catalan-power determinant of `B_s^{signless}(2k + 1, k)` over any commutative ring `R`).** -/
theorem det_tropicalBs_signless {R : Type*} [CommRing R] (k : ℕ) (s : R) :
    (tropicalBsColex false k s).det =
      (-1 : R) ^ parityExpSignless k * (constFactorSignless k : R) *
        ((∏ t ∈ Finset.range (k + 1), (s + (t : R))) *
          ∏ t ∈ Finset.range k, (2 * s + ((2 * t + 1 : ℕ) : R))) ^ catalan k := by
  have hpoly : (tropicalBsColex false k Polynomial.X).det =
      (-1 : ℤ[X]) ^ parityExpSignless k * (constFactorSignless k : ℤ[X]) *
        ((∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X]))) *
          ∏ t ∈ Finset.range k, (2 * Polynomial.X + ((2 * t + 1 : ℕ) : ℤ[X]))) ^ catalan k := by
    rw [← tropicalQ_diag_eq_BsColex, det_tropicalQ_unrolled false k k (le_refl k)]
    simp_rw [pathCount_eq_dyckSuffix]
    have hfactor_sl : ∀ x y : ℕ, x ≤ y →
        tropicalFactorPoly false y x =
          if (y - x) % 2 = 0 then
            ((y - x + 1 : ℕ) : ℤ[X]) * (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X]))
          else
            (((y - x + 1) / 2 : ℕ) : ℤ[X]) * (2 * Polynomial.X + ((x + y : ℕ) : ℤ[X])) := by
      intro x y hxy
      simp only [tropicalFactorPoly, Bool.false_eq_true, ↓reduceIte, Polynomial.C_eq_natCast]
      by_cases hpar : (y - x) % 2 = 0
      · rw [if_pos hpar]
        have hdiv : ((y - x + 1) * (x + y)) / 2 = (y - x + 1) * ((x + y) / 2) := by
          have h2 : 2 ∣ x + y := ⟨(x + y) / 2, by omega⟩
          rw [Nat.mul_div_assoc _ h2]
        rw [hdiv]; push_cast; ring
      · rw [if_neg hpar]
        have hdiv : ((y - x + 1) * (x + y)) / 2 = ((y - x + 1) / 2) * (x + y) := by
          have h2 : 2 ∣ y - x + 1 := ⟨(y - x + 1) / 2, by omega⟩
          rw [mul_comm, Nat.mul_div_assoc _ h2, mul_comm]
        have h2 : ((y - x + 1 : ℕ) : ℤ[X]) = 2 * (((y - x + 1) / 2 : ℕ) : ℤ[X]) := by
          exact_mod_cast (show y - x + 1 = 2 * ((y - x + 1) / 2) by omega)
        rw [hdiv, h2]; push_cast; ring
    have hcongr : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          ((-1 : ℤ[X]) ^ ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)) *
            (tropicalFactorPoly false y x) ^ ballotNum y x) ^ dyckSuffix k y x =
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (-1 : ℤ[X]) ^ (dyckSuffix k y x * ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1)))) *
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then ((y - x + 1 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x)
           else (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x))) *
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1)) *
        (∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 1 then (2 * Polynomial.X + ((x + y : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hxy := (Finset.mem_Icc.mp hy).1
      rw [hfactor_sl x y hxy]
      by_cases hpar : (y - x) % 2 = 0
      · have hodd_neg : ¬ (y - x) % 2 = 1 := by omega
        rw [if_pos hpar, if_pos hpar, if_pos hpar, if_neg hodd_neg, mul_one, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (_ * _) (dyckSuffix k y x)]; ring
      · have hodd : (y - x) % 2 = 1 := by omega
        rw [if_neg hpar, if_neg hpar, if_neg hpar, if_pos hodd, mul_one, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (_ * _) (dyckSuffix k y x)]; ring
    rw [hcongr]
    have h1 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (-1 : ℤ[X]) ^ (dyckSuffix k y x * ((if x = 0 then 0 else Nat.choose (x + y) (x - 1)) * (Nat.choose (x + y) x + 1))) =
        (-1 : ℤ[X]) ^ parityExpSignless k := by
      simp only [parityExpSignless, Finset.prod_pow_eq_pow_sum]
    have h2 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then ((y - x + 1 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x)
           else (((y - x + 1) / 2 : ℕ) : ℤ[X]) ^ (ballotNum y x * dyckSuffix k y x)) =
        (constFactorSignless k : ℤ[X]) := by
      simp only [constFactorSignless, Nat.cast_prod]
      refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
      split_ifs <;> simp
    have h3 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) =
        (∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X]))) ^ catalan k := by
      rw [← Finset.prod_pow]
      have hgroup : ∏ t ∈ Finset.range (k + 1), (Polynomial.X + (t : ℤ[X])) ^ catalan k =
          ∏ t ∈ Finset.range (k + 1), ∏ x ∈ Finset.range (k + 1),
            (Polynomial.X + (t : ℤ[X])) ^
              (if x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k then
                ballotNum (2 * t - x) x * dyckSuffix k (2 * t - x) x else 0) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.prod_pow_eq_pow_sum, antidiagonal_catalan_sum k (2 * t) (by have := Finset.mem_range.mp ht; omega)]
      rw [hgroup, Finset.prod_comm]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc x k) (fun y => (y - x) % 2 = 0)]
      have hnot1 : ∏ y ∈ (Finset.Icc x k).filter (fun y => ¬ (y - x) % 2 = 0),
          (if (y - x) % 2 = 0 then (Polynomial.X + (((x + y) / 2 : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) = 1 :=
        Finset.prod_eq_one fun y hy => if_neg (Finset.mem_filter.mp hy).2
      rw [hnot1, mul_one]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (k + 1)) (fun t => x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k)]
      have hnot2 : ∏ t ∈ (Finset.range (k + 1)).filter (fun t => ¬ (x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k)),
          (Polynomial.X + (t : ℤ[X])) ^ (if x ≤ 2 * t ∧ x ≤ 2 * t - x ∧ 2 * t - x ≤ k then
            ballotNum (2 * t - x) x * dyckSuffix k (2 * t - x) x else 0) = 1 :=
        Finset.prod_eq_one fun t ht => by rw [if_neg (Finset.mem_filter.mp ht).2, pow_zero]
      rw [hnot2, mul_one]
      refine Finset.prod_bij (fun y _ => (x + y) / 2) ?_ ?_ ?_ ?_
      · intro y hy; dsimp only; have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy; have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq; dsimp only at heq
        have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
        have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1).1; omega
      · intro t ht; have ⟨_, hcond⟩ := Finset.mem_filter.mp ht
        exact ⟨2 * t - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.2.1, hcond.2.2⟩, by omega⟩, by dsimp only; omega⟩
      · intro y hy; dsimp only; have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy; have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        rw [if_pos hpar, if_pos (by omega), show 2 * ((x + y) / 2) - x = y by omega]
    have h4 : ∏ x ∈ Finset.range (k + 1), ∏ y ∈ Finset.Icc x k,
          (if (y - x) % 2 = 1 then (2 * Polynomial.X + ((x + y : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) =
        (∏ t ∈ Finset.range k, (2 * Polynomial.X + ((2 * t + 1 : ℕ) : ℤ[X]))) ^ catalan k := by
      rw [← Finset.prod_pow]
      have hgroup : ∏ t ∈ Finset.range k, (2 * Polynomial.X + ((2 * t + 1 : ℕ) : ℤ[X])) ^ catalan k =
          ∏ t ∈ Finset.range k, ∏ x ∈ Finset.range (k + 1),
            (2 * Polynomial.X + ((2 * t + 1 : ℕ) : ℤ[X])) ^
              (if x ≤ 2 * t + 1 ∧ x ≤ 2 * t + 1 - x ∧ 2 * t + 1 - x ≤ k then
                ballotNum (2 * t + 1 - x) x * dyckSuffix k (2 * t + 1 - x) x else 0) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.prod_pow_eq_pow_sum, antidiagonal_catalan_sum k (2 * t + 1) (by have := Finset.mem_range.mp ht; omega)]
      rw [hgroup, Finset.prod_comm]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc x k) (fun y => (y - x) % 2 = 1)]
      have hnot1 : ∏ y ∈ (Finset.Icc x k).filter (fun y => ¬ (y - x) % 2 = 1),
          (if (y - x) % 2 = 1 then (2 * Polynomial.X + ((x + y : ℕ) : ℤ[X])) ^ (ballotNum y x * dyckSuffix k y x) else 1) = 1 :=
        Finset.prod_eq_one fun y hy => if_neg (Finset.mem_filter.mp hy).2
      rw [hnot1, mul_one]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun t => x ≤ 2 * t + 1 ∧ x ≤ 2 * t + 1 - x ∧ 2 * t + 1 - x ≤ k)]
      have hnot2 : ∏ t ∈ (Finset.range k).filter (fun t => ¬ (x ≤ 2 * t + 1 ∧ x ≤ 2 * t + 1 - x ∧ 2 * t + 1 - x ≤ k)),
          (2 * Polynomial.X + ((2 * t + 1 : ℕ) : ℤ[X])) ^ (if x ≤ 2 * t + 1 ∧ x ≤ 2 * t + 1 - x ∧ 2 * t + 1 - x ≤ k then
            ballotNum (2 * t + 1 - x) x * dyckSuffix k (2 * t + 1 - x) x else 0) = 1 :=
        Finset.prod_eq_one fun t ht => by rw [if_neg (Finset.mem_filter.mp ht).2, pow_zero]
      rw [hnot2, mul_one]
      refine Finset.prod_bij (fun y _ => (x + y) / 2) ?_ ?_ ?_ ?_
      · intro y hy; dsimp only; have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy; have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro y₁ hy₁ y₂ hy₂ heq; dsimp only at heq
        have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
        have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1).1; omega
      · intro t ht; have ⟨_, hcond⟩ := Finset.mem_filter.mp ht
        exact ⟨2 * t + 1 - x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.2.1, hcond.2.2⟩, by omega⟩, by dsimp only; omega⟩
      · intro y hy; dsimp only; have ⟨hyI, hpar⟩ := Finset.mem_filter.mp hy; have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hyI
        rw [if_pos hpar, if_pos (by omega), show 2 * ((x + y) / 2) + 1 = x + y by omega, Nat.add_sub_cancel_left]
    rw [h1, h2, h3, h4, mul_pow]; ring
  let ev : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) s
  have hev_det : ev ((tropicalBsColex false k Polynomial.X).det) = (tropicalBsColex false k s).det := by
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, tropicalBsColex, tropicalBs, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hsub
    · simp only [map_sum, map_add, map_natCast]
      refine Finset.sum_congr rfl fun a _ => by simp [ev]
    · simp only [map_zero]
  rw [← hev_det, hpoly]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_prod, map_add, map_ofNat]
  simp [ev]

/-! ## Section 4: Unconditional Full Rank of `B_s(N, k)` and Prime-Field Thresholds (Theorem 3.10) -/

lemma constFactorSigned_pos (k : ℕ) : 0 < constFactorSigned k := by
  unfold constFactorSigned
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun y hy => ?_
  split_ifs with hpar
  · exact pow_pos (by omega) _
  · exact zero_lt_one

lemma constFactorSignless_pos (k : ℕ) : 0 < constFactorSignless k := by
  unfold constFactorSignless
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun y hy => ?_
  split_ifs with hpar
  · exact pow_pos (by omega) _
  · have hxy := (Finset.mem_Icc.mp hy).1
    exact pow_pos (by omega) _

lemma constFactorSigned_not_dvd {k P : ℕ} (hP : Nat.Prime P) (hgt : k + 1 < P) :
    ¬ P ∣ constFactorSigned k := by
  unfold constFactorSigned
  intro hdvd
  rw [hP.prime.dvd_finset_prod_iff] at hdvd
  obtain ⟨x, hx, hdvd2⟩ := hdvd
  rw [hP.prime.dvd_finset_prod_iff] at hdvd2
  obtain ⟨y, hy, hdvd3⟩ := hdvd2
  have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
  have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hy
  split_ifs at hdvd3 with hpar
  · have hd := hP.dvd_of_dvd_pow hdvd3
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · exact hP.not_dvd_one hdvd3

lemma constFactorSignless_not_dvd {k P : ℕ} (hP : Nat.Prime P) (hgt : 2 * k + 1 < P) :
    ¬ P ∣ constFactorSignless k := by
  unfold constFactorSignless
  intro hdvd
  rw [hP.prime.dvd_finset_prod_iff] at hdvd
  obtain ⟨x, hx, hdvd2⟩ := hdvd
  rw [hP.prime.dvd_finset_prod_iff] at hdvd2
  obtain ⟨y, hy, hdvd3⟩ := hdvd2
  have hxk : x ≤ k := by have := Finset.mem_range.mp hx; omega
  have ⟨hxy, hyk⟩ := Finset.mem_Icc.mp hy
  split_ifs at hdvd3 with hpar
  · have hd := hP.dvd_of_dvd_pow hdvd3
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  · have hd := hP.dvd_of_dvd_pow hdvd3
    have hle := Nat.le_of_dvd (by omega) hd
    omega

/-- Generic field-polymorphic block-induction proving full rank of `tropicalBs signed N k s` over any field `K`
whenever all square determinants `tropicalBsColex signed k' s` for `k' ≤ min k (N - k - 1)` are nonzero. -/
theorem tropicalBs_full_rank_field {K : Type*} [Field K] (signed : Bool) (N k : ℕ) (hk : k < N) (s : K)
    (hdet : ∀ k' : ℕ, k' ≤ min k (N - k - 1) → (tropicalBsColex signed k' s).det ≠ 0) :
    (tropicalBs signed N k s).rank = min (Nat.choose N (k + 1)) (Nat.choose N k) := by
  -- Prove injectivity when `N ≥ 2k + 1` and surjectivity (transpose injectivity) when `N ≤ 2k + 1` by induction on `N`!
  have hboth : ∀ N k, k < N →
      (∀ k', k' ≤ min k (N - k - 1) → (tropicalBsColex signed k' s).det ≠ 0) →
      (2 * k + 1 ≤ N → Function.Injective (tropicalBs signed N k s).mulVecLin) ∧
      (N ≤ 2 * k + 1 → Function.Injective (tropicalBs signed N k s)ᵀ.mulVecLin) := by
    intro N
    induction N with
    | zero => intro _ hk0; omega
    | succ M ih =>
      intro k hkM hdetM
      -- Helper: if `N = 2k + 1`, square determinant `≠ 0` gives BOTH injectivity and transpose injectivity!
      by_cases hsq : M = 2 * k
      · subst hsq
        have hd : (tropicalBsColex signed k s).det ≠ 0 := hdetM k (by omega)
        have hch : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
        let eR : Fin (Nat.choose (2 * k + 1) k) ≃ SubFin (2 * k + 1) (k + 1) :=
          (finCongr hch.symm).trans (colexEquiv (2 * k + 1) (k + 1))
        let eC : Fin (Nat.choose (2 * k + 1) k) ≃ SubFin (2 * k + 1) k := colexEquiv (2 * k + 1) k
        have hre : tropicalBsColex signed k s = (tropicalBs signed (2 * k + 1) k s).submatrix eR eC := by
          ext i j; rfl
        constructor
        · intro _ v₁ v₂ hv
          have hv0 : (tropicalBs signed (2 * k + 1) k s).mulVec (v₁ - v₂) = 0 := by
            change (tropicalBs signed (2 * k + 1) k s).mulVecLin (v₁ - v₂) = 0
            rw [map_sub, hv, sub_self]
          have hw0 : (tropicalBsColex signed k s).mulVec ((v₁ - v₂) ∘ eC) = 0 := by
            ext i; simp only [Matrix.mulVec, dotProduct, hre, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
            rw [Equiv.sum_comp eC (fun I => tropicalBs signed (2 * k + 1) k s (eR i) I * (v₁ - v₂) I)]
            exact congrFun hv0 (eR i)
          have h0 := Matrix.eq_zero_of_mulVec_eq_zero hd hw0
          exact sub_eq_zero.mp (funext fun I => by simpa using congrFun h0 (eC.symm I))
        · intro _ v₁ v₂ hv
          have hv0 : (tropicalBs signed (2 * k + 1) k s)ᵀ.mulVec (v₁ - v₂) = 0 := by
            change (tropicalBs signed (2 * k + 1) k s)ᵀ.mulVecLin (v₁ - v₂) = 0
            rw [map_sub, hv, sub_self]
          have hw0 : (tropicalBsColex signed k s)ᵀ.mulVec ((v₁ - v₂) ∘ eR) = 0 := by
            ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hre, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
            rw [Equiv.sum_comp eR (fun J => tropicalBs signed (2 * k + 1) k s J (eC j) * (v₁ - v₂) J)]
            exact congrFun hv0 (eC j)
          have hdT : (tropicalBsColex signed k s)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
          have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdT hw0
          exact sub_eq_zero.mp (funext fun J => by simpa using congrFun h0 (eR.symm J))
      · -- Non-square: either `k = 0`, `k = M`, or `1 ≤ k ≤ M - 1` (use `2 × 2` block lower-triangular split by `Fin.last M`).
        have h01 : (tropicalBsColex signed 0 s).det = s := by
          rw [Matrix.det_fin_one]
          have hJ : (colexEquiv 1 1 (0 : Fin 1)).1 = {0} := by
            have hu : (colexEquiv 1 1 (0 : Fin 1)).1 = Finset.univ :=
              Finset.eq_univ_of_card (colexEquiv 1 1 (0 : Fin 1)).1 (by rw [(colexEquiv 1 1 (0 : Fin 1)).2]; decide)
            rw [hu]; ext x; fin_cases x; simp
          have hI : (colexEquiv 1 0 (0 : Fin 1)).1 = ∅ :=
            Finset.card_eq_zero.mp (colexEquiv 1 0 (0 : Fin 1)).2
          simp only [tropicalBsColex, tropicalBs, Nat.mul_zero, Nat.zero_add, Fin.cast_refl, id_eq, hJ, hI,
            Finset.empty_subset, ↓reduceDIte, Finset.sdiff_empty, Finset.sum_singleton]
          split_ifs <;> simp [posIn, missingBelow]
        by_cases hk0 : k = 0
        · subst hk0
          have hs0 : s ≠ 0 := by
            have hd0 := hdetM 0 (by omega)
            rwa [h01] at hd0
          constructor
          · intro _ v₁ v₂ hv
            have hv0 : (tropicalBs signed (M + 1) 0 s).mulVec (v₁ - v₂) = 0 := by
              change (tropicalBs signed (M + 1) 0 s).mulVecLin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
            let J0 : SubFin (M + 1) 1 := ⟨{⟨0, Nat.succ_pos M⟩}, by simp⟩
            let I0 : SubFin (M + 1) 0 := ⟨∅, rfl⟩
            have hrow := congrFun hv0 J0
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
            rw [Finset.sum_eq_single I0] at hrow
            · have hE : tropicalBs signed (M + 1) 0 s J0 I0 = s := by
                simp [tropicalBs, J0, I0, posIn, missingBelow]
              rw [hE] at hrow
              have hz : (v₁ - v₂) I0 = 0 := (mul_eq_zero.mp hrow).resolve_left hs0
              exact sub_eq_zero.mp (funext fun I => by
                have : I = I0 := Subtype.ext (Finset.card_eq_zero.mp I.2)
                rw [this, hz]; rfl)
            · intro I _ hne; exact absurd (Subtype.ext (Finset.card_eq_zero.mp I.2)) hne
            · intro h; exact absurd (Finset.mem_univ I0) h
          · intro hle; omega
        · by_cases hk_top : k = M
          · subst k
            have hs0 : s ≠ 0 := by
              have hd0 := hdetM 0 (by omega)
              rwa [h01] at hd0
            constructor
            · intro hge; omega
            · intro _ v₁ v₂ hv
              have hv0 : (tropicalBs signed (M + 1) M s)ᵀ.mulVec (v₁ - v₂) = 0 := by
                change (tropicalBs signed (M + 1) M s)ᵀ.mulVecLin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
              let J0 : SubFin (M + 1) (M + 1) := ⟨Finset.univ, by simp⟩
              let I0 : SubFin (M + 1) M := ⟨Finset.univ.erase ⟨0, Nat.succ_pos M⟩, by simp⟩
              have hrow := congrFun hv0 I0
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
              rw [Finset.sum_eq_single J0] at hrow
              · have hE : tropicalBs signed (M + 1) M s J0 I0 = s := by
                  have hsub : I0.1 ⊆ J0.1 := Finset.subset_univ _
                  have hsdiff : J0.1 \ I0.1 = {⟨0, Nat.succ_pos M⟩} := by
                    ext x; simp [J0, I0, Finset.mem_sdiff, Finset.mem_erase]
                  simp [tropicalBs, hsub, hsdiff, posIn, missingBelow, J0]
                rw [hE] at hrow
                have hz : (v₁ - v₂) J0 = 0 := (mul_eq_zero.mp hrow).resolve_left hs0
                exact sub_eq_zero.mp (funext fun J => by
                  have : J = J0 := Subtype.ext (Finset.eq_univ_of_card J.1 (by rw [J.2, Fintype.card_fin]))
                  rw [this, hz]; rfl)
              · intro J _ hne
                exact absurd (Subtype.ext (Finset.eq_univ_of_card J.1 (by rw [J.2, Fintype.card_fin]))) hne
              · intro h; exact absurd (Finset.mem_univ J0) h
          · -- Interior case `1 ≤ k < M` and `M ≠ 2k`: split `Fin (M + 1)` by membership of `Fin.last M`!
            have hk1 : 1 ≤ k := by omega
            have hk_lt_M : k < M := by omega
            -- Block helpers: embedding `SubFin M j ↪ SubFin (M + 1) j` (`not last`) and `SubFin M (j - 1) ↪ SubFin (M + 1) j` (`has last`).
            let emb0 : ∀ j, SubFin M j → SubFin (M + 1) j := fun j S =>
              ⟨S.1.map Fin.castSuccEmb, by rw [Finset.card_map, S.2]⟩
            let emb1 : ∀ j, SubFin M j → SubFin (M + 1) (j + 1) := fun j S =>
              ⟨insert (Fin.last M) (S.1.map Fin.castSuccEmb), by
                rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, S.2]⟩
            -- Entry preservation on the two diagonal blocks `(emb0, emb0)` and `(emb1, emb1)` and vanishing on `(emb0, emb1)`.
            have hmiss_c : ∀ (S : Finset (Fin M)) (x : Fin M),
                missingBelow (S.map Fin.castSuccEmb) x.castSucc = missingBelow S x := by
              intro S x; simp only [missingBelow]
              refine Finset.card_bij (fun (u : Fin (M + 1)) hu => (⟨u.1, lt_trans (Finset.mem_filter.mp hu).2.2 x.2⟩ : Fin M))
                (fun u hu => by
                  have ⟨_, huS, hlt⟩ := Finset.mem_filter.mp hu
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => huS (Finset.mem_map.mpr ⟨_, hm, Fin.ext rfl⟩), hlt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun v hv => by
                  have ⟨_, hvS, hlt⟩ := Finset.mem_filter.mp hv
                  refine ⟨v.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ?_, hlt⟩, Fin.ext rfl⟩
                  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hm; exact hvS (Fin.castSucc_injective M heq ▸ hw))
            have hmiss_i : ∀ (S : Finset (Fin M)) (x : Fin M),
                missingBelow (insert (Fin.last M) (S.map Fin.castSuccEmb)) x.castSucc = missingBelow S x := by
              intro S x; rw [← hmiss_c S x]; simp only [missingBelow]; congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
              exact ⟨fun ⟨⟨_, h2⟩, hlt⟩ => ⟨h2, hlt⟩,
                     fun ⟨h2, hlt⟩ => ⟨⟨fun heq => by rw [heq] at hlt; exact not_lt_of_ge (le_of_lt x.2) hlt, h2⟩, hlt⟩⟩
            have hpos_c : ∀ (S : Finset (Fin M)) (x : Fin M),
                posIn (S.map Fin.castSuccEmb) x.castSucc = posIn S x := by
              intro S x; simp only [posIn]
              refine Finset.card_bij (fun (u : Fin (M + 1)) hu => (⟨u.1, lt_trans (Finset.mem_filter.mp hu).2 x.2⟩ : Fin M))
                (fun u hu => by
                  have ⟨huS, hlt⟩ := Finset.mem_filter.mp hu
                  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp huS
                  exact Finset.mem_filter.mpr ⟨by convert hw using 1; exact Fin.ext (by simpa using congrArg Fin.val heq.symm), hlt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun v hv => by
                  have ⟨hvS, hlt⟩ := Finset.mem_filter.mp hv
                  exact ⟨v.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hvS, hlt⟩, Fin.ext rfl⟩)
            have hpos_i : ∀ (S : Finset (Fin M)) (x : Fin M),
                posIn (insert (Fin.last M) (S.map Fin.castSuccEmb)) x.castSucc = posIn S x := by
              intro S x; rw [← hpos_c S x]; simp only [posIn]; congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h1, hlt⟩ => ⟨h1.resolve_left (fun heq => by rw [heq] at hlt; exact not_lt_of_ge (le_of_lt x.2) hlt), hlt⟩,
                     fun ⟨h1, hlt⟩ => ⟨Or.inr h1, hlt⟩⟩
            have hdiag0 : ∀ (J : SubFin M (k + 1)) (I : SubFin M k),
                tropicalBs signed (M + 1) k s (emb0 (k + 1) J) (emb0 k I) = tropicalBs signed M k s J I := by
              intro J I
              simp only [tropicalBs, emb0]
              have hiff : I.1.map Fin.castSuccEmb ⊆ J.1.map Fin.castSuccEmb ↔ I.1 ⊆ J.1 :=
                Finset.map_subset_map
              by_cases hsub : I.1 ⊆ J.1
              · rw [dif_pos (hiff.mpr hsub), dif_pos hsub]
                have hsdiff : J.1.map Fin.castSuccEmb \ I.1.map Fin.castSuccEmb = (J.1 \ I.1).map Fin.castSuccEmb := by
                  ext u; simp only [Finset.mem_sdiff, Finset.mem_map, Fin.castSuccEmb_apply]
                  constructor
                  · rintro ⟨⟨x, hx, hxu⟩, hn⟩; subst hxu; exact ⟨x, ⟨hx, fun hI => hn ⟨x, hI, rfl⟩⟩, rfl⟩
                  · rintro ⟨x, ⟨hxJ, hxI⟩, hxu⟩; subst hxu
                    exact ⟨⟨x, hxJ, rfl⟩, fun ⟨y, hyI, heq⟩ => hxI (Fin.castSucc_injective M heq ▸ hyI)⟩
                rw [hsdiff, Finset.sum_map]
                refine Finset.sum_congr rfl fun a _ => by simp [hpos_c, hmiss_c]
              · rw [dif_neg (mt hiff.mp hsub), dif_neg hsub]
            have hdiag1 : ∀ (J : SubFin M k) (I : SubFin M (k - 1)),
                tropicalBs signed (M + 1) k s (emb1 k J) ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩ =
                  tropicalBs signed M (k - 1) s ⟨J.1, by rw [J.2]; omega⟩ I := by
              intro J I
              simp only [tropicalBs, emb1]
              have hiff : insert (Fin.last M) (I.1.map Fin.castSuccEmb) ⊆ insert (Fin.last M) (J.1.map Fin.castSuccEmb) ↔
                  I.1 ⊆ J.1 := by
                constructor
                · intro h x hx
                  have hm := h (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))
                  rcases Finset.mem_insert.mp hm with hl | hmap
                  · exact absurd hl (Fin.castSucc_ne_last x)
                  · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmap; exact Fin.castSucc_injective M heq ▸ hy
                · intro h u hu
                  rcases Finset.mem_insert.mp hu with rfl | hmap
                  · exact Finset.mem_insert_self _ _
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hmap
                    exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (h hx))
              by_cases hsub : I.1 ⊆ J.1
              · rw [dif_pos (hiff.mpr hsub), dif_pos hsub]
                have hsdiff : insert (Fin.last M) (J.1.map Fin.castSuccEmb) \ insert (Fin.last M) (I.1.map Fin.castSuccEmb) =
                    (J.1 \ I.1).map Fin.castSuccEmb := by
                  ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, not_or]
                  constructor
                  · rintro ⟨rfl | ⟨x, hx, hxu⟩, hne, hn⟩
                    · exact absurd rfl hne
                    · subst hxu; exact ⟨x, ⟨hx, fun hI => hn ⟨x, hI, rfl⟩⟩, rfl⟩
                  · rintro ⟨x, ⟨hxJ, hxI⟩, hxu⟩
                    subst hxu
                    exact ⟨Or.inr ⟨x, hxJ, rfl⟩, Fin.castSucc_ne_last x, fun ⟨y, hyI, heq⟩ => hxI (Fin.castSucc_injective M heq ▸ hyI)⟩
                rw [hsdiff, Finset.sum_map]
                refine Finset.sum_congr rfl fun a _ => by simp [hpos_i, hmiss_i]
              · rw [dif_neg (mt hiff.mp hsub), dif_neg hsub]
            have hzero12 : ∀ (J : SubFin M (k + 1)) (I : SubFin (M + 1) k),
                Fin.last M ∈ I.1 → tropicalBs signed (M + 1) k s (emb0 (k + 1) J) I = 0 := by
              intro J I hlast
              simp only [tropicalBs, emb0]
              rw [dif_neg]
              intro hsub
              obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (hsub hlast)
              exact Fin.castSucc_ne_last x hx
            have hsplit0 : ∀ (j : ℕ) (S : SubFin (M + 1) j), Fin.last M ∉ S.1 →
                ∃ S0 : SubFin M j, emb0 j S0 = S := by
              intro j S hnot
              let S0 : Finset (Fin M) := S.1.attach.image fun x => ⟨x.1.1, by
                have hne : x.1.1 ≠ M := fun heq => hnot ((Fin.ext heq : x.1 = Fin.last M) ▸ x.2)
                have := x.1.2; omega⟩
              have hmap : S0.map Fin.castSuccEmb = S.1 := by
                ext u; simp only [S0, Finset.mem_map, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Fin.castSuccEmb_apply]
                constructor
                · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩; exact hz
                · intro hu
                  have hne : u.1 ≠ M := fun heq => hnot ((Fin.ext heq : u = Fin.last M) ▸ hu)
                  exact ⟨⟨u.1, by have := u.2; omega⟩, ⟨u, hu, rfl⟩, Fin.ext rfl⟩
              have hcard : S0.card = j := by have := congrArg Finset.card hmap; rw [Finset.card_map, S.2] at this; exact this
              exact ⟨⟨S0, hcard⟩, Subtype.ext hmap⟩
            have hsplit1 : ∀ (j : ℕ) (hj : 1 ≤ j) (S : SubFin (M + 1) j), Fin.last M ∈ S.1 →
                ∃ S0 : SubFin M (j - 1), (emb1 (j - 1) S0).1 = S.1 := by
              intro j hj S hmem
              let Se := S.1.erase (Fin.last M)
              let S0 : Finset (Fin M) := Se.attach.image fun x => ⟨x.1.1, by
                have hne : x.1.1 ≠ M := fun heq => (Finset.mem_erase.mp x.2).1 (Fin.ext heq)
                have := x.1.2; omega⟩
              have hmap : insert (Fin.last M) (S0.map Fin.castSuccEmb) = S.1 := by
                ext u; simp only [S0, Se, Finset.mem_insert, Finset.mem_map, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, true_and, Finset.mem_erase, Fin.castSuccEmb_apply]
                constructor
                · rintro (rfl | ⟨v, ⟨z, ⟨_, hz⟩, rfl⟩, rfl⟩)
                  · exact hmem
                  · exact hz
                · intro hu
                  by_cases heq : u = Fin.last M
                  · exact Or.inl heq
                  · have hne : u.1 ≠ M := fun h => heq (Fin.ext h)
                    exact Or.inr ⟨⟨u.1, by have := u.2; omega⟩, ⟨u, ⟨heq, hu⟩, rfl⟩, Fin.ext rfl⟩
              have hcard : S0.card = j - 1 := by
                have := congrArg Finset.card hmap
                rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, S.2] at this; omega
              exact ⟨⟨S0, hcard⟩, hmap⟩
            constructor
            · -- Tall case `2k + 1 ≤ M + 1` (and `M ≠ 2k`, so `2k + 1 ≤ M`): both `B_s(M, k)` and `B_s(M, k-1)` are injective!
              intro hge v₁ v₂ hv
              have htall : 2 * k + 1 ≤ M := by omega
              have hB0_inj := (ih k hk_lt_M (fun k' hk' => hdetM k' (by omega))).1 htall
              have hB1_inj := (ih (k - 1) (by omega) (fun k' hk' => hdetM k' (by omega))).1 (by omega)
              have hv0 : (tropicalBs signed (M + 1) k s).mulVec (v₁ - v₂) = 0 := by
                change (tropicalBs signed (M + 1) k s).mulVecLin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
              set w := v₁ - v₂
              have hw0_top : ∀ I : SubFin M k, w (emb0 k I) = 0 := by
                have hmv : (tropicalBs signed M k s).mulVec (fun I : SubFin M k => w (emb0 k I)) = 0 := by
                  ext J
                  have hrow := congrFun hv0 (emb0 (k + 1) J)
                  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
                  rw [← hrow]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun I : SubFin (M + 1) k => Fin.last M ∉ I.1))]
                  · refine Finset.sum_bij (fun I _ => emb0 k I) ?_ ?_ ?_ ?_
                    · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb0]⟩
                    · intro I₁ _ I₂ _ heq
                      apply Subtype.ext; ext x
                      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) x.castSucc
                      simpa [emb0] using h
                    · intro I hI
                      obtain ⟨I0, hI0⟩ := hsplit0 k I (Finset.mem_filter.mp hI).2
                      exact ⟨I0, Finset.mem_univ _, hI0⟩
                    · intro I _; rw [hdiag0]
                  · intro I _ hnot
                    have hmem : Fin.last M ∈ I.1 := by simpa using hnot
                    rw [hzero12 J I hmem, zero_mul]
                have h0 : (fun I : SubFin M k => w (emb0 k I)) = 0 :=
                  hB0_inj (by change (tropicalBs signed M k s).mulVecLin _ = (tropicalBs signed M k s).mulVecLin 0; rw [map_zero]; exact hmv)
                intro I; exact congrFun h0 I
              have hw0_bot : ∀ I : SubFin M (k - 1),
                  w ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩ = 0 := by
                have hmv : (tropicalBs signed M (k - 1) s).mulVec
                    (fun I : SubFin M (k - 1) => w ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩) = 0 := by
                  ext J
                  let J' : SubFin M k := ⟨J.1, by rw [J.2]; omega⟩
                  have hrow := congrFun hv0 (emb1 k J')
                  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
                  rw [← hrow]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun I : SubFin (M + 1) k => Fin.last M ∈ I.1))]
                  · refine Finset.sum_bij (fun I _ => ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩) ?_ ?_ ?_ ?_
                    · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb1]⟩
                    · intro I₁ _ I₂ _ heq
                      apply Subtype.ext; ext x
                      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) x.castSucc
                      simpa [emb1, Fin.castSucc_ne_last] using h
                    · intro I hI
                      obtain ⟨I0, hI0⟩ := hsplit1 k hk1 I (Finset.mem_filter.mp hI).2
                      exact ⟨I0, Finset.mem_univ _, Subtype.ext hI0⟩
                    · intro I _; rw [hdiag1 J' I]
                  · intro I _ hnot
                    have hnot' : Fin.last M ∉ I.1 := by simpa using hnot
                    obtain ⟨I0, hI0⟩ := hsplit0 k I hnot'
                    rw [← hI0, hw0_top, mul_zero]
                have h0 : (fun I : SubFin M (k - 1) => w ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩) = 0 :=
                  hB1_inj (by change (tropicalBs signed M (k - 1) s).mulVecLin _ = (tropicalBs signed M (k - 1) s).mulVecLin 0; rw [map_zero]; exact hmv)
                intro I; exact congrFun h0 I
              exact sub_eq_zero.mp (funext fun I => by
                by_cases hlast : Fin.last M ∈ I.1
                · obtain ⟨I0, hI0⟩ := hsplit1 k hk1 I hlast
                  have hIeq : I = ⟨(emb1 (k - 1) I0).1, by rw [(emb1 (k - 1) I0).2]; omega⟩ := Subtype.ext hI0.symm
                  rw [hIeq]; exact hw0_bot I0
                · obtain ⟨I0, hI0⟩ := hsplit0 k I hlast
                  rw [← hI0]; exact hw0_top I0)
            · -- Wide case `M + 1 ≤ 2k + 1` (and `M ≠ 2k`, so `M ≤ 2k - 1`): both `B_s(M, k)ᵀ` and `B_s(M, k-1)ᵀ` are injective!
              intro hle v₁ v₂ hv
              have hwide : M ≤ 2 * (k - 1) + 1 := by omega
              have hB0_surj := (ih k hk_lt_M (fun k' hk' => hdetM k' (by omega))).2 (by omega)
              have hB1_surj := (ih (k - 1) (by omega) (fun k' hk' => hdetM k' (by omega))).2 hwide
              have hv0 : (tropicalBs signed (M + 1) k s)ᵀ.mulVec (v₁ - v₂) = 0 := by
                change (tropicalBs signed (M + 1) k s)ᵀ.mulVecLin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
              set w := v₁ - v₂
              have hw0_bot : ∀ J : SubFin M k, w (emb1 k J) = 0 := by
                have hmv : (tropicalBs signed M (k - 1) s)ᵀ.mulVec
                    (fun J : SubFin M (k - 1 + 1) => w (emb1 k ⟨J.1, by rw [J.2]; omega⟩)) = 0 := by
                  ext I
                  have hrow := congrFun hv0 ⟨(emb1 (k - 1) I).1, by rw [(emb1 (k - 1) I).2]; omega⟩
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow ⊢
                  rw [← hrow]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun J : SubFin (M + 1) (k + 1) => Fin.last M ∈ J.1))]
                  · refine Finset.sum_bij (fun J _ => emb1 k ⟨J.1, by rw [J.2]; omega⟩) ?_ ?_ ?_ ?_
                    · intro J _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb1]⟩
                    · intro J₁ _ J₂ _ heq
                      apply Subtype.ext; ext x
                      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) x.castSucc
                      simpa [emb1, Fin.castSucc_ne_last] using h
                    · intro J hJ
                      obtain ⟨J0, hJ0⟩ := hsplit1 (k + 1) (by omega) J (Finset.mem_filter.mp hJ).2
                      exact ⟨⟨J0.1, by rw [J0.2]; omega⟩, Finset.mem_univ _, Subtype.ext hJ0⟩
                    · intro J _; rw [hdiag1 ⟨J.1, by rw [J.2]; omega⟩ I]
                  · intro J _ hnot
                    have hnot' : Fin.last M ∉ J.1 := by simpa using hnot
                    obtain ⟨J0, hJ0⟩ := hsplit0 (k + 1) J hnot'
                    rw [← hJ0, hzero12 J0 _ (by simp [emb1]), zero_mul]
                have h0 : (fun J : SubFin M (k - 1 + 1) => w (emb1 k ⟨J.1, by rw [J.2]; omega⟩)) = 0 :=
                  hB1_surj (by change (tropicalBs signed M (k - 1) s)ᵀ.mulVecLin _ = (tropicalBs signed M (k - 1) s)ᵀ.mulVecLin 0; rw [map_zero]; exact hmv)
                intro J; exact congrFun h0 ⟨J.1, by rw [J.2]; omega⟩
              have hw0_top : ∀ J : SubFin M (k + 1), w (emb0 (k + 1) J) = 0 := by
                have hmv : (tropicalBs signed M k s)ᵀ.mulVec (fun J : SubFin M (k + 1) => w (emb0 (k + 1) J)) = 0 := by
                  ext I
                  have hrow := congrFun hv0 (emb0 k I)
                  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow ⊢
                  rw [← hrow]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun J : SubFin (M + 1) (k + 1) => Fin.last M ∉ J.1))]
                  · refine Finset.sum_bij (fun J _ => emb0 (k + 1) J) ?_ ?_ ?_ ?_
                    · intro J _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [emb0]⟩
                    · intro J₁ _ J₂ _ heq
                      apply Subtype.ext; ext x
                      have h := Finset.ext_iff.mp (congrArg Subtype.val heq) x.castSucc
                      simpa [emb0] using h
                    · intro J hJ
                      obtain ⟨J0, hJ0⟩ := hsplit0 (k + 1) J (Finset.mem_filter.mp hJ).2
                      exact ⟨J0, Finset.mem_univ _, hJ0⟩
                    · intro J _; rw [hdiag0 J I]
                  · intro J _ hnot
                    have hmem : Fin.last M ∈ J.1 := by simpa using hnot
                    obtain ⟨J0, hJ0⟩ := hsplit1 (k + 1) (by omega) J hmem
                    have hJeq : J = emb1 k ⟨J0.1, by rw [J0.2]; omega⟩ := Subtype.ext hJ0.symm
                    rw [hJeq, hw0_bot ⟨J0.1, by rw [J0.2]; omega⟩, mul_zero]
                have h0 : (fun J : SubFin M (k + 1) => w (emb0 (k + 1) J)) = 0 :=
                  hB0_surj (by change (tropicalBs signed M k s)ᵀ.mulVecLin _ = (tropicalBs signed M k s)ᵀ.mulVecLin 0; rw [map_zero]; exact hmv)
                intro J; exact congrFun h0 J
              exact sub_eq_zero.mp (funext fun J => by
                by_cases hlast : Fin.last M ∈ J.1
                · obtain ⟨J0, hJ0⟩ := hsplit1 (k + 1) (by omega) J hlast
                  have hJeq : J = emb1 k ⟨J0.1, by rw [J0.2]; omega⟩ := Subtype.ext hJ0.symm
                  rw [hJeq]; exact hw0_bot ⟨J0.1, by rw [J0.2]; omega⟩
                · obtain ⟨J0, hJ0⟩ := hsplit0 (k + 1) J hlast
                  rw [← hJ0]; exact hw0_top J0)
  have hcard_sf : ∀ n j, Fintype.card (SubFin n j) = Nat.choose n j := fun n j => by
    have heq : SubFin n j ≃ Finset.powersetCard j (univ : Finset (Fin n)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hres := hboth N k hk hdet
  by_cases hle : 2 * k + 1 ≤ N
  · have hinj := hres.1 hle
    have hrk : (tropicalBs signed N k s).rank = Fintype.card (SubFin N k) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (tropicalBs signed N k s).mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi] at hrn
      exact hrn
    have hch_le : Nat.choose N k ≤ Nat.choose N (k + 1) := by
      have h1 := Nat.choose_succ_right_eq N k
      have : k + 1 ≤ N - k := by omega
      nlinarith
    rw [hrk, hcard_sf, min_eq_right hch_le]
  · have hge : N ≤ 2 * k + 1 := by omega
    have hinj := hres.2 hge
    have hrk : (tropicalBs signed N k s)ᵀ.rank = Fintype.card (SubFin N (k + 1)) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (tropicalBs signed N k s)ᵀ.mulVecLin
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi] at hrn
      exact hrn
    have hch_le : Nat.choose N (k + 1) ≤ Nat.choose N k := by
      have h1 := Nat.choose_succ_right_eq N k
      have : N - k ≤ k + 1 := by omega
      nlinarith
    rw [← Matrix.rank_transpose, hrk, hcard_sf, min_eq_left hch_le]

/-- **Theorem 3.10(1) (Unconditional full rank of `B_s(N, k)` over `ℂ`).** -/
theorem tropicalBs_full_rank_C (signed : Bool) (N k : ℕ) (hk : k < N) (s : ℂ)
    (hs : if signed then ∀ t ≤ min k (N - k - 1), s ≠ -(t : ℂ)
          else (∀ t ≤ min k (N - k - 1), s ≠ -(t : ℂ)) ∧
               (∀ t < min k (N - k - 1), 2 * s ≠ -((2 * t + 1 : ℕ) : ℂ))) :
    (tropicalBs signed N k s).rank = min (Nat.choose N (k + 1)) (Nat.choose N k) := by
  refine tropicalBs_full_rank_field signed N k hk s fun k' hk' => ?_
  cases signed with
  | true =>
    simp only [↓reduceIte] at hs
    rw [det_tropicalBs_signed]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (constFactorSigned_pos k').ne')) ?_
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun t ht => ?_)
    have htle : t ≤ min k (N - k - 1) := by have := Finset.mem_range.mp ht; omega
    intro h0; exact hs t htle (eq_neg_of_add_eq_zero_left h0)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [det_tropicalBs_signless]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (constFactorSignless_pos k').ne')) ?_
    refine pow_ne_zero _ (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t ht => ?_) (Finset.prod_ne_zero_iff.mpr fun t ht => ?_))
    · have htle : t ≤ min k (N - k - 1) := by have := Finset.mem_range.mp ht; omega
      intro h0; exact hs.1 t htle (eq_neg_of_add_eq_zero_left h0)
    · have htlt : t < min k (N - k - 1) := by have := Finset.mem_range.mp ht; omega
      intro h0; exact hs.2 t htlt (eq_neg_of_add_eq_zero_left h0)

/-- **Theorem 3.10(2) (Exact prime-field thresholds at `s = 1`: `P > m + 1` signed, `P > 2m + 1` signless).** -/
theorem tropicalBs_full_rank_ZMod (signed : Bool) (N k P : ℕ) [Fact (Nat.Prime P)] (hk : k < N)
    (hP : if signed then min k (N - k - 1) + 1 < P else 2 * min k (N - k - 1) + 1 < P) :
    (tropicalBs signed N k (1 : ZMod P)).rank = min (Nat.choose N (k + 1)) (Nat.choose N k) := by
  have hPrime : Nat.Prime P := Fact.out
  refine tropicalBs_full_rank_field signed N k hk (1 : ZMod P) fun k' hk' => ?_
  have hcast_ne : ∀ n : ℕ, 0 < n → n < P → (n : ZMod P) ≠ 0 := fun n hpos hlt h0 => by
    have hdvd : P ∣ n := (ZMod.natCast_eq_zero_iff n P).mp h0
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  cases signed with
  | true =>
    simp only [↓reduceIte] at hP
    rw [det_tropicalBs_signed]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) ?_) ?_
    · intro h0; exact constFactorSigned_not_dvd hPrime (by omega) ((ZMod.natCast_eq_zero_iff _ P).mp h0)
    · refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun t ht => ?_)
      have h1 : (1 : ZMod P) + (t : ZMod P) = ((t + 1 : ℕ) : ZMod P) := by push_cast; ring
      rw [h1]
      exact hcast_ne (t + 1) (Nat.succ_pos t) (by have := Finset.mem_range.mp ht; omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hP
    rw [det_tropicalBs_signless]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) ?_) ?_
    · intro h0; exact constFactorSignless_not_dvd hPrime (by omega) ((ZMod.natCast_eq_zero_iff _ P).mp h0)
    · refine pow_ne_zero _ (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t ht => ?_) (Finset.prod_ne_zero_iff.mpr fun t ht => ?_))
      · have h1 : (1 : ZMod P) + (t : ZMod P) = ((t + 1 : ℕ) : ZMod P) := by push_cast; ring
        rw [h1]; exact hcast_ne (t + 1) (Nat.succ_pos t) (by have := Finset.mem_range.mp ht; omega)
      · have h1 : 2 * (1 : ZMod P) + ((2 * t + 1 : ℕ) : ZMod P) = ((2 * t + 3 : ℕ) : ZMod P) := by push_cast; ring
        rw [h1]; exact hcast_ne (2 * t + 3) (by omega) (by have := Finset.mem_range.mp ht; omega)

/-! ## Section 5: Cauchy-Residue Log-Derivative Matrices and Theorem 3.11 -/

/-- Cauchy-residue log-derivative matrix `L(q, p)(α)` (signed or signless):
for `J = I ∪ {a}`, entry `(J, I)` is `(±1)^{pos(a, J)} ∑_{b ∈ Jᶜ} (α_a - α_b)⁻¹`. -/
def logDerivMat (signed : Bool) (q p : ℕ) (α : Fin q → ℂ) :
    Matrix (SubFin q (p + 1)) (SubFin q p) ℂ :=
  fun J I =>
    if I.1 ⊆ J.1 then
      ∑ a ∈ J.1 \ I.1,
        (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) *
          ∑ b ∈ J.1ᶜ, (α a - α b)⁻¹
    else 0

/-- Complement-transpose operator `T_r^{signless}(α)` acting on functions of `r`-subsets of `[q]`. -/
def complementOp (q r : ℕ) (α : Fin q → ℂ) :
    Matrix (SubFin q (r + 1)) (SubFin q r) ℂ :=
  fun M K =>
    if K.1 ⊆ M.1 then
      ∑ a ∈ M.1 \ K.1, ∑ b ∈ K.1, (α a - α b)⁻¹
    else 0

lemma complementOp_eq_transpose_logDeriv {q p r : ℕ} (hqr : p + r + 1 = q) (α : Fin q → ℂ) :
    let eR : SubFin q (r + 1) ≃ SubFin q p :=
      { toFun := fun M => ⟨M.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, M.2]; omega⟩
        invFun := fun I => ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]; omega⟩
        left_inv := fun M => Subtype.ext (compl_compl M.1)
        right_inv := fun I => Subtype.ext (compl_compl I.1) }
    let eC : SubFin q r ≃ SubFin q (p + 1) :=
      { toFun := fun K => ⟨K.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, K.2]; omega⟩
        invFun := fun J => ⟨J.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, J.2]; omega⟩
        left_inv := fun K => Subtype.ext (compl_compl K.1)
        right_inv := fun J => Subtype.ext (compl_compl J.1) }
    ∀ M K, complementOp q r α M K = (logDerivMat false q p α)ᵀ (eR M) (eC K) := by
  intro eR eC M K
  simp only [complementOp, Matrix.transpose_apply, logDerivMat, Bool.false_eq_true, ↓reduceIte, one_mul,
    eR, eC, Equiv.coe_fn_mk]
  have hiff : K.1 ⊆ M.1 ↔ M.1ᶜ ⊆ K.1ᶜ := compl_subset_compl.symm
  by_cases hsub : K.1 ⊆ M.1
  · rw [if_pos hsub, if_pos (hiff.mp hsub)]
    have hsdiff : K.1ᶜ \ M.1ᶜ = M.1 \ K.1 := by ext x; simp [Finset.mem_sdiff]; tauto
    rw [hsdiff, compl_compl]
  · rw [if_neg hsub, if_neg (mt hiff.mpr hsub)]

/-- Minimum missing element `m(S) = min([q] \ S)` (returned as `q` when `S = univ`). -/
def minMissing {q : ℕ} (S : Finset (Fin q)) : ℕ :=
  if h : Sᶜ.Nonempty then (Sᶜ.min' h).1 else q

lemma minMissing_lt_iff {q : ℕ} (S : Finset (Fin q)) :
    minMissing S < q ↔ Sᶜ.Nonempty := by
  unfold minMissing
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Sᶜ.min' h).2⟩
  · exact ⟨fun hlt => absurd hlt (lt_irrefl q), fun hne => absurd hne h⟩

lemma minMissing_mem_compl {q : ℕ} (S : Finset (Fin q)) (h : Sᶜ.Nonempty) :
    (⟨minMissing S, (minMissing_lt_iff S).mpr h⟩ : Fin q) ∈ Sᶜ := by
  simp only [minMissing, h, ↓reduceDIte]
  exact Finset.min'_mem Sᶜ h

lemma minMissing_le_of_notMem {q : ℕ} (S : Finset (Fin q)) {x : Fin q} (hx : x ∉ S) :
    minMissing S ≤ x.1 := by
  have hne : Sᶜ.Nonempty := ⟨x, Finset.mem_compl.mpr hx⟩
  simp only [minMissing, hne, ↓reduceDIte]
  exact Finset.min'_le Sᶜ x (Finset.mem_compl.mpr hx)

lemma mem_of_lt_minMissing {q : ℕ} (S : Finset (Fin q)) {x : Fin q} (hx : x.1 < minMissing S) :
    x ∈ S := by
  by_contra hnot
  have := minMissing_le_of_notMem S hnot
  omega

lemma minMissing_le_card {q : ℕ} (S : Finset (Fin q)) : minMissing S ≤ S.card := by
  have hsub : (Finset.univ.filter fun x : Fin q => x.1 < minMissing S) ⊆ S :=
    fun x hx => mem_of_lt_minMissing S (Finset.mem_filter.mp hx).2
  have hcard : (Finset.univ.filter fun x : Fin q => x.1 < minMissing S).card = minMissing S := by
    have hle : minMissing S ≤ q := by unfold minMissing; split_ifs with h; exact le_of_lt (Sᶜ.min' h).2; exact le_refl q
    have heq : Finset.univ.filter (fun x : Fin q => x.1 < minMissing S) =
        (Finset.range (minMissing S)).attach.image fun t => ⟨t.1, lt_of_lt_of_le (Finset.mem_range.mp t.2) hle⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hx => ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  exact hcard ▸ Finset.card_le_card hsub

/-- Tropical limit matrix `L_0(q, p)` obtained from `L(q, p)(α_t)` as `t → 0⁺`. -/
def tropicalLimitMat (signed : Bool) (q p : ℕ) :
    Matrix (SubFin q (p + 1)) (SubFin q p) ℂ :=
  fun J I =>
    if I.1 ⊆ J.1 ∧ minMissing I.1 = minMissing J.1 then
      ∑ a ∈ J.1 \ I.1,
        (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) * (missingBelow J.1 a : ℂ)
    else 0

/-- Helper bijection between `SubFin (q - m - 1) j` and `{S : SubFin q (j + m) // minMissing S.1 = m}`. -/
private def minMissingPrefix (q m : ℕ) (hm : m < q) : Finset (Fin q) :=
  (Finset.range m).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) hm⟩

private lemma card_minMissingPrefix (q m : ℕ) (hm : m < q) :
    (minMissingPrefix q m hm).card = m := by
  unfold minMissingPrefix
  rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma mem_minMissingPrefix {q m : ℕ} (hm : m < q) (x : Fin q) :
    x ∈ minMissingPrefix q m hm ↔ x.1 < m := by
  simp only [minMissingPrefix, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_range]
  exact ⟨fun ⟨t, ht, h⟩ => h ▸ ht, fun h => ⟨x.1, h, Fin.ext rfl⟩⟩

private def minMissingShift (q m : ℕ) : Fin (q - m - 1) ↪ Fin q :=
  ⟨fun x => ⟨x.1 + m + 1, by have := x.2; omega⟩,
   fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

private def minMissingEquiv (q m j : ℕ) (hm : m < q) (hjm : j + m < q) :
    SubFin (q - m - 1) j ≃ {S : SubFin q (j + m) // minMissing S.1 = m} where
  toFun T :=
    have hdisj : Disjoint (minMissingPrefix q m hm) (T.1.map (minMissingShift q m)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have hlt := (mem_minMissingPrefix hm x).mp h1
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h2
        simp only [minMissingShift, Function.Embedding.coeFn_mk] at hlt; omega
    have hcard : (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m)).card = j + m := by
      rw [Finset.card_union_of_disjoint hdisj, card_minMissingPrefix, Finset.card_map, T.2]; omega
    have hmm : minMissing (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m)) = m := by
      have hm_not : (⟨m, hm⟩ : Fin q) ∉ minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m) := by
        simp only [Finset.mem_union, mem_minMissingPrefix, Finset.mem_map, not_or]
        refine ⟨by omega, fun ⟨y, _, h⟩ => by
          have := congrArg Fin.val h; simp only [minMissingShift, Function.Embedding.coeFn_mk] at this; omega⟩
      have hle := minMissing_le_of_notMem (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m)) hm_not
      have hne : (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m))ᶜ.Nonempty :=
        ⟨⟨m, hm⟩, Finset.mem_compl.mpr hm_not⟩
      have hge : m ≤ minMissing (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m)) := by
        by_contra hlt; push_neg at hlt
        have hmem := minMissing_mem_compl (minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m)) hne
        exact Finset.mem_compl.mp hmem (Finset.mem_union_left _ ((mem_minMissingPrefix hm _).mpr hlt))
      dsimp only at hle; omega
    ⟨⟨minMissingPrefix q m hm ∪ T.1.map (minMissingShift q m), hcard⟩, hmm⟩
  invFun := fun ⟨S, hS⟩ =>
    let T0 : Finset (Fin (q - m - 1)) := (S.1.filter fun x => m < x.1).attach.image fun x =>
      ⟨x.1.1 - m - 1, by have := x.1.2; have := (Finset.mem_filter.mp x.2).2; omega⟩
    have hsplit : minMissingPrefix q m hm ∪ T0.map (minMissingShift q m) = S.1 := by
      ext x
      simp only [Finset.mem_union, mem_minMissingPrefix, T0, Finset.mem_map, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter, minMissingShift, Function.Embedding.coeFn_mk]
      constructor
      · rintro (hlt | ⟨y, ⟨z, ⟨hzS, hzm⟩, rfl⟩, rfl⟩)
        · exact mem_of_lt_minMissing S.1 (by rw [hS]; exact hlt)
        · convert hzS using 1; apply Fin.ext; dsimp only; omega
      · intro hxS
        by_cases hlt : x.1 < m
        · exact Or.inl hlt
        · have hne : x.1 ≠ m := by
            intro heq
            have hneS : S.1ᶜ.Nonempty := (minMissing_lt_iff S.1).mp (by rw [hS]; exact hm)
            have hnot := Finset.mem_compl.mp (minMissing_mem_compl S.1 hneS)
            exact hnot (by convert hxS using 1; apply Fin.ext; exact hS.trans heq.symm)
          exact Or.inr ⟨⟨x.1 - m - 1, by have := x.2; omega⟩, ⟨x, ⟨hxS, by omega⟩, rfl⟩, Fin.ext (by dsimp only; omega)⟩
    have hdisj : Disjoint (minMissingPrefix q m hm) (T0.map (minMissingShift q m)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have hlt := (mem_minMissingPrefix hm x).mp h1
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h2
        simp only [minMissingShift, Function.Embedding.coeFn_mk] at hlt; omega
    have hcard : T0.card = j := by
      have := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj, card_minMissingPrefix, Finset.card_map, S.2] at this; omega
    ⟨T0, hcard⟩
  left_inv T := Subtype.ext (by
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter,
      Finset.mem_union, mem_minMissingPrefix, Finset.mem_map]
    constructor
    · rintro ⟨x, ⟨hlt | ⟨z, hzT, rfl⟩, hxm⟩, hy⟩
      · omega
      · convert hzT using 1; apply Fin.ext
        have := congrArg Fin.val hy; simp only [minMissingShift, Function.Embedding.coeFn_mk] at this ⊢; omega
    · intro hyT
      refine ⟨minMissingShift q m y, ⟨Or.inr ⟨y, hyT, rfl⟩, by simp only [minMissingShift, Function.Embedding.coeFn_mk]; omega⟩,
        Fin.ext (by simp only [minMissingShift, Function.Embedding.coeFn_mk]; omega)⟩)
  right_inv := fun ⟨S, hS⟩ => Subtype.ext (Subtype.ext (by
    ext x
    simp only [Finset.mem_union, mem_minMissingPrefix, Finset.mem_map, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, true_and, Finset.mem_filter, minMissingShift, Function.Embedding.coeFn_mk]
    constructor
    · rintro (hlt | ⟨y, ⟨z, ⟨hzS, hzm⟩, rfl⟩, rfl⟩)
      · exact mem_of_lt_minMissing S.1 (by rw [hS]; exact hlt)
      · convert hzS using 1; apply Fin.ext; dsimp only; omega
    · intro hxS
      by_cases hlt : x.1 < m
      · exact Or.inl hlt
      · have hne : x.1 ≠ m := by
          intro heq
          have hneS : S.1ᶜ.Nonempty := (minMissing_lt_iff S.1).mp (by rw [hS]; exact hm)
          have hnot := Finset.mem_compl.mp (minMissing_mem_compl S.1 hneS)
          exact hnot (by convert hxS using 1; apply Fin.ext; exact hS.trans heq.symm)
        exact Or.inr ⟨⟨x.1 - m - 1, by have := x.2; omega⟩, ⟨x, ⟨hxS, by omega⟩, rfl⟩, Fin.ext (by dsimp only; omega)⟩))

private lemma posIn_minMissingPrefix_union {q m : ℕ} (hm : m < q)
    (S : Finset (Fin (q - m - 1))) (a : Fin (q - m - 1)) :
    posIn (minMissingPrefix q m hm ∪ S.map (minMissingShift q m)) (minMissingShift q m a) =
      m + posIn S a := by
  simp only [posIn]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.filter_true_of_mem, card_minMissingPrefix]
      intro x hx
      have hlt := (mem_minMissingPrefix hm x).mp hx
      simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk]; omega
    · rw [show (S.map (minMissingShift q m)).filter (fun b => b < minMissingShift q m a) =
          (S.filter fun b => b < a).map (minMissingShift q m) by
        ext u; simp only [Finset.mem_filter, Finset.mem_map]; constructor
        · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
          exact ⟨x, ⟨hx, by simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk] at hlt ⊢; omega⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk] at hlt ⊢; omega⟩]
      exact Finset.card_map _
  · exact Finset.disjoint_left.mpr fun x h1 h2 => by
      have hlt := (mem_minMissingPrefix hm x).mp (Finset.mem_filter.mp h1).1
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h2).1
      simp only [minMissingShift, Function.Embedding.coeFn_mk] at hlt; omega

private lemma missingBelow_minMissingPrefix_union {q m : ℕ} (hm : m < q)
    (S : Finset (Fin (q - m - 1))) (a : Fin (q - m - 1)) :
    missingBelow (minMissingPrefix q m hm ∪ S.map (minMissingShift q m)) (minMissingShift q m a) =
      1 + missingBelow S a := by
  simp only [missingBelow]
  have hsplit : Finset.univ.filter (fun c : Fin q => c ∉ minMissingPrefix q m hm ∪ S.map (minMissingShift q m) ∧ c < minMissingShift q m a) =
      insert ⟨m, hm⟩ ((Finset.univ.filter fun c : Fin (q - m - 1) => c ∉ S ∧ c < a).map (minMissingShift q m)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or,
      Finset.mem_insert, Finset.mem_map, mem_minMissingPrefix]
    constructor
    · rintro ⟨⟨hnp, hnj⟩, hlt⟩
      by_cases hcm : c.1 = m
      · exact Or.inl (Fin.ext hcm)
      · refine Or.inr ⟨⟨c.1 - m - 1, by have := c.2; omega⟩, ⟨?_, ?_⟩,
          Fin.ext (by simp only [minMissingShift, Function.Embedding.coeFn_mk]; omega)⟩
        · intro hmem; exact hnj ⟨_, hmem, Fin.ext (by simp only [minMissingShift, Function.Embedding.coeFn_mk]; omega)⟩
        · simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk] at hlt ⊢; omega
    · rintro (rfl | ⟨y, ⟨hyS, hya⟩, rfl⟩)
      · refine ⟨⟨by dsimp only; omega, fun ⟨y, _, heq⟩ => ?_⟩, by simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk]; omega⟩
        have := congrArg Fin.val heq; simp only [minMissingShift, Function.Embedding.coeFn_mk] at this; omega
      · refine ⟨⟨by simp only [minMissingShift, Function.Embedding.coeFn_mk]; omega,
          fun ⟨z, hzS, heq⟩ => hyS ((minMissingShift q m).injective heq ▸ hzS)⟩,
          by simp only [Fin.lt_def, minMissingShift, Function.Embedding.coeFn_mk] at hya ⊢; omega⟩
  rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]; omega
  rintro hmem; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
  have := congrArg Fin.val hy; simp only [minMissingShift, Function.Embedding.coeFn_mk] at this; omega

private lemma matrix_rank_smul_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    {sc : ℂ} (hsc : sc ≠ 0) (M : Matrix α β ℂ) : (sc • M).rank = M.rank := by
  have hrg : LinearMap.range (sc • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨x, hx⟩ => ⟨sc • x, by rwa [Matrix.mulVec_smul]⟩,
           fun ⟨x, hx⟩ => ⟨sc⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hsc, one_smul, hx]⟩⟩
  change Module.finrank ℂ (LinearMap.range (sc • M).mulVecLin) = Module.finrank ℂ (LinearMap.range M.mulVecLin)
  rw [hrg]

private lemma tropicalLimitMat_blk_submatrix_eq (signed : Bool) {q p : ℕ}
    (hp : 1 ≤ p) (hqr : p + 2 ≤ q) (m : Fin (p + 1)) :
    let N' := q - m.1 - 1
    let k' := p - m.1
    let hm_lt : m.1 < q := by omega
    let eR_m : SubFin N' (k' + 1) ≃ {J : SubFin q (p + 1) // minMissing J.1 = m.1} :=
      (minMissingEquiv q m.1 (k' + 1) hm_lt (by omega)).trans
        { toFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
          invFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let eC_m : SubFin N' k' ≃ {I : SubFin q p // minMissing I.1 = m.1} :=
      (minMissingEquiv q m.1 k' hm_lt (by omega)).trans
        { toFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
          invFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let blkMat : Matrix {J : SubFin q (p + 1) // minMissing J.1 = m.1} {I : SubFin q p // minMissing I.1 = m.1} ℂ :=
      fun J I => tropicalLimitMat signed q p J.1 I.1
    let sc : ℂ := if signed then (-1 : ℂ) ^ m.1 else 1
    blkMat.submatrix eR_m eC_m = sc • tropicalBs signed N' k' (1 : ℂ) := by
  classical
  intro N' k' hm_lt eR_m eC_m blkMat sc
  let prefixSet : Finset (Fin q) := minMissingPrefix q m.1 hm_lt
  let shiftEmb : Fin N' ↪ Fin q := minMissingShift q m.1
  ext J' I'
  simp only [Matrix.submatrix_apply, blkMat, tropicalLimitMat, Matrix.smul_apply, smul_eq_mul, tropicalBs]
  have hJm : minMissing (eR_m J').1.1 = m.1 := (eR_m J').2
  have hIm : minMissing (eC_m I').1.1 = m.1 := (eC_m I').2
  have heR_val : (eR_m J').1.1 = prefixSet ∪ J'.1.map shiftEmb := rfl
  have heC_val : (eC_m I').1.1 = prefixSet ∪ I'.1.map shiftEmb := rfl
  have hsub_iff : (eC_m I').1.1 ⊆ (eR_m J').1.1 ↔ I'.1 ⊆ J'.1 := by
    rw [heC_val, heR_val]
    constructor
    · intro h x hx
      have hm := h (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hx))
      rcases Finset.mem_union.mp hm with hp1 | hp2
      · have hlt := (mem_minMissingPrefix hm_lt _).mp hp1
        simp only [shiftEmb, minMissingShift, Function.Embedding.coeFn_mk] at hlt; omega
      · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hp2; exact shiftEmb.injective heq ▸ hy
    · intro h; exact Finset.union_subset_union_right (Finset.map_subset_map.mpr h)
  by_cases hsub : I'.1 ⊆ J'.1
  · rw [if_pos ⟨hsub_iff.mpr hsub, hIm.trans hJm.symm⟩, dif_pos hsub, Finset.mul_sum]
    have hsdiff : (eR_m J').1.1 \ (eC_m I').1.1 = (J'.1 \ I'.1).map shiftEmb := by
      rw [heR_val, heC_val]
      ext u; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, not_or]
      constructor
      · rintro ⟨h1 | ⟨x, hxJ, rfl⟩, hn1, hn2⟩
        · exact absurd h1 hn1
        · exact ⟨x, ⟨hxJ, fun hxI => hn2 ⟨x, hxI, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hxJ, hxI⟩, rfl⟩
        refine ⟨Or.inr ⟨x, hxJ, rfl⟩, ?_, fun ⟨y, hyI, heq⟩ => hxI (shiftEmb.injective heq ▸ hyI)⟩
        intro hp1; have hlt := (mem_minMissingPrefix hm_lt _).mp hp1
        simp only [shiftEmb, minMissingShift, Function.Embedding.coeFn_mk] at hlt; omega
    rw [hsdiff, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [heR_val, posIn_minMissingPrefix_union hm_lt J'.1 a,
      missingBelow_minMissingPrefix_union hm_lt J'.1 a]
    cases signed with
    | true => simp [sc, pow_add]; ring
    | false => simp [sc]
  · rw [if_neg (fun h => hsub (hsub_iff.mp h.1)), dif_neg hsub, mul_zero]

/-- Exact cokernel dimension of the `m`-th diagonal block of `tropicalLimitMat signed q p`. -/
private lemma tropicalLimitMat_blk_ker_finrank (signed : Bool) {q p : ℕ}
    (hp : 1 ≤ p) (hqr : p + 2 ≤ q) (m : Fin (p + 1)) :
    let blkMat : Matrix {J : SubFin q (p + 1) // minMissing J.1 = m.1} {I : SubFin q p // minMissing I.1 = m.1} ℂ :=
      fun J I => tropicalLimitMat signed q p J.1 I.1
    Module.finrank ℂ (LinearMap.ker blkMatᵀ.mulVecLin) =
      Nat.choose (q - m.1 - 1) (p - m.1 + 1) -
        min (Nat.choose (q - m.1 - 1) (p - m.1 + 1)) (Nat.choose (q - m.1 - 1) (p - m.1)) := by
  classical
  intro blkMat
  let N' := q - m.1 - 1
  let k' := p - m.1
  have hm_lt : m.1 < q := by omega
  have hk'N' : k' < N' := by omega
  let eR_m : SubFin N' (k' + 1) ≃ {J : SubFin q (p + 1) // minMissing J.1 = m.1} :=
    (minMissingEquiv q m.1 (k' + 1) hm_lt (by omega)).trans
      { toFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
        invFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let eC_m : SubFin N' k' ≃ {I : SubFin q p // minMissing I.1 = m.1} :=
    (minMissingEquiv q m.1 k' hm_lt (by omega)).trans
      { toFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
        invFun := fun ⟨S, hS⟩ => ⟨⟨S.1, by rw [S.2]; omega⟩, hS⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let sc : ℂ := if signed then (-1 : ℂ) ^ m.1 else 1
  have hsc_ne : sc ≠ 0 := by simp only [sc]; split_ifs <;> norm_num
  have hsub_eq : blkMat.submatrix eR_m eC_m = sc • tropicalBs signed N' k' (1 : ℂ) :=
    tropicalLimitMat_blk_submatrix_eq signed hp hqr m
  have hfull := tropicalBs_full_rank_C signed N' k' hk'N' (1 : ℂ) (by
    cases signed with
    | true =>
      simp only [↓reduceIte]; intro t _ h0
      have : (1 + t : ℝ) = 0 := by exact_mod_cast (by linear_combination h0 : (1 : ℂ) + (t : ℂ) = 0)
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; constructor
      · intro t _ h0
        have : (1 + t : ℝ) = 0 := by exact_mod_cast (by linear_combination h0 : (1 : ℂ) + (t : ℂ) = 0)
        linarith
      · intro t _ h0
        have : (2 + (2 * t + 1) : ℝ) = 0 := by exact_mod_cast (by linear_combination h0 : (2 : ℂ) + ((2 * t + 1 : ℕ) : ℂ) = 0)
        linarith)
  have hrk_blk : blkMat.rank = min (Nat.choose N' (k' + 1)) (Nat.choose N' k') := by
    have h1 : blkMat.rank = (blkMat.submatrix eR_m eC_m).rank := by
      have hre : blkMat.reindex eR_m.symm eC_m.symm = blkMat.submatrix eR_m eC_m := rfl
      rw [← hre, Matrix.rank_reindex]
    rw [h1, hsub_eq, matrix_rank_smul_ne_zero hsc_ne, hfull]
  have hrn := LinearMap.finrank_range_add_finrank_ker blkMatᵀ.mulVecLin
  have hcard_R : Fintype.card {J : SubFin q (p + 1) // minMissing J.1 = m.1} = Nat.choose N' (k' + 1) := by
    rw [← Fintype.card_congr eR_m]
    have heq : SubFin N' (k' + 1) ≃ Finset.powersetCard (k' + 1) (univ : Finset (Fin N')) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Module.finrank_pi, hcard_R] at hrn
  have hrkT : Module.finrank ℂ (LinearMap.range blkMatᵀ.mulVecLin) = blkMat.rank :=
    Matrix.rank_transpose blkMat
  rw [hrkT, hrk_blk] at hrn
  dsimp only [N', k'] at hrn
  omega

/-- Exact rank of the tropical limit matrix `L_0(q, p)` for `1 ≤ r = q - p - 1 ≤ p`:
`rank L_0(q, p) = choose q (p + 1) - C_r`. -/
theorem tropicalLimitMat_rank (signed : Bool) {q p : ℕ} (hp : 1 ≤ p) (hqr : p + 2 ≤ q) (hrp : q - p - 1 ≤ p) :
    (tropicalLimitMat signed q p).rank = Nat.choose q (p + 1) - catalan (q - p - 1) := by
  classical
  let r := q - p - 1
  have hr1 : 1 ≤ r := by omega
  have hqp : p + 1 < q := by omega
  -- `L_0` is block-diagonal across `m ∈ {0, ..., p + 1}` where block `m` consists of sets with `minMissing = m`!
  -- Show `finrank ker L_0ᵀ = C_r` by decomposing `(SubFin q (p + 1) → ℂ)` into blocks `m = 0..p+1`.
  have hker_dim : Module.finrank ℂ (LinearMap.ker (tropicalLimitMat signed q p)ᵀ.mulVecLin) = catalan r := by
    let Rblk (m : Fin (p + 2)) := {J : SubFin q (p + 1) // minMissing J.1 = m.1}
    let Cblk (m : Fin (p + 1)) := {I : SubFin q p // minMissing I.1 = m.1}
    -- Note every `J : SubFin q (p + 1)` has `minMissing J.1 ≤ p + 1`, and every `I : SubFin q p` has `minMissing I.1 ≤ p`!
    have hJm : ∀ J : SubFin q (p + 1), minMissing J.1 < p + 2 := fun J => by
      have := minMissing_le_card J.1; rw [J.2] at this; omega
    have hIm : ∀ I : SubFin q p, minMissing I.1 < p + 1 := fun I => by
      have := minMissing_le_card I.1; rw [I.2] at this; omega
    -- For each `m : Fin (p + 1)`, the `(m, m)` block is `(±1)^m • B_1(q - m - 1, p - m)`.
    let blkMat (m : Fin (p + 1)) : Matrix (Rblk ⟨m.1, by omega⟩) (Cblk m) ℂ :=
      fun J I => tropicalLimitMat signed q p J.1 I.1
    -- Split `ker L_0ᵀ ≃ₗ[ℂ] (∀ m : Fin (p + 1), ker (blkMat m)ᵀ) × (Rblk (Fin.last (p + 1)) → ℂ)`!
    let kerTo : LinearMap.ker (tropicalLimitMat signed q p)ᵀ.mulVecLin →
        (∀ m : Fin (p + 1), LinearMap.ker (blkMat m)ᵀ.mulVecLin) × (Rblk (Fin.last (p + 1)) → ℂ) :=
      fun ⟨v, hv⟩ =>
        (fun m => ⟨fun J => v J.1, by
          rw [LinearMap.mem_ker]; ext I
          have h0 := congrFun hv I.1
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Pi.zero_apply] at h0 ⊢
          rw [← h0]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun J : SubFin q (p + 1) => minMissing J.1 = m.1))]
          · refine Finset.sum_bij (fun (J : Rblk ⟨m.1, by omega⟩) _ => J.1)
              (fun J _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun J hJ => ⟨⟨J, (Finset.mem_filter.mp hJ).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          · intro J _ hnot
            have hne : minMissing I.1.1 ≠ minMissing J.1 := by
              rw [I.2]; intro heq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
            simp [tropicalLimitMat, hne]⟩,
         fun J => v J.1)
    let kerInv : ((∀ m : Fin (p + 1), LinearMap.ker (blkMat m)ᵀ.mulVecLin) × (Rblk (Fin.last (p + 1)) → ℂ)) →
        LinearMap.ker (tropicalLimitMat signed q p)ᵀ.mulVecLin :=
      fun ⟨f, g⟩ =>
        ⟨fun J =>
          if hm : minMissing J.1 < p + 1 then
            (f ⟨minMissing J.1, hm⟩).1 ⟨J, rfl⟩
          else
            g ⟨J, by have := hJm J; simp only [Fin.val_last]; omega⟩, by
          rw [LinearMap.mem_ker]; ext I
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          let m : Fin (p + 1) := ⟨minMissing I.1, hIm I⟩
          have hf := (f m).2
          rw [LinearMap.mem_ker] at hf
          have hfm := congrFun hf ⟨I, rfl⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hfm
          rw [← hfm]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun J : SubFin q (p + 1) => minMissing J.1 = m.1))]
          · symm
            refine Finset.sum_bij (fun (J : Rblk ⟨m.1, by omega⟩) _ => J.1)
              (fun J _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun J hJ => ⟨⟨J, (Finset.mem_filter.mp hJ).2⟩, Finset.mem_univ _, rfl⟩)
              (fun ⟨J, hJ⟩ _ => by
                have hlt : minMissing J.1 < p + 1 := by rw [hJ]; exact m.2
                simp only [hlt, ↓reduceDIte, blkMat]
                congr 1
                have hfeq : ∀ (m₁ m₂ : Fin (p + 1)) (hm : m₁ = m₂) (h1 : minMissing J.1 = m₁.1) (h2 : minMissing J.1 = m₂.1),
                    (f m₁).1 ⟨J, h1⟩ = (f m₂).1 ⟨J, h2⟩ := by intro m₁ m₂ hm; subst hm; intro _ _; rfl
                exact (hfeq ⟨minMissing J.1, hlt⟩ m (Fin.ext hJ) rfl hJ).symm)
          · intro J _ hnot
            have hne : minMissing I.1 ≠ minMissing J.1 := by
              intro heq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
            simp [tropicalLimitMat, hne]⟩
    have hker_iso : Nonempty (LinearMap.ker (tropicalLimitMat signed q p)ᵀ.mulVecLin ≃ₗ[ℂ]
        (∀ m : Fin (p + 1), LinearMap.ker (blkMat m)ᵀ.mulVecLin) × (Rblk (Fin.last (p + 1)) → ℂ)) :=
      ⟨{ toFun := kerTo
         invFun := kerInv
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun J => by
           dsimp only [kerTo, kerInv]
           by_cases hm : minMissing J.1 < p + 1 <;> simp [hm])
         right_inv := fun ⟨f, g⟩ => Prod.ext (funext fun m => Subtype.ext (funext fun ⟨J, hJ⟩ => by
           dsimp only [kerTo, kerInv]
           have hlt : minMissing J.1 < p + 1 := by rw [hJ]; exact m.2
           simp only [hlt, ↓reduceDIte]
           have hfeq : ∀ (m₁ m₂ : Fin (p + 1)) (hm : m₁ = m₂) (h1 : minMissing J.1 = m₁.1) (h2 : minMissing J.1 = m₂.1),
               (f m₁).1 ⟨J, h1⟩ = (f m₂).1 ⟨J, h2⟩ := by intro m₁ m₂ hm; subst hm; intro _ _; rfl
           exact hfeq ⟨minMissing J.1, hlt⟩ m (Fin.ext hJ) rfl hJ))
           (funext fun ⟨J, hJ⟩ => by
             dsimp only [kerTo, kerInv]
             have hnot : ¬ minMissing J.1 < p + 1 := by rw [hJ]; simp [Fin.last]
             simp [hnot]) }⟩
    obtain ⟨kerEquiv⟩ := hker_iso
    -- Compute `Fintype.card (Rblk (Fin.last (p + 1))) = 1` (unique set `{0, ..., p}`).
    have hcard_last : Fintype.card (Rblk (Fin.last (p + 1))) = 1 := by
      let S0 : Finset (Fin q) := Finset.univ.filter fun x : Fin q => x.1 < p + 1
      have hS0_card : S0.card = p + 1 := by
        have heq : S0 = (Finset.range (p + 1)).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) hqp⟩ := by
          ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hx => ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      let J0 : SubFin q (p + 1) := ⟨S0, hS0_card⟩
      have hJ0_m : minMissing J0.1 = p + 1 := by
        have h1 := minMissing_le_card J0.1
        rw [J0.2] at h1
        have hnot : (⟨p + 1, hqp⟩ : Fin q) ∉ J0.1 := by simp [J0, S0]
        have hne : J0.1ᶜ.Nonempty := ⟨⟨p + 1, hqp⟩, Finset.mem_compl.mpr hnot⟩
        have hge : p + 1 ≤ minMissing J0.1 := by
          by_contra hlt; push_neg at hlt
          have hmem := minMissing_mem_compl J0.1 hne
          exact Finset.mem_compl.mp hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        omega
      refine Fintype.card_eq_one_iff.mpr ⟨⟨J0, hJ0_m⟩, fun ⟨J, hJ⟩ => Subtype.ext (Subtype.ext ?_)⟩
      have hsub : J0.1 ⊆ J.1 := fun x hx =>
        mem_of_lt_minMissing J.1 (by rw [hJ]; exact (Finset.mem_filter.mp hx).2)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [J0.2, J.2])).symm
    have hblk_ker : ∀ m : Fin (p + 1),
        Module.finrank ℂ (LinearMap.ker (blkMat m)ᵀ.mulVecLin) =
          Nat.choose (q - m.1 - 1) (p - m.1 + 1) -
            min (Nat.choose (q - m.1 - 1) (p - m.1 + 1)) (Nat.choose (q - m.1 - 1) (p - m.1)) :=
      fun m => tropicalLimitMat_blk_ker_finrank signed hp hqr m
    -- Sum `hblk_ker` across `m = 0..p` plus `1` for `m = p + 1` via `hockey_stick_catalan`!
    rw [LinearEquiv.finrank_eq kerEquiv, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_pi, hcard_last]
    simp_rw [hblk_ker]
    -- Reindex `m ∈ Fin (p + 1)` by `j = p + 1 - m ∈ {1, ..., p + 1}`!
    have hsum : (∑ m : Fin (p + 1),
        (Nat.choose (q - m.1 - 1) (p - m.1 + 1) -
          min (Nat.choose (q - m.1 - 1) (p - m.1 + 1)) (Nat.choose (q - m.1 - 1) (p - m.1)))) + 1 =
        ∑ j ∈ Finset.range r, ballotNum (r - 1) j := by
      -- For `j = 0`, `ballotNum (r - 1) 0 = 1`.
      -- For `1 ≤ j ≤ r - 1` (`m = p + 1 - j`), `q - m - 1 = r + j - 1`, `p - m + 1 = j`,
      -- `choose (r + j - 1) j ≥ choose (r + j - 1) (j - 1)`, difference = `ballotNum (r - 1) j`!
      -- For `j ≥ r` (`m ≤ p + 1 - r`), `choose (r + j - 1) j ≤ choose (r + j - 1) (j - 1)`, difference = `0`!
      rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ', ballotNum_zero]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun m : Fin (p + 1) => p + 2 - r ≤ m.1))]
      · refine Finset.sum_bij (fun m _ => p - m.1) ?_ ?_ ?_ ?_
        · intro m hm
          dsimp only
          have hlo : p + 2 - r ≤ m.1 := (Finset.mem_filter.mp hm).2
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ _ m₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
        · intro t ht
          have htr : t < r - 1 := Finset.mem_range.mp ht
          refine ⟨⟨p - t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        · intro m hm
          dsimp only
          simp only [Nat.add_sub_cancel]
          have hlo : p + 2 - r ≤ m.1 := (Finset.mem_filter.mp hm).2
          have h1 : q - m.1 - 1 = (p - m.1) + 1 + (r - 1) := by omega
          have hle : Nat.choose (q - m.1 - 1) (p - m.1) ≤ Nat.choose (q - m.1 - 1) (p - m.1 + 1) := by
            rw [h1]; exact choose_le_choose_of_le (by omega)
          rw [min_eq_right hle, ballotNum_succ_eq (by omega)]
          have h2 : p - m.1 + 1 + (r - 1) = q - m.1 - 1 := by omega
          rw [h2]
      · intro m _ hnot
        have hhi : m.1 < p + 2 - r := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
        have hle : Nat.choose (q - m.1 - 1) (p - m.1 + 1) ≤ Nat.choose (q - m.1 - 1) (p - m.1) := by
          have hc := Nat.choose_succ_right_eq (q - m.1 - 1) (p - m.1)
          have hsub : q - m.1 - 1 - (p - m.1) ≤ p - m.1 + 1 := by omega
          nlinarith
        rw [min_eq_left hle, Nat.sub_self]
    rw [hsum, hockey_stick_catalan r hr1]
  have hrn := LinearMap.finrank_range_add_finrank_ker (tropicalLimitMat signed q p)ᵀ.mulVecLin
  have hcard_R : Fintype.card (SubFin q (p + 1)) = Nat.choose q (p + 1) := by
    have heq : SubFin q (p + 1) ≃ Finset.powersetCard (p + 1) (univ : Finset (Fin q)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  change (tropicalLimitMat signed q p)ᵀ.rank + Module.finrank ℂ (LinearMap.ker (tropicalLimitMat signed q p)ᵀ.mulVecLin) = _ at hrn
  rw [Module.finrank_pi, hcard_R, hker_dim, Matrix.rank_transpose] at hrn
  dsimp only [r] at hrn
  omega

/-- Vandermonde denominator polynomial `∏_{u < v} (X_u - X_v)` in `MvPolynomial (Fin q) ℂ`. -/
def vandermondePoly (q : ℕ) : MvPolynomial (Fin q) ℂ :=
  ∏ u : Fin q, ∏ v ∈ Finset.univ.filter (fun v : Fin q => u < v),
    (MvPolynomial.X u - MvPolynomial.X v)

lemma vandermondePoly_eval_ne_zero {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α) :
    MvPolynomial.eval α (vandermondePoly q) ≠ 0 := by
  simp only [vandermondePoly, map_prod, map_sub, MvPolynomial.eval_X]
  refine Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun v hv => ?_
  exact sub_ne_zero.mpr (hα.ne (ne_of_lt (Finset.mem_filter.mp hv).2))

/-- Polynomial matrix `V(α) * L(q, p)(α)` over `MvPolynomial (Fin q) ℂ` obtained by clearing all `(X_a - X_b)` denominators. -/
def logDerivPolyMat (signed : Bool) (q p : ℕ) :
    Matrix (SubFin q (p + 1)) (SubFin q p) (MvPolynomial (Fin q) ℂ) :=
  fun J I =>
    if I.1 ⊆ J.1 then
      ∑ a ∈ J.1 \ I.1,
        (if signed then (-1 : MvPolynomial (Fin q) ℂ) ^ posIn J.1 a else 1) *
          ∑ b ∈ J.1ᶜ,
            (if a < b then 1 else -1) *
              ∏ u : Fin q, ∏ v ∈ Finset.univ.filter (fun v : Fin q => u < v),
                if (u = min a b ∧ v = max a b) then 1 else (MvPolynomial.X u - MvPolynomial.X v)
    else 0

lemma logDerivPolyMat_eval (signed : Bool) {q p : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α) :
    (logDerivPolyMat signed q p).map (MvPolynomial.eval α) =
      (MvPolynomial.eval α (vandermondePoly q)) • logDerivMat signed q p α := by
  ext J I
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, logDerivPolyMat, logDerivMat]
  by_cases hsub : I.1 ⊆ J.1
  · rw [if_pos hsub, if_pos hsub, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, map_sum]
    have hsign : MvPolynomial.eval α (if signed then (-1 : MvPolynomial (Fin q) ℂ) ^ posIn J.1 a else 1) =
        if signed then (-1 : ℂ) ^ posIn J.1 a else 1 := by split_ifs <;> simp
    rw [hsign]
    have hpull : (MvPolynomial.eval α (vandermondePoly q)) *
        ((if signed then (-1 : ℂ) ^ posIn J.1 a else 1) * ∑ b ∈ J.1ᶜ, (α a - α b)⁻¹) =
        (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) *
          ∑ b ∈ J.1ᶜ, MvPolynomial.eval α (vandermondePoly q) * (α a - α b)⁻¹ := by
      rw [mul_left_comm, Finset.mul_sum]
    rw [hpull]; congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab_ne : a ≠ b := fun heq => by
      have haJ : a ∈ J.1 := (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_compl.mp hb (heq ▸ haJ)
    -- Show `eval α (vandermondePoly q) = (α (min a b) - α (max a b)) * (product skipping (min a b, max a b))`.
    have hfactor : MvPolynomial.eval α (vandermondePoly q) =
        (α (min a b) - α (max a b)) *
          MvPolynomial.eval α (∏ u : Fin q, ∏ v ∈ Finset.univ.filter (fun v : Fin q => u < v),
            if (u = min a b ∧ v = max a b) then 1 else (MvPolynomial.X u - MvPolynomial.X v)) := by
      simp only [vandermondePoly, map_prod]
      have hmin_lt : min a b < max a b := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (min a b))]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (min a b))]
      rw [← mul_assoc]
      congr 1
      · have hmem : max a b ∈ Finset.univ.filter (fun v : Fin q => min a b < v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_lt⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ hmem]
        simp only [and_self, ↓reduceIte, map_one, one_mul, map_sub, MvPolynomial.eval_X]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne : v ≠ max a b := (Finset.mem_erase.mp hv).1
        simp [hne]
      · refine Finset.prod_congr rfl fun u hu => Finset.prod_congr rfl fun v _ => ?_
        have hne : u ≠ min a b := (Finset.mem_erase.mp hu).1
        simp [hne]
    rw [hfactor]
    have hne_sub : α a - α b ≠ 0 := sub_ne_zero.mpr (hα.ne hab_ne)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · rw [if_pos hlt, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      simp only [map_mul, map_one, one_mul]
      field_simp [hne_sub]
    · rw [if_neg (not_lt_of_gt hgt), min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      simp only [map_mul, map_neg, map_one, neg_mul, one_mul]
      have hneg : α b - α a = -(α a - α b) := by ring
      rw [hneg]; field_simp [hne_sub]
  · rw [if_neg hsub, if_neg hsub, map_zero, mul_zero]

/-- Every matrix `M : Matrix α β ℂ` of rank `k` has `k` linearly independent columns. -/
private lemma matrix_exists_indep_cols {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β ℂ) :
    ∃ colS : Fin M.rank ↪ β, LinearIndependent ℂ (fun i : Fin M.rank => fun a : α => M a (colS i)) := by
  classical
  have hspan_univ : Submodule.span ℂ ((Finset.univ : Finset β).image (fun j : β => fun a : α => M a j) : Set (α → ℂ)) =
      LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]; intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact ⟨Pi.single j 1, by ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    · rintro _ ⟨w, rfl⟩
      have hw : M.mulVecLin w = ∑ j : β, w j • (fun a => M a j) := by
        ext a; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hw]; exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let P : ℕ → Prop := fun m => ∃ S : Finset β, S.card = m ∧
    Submodule.span ℂ ((S.image (fun j : β => fun a : α => M a j)) : Set (α → ℂ)) = LinearMap.range M.mulVecLin
  have hP_ex : ∃ m, P m := ⟨Fintype.card β, Finset.univ, Finset.card_univ, hspan_univ⟩
  let m0 := Nat.find hP_ex
  obtain ⟨S, hScard, hSspan⟩ := Nat.find_spec hP_ex
  have hSli : LinearIndependent ℂ (fun j : S => fun a : α => M a j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j0
    by_contra hne
    -- Express column `j0` as a linear combination of `S.erase j0`, contradicting minimality of `m0`!
    have hmem_erase : (fun a : α => M a j0.1) ∈
        Submodule.span ℂ (((S.erase j0.1).image (fun j : β => fun a : α => M a j)) : Set (α → ℂ)) := by
      have hsol : (fun a : α => M a j0.1) =
          ∑ j ∈ Finset.univ.erase j0, (-(c j0)⁻¹ * c j) • (fun a : α => M a j.1) := by
        ext a
        have hca := congrFun hc a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hca ⊢
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hca
        have h1 : c j0 * M a j0.1 = -(∑ j ∈ Finset.univ.erase j0, c j * M a j.1) := eq_neg_of_add_eq_zero_left hca
        have h2 : M a j0.1 = -(c j0)⁻¹ * ∑ j ∈ Finset.univ.erase j0, c j * M a j.1 := by
          rw [neg_mul, ← mul_neg, ← h1, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsol]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j.1, Finset.mem_erase.mpr ⟨?_, j.2⟩, rfl⟩)
      exact fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
    have hspan_er : Submodule.span ℂ (((S.erase j0.1).image (fun j : β => fun a : α => M a j)) : Set (α → ℂ)) =
        LinearMap.range M.mulVecLin := by
      apply le_antisymm
      · rw [← hSspan]; exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.erase_subset _ _)))
      · rw [← hSspan, Submodule.span_le]
        intro v hv
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        by_cases hjj : j = j0.1
        · subst hjj; exact hmem_erase
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hjj, hjS⟩)))
    have hcard_lt : (S.erase j0.1).card < m0 := by
      rw [Finset.card_erase_of_mem j0.2, hScard]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j0.1, j0.2⟩
      omega
    exact Nat.find_min hP_ex hcard_lt ⟨S.erase j0.1, rfl, hspan_er⟩
  have hSspan_range : Submodule.span ℂ (Set.range fun j : S => fun a : α => M a j.1) = LinearMap.range M.mulVecLin := by
    rw [← hSspan]; congr 1; ext v; simp [Finset.mem_image]
  have hm0_eq : S.card = M.rank := by
    have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : S => fun a : α => M a j.1)) = Fintype.card S :=
      finrank_span_eq_card hSli
    rw [hSspan_range, Fintype.card_coe] at h1
    exact h1.symm
  let eS : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm0_eq])).symm
  refine ⟨⟨fun i => (eS i).1, fun i j hij => eS.injective (Subtype.ext hij)⟩, ?_⟩
  exact hSli.comp eS eS.injective

/-- Every matrix `M : Matrix α β ℂ` of rank `k` has a nonzero `k × k` minor. -/
private lemma matrix_exists_nonzero_minor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℂ) (k : ℕ) (hk : M.rank = k) :
    ∃ (rowS : Fin k ↪ α) (colS : Fin k ↪ β), (M.submatrix rowS colS).det ≠ 0 := by
  subst hk
  obtain ⟨colS, hcol_li⟩ := matrix_exists_indep_cols M
  let M1 : Matrix α (Fin M.rank) ℂ := M.submatrix id colS
  have hM1_rk : M1.rank = M.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M1.mulVecLin
    have hker : LinearMap.ker M1.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      have hlin : ∑ i : Fin M.rank, w i • (fun a => M a (colS i)) = 0 := by
        ext a; simpa [M1, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw a
      exact funext fun i => Fintype.linearIndependent_iff.mp hcol_li w hlin i
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
    exact hrn
  have hM1T_rk : M1ᵀ.rank = M.rank := by rw [Matrix.rank_transpose, hM1_rk]
  obtain ⟨rowS0, hrow_li0⟩ := matrix_exists_indep_cols M1ᵀ
  let rowS : Fin M.rank ↪ α := (finCongr hM1T_rk.symm).toEmbedding.trans rowS0
  refine ⟨rowS, colS, ?_⟩
  have hrows_li : LinearIndependent ℂ (fun i : Fin M.rank => (M.submatrix rowS colS) i) :=
    hrow_li0.comp (finCongr hM1T_rk.symm) (finCongr hM1T_rk.symm).injective
  by_contra h0
  rw [← Matrix.det_transpose] at h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv_ne; ext i
  exact Fintype.linearIndependent_iff.mp hrows_li v (funext fun j => by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv0 j) i

/-- Existence of a full-rank `(choose q (p+1) - C_r) × (choose q (p+1) - C_r)` polynomial minor of `L(q, p)`
(tropical specialization + continuity at `t → 0⁺`). -/
theorem logDerivPolyMat_exists_nonzero_minor (signed : Bool) {q p : ℕ}
    (hp : 1 ≤ p) (hqr : p + 2 ≤ q) (hrp : q - p - 1 ≤ p) :
    let k := Nat.choose q (p + 1) - catalan (q - p - 1)
    ∃ (rowS : Fin k ↪ SubFin q (p + 1)) (colS : Fin k ↪ SubFin q p),
      ((logDerivPolyMat signed q p).submatrix rowS colS).det ≠ 0 := by
  classical
  intro k
  -- Step 1: Extract a nonzero `k × k` minor of `tropicalLimitMat signed q p` using `tropicalLimitMat_rank`.
  have hrk : (tropicalLimitMat signed q p).rank = k := tropicalLimitMat_rank signed hp hqr hrp
  obtain ⟨rowS, colS, hdet0⟩ := matrix_exists_nonzero_minor (tropicalLimitMat signed q p) k hrk
  refine ⟨rowS, colS, ?_⟩
  -- Step 2: Evaluate along the curve `α_t(a) = (t : ℂ)⁻¹ ^ a.1` for real `t ∈ (0, 1)`, showing
  -- `D_R(t) * L(q, p)(α_t) * D_C(t) → tropicalLimitMat` as `t → 0⁺`!
  let M_t : ℝ → Matrix (SubFin q (p + 1)) (SubFin q p) ℂ := fun t J I =>
    if I.1 ⊆ J.1 then
      ∑ a ∈ J.1 \ I.1,
        (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) *
          ∑ b ∈ J.1ᶜ,
            if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
            else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹)
    else 0
  have hM_tendsto : Filter.Tendsto (fun t : ℝ => ((M_t t).submatrix rowS colS).det)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (((tropicalLimitMat signed q p).submatrix rowS colS).det)) := by
    -- Continuous matrix entries converge pointwise to `tropicalLimitMat`, and `Matrix.det` is a polynomial in entries!
    have hentry : ∀ (i j : Fin k),
        Filter.Tendsto (fun t : ℝ => M_t t (rowS i) (colS j))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (tropicalLimitMat signed q p (rowS i) (colS j))) := by
      intro i j
      set J := rowS i
      set I := colS j
      by_cases hsub : I.1 ⊆ J.1
      · obtain ⟨a, haJ, haI, hsdiff, _⟩ := sdiff_singleton_of_subset hsub
        -- Evaluate limit of each summand `b ∈ J.1ᶜ`: tends to `1` if `b < a`, `0` if `a < b`!
        have hterm : ∀ b ∈ J.1ᶜ,
            Filter.Tendsto (fun t : ℝ =>
              if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
              else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹))
              (nhdsWithin (0 : ℝ) (Set.Ioi 0))
              (nhds (if b < a then (1 : ℂ) else 0)) := by
          intro b hb
          have hab : a ≠ b := fun heq => Finset.mem_compl.mp hb (heq ▸ haJ)
          have ht0 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          by_cases hba : b < a
          · simp only [hba, ↓reduceIte]
            have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (a.1 - b.1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have : (0 : ℂ) ^ (a.1 - b.1) = 0 := zero_pow (by omega)
              rw [← this]; exact ht0.pow (a.1 - b.1)
            have h1 := (tendsto_const_nhds.sub hpow).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0)
            simpa using h1
          · simp only [hba, ↓reduceIte]
            have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
            have hpow : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ (b.1 - a.1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have : (0 : ℂ) ^ (b.1 - a.1) = 0 := zero_pow (by omega)
              rw [← this]; exact ht0.pow (b.1 - a.1)
            have h1 := (hpow.mul ((tendsto_const_nhds.sub hpow).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0))).neg
            simpa using h1
        have hsum_lim := tendsto_finset_sum J.1ᶜ hterm
        have hsum_val : (∑ b ∈ J.1ᶜ, if b < a then (1 : ℂ) else 0) = (missingBelow J.1 a : ℂ) := by
          rw [Finset.sum_boole, missingBelow]
          congr 2; ext b; simp [Finset.mem_filter, Finset.mem_compl]
        -- Notice `missingBelow J.1 a = 0 ↔ a.1 < minMissing J.1 ↔ minMissing I.1 ≠ minMissing J.1`!
        have hlim_eq : (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) * (missingBelow J.1 a : ℂ) =
            tropicalLimitMat signed q p J I := by
          simp only [tropicalLimitMat, hsub, true_and, hsdiff, Finset.sum_singleton]
          by_cases hm : minMissing I.1 = minMissing J.1
          · rw [if_pos hm]
          · rw [if_neg hm]
            -- Since `I = J \ {a}`, `Iᶜ = Jᶜ ∪ {a}`, so `minMissing I = min(a, minMissing J)`.
            -- Thus `minMissing I ≠ minMissing J` forces `a < minMissing J`, so NO `b ∈ Jᶜ` satisfies `b < a`!
            have hmiss0 : missingBelow J.1 a = 0 := by
              rw [missingBelow, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro c hc
              have ⟨_, hcJ, hca⟩ := Finset.mem_filter.mp hc
              have hleJ := minMissing_le_of_notMem J.1 hcJ
              have hmin_eq : minMissing I.1 = minMissing J.1 := by
                have hneJ : J.1ᶜ.Nonempty := ⟨c, Finset.mem_compl.mpr hcJ⟩
                have hneI : I.1ᶜ.Nonempty := ⟨c, Finset.mem_compl.mpr fun h => hcJ (hsub h)⟩
                have hle1 : minMissing I.1 ≤ minMissing J.1 :=
                  minMissing_le_of_notMem I.1 fun h => Finset.mem_compl.mp (minMissing_mem_compl J.1 hneJ) (hsub h)
                have hle2 : minMissing J.1 ≤ minMissing I.1 := by
                  have hmI := minMissing_mem_compl I.1 hneI
                  by_cases hJmem : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin q) ∈ J.1
                  · have heq_a : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin q) = a := by
                      have : (⟨minMissing I.1, (minMissing_lt_iff I.1).mpr hneI⟩ : Fin q) ∈ J.1 \ I.1 :=
                        Finset.mem_sdiff.mpr ⟨hJmem, Finset.mem_compl.mp hmI⟩
                      rw [hsdiff, Finset.mem_singleton] at this; exact this
                    have : minMissing I.1 = a.1 := congrArg Fin.val heq_a
                    omega
                  · exact minMissing_le_of_notMem J.1 hJmem
                omega
              exact hm hmin_eq
            rw [hmiss0, Nat.cast_zero, mul_zero]
        have hMt_eq : (fun t : ℝ => M_t t J I) = fun t : ℝ =>
            (if signed then (-1 : ℂ) ^ posIn J.1 a else 1) *
              ∑ b ∈ J.1ᶜ, if b < a then (1 - ((t : ℂ) ^ (a.1 - b.1)))⁻¹
                else -(((t : ℂ) ^ (b.1 - a.1)) * (1 - ((t : ℂ) ^ (b.1 - a.1)))⁻¹) := by
          funext t; simp [M_t, hsub, hsdiff]
        rw [hMt_eq, ← hlim_eq, ← hsum_val]
        exact tendsto_const_nhds.mul hsum_lim
      · have h1 : (fun t : ℝ => M_t t J I) = fun _ => 0 := funext fun t => by simp [M_t, hsub]
        have h2 : tropicalLimitMat signed q p J I = 0 := by simp [tropicalLimitMat, hsub]
        rw [h1, h2]; exact tendsto_const_nhds
    -- Apply continuity of `Matrix.det` (sum over `Equiv.Perm (Fin k)` of products of entries)!
    simp_rw [Matrix.det_apply]
    refine tendsto_finset_sum Finset.univ fun σ _ => ?_
    exact (tendsto_finset_prod Finset.univ fun i _ => hentry (σ i) i).const_smul (Equiv.Perm.sign σ)
  -- Pick `t₀ ∈ (0, 1)` where `((M_t t₀).submatrix rowS colS).det ≠ 0`!
  have hev_nz : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ((M_t t).submatrix rowS colS).det ≠ 0 :=
    hM_tendsto.eventually_ne hdet0
  have hev_lt : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hev_pos : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_nz, ht₀_lt, ht₀_pos⟩ := (hev_nz.and (hev_lt.and hev_pos)).exists
  -- Define distinct nodes `α₀(a) = ((t₀ : ℂ)⁻¹) ^ a.1` and relate `M_t t₀` to `logDerivMat signed q p α₀` via diagonal scaling!
  let α₀ : Fin q → ℂ := fun a => ((t₀ : ℂ)⁻¹) ^ a.1
  have hα₀_inj : Function.Injective α₀ := by
    intro a b hab
    have hgt1 : (1 : ℝ) < t₀⁻¹ := one_lt_inv₀ ht₀_pos |>.mpr ht₀_lt
    have hreal : (t₀⁻¹ : ℝ) ^ a.1 = (t₀⁻¹ : ℝ) ^ b.1 := by
      exact_mod_cast (by simpa [α₀] using hab : ((t₀⁻¹ ^ a.1 : ℝ) : ℂ) = ((t₀⁻¹ ^ b.1 : ℝ) : ℂ))
    exact Fin.ext (StrictMono.injective (pow_right_strictMono₀ hgt1) hreal)
  have hMt_scaled : ∀ (J : SubFin q (p + 1)) (I : SubFin q p),
      M_t t₀ J I = ((t₀ : ℂ) ^ (∑ x ∈ I.1, x.1)) * ((t₀ : ℂ)⁻¹ ^ (∑ x ∈ J.1, x.1)) * logDerivMat signed q p α₀ J I := by
    intro J I
    simp only [M_t, logDerivMat]
    by_cases hsub : I.1 ⊆ J.1
    · rw [if_pos hsub, if_pos hsub]
      obtain ⟨a, haJ, haI, hsdiff, hJins⟩ := sdiff_singleton_of_subset hsub
      rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton]
      have hsumJ : ∑ x ∈ J.1, x.1 = a.1 + ∑ x ∈ I.1, x.1 := by
        rw [hJins, Finset.sum_insert haI]
      have ht₀c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
      have hscale : (t₀ : ℂ) ^ (∑ x ∈ I.1, x.1) * (t₀ : ℂ)⁻¹ ^ (∑ x ∈ J.1, x.1) = (t₀ : ℂ)⁻¹ ^ a.1 := by
        simp only [inv_pow]
        rw [hsumJ, pow_add]; field_simp [pow_ne_zero _ ht₀c]
      rw [hscale, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := fun heq => Finset.mem_compl.mp hb (heq ▸ haJ)
      have hne_sub : α₀ a - α₀ b ≠ 0 := sub_ne_zero.mpr (hα₀_inj.ne hab)
      have hlt_pow : ∀ d : ℕ, 0 < d → (1 : ℂ) - (t₀ : ℂ) ^ d ≠ 0 := fun d hd => by
        intro h0
        have hr : t₀ ^ d = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
        have hlt1 : t₀ ^ d < 1 := pow_lt_one₀ ht₀_pos.le ht₀_lt hd.ne'
        linarith
      by_cases hba : b < a
      · rw [if_pos hba]
        have h1 : (1 - (t₀ : ℂ) ^ (a.1 - b.1)) * (t₀ : ℂ)⁻¹ ^ a.1 = α₀ a - α₀ b := by
          have ha_eq : a.1 = (a.1 - b.1) + b.1 := by omega
          have hpow : (t₀ : ℂ) ^ (a.1 - b.1) * ((t₀ : ℂ)⁻¹ ^ a.1) = (t₀ : ℂ)⁻¹ ^ b.1 := by
            simp only [inv_pow]
            calc (t₀ : ℂ) ^ (a.1 - b.1) * ((t₀ : ℂ) ^ a.1)⁻¹
                = (t₀ : ℂ) ^ (a.1 - b.1) * ((t₀ : ℂ) ^ (a.1 - b.1) * (t₀ : ℂ) ^ b.1)⁻¹ := by rw [← pow_add, ← ha_eq]
              _ = ((t₀ : ℂ) ^ b.1)⁻¹ := by field_simp [pow_ne_zero _ ht₀c]
          simp only [α₀]; rw [sub_mul, one_mul, hpow]
        have hden := hlt_pow (a.1 - b.1) (by omega)
        have hgen : ∀ (x y z : ℂ), x ≠ 0 → y ≠ 0 → x * z = y → x⁻¹ = z * y⁻¹ := fun x y z hx hy hxy => by
          have hz : z ≠ 0 := right_ne_zero_of_mul (hxy.symm ▸ hy)
          rw [← hxy]; field_simp [hx, hz]
        exact hgen _ _ _ hden hne_sub h1
      · rw [if_neg hba]
        have hlt : a < b := lt_of_le_of_ne (not_lt.mp hba) hab
        have h1 : (t₀ : ℂ) ^ (b.1 - a.1) * (α₀ a - α₀ b) = -((1 - (t₀ : ℂ) ^ (b.1 - a.1)) * (t₀ : ℂ)⁻¹ ^ a.1) := by
          have hb_eq : b.1 = (b.1 - a.1) + a.1 := by omega
          have hpow : (t₀ : ℂ) ^ (b.1 - a.1) * ((t₀ : ℂ)⁻¹ ^ b.1) = (t₀ : ℂ)⁻¹ ^ a.1 := by
            simp only [inv_pow]
            calc (t₀ : ℂ) ^ (b.1 - a.1) * ((t₀ : ℂ) ^ b.1)⁻¹
                = (t₀ : ℂ) ^ (b.1 - a.1) * ((t₀ : ℂ) ^ (b.1 - a.1) * (t₀ : ℂ) ^ a.1)⁻¹ := by rw [← pow_add, ← hb_eq]
              _ = ((t₀ : ℂ) ^ a.1)⁻¹ := by field_simp [pow_ne_zero _ ht₀c]
          simp only [α₀]; rw [mul_sub, hpow]; ring
        have hden := hlt_pow (b.1 - a.1) (by omega)
        have hgen : ∀ (w x y z : ℂ), x ≠ 0 → y ≠ 0 → w * y = -(x * z) → -(w * x⁻¹) = z * y⁻¹ := fun w x y z hx hy h => by
          field_simp [hx, hy]; linear_combination -h
        exact hgen _ _ _ _ hden hne_sub h1
    · rw [if_neg hsub, if_neg hsub, mul_zero]
  -- Deduce `det((logDerivMat signed q p α₀).submatrix rowS colS) ≠ 0`, hence `det((logDerivPolyMat ...).submatrix rowS colS) ≠ 0`!
  have hdet_L0 : ((logDerivMat signed q p α₀).submatrix rowS colS).det ≠ 0 := by
    have hfac : (M_t t₀).submatrix rowS colS =
        Matrix.diagonal (fun i : Fin k => (t₀ : ℂ)⁻¹ ^ (∑ x ∈ (rowS i).1, x.1)) *
        ((logDerivMat signed q p α₀).submatrix rowS colS) *
        Matrix.diagonal (fun j : Fin k => (t₀ : ℂ) ^ (∑ x ∈ (colS j).1, x.1)) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hMt_scaled]; ring
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at ht₀_nz
    exact right_ne_zero_of_mul (left_ne_zero_of_mul ht₀_nz)
  intro hpoly0
  have hev0 := congrArg (MvPolynomial.eval α₀) hpoly0
  rw [map_zero, RingHom.map_det] at hev0
  have hmap : ((logDerivPolyMat signed q p).submatrix rowS colS).map (MvPolynomial.eval α₀) =
      (MvPolynomial.eval α₀ (vandermondePoly q)) • ((logDerivMat signed q p α₀).submatrix rowS colS) := by
    ext i j
    have := congrFun (congrFun (logDerivPolyMat_eval signed hα₀_inj) (rowS i)) (colS j)
    simpa using this
  rw [show (MvPolynomial.eval α₀).mapMatrix ((logDerivPolyMat signed q p).submatrix rowS colS) =
      ((logDerivPolyMat signed q p).submatrix rowS colS).map (MvPolynomial.eval α₀) from rfl,
      hmap, Matrix.det_smul, Fintype.card_fin] at hev0
  exact mul_ne_zero (pow_ne_zero k (vandermondePoly_eval_ne_zero hα₀_inj)) hdet_L0 hev0

/-- **Theorem 3.11(1) (Zariski-generic Catalan upper bound for `L(q, p)` and `L(2p + 1, p)`).** -/
theorem theorem_3_11_generic_upper (signed : Bool) {q p : ℕ}
    (hp : 1 ≤ p) (hqr : p + 2 ≤ q) (hrp : q - p - 1 ≤ p) :
    let r := q - p - 1
    ∃ P : MvPolynomial (Fin q) ℂ, P ≠ 0 ∧
      ∀ α : Fin q → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat signed q p α)ᵀ.mulVecLin) ≤ catalan r := by
  intro r
  obtain ⟨rowS, colS, hP_ne⟩ := logDerivPolyMat_exists_nonzero_minor signed hp hqr hrp
  refine ⟨((logDerivPolyMat signed q p).submatrix rowS colS).det, hP_ne, fun α hα hP_eval => ?_⟩
  -- `MvPolynomial.eval α P ≠ 0` implies `det((logDerivMat signed q p α).submatrix rowS colS) ≠ 0`, so `rank ≥ k`!
  have hdet_ne : ((logDerivMat signed q p α).submatrix rowS colS).det ≠ 0 := by
    rw [RingHom.map_det] at hP_eval
    have hmap : (MvPolynomial.eval α).mapMatrix ((logDerivPolyMat signed q p).submatrix rowS colS) =
        (MvPolynomial.eval α (vandermondePoly q)) • ((logDerivMat signed q p α).submatrix rowS colS) := by
      ext i j; simpa using congrFun (congrFun (logDerivPolyMat_eval signed hα) (rowS i)) (colS j)
    rw [hmap, Matrix.det_smul, Fintype.card_fin] at hP_eval
    exact right_ne_zero_of_mul hP_eval
  have hrk_ge : Nat.choose q (p + 1) - catalan r ≤ (logDerivMat signed q p α).rank := by
    have hsub_rk : ((logDerivMat signed q p α).submatrix rowS colS).rank = Nat.choose q (p + 1) - catalan r := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((logDerivMat signed q p α).submatrix rowS colS).mulVecLin
      have hker : LinearMap.ker ((logDerivMat signed q p α).submatrix rowS colS).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro w hw; exact Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hw
      rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
      exact hrn
    -- `rank (M.submatrix rowS colS) ≤ rank M` since submatrix is `P_row * M * P_col`!
    let A := logDerivMat signed q p α
    let f_col : (Fin (Nat.choose q (p + 1) - catalan r) → ℂ) →ₗ[ℂ] (SubFin q p → ℂ) :=
      { toFun := fun v I => ∑ j, if colS j = I then v j else 0
        map_add' := fun u v => by
          ext I; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        map_smul' := fun c u => by
          ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
    let f_row : (SubFin q (p + 1) → ℂ) →ₗ[ℂ] (Fin (Nat.choose q (p + 1) - catalan r) → ℂ) :=
      { toFun := fun w i => w (rowS i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : (A.submatrix rowS colS).mulVecLin = f_row.comp (A.mulVecLin.comp f_col) := by
      apply LinearMap.ext; intro v; funext i
      change ∑ j : Fin (Nat.choose q (p + 1) - catalan r), A (rowS i) (colS j) * v j =
        ∑ I : SubFin q p, A (rowS i) I * ∑ j : Fin (Nat.choose q (p + 1) - catalan r), if colS j = I then v j else 0
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (colS j)]
      · rw [if_pos rfl]
      · intro I _ hne; rw [if_neg hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle1 : Module.finrank ℂ (LinearMap.range (A.submatrix rowS colS).mulVecLin) ≤
        Module.finrank ℂ (LinearMap.range (A.mulVecLin.comp f_col)) := by
      rw [hcomp, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
    have hle2 : Module.finrank ℂ (LinearMap.range (A.mulVecLin.comp f_col)) ≤
        Module.finrank ℂ (LinearMap.range A.mulVecLin) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range f_col A.mulVecLin)
    rw [← hsub_rk]; exact hle1.trans hle2
  have hrn := LinearMap.finrank_range_add_finrank_ker (logDerivMat signed q p α)ᵀ.mulVecLin
  have hcard_R : Fintype.card (SubFin q (p + 1)) = Nat.choose q (p + 1) := by
    have heq : SubFin q (p + 1) ≃ Finset.powersetCard (p + 1) (univ : Finset (Fin q)) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  change (logDerivMat signed q p α)ᵀ.rank + _ = _ at hrn
  rw [Module.finrank_pi, hcard_R, Matrix.rank_transpose] at hrn
  omega

/-- Square specialization (`q = 2p + 1`): Zariski-generic `dim ker L(2p + 1, p)(α) ≤ C_p`. -/
theorem theorem_3_11_generic_upper_square (signed : Bool) {p : ℕ} (hp : 1 ≤ p) :
    ∃ P : MvPolynomial (Fin (2 * p + 1)) ℂ, P ≠ 0 ∧
      ∀ α : Fin (2 * p + 1) → ℂ, Function.Injective α → MvPolynomial.eval α P ≠ 0 →
        Module.finrank ℂ (LinearMap.ker (logDerivMat signed (2 * p + 1) p α).mulVecLin) ≤ catalan p := by
  obtain ⟨P, hP_ne, hP⟩ := theorem_3_11_generic_upper signed (q := 2 * p + 1) (p := p) hp (by omega) (by omega)
  refine ⟨P, hP_ne, fun α hα hP_eval => ?_⟩
  have hco := hP α hα hP_eval
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (logDerivMat signed (2 * p + 1) p α).mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (logDerivMat signed (2 * p + 1) p α)ᵀ.mulVecLin
  have hcard : ∀ j, Fintype.card (SubFin (2 * p + 1) j) = Nat.choose (2 * p + 1) j := fun j => by
    have heq : SubFin (2 * p + 1) j ≃ Finset.powersetCard j (univ : Finset (Fin (2 * p + 1))) :=
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsym : Nat.choose (2 * p + 1) (p + 1) = Nat.choose (2 * p + 1) p := by
    rw [← Nat.choose_symm (by omega : p + 1 ≤ 2 * p + 1)]; congr 1; omega
  change (logDerivMat signed (2 * p + 1) p α).rank + _ = _ at hrn1
  change (logDerivMat signed (2 * p + 1) p α)ᵀ.rank + _ = _ at hrn2
  rw [Module.finrank_pi, hcard] at hrn1
  rw [Module.finrank_pi, hcard, hsym, Matrix.rank_transpose] at hrn2
  have hsub : 2 * p + 1 - p - 1 = p := by omega
  rw [hsub] at hco
  omega

/-- Vandermonde product `Δ(S) = ∏_{x < y ∈ S} (α x - α y)`. -/
def subsetVandermonde {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) : ℂ :=
  ∏ x ∈ S, ∏ y ∈ S.filter (fun y => x < y), (α x - α y)

lemma subsetVandermonde_ne_zero {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α) (S : Finset (Fin q)) :
    subsetVandermonde α S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ hy =>
    sub_ne_zero.mpr (hα.ne (ne_of_lt (Finset.mem_filter.mp hy).2))

lemma subsetVandermonde_insert {q : ℕ} (α : Fin q → ℂ) (S : Finset (Fin q)) {a : Fin q} (ha : a ∉ S) :
    subsetVandermonde α (insert a S) =
      (-1 : ℂ) ^ (S.filter fun c => c < a).card * (omegaPoly α S).eval (α a) * subsetVandermonde α S := by
  simp only [subsetVandermonde, Finset.prod_insert ha]
  have hfilt_a : (insert a S).filter (fun y => a < y) = S.filter (fun y => a < y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, hlt⟩ => ⟨h1.resolve_left (ne_of_gt hlt), hlt⟩, fun ⟨hy, hlt⟩ => ⟨Or.inr hy, hlt⟩⟩
  rw [hfilt_a]
  have hinner : ∀ x ∈ S,
      (∏ y ∈ (insert a S).filter (fun y => x < y), (α x - α y)) =
      (if x < a then α x - α a else 1) * (∏ y ∈ S.filter (fun y => x < y), (α x - α y)) := by
    intro x _
    by_cases hxa : x < a
    · rw [if_pos hxa]
      have hf : (insert a S).filter (fun y => x < y) = insert a (S.filter (fun y => x < y)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hxy⟩; exact Or.inl rfl; exact Or.inr ⟨hy, hxy⟩
        · rintro (rfl | ⟨hy, hxy⟩); exact ⟨Or.inl rfl, hxa⟩; exact ⟨Or.inr hy, hxy⟩
      rw [hf, Finset.prod_insert (by simp [ha])]
    · rw [if_neg hxa, one_mul]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, hlt⟩ => ⟨h1.resolve_left (fun heq => hxa (heq ▸ hlt)), hlt⟩, fun ⟨hy, hlt⟩ => ⟨Or.inr hy, hlt⟩⟩
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, ← mul_assoc]
  congr 1
  conv_rhs => rw [omegaPoly_eval, ← Finset.prod_filter_mul_prod_filter_not S (fun c => c < a)]
  have h1 : ∏ x ∈ S, (if x < a then α x - α a else 1) =
      (-1 : ℂ) ^ (S.filter fun c => c < a).card * ∏ c ∈ S.filter (fun c => c < a), (α a - α c) := by
    rw [← Finset.prod_filter, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => by ring
  have h2 : S.filter (fun c => ¬ c < a) = S.filter (fun c => a < c) := by
    ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hcS, hnot⟩ => ⟨hcS, lt_of_le_of_ne (not_lt.mp hnot) (fun heq => ha (heq ▸ hcS))⟩,
           fun ⟨hcS, hgt⟩ => ⟨hcS, not_lt_of_gt hgt⟩⟩
  rw [h1, h2]; ring

private lemma deriv_inv_sq_omegaPoly {q : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (S : Finset (Fin q)) (a : Fin q) (ha : a ∉ S) :
    deriv (fun t : ℂ => ((omegaPoly α S).eval t ^ 2)⁻¹) (α a) =
      (-2 : ℂ) * ((omegaPoly α S).eval (α a) ^ 2)⁻¹ * ∑ c ∈ S, (α a - α c)⁻¹ := by
  have hne : (omegaPoly α S).eval (α a) ≠ 0 := by
    rw [omegaPoly_eval]
    exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne fun heq => ha (heq ▸ hc))
  have hdiff : HasDerivAt (fun t : ℂ => (omegaPoly α S).eval t)
      ((omegaPoly α S).eval (α a) * ∑ c ∈ S, (α a - α c)⁻¹) (α a) := by
    have h1 : (fun t : ℂ => (omegaPoly α S).eval t) = ∏ c ∈ S, (fun t => t - α c) :=
      funext fun t => by rw [omegaPoly_eval, Finset.prod_apply]
    rw [h1]
    have hd := HasDerivAt.finset_prod (u := S) (f := fun c t => t - α c) (f' := fun _ => (1 : ℂ))
      fun c _ => (hasDerivAt_id (α a)).sub_const (α c)
    convert hd using 1
    rw [omegaPoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [smul_eq_mul, mul_one]
    rw [← Finset.mul_prod_erase S _ hc]
    have hcne : α a - α c ≠ 0 := sub_ne_zero.mpr (hα.ne fun heq => ha (heq ▸ hc))
    field_simp [hcne]
  have hsq := hdiff.pow 2
  have hinv := hsq.inv (pow_ne_zero 2 hne)
  change deriv (((fun t : ℂ => (omegaPoly α S).eval t) ^ 2)⁻¹) (α a) = _
  rw [hinv.deriv]
  simp only [Pi.pow_apply]
  field_simp [hne]; ring

private lemma lagrange_degreeLT_iff {q p : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (J : SubFin q (p + 1)) (v : {x : Fin q // x ∈ J.1} → ℂ) :
    (∃ P : Polynomial.degreeLT ℂ p, ∀ a : {x : Fin q // x ∈ J.1}, P.1.eval (α a.1) = v a) ↔
    ∑ a : {x : Fin q // x ∈ J.1}, v a / (omegaPoly α (J.1.erase a.1)).eval (α a.1) = 0 := by
  have hdeg_C_mul : ∀ (c : ℂ) (P : ℂ[X]), (Polynomial.C c * P).degree ≤ P.degree := fun c P =>
    (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl)
  let Lv : ℂ[X] := ∑ a : {x : Fin q // x ∈ J.1},
    Polynomial.C (v a / (omegaPoly α (J.1.erase a.1)).eval (α a.1)) * omegaPoly α (J.1.erase a.1)
  have hLv_deg : Lv ∈ Polynomial.degreeLT ℂ (p + 1) := by
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (hdeg_C_mul _ _) ?_
    rw [Polynomial.degree_eq_natDegree (omegaPoly_ne_zero α _), omegaPoly_natDegree,
      Finset.card_erase_of_mem a.2, J.2, Nat.add_sub_cancel]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p)
  have hLv_eval : ∀ a : {x : Fin q // x ∈ J.1}, Lv.eval (α a.1) = v a := by
    intro a
    simp only [Lv, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single a]
    · have hne : (omegaPoly α (J.1.erase a.1)).eval (α a.1) ≠ 0 := by
        rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
      exact div_mul_cancel₀ _ hne
    · intro c _ hne
      have hz : (omegaPoly α (J.1.erase c.1)).eval (α a.1) = 0 := by
        rw [omegaPoly_eval]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), a.2⟩) (sub_self (α a.1))
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hLv_coeff : Lv.coeff p = ∑ a : {x : Fin q // x ∈ J.1}, v a / (omegaPoly α (J.1.erase a.1)).eval (α a.1) := by
    simp only [Lv, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd : (omegaPoly α (J.1.erase a.1)).natDegree = p := by
      rw [omegaPoly_natDegree, Finset.card_erase_of_mem a.2, J.2]; omega
    have hcf : (omegaPoly α (J.1.erase a.1)).coeff p = 1 := by
      have h1 := congrArg (omegaPoly α (J.1.erase a.1)).coeff hd.symm
      rw [h1]; exact (omegaPoly_monic α _).coeff_natDegree
    rw [hcf, mul_one]
  constructor
  · rintro ⟨P, hP⟩
    have heq : P.1 = Lv := by
      have hdiff : ∀ a ∈ J.1, (P.1 - Lv).eval (α a) = 0 := fun a ha => by
        rw [Polynomial.eval_sub, hP ⟨a, ha⟩, hLv_eval ⟨a, ha⟩, sub_self]
      have hdvd := (omegaPoly_dvd_iff_roots hα J.1 (P.1 - Lv)).mpr hdiff
      by_contra hne
      have h1 := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
      rw [omegaPoly_natDegree, J.2] at h1
      have h2 : (P.1 - Lv) ∈ Polynomial.degreeLT ℂ (p + 1) :=
        Submodule.sub_mem _ (by
          rw [Polynomial.mem_degreeLT]; exact lt_trans (Polynomial.mem_degreeLT.mp P.2) (by exact_mod_cast Nat.lt_succ_self p)) hLv_deg
      have h3 := Polynomial.mem_degreeLT.mp h2
      rw [Polynomial.degree_eq_natDegree (sub_ne_zero.mpr hne)] at h3
      have : (P.1 - Lv).natDegree < p + 1 := WithBot.coe_lt_coe.mp h3
      omega
    rw [← hLv_coeff, ← heq]
    exact Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp P.2)
  · intro hsum0
    refine ⟨⟨Lv, ?_⟩, hLv_eval⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hLv0 : Lv = 0
    · rw [hLv0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
    · have hle : Lv.natDegree ≤ p := by
        have hmem := Polynomial.mem_degreeLT.mp hLv_deg
        rw [Polynomial.degree_eq_natDegree hLv0] at hmem
        have hlt : Lv.natDegree < p + 1 := WithBot.coe_lt_coe.mp hmem
        omega
      have hlt : Lv.natDegree < p := by
        refine lt_of_le_of_ne hle fun heq => ?_
        have hlc : Lv.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hLv_coeff, hsum0]
        exact hLv0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      rw [Polynomial.degree_eq_natDegree hLv0]; exact WithBot.coe_lt_coe.mpr hlt

private lemma lagrange_degreeLT_uniq {q p m : ℕ} {α : Fin q → ℂ} (hα : Function.Injective α)
    (J : SubFin q (p + 1)) (hm : m ≤ p + 1)
    (P₁ P₂ : Polynomial.degreeLT ℂ m)
    (hEq : ∀ a ∈ J.1, P₁.1.eval (α a) = P₂.1.eval (α a)) : P₁ = P₂ := by
  apply Subtype.ext; by_contra hne
  have hdvd := (omegaPoly_dvd_iff_roots hα J.1 (P₁.1 - P₂.1)).mpr fun a ha => by
    rw [Polynomial.eval_sub, hEq a ha, sub_self]
  have h1 := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
  rw [omegaPoly_natDegree, J.2] at h1
  have h2 : (P₁.1 - P₂.1).natDegree < m := by
    have := Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ P₁.2 P₂.2)
    rw [Polynomial.degree_eq_natDegree (sub_ne_zero.mpr hne)] at this
    exact WithBot.coe_lt_coe.mp this
  omega

/-- **Theorem 3.11(2a) (Hermite--Vandermonde transpose isomorphism at `(b_0, b_1) = (p, p + 1)`).** -/
theorem theorem_3_11_hermite_iso {p : ℕ} (hp : 1 ≤ p) {α : Fin (2 * p + 1) → ℂ}
    (hα : Function.Injective α) :
    let q := 2 * p + 1
    let hb : ∑ i : Fin 2, (![p, p + 1] : Fin 2 → ℕ) i = q := by simp [Fin.sum_univ_two]; omega
    Module.finrank ℂ (LinearMap.ker (koszulFlat p (jetTensor q 1 q α ![p, p + 1] hb))ᵀ.mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (logDerivMat false q p α).mulVecLin) := by
  classical
  intro q hb
  let b : Fin 2 → ℕ := ![p, p + 1]
  have hb_pos : ∀ j : Fin 2, 1 ≤ b j := fun j => by fin_cases j <;> simp [b] <;> omega
  have hb_le : ∀ j : Fin 2, b j ≤ p + 1 := fun j => by fin_cases j <;> simp [b]
  have hdeg_C_mul : ∀ (c : ℂ) (P : ℂ[X]), (Polynomial.C c * P).degree ≤ P.degree := fun c P =>
    (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl)
  have hderiv_inv_sq := deriv_inv_sq_omegaPoly hα
  have hlag_iff := lagrange_degreeLT_iff (p := p) hα
  have hlag_uniq := fun m J hm P₁ P₂ hEq => lagrange_degreeLT_uniq (p := p) (m := m) hα J hm P₁ P₂ hEq
  let Ω := omegaPoly α Finset.univ
  have hΩ'_ne : ∀ a : Fin q, Ω.derivative.eval (α a) ≠ 0 := fun a => by
    have hfac : Ω = (Polynomial.X - Polynomial.C (α a)) * omegaPoly α (Finset.univ.erase a) := by
      simp only [Ω, omegaPoly]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, omegaPoly_eval]
    exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
  have hΩ'_split : ∀ (J : SubFin q (p + 1)) (a : Fin q) (ha : a ∈ J.1),
      Ω.derivative.eval (α a) = (omegaPoly α (J.1.erase a)).eval (α a) * (omegaPoly α J.1ᶜ).eval (α a) := by
    intro J a ha
    have hfac : Ω = (Polynomial.X - Polynomial.C (α a)) * (omegaPoly α (J.1.erase a) * omegaPoly α J.1ᶜ) := by
      have hun : insert a (J.1.erase a ∪ J.1ᶜ) = Finset.univ := by
        rw [← Finset.insert_union, Finset.insert_erase ha, Finset.union_compl]
      have hdisj : Disjoint (J.1.erase a) J.1ᶜ :=
        Finset.disjoint_left.mpr fun x h1 h2 => Finset.mem_compl.mp h2 (Finset.mem_of_mem_erase h1)
      have hnot : a ∉ J.1.erase a ∪ J.1ᶜ := by
        simp [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, ha]
      simp only [Ω, omegaPoly, ← hun]
      rw [Finset.prod_insert hnot, Finset.prod_union hdisj]
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    simp
  -- Construct the exact linear equivalence `ker K_p(T)ᵀ ≃ₗ[ℂ] ker L^{signless}(2p+1, p)`.
  -- Step 1: Rescaling factor `scale I = (∏_{x ∈ I} (-1)^x.1 * Ω'(α x)) / Δ(Iᶜ)`.
  let scale (I : SubFin q p) : ℂ :=
    (∏ x ∈ I.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x))) / subsetVandermonde α I.1ᶜ
  have hscale_ne : ∀ I : SubFin q p, scale I ≠ 0 := fun I =>
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hΩ'_ne x))
      (subsetVandermonde_ne_zero hα I.1ᶜ)
  -- Key ratio identity: for `a ∈ J` and `I = J \ {a}`,
  -- `(kSign I a / (ω_{J \ {a}}(α a) * ω_{Jᶜ}(α a)^2)) = (Δ(Jᶜ) / ∏_{x ∈ J} ((-1)^x Ω'(α x))) * scale I`!
  have hratio : ∀ (J : SubFin q (p + 1)) (a : Fin q) (ha : a ∈ J.1),
      let I : SubFin q p := ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩
      kSign I.1 a / ((omegaPoly α (J.1.erase a)).eval (α a) * (omegaPoly α J.1ᶜ).eval (α a) ^ 2) =
        (subsetVandermonde α J.1ᶜ / (∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)))) * scale I := by
    intro J a ha I
    have hIc : I.1ᶜ = insert a J.1ᶜ := by
      ext x; simp only [I, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa]
    have haJc : a ∉ J.1ᶜ := fun h => Finset.mem_compl.mp h ha
    have hΔ := subsetVandermonde_insert α J.1ᶜ haJc
    rw [← hIc] at hΔ
    have hsign_sum : (I.1.filter fun x => x < a).card + (J.1ᶜ.filter fun x => x < a).card = a.1 := by
      have hun : I.1.filter (fun x => x < a) ∪ J.1ᶜ.filter (fun x => x < a) = Finset.univ.filter (fun x : Fin q => x < a) := by
        ext x; simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩); exact hlt; exact hlt
        · intro hlt
          by_cases hxJ : x ∈ J.1
          · exact Or.inl ⟨⟨ne_of_lt hlt, hxJ⟩, hlt⟩
          · exact Or.inr ⟨hxJ, hlt⟩
      have hdisj : Disjoint (I.1.filter fun x => x < a) (J.1ᶜ.filter fun x => x < a) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1)
      rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hfin : Finset.univ.filter (fun x : Fin q => x < a) =
          (Finset.range a.1).attach.image fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) a.2⟩ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨x.1, h, Fin.ext rfl⟩, fun ⟨t, ht, he⟩ => he ▸ ht⟩
      rw [hfin, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hprodJ : ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)) =
        ((-1 : ℂ) ^ a.1 * Ω.derivative.eval (α a)) * ∏ x ∈ I.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)) := by
      have : J.1 = insert a I.1 := (Finset.insert_erase ha).symm
      conv_lhs => rw [this, Finset.prod_insert (Finset.notMem_erase a J.1)]
    have hΩa := hΩ'_split J a ha
    have hne1 : (omegaPoly α (J.1.erase a)).eval (α a) ≠ 0 := by
      rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
    have hne2 : (omegaPoly α J.1ᶜ).eval (α a) ≠ 0 := by
      rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne fun heq => haJc (heq ▸ hc))
    have hne3 : ∏ x ∈ I.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hΩ'_ne x)
    have hne4 : subsetVandermonde α J.1ᶜ ≠ 0 := subsetVandermonde_ne_zero hα J.1ᶜ
    have hpow : (-1 : ℂ) ^ a.1 = kSign I.1 a * (-1 : ℂ) ^ (J.1ᶜ.filter fun x => x < a).card := by
      simp only [kSign, ← hsign_sum, pow_add]
    have hsign_sq : (-1 : ℂ) ^ (J.1ᶜ.filter fun x => x < a).card * (-1 : ℂ) ^ (J.1ᶜ.filter fun x => x < a).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hk_sq : kSign I.1 a * kSign I.1 a = 1 := by
      simp only [kSign, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hk_ne : kSign I.1 a ≠ 0 := by simp [kSign]
    have hs_ne : (-1 : ℂ) ^ (J.1ᶜ.filter fun x => x < a).card ≠ 0 := pow_ne_zero _ (by norm_num)
    have hinv_k : (kSign I.1 a)⁻¹ = kSign I.1 a := inv_eq_of_mul_eq_one_right hk_sq
    simp only [scale]
    rw [hprodJ, hΔ, hΩa, hpow]
    have hcancel_gen : ∀ (a' b' c' d' e' f' : ℂ),
        a' ≠ 0 → b' ≠ 0 → c' ≠ 0 → d' ≠ 0 → e' ≠ 0 → f' ≠ 0 →
        b' * b' = 1 → c' * c' = 1 →
        b' / (d' * e' ^ 2) = (a' / (b' * c' * (d' * e') * f')) * (f' / (c' * e' * a')) :=
      fun a' b' c' d' e' f' ha' hb' hc' hd' he' hf' hb2 hc2 => by
        field_simp [ha', hb', hc', hd', he', hf']
        calc b' ^ 2 * c' ^ 2
            = (b' * b') * (c' * c') := by ring
          _ = 1 := by rw [hb2, hc2, one_mul]
    exact hcancel_gen _ _ _ _ _ _ hne4 hk_ne hs_ne hne1 hne2 hne3 hk_sq hsign_sq
  -- Map `Φ : ker K_p(T)ᵀ →ₗ[ℂ] ker L^{signless}(q, p)` sending `y` to `v I = scale I * (R_y I).coeff 0`!
  -- Express `y` via polynomials `P_of_y y J j := polyOfVec (fun k => y (J, sigmaFinEquiv b hb ⟨j, k⟩))`.
  let P_of_y (y : SubFin q (p + 1) × Fin q → ℂ) (J : SubFin q (p + 1)) (j : Fin 2) : Polynomial.degreeLT ℂ (b j) :=
    ⟨polyOfVec (fun k : Fin (b j) => y (J, sigmaFinEquiv b hb ⟨j, k⟩)), polyOfVec_mem_degreeLT _⟩
  have hy_recon : ∀ (y : SubFin q (p + 1) × Fin q → ℂ),
      y = fun ⟨J, c⟩ => let jc := (sigmaFinEquiv b hb).symm c; (P_of_y y J jc.1).1.coeff jc.2.1 := by
    intro y; ext ⟨J, c⟩
    set jc := (sigmaFinEquiv b hb).symm c
    have hc : sigmaFinEquiv b hb jc = c := (sigmaFinEquiv b hb).apply_symm_apply c
    simp only [P_of_y, polyOfVec, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single jc.2]
    · simp only [jc, ↓reduceIte, mul_one, Sigma.eta, hc]
    · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- For any `y ∈ ker K_p(T)ᵀ`, `theorem_3_3_part4` yields a unique `R : SubFin q p → degreeLT 1`.
  have hR_exists : ∀ y : LinearMap.ker (koszulFlat p (jetTensor q 1 q α b hb))ᵀ.mulVecLin,
      ∃! R : SubFin q p → ℂ,
        ∀ (I : SubFin q p) (a : Fin q) (ha : a ∉ I.1) (j : Fin 2),
          let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
          kSign I.1 a * (P_of_y y.1 J j).1.eval (α a) =
            if j = 0 then
              (-2 : ℂ) * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a - α c)⁻¹
            else
              R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ := by
    intro y
    have h4 := (theorem_3_3_part4 (r := 1) hα b hb hb_pos hb_le (P_of_y y.1)).mp
      (by rw [← hy_recon y.1]; exact y.2)
    have hD1 : (p + 1) * (1 + 1) - q = 1 := by omega
    obtain ⟨R0, hR0, hR0u⟩ := h4
    refine ⟨fun I => (R0 I).1.coeff 0, ?_, ?_⟩
    · intro I a ha j J
      have hspec := hR0 I a ha j
      have hconst : (R0 I).1 = Polynomial.C ((R0 I).1.coeff 0) := by
        have hmem : (R0 I).1 ∈ Polynomial.degreeLT ℂ 1 := by simpa [hD1] using (R0 I).2
        ext d; cases d with
        | zero => simp
        | succ d' =>
          simp only [Polynomial.coeff_C_succ]
          exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hmem) (by exact_mod_cast Nat.succ_pos d'))
      rw [hconst] at hspec
      fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte, Fin.val_zero, Nat.factorial_zero, Nat.sub_zero,
          Nat.factorial_one, Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_one] at hspec ⊢
        rw [hspec]
        have hfun : (fun t : ℂ => (Polynomial.C ((R0 I).1.coeff 0)).eval t / (omegaPoly α J.1ᶜ).eval t ^ 2) =
            fun t => ((R0 I).1.coeff 0) * ((omegaPoly α J.1ᶜ).eval t ^ 2)⁻¹ :=
          funext fun t => by simp [div_eq_mul_inv]
        rw [hfun, deriv_const_mul_field']
        dsimp only
        rw [hderiv_inv_sq J.1ᶜ a (by simp [J])]
        ring
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero,
          Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_zero] at hspec ⊢
        have hJc : J.1ᶜ = (I.1)ᶜ.erase a := by
          ext x; simp [J, Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        rw [hJc]
        simpa [div_eq_mul_inv] using hspec
    · intro R' hR'
      let R'p : SubFin q p → Polynomial.degreeLT ℂ ((p + 1) * (1 + 1) - q) :=
        fun I => ⟨Polynomial.C (R' I), by
          rw [hD1, Polynomial.mem_degreeLT]
          exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)⟩
      have hEqp : R'p = R0 := hR0u R'p fun I a ha j => by
        have h := hR' I a ha j
        fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte] at h
          simp only [Fin.zero_eta, Nat.factorial_zero, Nat.sub_zero, Nat.factorial_one,
            Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_one, R'p]
          have hfun : (fun t : ℂ => (Polynomial.C (R' I)).eval t / (omegaPoly α (insert a I.1)ᶜ).eval t ^ 2) =
              fun t => R' I * ((omegaPoly α (insert a I.1)ᶜ).eval t ^ 2)⁻¹ :=
            funext fun t => by simp [div_eq_mul_inv]
          rw [hfun, deriv_const_mul_field']
          dsimp only
          rw [hderiv_inv_sq (insert a I.1)ᶜ a (by simp)]
          linear_combination h
        · simp only [Fin.mk_one, Fin.one_eq_zero_iff] at h
          simp only [Fin.mk_one, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero,
            Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_zero, R'p]
          simpa [div_eq_mul_inv] using h
      funext I
      have := congrArg (fun f : SubFin q p → Polynomial.degreeLT ℂ ((p + 1) * (1 + 1) - q) => (f I).1.coeff 0) hEqp
      simpa [R'p] using this
  -- Build the linear equivalence directly using `hR_exists`!
  let toKerL (y : LinearMap.ker (koszulFlat p (jetTensor q 1 q α b hb))ᵀ.mulVecLin) :
      LinearMap.ker (logDerivMat false q p α).mulVecLin :=
    ⟨fun I => scale I * (hR_exists y).choose I, by
      rw [LinearMap.mem_ker]; ext J
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      -- From `hlag_iff` applied to `P_of_y y.1 J 0`, the Lagrange sum vanishes!
      have hlag0 := (hlag_iff J (fun a => (P_of_y y.1 J 0).1.eval (α a.1))).mp ⟨P_of_y y.1 J 0, fun _ => rfl⟩
      -- Rewrite each summand via `(hR_exists y).choose_spec` and `hratio`!
      have hsum_eq : (∑ a : {x : Fin q // x ∈ J.1},
          (P_of_y y.1 J 0).1.eval (α a.1) / (omegaPoly α (J.1.erase a.1)).eval (α a.1)) =
        ((-2 : ℂ) * (subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)))) *
          ∑ I : SubFin q p, logDerivMat false q p α J I * (scale I * (hR_exists y).choose I) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun I : SubFin q p => I.1 ⊆ J.1))]
        · refine Finset.sum_bij (fun a _ => ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩)
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset a.1 J.1⟩)
            (fun a₁ _ a₂ _ heq => by
              dsimp only at heq
              apply Subtype.ext; by_contra hne
              have h1 : a₁.1 ∈ J.1.erase a₂.1 := Finset.mem_erase.mpr ⟨hne, a₁.2⟩
              have hset : J.1.erase a₁.1 = J.1.erase a₂.1 := congrArg Subtype.val heq
              rw [← hset] at h1; exact Finset.notMem_erase _ _ h1)
            (fun I hI => by
              obtain ⟨a, haJ, haI, _, hJins⟩ := sdiff_singleton_of_subset (Finset.mem_filter.mp hI).2
              exact ⟨⟨a, haJ⟩, Finset.mem_univ _, Subtype.ext (by dsimp only; rw [hJins, Finset.erase_insert haI])⟩)
            (fun a _ => ?_)
          let Ia : SubFin q p := ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩
          have hspec := (hR_exists y).choose_spec.1 Ia a.1 (Finset.notMem_erase a.1 J.1) 0
          simp only [↓reduceIte] at hspec
          have hJeq : (⟨insert a.1 Ia.1, by rw [Finset.card_insert_of_notMem (Finset.notMem_erase a.1 J.1), Ia.2]⟩ : SubFin q (p + 1)) = J :=
            Subtype.ext (Finset.insert_erase a.2)
          have hJins_val : insert a.1 Ia.1 = J.1 := Finset.insert_erase a.2
          rw [hJeq, hJins_val] at hspec
          have hkSign_sq : kSign Ia.1 a.1 * kSign Ia.1 a.1 = 1 := by
            simp only [kSign, ← pow_add, ← two_mul, pow_mul]; norm_num
          have hPval : (P_of_y y.1 J 0).1.eval (α a.1) =
              kSign Ia.1 a.1 * ((-2 : ℂ) * (hR_exists y).choose Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ *
                ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹) := by
            calc (P_of_y y.1 J 0).1.eval (α a.1)
                = (kSign Ia.1 a.1 * kSign Ia.1 a.1) * (P_of_y y.1 J 0).1.eval (α a.1) := by rw [hkSign_sq, one_mul]
              _ = kSign Ia.1 a.1 * (kSign Ia.1 a.1 * (P_of_y y.1 J 0).1.eval (α a.1)) := by ring
              _ = _ := by rw [hspec]
          have hLval : logDerivMat false q p α J Ia = ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by
            have hsdiff : J.1 \ Ia.1 = {a.1} := by
              ext x; simp only [Ia, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
              exact ⟨fun ⟨hxJ, hn⟩ => by by_contra hne; exact hn hne hxJ, fun hx => ⟨hx ▸ a.2, fun hne _ => hne hx⟩⟩
            have hIa_sub : Ia.1 ⊆ J.1 := Finset.erase_subset a.1 J.1
            simp [logDerivMat, hIa_sub, hsdiff]
          rw [hPval, hLval]
          have hrat := hratio J a.1 a.2
          change kSign Ia.1 a.1 / ((omegaPoly α (J.1.erase a.1)).eval (α a.1) * (omegaPoly α J.1ᶜ).eval (α a.1) ^ 2) = _ at hrat
          calc kSign Ia.1 a.1 * (-2 * (hR_exists y).choose Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ *
                  ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹) / (omegaPoly α (J.1.erase a.1)).eval (α a.1)
              = (-2) * (kSign Ia.1 a.1 / ((omegaPoly α (J.1.erase a.1)).eval (α a.1) * (omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)) *
                  (hR_exists y).choose Ia * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by ring
            _ = (-2) * ((subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x))) * scale Ia) *
                  (hR_exists y).choose Ia * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by rw [hrat]
            _ = _ := by ring
        · intro I _ hnot
          have hnsub : ¬ I.1 ⊆ J.1 := by simpa using hnot
          simp [logDerivMat, hnsub]
      rw [hsum_eq] at hlag0
      have hfac_ne : (-2 : ℂ) * (subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x))) ≠ 0 :=
        mul_ne_zero (by norm_num) (div_ne_zero (subsetVandermonde_ne_zero hα J.1ᶜ)
          (Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hΩ'_ne x)))
      exact (mul_eq_zero.mp hlag0).resolve_left hfac_ne⟩
  -- Prove `toKerL` is bijective and linear!
  have hto_lin : ∃ e : LinearMap.ker (koszulFlat p (jetTensor q 1 q α b hb))ᵀ.mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (logDerivMat false q p α).mulVecLin, ∀ y, e y = toKerL y := by
    have hadd : ∀ y₁ y₂, toKerL (y₁ + y₂) = toKerL y₁ + toKerL y₂ := fun y₁ y₂ => by
      apply Subtype.ext; funext I
      have hRsum : (hR_exists (y₁ + y₂)).choose = fun I => (hR_exists y₁).choose I + (hR_exists y₂).choose I := by
        symm; apply (hR_exists (y₁ + y₂)).choose_spec.2
        intro I a ha j
        have h1 := (hR_exists y₁).choose_spec.1 I a ha j
        have h2 := (hR_exists y₂).choose_spec.1 I a ha j
        have hPadd : (P_of_y (y₁ + y₂).1 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩ j).1.eval (α a) =
            (P_of_y y₁.1 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩ j).1.eval (α a) +
            (P_of_y y₂.1 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩ j).1.eval (α a) := by
          simp only [P_of_y, polyOfVec, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        dsimp only at h1 h2 ⊢
        rw [hPadd, mul_add, h1, h2]; split_ifs <;> ring
      simp only [toKerL, Submodule.coe_add, Pi.add_apply, hRsum]; ring
    have hsmul : ∀ (c : ℂ) y, toKerL (c • y) = c • toKerL y := fun c y => by
      apply Subtype.ext; funext I
      have hRsm : (hR_exists (c • y)).choose = fun I => c * (hR_exists y).choose I := by
        symm; apply (hR_exists (c • y)).choose_spec.2
        intro I a ha j
        have h1 := (hR_exists y).choose_spec.1 I a ha j
        have hPsm : (P_of_y (c • y).1 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩ j).1.eval (α a) =
            c * (P_of_y y.1 ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩ j).1.eval (α a) := by
          simp only [P_of_y, polyOfVec, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
            SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        dsimp only at h1 ⊢
        rw [hPsm, ← mul_assoc, mul_comm (kSign I.1 a) c, mul_assoc, h1]; split_ifs <;> ring
      simp only [toKerL, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hRsm]; ring
    have hinj : Function.Injective toKerL := fun y₁ y₂ hEq => by
      have hR_eq : (hR_exists y₁).choose = (hR_exists y₂).choose := funext fun I => by
        have := congrFun (congrArg Subtype.val hEq) I
        exact mul_left_cancel₀ (hscale_ne I) this
      apply Subtype.ext; rw [hy_recon y₁.1, hy_recon y₂.1]; ext ⟨J, c⟩
      dsimp only
      set jc := (sigmaFinEquiv b hb).symm c
      suffices hP : P_of_y y₁.1 J jc.1 = P_of_y y₂.1 J jc.1 by rw [hP]
      refine hlag_uniq (b jc.1) J (hb_le jc.1) _ _ fun a ha => ?_
      let Ia : SubFin q p := ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩
      have h1 := (hR_exists y₁).choose_spec.1 Ia a (Finset.notMem_erase a J.1) jc.1
      have h2 := (hR_exists y₂).choose_spec.1 Ia a (Finset.notMem_erase a J.1) jc.1
      have hJeq : (⟨insert a Ia.1, by rw [Finset.card_insert_of_notMem (Finset.notMem_erase a J.1), Ia.2]⟩ : SubFin q (p + 1)) = J :=
        Subtype.ext (Finset.insert_erase ha)
      rw [hJeq, hR_eq] at h1; rw [hJeq] at h2
      exact mul_left_cancel₀ (by simp [kSign]) (h1.trans h2.symm)
    have hsurj : Function.Surjective toKerL := fun ⟨v, hv⟩ => by
      let R : SubFin q p → ℂ := fun I => v I / scale I
      -- For each `J`, construct `P J 0 ∈ degreeLT p` (using `hlag_iff` + `v ∈ ker L`!) and `P J 1 ∈ degreeLT (p + 1)` (unconstrained Lagrange)!
      have hex0 : ∀ J : SubFin q (p + 1), ∃ P0 : Polynomial.degreeLT ℂ p,
          ∀ a : {x : Fin q // x ∈ J.1},
            let Ia : SubFin q p := ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩
            P0.1.eval (α a.1) = kSign Ia.1 a.1 *
              ((-2 : ℂ) * R Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹) := by
        intro J
        rw [hlag_iff]
        have hvJ := congrFun hv J
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hvJ
        have hsum_eq : (∑ a : {x : Fin q // x ∈ J.1},
            kSign (J.1.erase a.1) a.1 * ((-2 : ℂ) * R ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩ *
              ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹) /
              (omegaPoly α (J.1.erase a.1)).eval (α a.1)) =
          ((-2 : ℂ) * (subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x)))) *
            ∑ I : SubFin q p, logDerivMat false q p α J I * v I := by
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun I : SubFin q p => I.1 ⊆ J.1))]
          · refine Finset.sum_bij (fun a _ => ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩)
              (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset a.1 J.1⟩)
              (fun a₁ _ a₂ _ heq => by
                dsimp only at heq
                apply Subtype.ext; by_contra hne
                have h1 : a₁.1 ∈ J.1.erase a₂.1 := Finset.mem_erase.mpr ⟨hne, a₁.2⟩
                have hset : J.1.erase a₁.1 = J.1.erase a₂.1 := congrArg Subtype.val heq
                rw [← hset] at h1; exact Finset.notMem_erase _ _ h1)
              (fun I hI => by
                obtain ⟨a, haJ, haI, _, hJins⟩ := sdiff_singleton_of_subset (Finset.mem_filter.mp hI).2
                exact ⟨⟨a, haJ⟩, Finset.mem_univ _, Subtype.ext (by dsimp only; rw [hJins, Finset.erase_insert haI])⟩)
              (fun a _ => ?_)
            let Ia : SubFin q p := ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩
            have hLval : logDerivMat false q p α J Ia = ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by
              have hsdiff : J.1 \ Ia.1 = {a.1} := by
                ext x; simp only [Ia, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
                exact ⟨fun ⟨hxJ, hn⟩ => by by_contra hne; exact hn hne hxJ, fun hx => ⟨hx ▸ a.2, fun hne _ => hne hx⟩⟩
              have hIa_sub : Ia.1 ⊆ J.1 := Finset.erase_subset a.1 J.1
              simp [logDerivMat, hIa_sub, hsdiff]
            have hrat := hratio J a.1 a.2
            change kSign Ia.1 a.1 / ((omegaPoly α (J.1.erase a.1)).eval (α a.1) * (omegaPoly α J.1ᶜ).eval (α a.1) ^ 2) = _ at hrat
            rw [hLval]
            have hsc_cancel : scale Ia * R Ia = v Ia := mul_div_cancel₀ (v Ia) (hscale_ne Ia)
            calc kSign Ia.1 a.1 * (-2 * R Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ *
                    ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹) / (omegaPoly α (J.1.erase a.1)).eval (α a.1)
                = (-2) * (kSign Ia.1 a.1 / ((omegaPoly α (J.1.erase a.1)).eval (α a.1) * (omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)) *
                    R Ia * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by ring
              _ = (-2) * ((subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x))) * scale Ia) *
                    R Ia * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by rw [hrat]
              _ = (-2) * (subsetVandermonde α J.1ᶜ / ∏ x ∈ J.1, ((-1 : ℂ) ^ x.1 * Ω.derivative.eval (α x))) *
                    (scale Ia * R Ia) * ∑ c ∈ J.1ᶜ, (α a.1 - α c)⁻¹ := by ring
              _ = _ := by rw [hsc_cancel]; ring
          · intro I _ hnot
            have hnsub : ¬ I.1 ⊆ J.1 := by simpa using hnot
            simp [logDerivMat, hnsub]
        rw [hsum_eq, hvJ, mul_zero]
      -- Construct `P J 1 ∈ degreeLT (p + 1)` via direct Lagrange formula!
      let P1_of (J : SubFin q (p + 1)) : Polynomial.degreeLT ℂ (p + 1) :=
        ⟨∑ a : {x : Fin q // x ∈ J.1},
          let Ia : SubFin q p := ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩
          Polynomial.C ((kSign Ia.1 a.1 * R Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹) /
            (omegaPoly α (J.1.erase a.1)).eval (α a.1)) * omegaPoly α (J.1.erase a.1), by
          refine Submodule.sum_mem _ fun a _ => ?_
          rw [Polynomial.mem_degreeLT]
          dsimp only
          refine lt_of_le_of_lt (hdeg_C_mul _ _) ?_
          rw [Polynomial.degree_eq_natDegree (omegaPoly_ne_zero α _), omegaPoly_natDegree,
            Finset.card_erase_of_mem a.2, J.2, Nat.add_sub_cancel]
          exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p)⟩
      have hP1_eval : ∀ (J : SubFin q (p + 1)) (a : {x : Fin q // x ∈ J.1}),
          let Ia : SubFin q p := ⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩
          (P1_of J).1.eval (α a.1) = kSign Ia.1 a.1 * R Ia * ((omegaPoly α J.1ᶜ).eval (α a.1) ^ 2)⁻¹ := by
        intro J a
        simp only [P1_of, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single a]
        · have hne : (omegaPoly α (J.1.erase a.1)).eval (α a.1) ≠ 0 := by
            rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hc).symm)
          exact div_mul_cancel₀ _ hne
        · intro c _ hne
          have hz : (omegaPoly α (J.1.erase c.1)).eval (α a.1) = 0 := by
            rw [omegaPoly_eval]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), a.2⟩) (sub_self (α a.1))
          rw [hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      let P_all (J : SubFin q (p + 1)) : ∀ j : Fin 2, Polynomial.degreeLT ℂ (b j) := fun j =>
        match j with
        | ⟨0, _⟩ => (hex0 J).choose
        | ⟨1, _⟩ => P1_of J
      let y0 : SubFin q (p + 1) × Fin q → ℂ := fun ⟨J, c⟩ =>
        let jc := (sigmaFinEquiv b hb).symm c
        (P_all J jc.1).1.coeff jc.2.1
      have hD1 : (p + 1) * (1 + 1) - q = 1 := by omega
      have hy0_mem : y0 ∈ LinearMap.ker (koszulFlat p (jetTensor q 1 q α b hb))ᵀ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        refine (theorem_3_3_part4 (r := 1) hα b hb hb_pos hb_le P_all).mpr ?_
        refine ⟨fun I => ⟨Polynomial.C (R I), by
            rw [hD1, Polynomial.mem_degreeLT]
            exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)⟩, ?_, ?_⟩
        · intro I a ha j
          let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
          have hIa : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self a I.1), J.2]; omega⟩ : SubFin q p) = I :=
            Subtype.ext (Finset.erase_insert ha)
          have hIa_val : J.1.erase a = I.1 := Finset.erase_insert ha
          have hkSign_sq : kSign I.1 a * kSign I.1 a = 1 := by
            simp only [kSign, ← pow_add, ← two_mul, pow_mul]; norm_num
          fin_cases j
          · simp only [Fin.zero_eta, Fin.val_zero, Nat.factorial_zero, Nat.sub_zero, Nat.factorial_one,
              Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_one, P_all]
            have h0 := (hex0 J).choose_spec ⟨a, Finset.mem_insert_self a I.1⟩
            dsimp only at h0; rw [hIa, hIa_val] at h0; rw [h0]
            have hfun : (fun t : ℂ => (Polynomial.C (R I)).eval t / (omegaPoly α J.1ᶜ).eval t ^ 2) =
                fun t => R I * ((omegaPoly α J.1ᶜ).eval t ^ 2)⁻¹ := funext fun t => by simp [div_eq_mul_inv]
            rw [hfun, deriv_const_mul_field']
            dsimp only
            rw [hderiv_inv_sq J.1ᶜ a (by simp [J])]
            calc kSign I.1 a * (kSign I.1 a * (-2 * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a - α c)⁻¹))
                = (kSign I.1 a * kSign I.1 a) * (-2 * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a - α c)⁻¹) := by ring
              _ = _ := by rw [hkSign_sq]; ring
          · simp only [Fin.mk_one, Fin.val_one, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero,
              Nat.cast_one, mul_one, inv_one, one_mul, iteratedDeriv_zero, P_all]
            have h1 := hP1_eval J ⟨a, Finset.mem_insert_self a I.1⟩
            dsimp only at h1; rw [hIa, hIa_val] at h1; rw [h1]
            simp only [Polynomial.eval_C, div_eq_mul_inv]
            calc kSign I.1 a * (kSign I.1 a * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹)
                = (kSign I.1 a * kSign I.1 a) * (R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹) := by ring
              _ = _ := by rw [hkSign_sq, one_mul]
        · intro R' hR'
          funext I; apply Subtype.ext
          have hconst : (R' I).1 = Polynomial.C ((R' I).1.coeff 0) := by
            have hmem : (R' I).1 ∈ Polynomial.degreeLT ℂ 1 := by simpa [hD1] using (R' I).2
            ext d; cases d with | zero => simp | succ d' =>
              simp only [Polynomial.coeff_C_succ]
              exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hmem) (by exact_mod_cast Nat.succ_pos d'))
          obtain ⟨a, ha⟩ : ∃ a : Fin q, a ∉ I.1 := by
            by_contra hall; push_neg at hall
            have : I.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            have := congrArg Finset.card this; rw [I.2, Finset.card_univ, Fintype.card_fin] at this; omega
          have hspec := hR' I a ha 1
          let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
          have hIa : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self a I.1), J.2]; omega⟩ : SubFin q p) = I :=
            Subtype.ext (Finset.erase_insert ha)
          have hIa_val : J.1.erase a = I.1 := Finset.erase_insert ha
          have h1 := hP1_eval J ⟨a, Finset.mem_insert_self a I.1⟩
          dsimp only at h1; rw [hIa, hIa_val] at h1
          have hkSign_sq : kSign I.1 a * kSign I.1 a = 1 := by
            simp only [kSign, ← pow_add, ← two_mul, pow_mul]; norm_num
          rw [hconst] at hspec
          simp only [Fin.val_one, Nat.factorial_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
            mul_one, inv_one, one_mul, iteratedDeriv_zero, Polynomial.eval_C, P_all] at hspec
          rw [h1] at hspec
          have hne : (omegaPoly α J.1ᶜ).eval (α a) ≠ 0 := by
            rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (hα.ne fun heq => by
              exact Finset.mem_compl.mp hc (heq ▸ Finset.mem_insert_self a I.1))
          have hEqR : (R' I).1.coeff 0 = R I := by
            have hmul : kSign I.1 a * (kSign I.1 a * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹) =
                R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ := by
              calc _ = (kSign I.1 a * kSign I.1 a) * (R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹) := by ring
                _ = _ := by rw [hkSign_sq, one_mul]
            rw [hmul, div_eq_mul_inv] at hspec
            exact (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hne)) hspec).symm
          rw [hconst, hEqR]
      refine ⟨⟨y0, hy0_mem⟩, Subtype.ext (funext fun I => ?_)⟩
      have hReq : (hR_exists ⟨y0, hy0_mem⟩).choose = R := by
        symm; apply (hR_exists ⟨y0, hy0_mem⟩).choose_spec.2
        intro I a ha j
        let J : SubFin q (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
        have hPeq : P_of_y y0 J j = P_all J j := by
          apply Subtype.ext; ext d
          simp only [P_of_y, polyOfVec, y0, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hd : d < b j
          · rw [Finset.sum_eq_single ⟨d, hd⟩]
            · rw [Equiv.symm_apply_apply]; simp
            · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm)), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero (fun k _ => by rw [if_neg (by have := k.2; omega), mul_zero])]
            exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (P_all J j).2) (by exact_mod_cast Nat.le_of_not_lt hd))).symm
        have hIa : (⟨J.1.erase a, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self a I.1), J.2]; omega⟩ : SubFin q p) = I :=
          Subtype.ext (Finset.erase_insert ha)
        have hIa_val : J.1.erase a = I.1 := Finset.erase_insert ha
        have hkSign_sq : kSign I.1 a * kSign I.1 a = 1 := by
          simp only [kSign, ← pow_add, ← two_mul, pow_mul]; norm_num
        dsimp only
        rw [hPeq]; fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte, P_all]
          have h0 := (hex0 J).choose_spec ⟨a, Finset.mem_insert_self a I.1⟩
          dsimp only at h0; rw [hIa, hIa_val] at h0; rw [h0]
          calc kSign I.1 a * (kSign I.1 a * (-2 * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a - α c)⁻¹))
              = (kSign I.1 a * kSign I.1 a) * (-2 * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹ * ∑ c ∈ J.1ᶜ, (α a - α c)⁻¹) := by ring
            _ = _ := by rw [hkSign_sq, one_mul]
        · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, P_all]
          have h1 := hP1_eval J ⟨a, Finset.mem_insert_self a I.1⟩
          dsimp only at h1; rw [hIa, hIa_val] at h1; rw [h1]
          calc kSign I.1 a * (kSign I.1 a * R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹)
              = (kSign I.1 a * kSign I.1 a) * (R I * ((omegaPoly α J.1ᶜ).eval (α a) ^ 2)⁻¹) := by ring
            _ = _ := by rw [hkSign_sq, one_mul]
      change scale I * (hR_exists ⟨y0, hy0_mem⟩).choose I = v I
      rw [hReq]; dsimp only [R]; exact mul_div_cancel₀ (v I) (hscale_ne I)
    exact ⟨LinearEquiv.ofBijective ⟨⟨toKerL, hadd⟩, hsmul⟩ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  obtain ⟨e, _⟩ := hto_lin
  exact LinearEquiv.finrank_eq e

/-- Disjoint-parameter case of the Cauchy-residue master identity for `T_r^{signless}`. -/
private lemma theorem_3_11_residue_master_disj {q r m : ℕ} (hm : 1 ≤ m) {α : Fin q → ℂ}
    (hα : Function.Injective α) (M : SubFin q (r + 1)) (t : Fin m → ℂ)
    (ht_inj : Function.Injective t) (hdisj : ∀ a ∈ M.1, ∀ j : Fin m, α a ≠ t j) :
    ∑ a ∈ M.1,
      (∑ b ∈ M.1.erase a, (α a - α b)⁻¹) * (∏ j : Fin m, (omegaPoly α (M.1.erase a)).eval (t j)) =
    (2 : ℂ)⁻¹ * ∑ ℓ : Fin m,
      (Polynomial.derivative^[2] (omegaPoly α M.1)).eval (t ℓ) *
        ∏ j ∈ Finset.univ.erase ℓ, (omegaPoly α M.1).eval (t j) / (t j - t ℓ) := by
  classical
  -- Lagrange vanishing of the `(r + m)`-th coefficient of `H(z) = (1/2) ω_M''(z)` on the `r + 1 + m` distinct points `S = α(M) ∪ t([m])`!
  let S : Finset ℂ := M.1.image α ∪ Finset.univ.image t
  have hS_disj : Disjoint (M.1.image α) (Finset.univ.image t) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      exact hdisj a ha j hj.symm
  have hS_card : S.card = r + 1 + m := by
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_image_of_injective _ hα, M.2,
      Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
  have hdeg_C_mul : ∀ (c : ℂ) (P : ℂ[X]), (Polynomial.C c * P).degree ≤ P.degree := fun c P =>
    (Polynomial.degree_mul_le _ _).trans (by simpa using add_le_add Polynomial.degree_C_le le_rfl)
  let H : ℂ[X] := Polynomial.C (2 : ℂ)⁻¹ * Polynomial.derivative^[2] (omegaPoly α M.1)
  have hH_deg : H ∈ Polynomial.degreeLT ℂ (S.card - 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hH0 : H = 0
    · rw [hH0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · refine lt_of_le_of_lt (hdeg_C_mul _ _) ?_
      have hd1 : (Polynomial.derivative (omegaPoly α M.1)).natDegree ≤ r := by
        have := Polynomial.natDegree_derivative_le (omegaPoly α M.1)
        rw [omegaPoly_natDegree, M.2] at this; omega
      have hd2 : (Polynomial.derivative^[2] (omegaPoly α M.1)).natDegree ≤ r - 1 := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
        have := Polynomial.natDegree_derivative_le (Polynomial.derivative (omegaPoly α M.1))
        omega
      by_cases h20 : Polynomial.derivative^[2] (omegaPoly α M.1) = 0
      · rw [h20, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h20]
        have hlt : (Polynomial.derivative^[2] (omegaPoly α M.1)).natDegree < S.card - 1 := by omega
        exact WithBot.coe_lt_coe.mpr hlt
  -- Prove the pure-algebra Lagrange identity `∑ u ∈ S, H.eval u / ∏ v ∈ S.erase u, (u - v) = 0`!
  have hlag_zero : ∑ u ∈ S, H.eval u / ∏ v ∈ S.erase u, (u - v) = 0 := by
    let Q_u (u : ℂ) : ℂ[X] := ∏ v ∈ S.erase u, (Polynomial.X - Polynomial.C v)
    let L : ℂ[X] := ∑ u ∈ S, Polynomial.C (H.eval u / ∏ v ∈ S.erase u, (u - v)) * Q_u u
    have hL_deg : L ∈ Polynomial.degreeLT ℂ S.card := by
      refine Submodule.sum_mem _ fun u hu => ?_
      rw [Polynomial.mem_degreeLT]
      refine lt_of_le_of_lt (hdeg_C_mul _ _) ?_
      have hQne : Q_u u ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero
      rw [Polynomial.degree_eq_natDegree hQne, Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu]
      have hlt : S.card - 1 < S.card := by omega
      exact WithBot.coe_lt_coe.mpr hlt
    have hHL : H = L := by
      have hroots : ∀ u ∈ S, (H - L).eval u = 0 := fun u hu => by
        rw [Polynomial.eval_sub, sub_eq_zero]; symm
        simp only [L, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single u]
        · have hQev : (Q_u u).eval u = ∏ v ∈ S.erase u, (u - v) := by simp [Q_u, Polynomial.eval_prod]
          rw [hQev, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun v hv => sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm)]
        · intro w _ hne
          rw [show (Q_u w).eval u = ∏ v ∈ S.erase w, (u - v) from by simp [Q_u, Polynomial.eval_prod],
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hu⟩) (sub_self _), mul_zero]
        · intro h; exact absurd hu h
      have hdvd : (∏ u ∈ S, (Polynomial.X - Polynomial.C u)) ∣ (H - L) :=
        Finset.prod_dvd_of_coprime (fun a _ b _ hne => Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne)))
          fun u hu => Polynomial.dvd_iff_isRoot.mpr (hroots u hu)
      by_contra hne
      have h1 := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
      rw [Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)] at h1
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at h1
      have h2 : H - L ∈ Polynomial.degreeLT ℂ S.card :=
        Submodule.sub_mem _ (by
          rw [Polynomial.mem_degreeLT]
          have hlt : S.card - 1 < S.card := by omega
          exact lt_trans (Polynomial.mem_degreeLT.mp hH_deg) (WithBot.coe_lt_coe.mpr hlt)) hL_deg
      have h3 := Polynomial.mem_degreeLT.mp h2
      rw [Polynomial.degree_eq_natDegree (sub_ne_zero.mpr hne)] at h3
      have hlt : (H - L).natDegree < S.card := WithBot.coe_lt_coe.mp h3
      omega
    have hcoeff : L.coeff (S.card - 1) = ∑ u ∈ S, H.eval u / ∏ v ∈ S.erase u, (u - v) := by
      simp only [L, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hmon : (Q_u u).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hd : (Q_u u).natDegree = S.card - 1 := by
        rw [Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)]
        simp [Finset.card_erase_of_mem hu]
      rw [← hd, hmon.coeff_natDegree, mul_one]
    rw [← hcoeff, ← hHL]
    exact Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hH_deg)
  -- Helper: `(1/2) ω_M''(α a) = ω_{M \ {a}}(α a) * ∑_{b ∈ M \ {a}} (α a - α b)⁻¹`.
  have hsecond_deriv : ∀ a ∈ M.1,
      H.eval (α a) = (omegaPoly α (M.1.erase a)).eval (α a) * ∑ b ∈ M.1.erase a, (α a - α b)⁻¹ := by
    intro a ha
    have hfac : omegaPoly α M.1 = (Polynomial.X - Polynomial.C (α a)) * omegaPoly α (M.1.erase a) := by
      simp only [omegaPoly]; rw [← Finset.mul_prod_erase _ _ ha]
    have hd2 : Polynomial.derivative^[2] (omegaPoly α M.1) =
        Polynomial.C 2 * Polynomial.derivative (omegaPoly α (M.1.erase a)) +
        (Polynomial.X - Polynomial.C (α a)) * Polynomial.derivative^[2] (omegaPoly α (M.1.erase a)) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hfac, Polynomial.derivative_mul,
        Polynomial.derivative_X_sub_C, one_mul, Polynomial.derivative_add]
      ring_nf; simp [Polynomial.C_ofNat]
    have hd1_eval : (Polynomial.derivative (omegaPoly α (M.1.erase a))).eval (α a) =
        (omegaPoly α (M.1.erase a)).eval (α a) * ∑ b ∈ M.1.erase a, (α a - α b)⁻¹ := by
      have h1 : (fun z : ℂ => (omegaPoly α (M.1.erase a)).eval z) = ∏ b ∈ M.1.erase a, (fun z => z - α b) :=
        funext fun z => by rw [omegaPoly_eval, Finset.prod_apply]
      have hda := HasDerivAt.finset_prod (u := M.1.erase a) (f := fun b z => z - α b) (f' := fun _ => (1 : ℂ))
        fun b _ => (hasDerivAt_id (α a)).sub_const (α b)
      have hev : (Polynomial.derivative (omegaPoly α (M.1.erase a))).eval (α a) =
          deriv (fun z : ℂ => (omegaPoly α (M.1.erase a)).eval z) (α a) := by
        simpa [iteratedDeriv_one] using (iteratedDeriv_poly_eval (omegaPoly α (M.1.erase a)) 1 (α a)).symm
      rw [hev, h1, hda.deriv, omegaPoly_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [smul_eq_mul, mul_one]
      rw [← Finset.mul_prod_erase _ _ hb]
      have hne : α a - α b ≠ 0 := sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hb).symm)
      field_simp [hne]
    simp only [H, hd2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero, hd1_eval]
    ring
  -- Multiply `hlag_zero` by `(-1)^m * ∏ j, ω_M(t j)` and split `S = α(M) ⊔ t([m])`!
  have hmul0 : ((-1 : ℂ) ^ m * ∏ j : Fin m, (omegaPoly α M.1).eval (t j)) *
      (∑ u ∈ S, H.eval u / ∏ v ∈ S.erase u, (u - v)) = 0 := by rw [hlag_zero, mul_zero]
  rw [Finset.sum_union hS_disj, Finset.sum_image (fun _ _ _ _ h => hα h),
    Finset.sum_image (fun _ _ _ _ h => ht_inj h), mul_add] at hmul0
  have hpart1 : ((-1 : ℂ) ^ m * ∏ j : Fin m, (omegaPoly α M.1).eval (t j)) *
      (∑ a ∈ M.1, H.eval (α a) / ∏ v ∈ S.erase (α a), (α a - v)) =
      ∑ a ∈ M.1, (∑ b ∈ M.1.erase a, (α a - α b)⁻¹) * ∏ j : Fin m, (omegaPoly α (M.1.erase a)).eval (t j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hSe : S.erase (α a) = (M.1.erase a).image α ∪ Finset.univ.image t := by
      ext z; simp only [S, Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, ⟨b, hb, rfl⟩ | ⟨j, rfl⟩⟩
        · exact Or.inl ⟨b, ⟨fun h => hne (h ▸ rfl), hb⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨b, ⟨hne, hb⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨hα.ne hne, Or.inl ⟨b, hb, rfl⟩⟩
        · exact ⟨(hdisj a ha j).symm, Or.inr ⟨j, rfl⟩⟩
    have hdisj_e : Disjoint ((M.1.erase a).image α) (Finset.univ.image t) :=
      Finset.disjoint_of_subset_left (Finset.image_subset_image (Finset.erase_subset a M.1)) hS_disj
    have hden : ∏ v ∈ S.erase (α a), (α a - v) =
        (omegaPoly α (M.1.erase a)).eval (α a) * ((-1 : ℂ) ^ m * ∏ j : Fin m, (t j - α a)) := by
      rw [hSe, Finset.prod_union hdisj_e, Finset.prod_image (fun _ _ _ _ h => hα h),
        Finset.prod_image (fun _ _ _ _ h => ht_inj h), omegaPoly_eval]
      congr 1
      rw [show (-1 : ℂ) ^ m = ∏ _j : Fin m, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    have hnum_prod : ∏ j : Fin m, (omegaPoly α M.1).eval (t j) =
        (∏ j : Fin m, (t j - α a)) * ∏ j : Fin m, (omegaPoly α (M.1.erase a)).eval (t j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by
        rw [omegaPoly_eval, omegaPoly_eval, ← Finset.mul_prod_erase _ _ ha]
    have hne1 : (omegaPoly α (M.1.erase a)).eval (α a) ≠ 0 := by
      rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hb).symm)
    have hne2 : ∏ j : Fin m, (t j - α a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hdisj a ha j).symm
    have hne3 : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rw [hsecond_deriv a ha, hden, hnum_prod]
    field_simp [hne1, hne2, hne3]
  have hpart2 : ((-1 : ℂ) ^ m * ∏ j : Fin m, (omegaPoly α M.1).eval (t j)) *
      (∑ ℓ : Fin m, H.eval (t ℓ) / ∏ v ∈ S.erase (t ℓ), (t ℓ - v)) =
      -((2 : ℂ)⁻¹ * ∑ ℓ : Fin m,
        (Polynomial.derivative^[2] (omegaPoly α M.1)).eval (t ℓ) *
          ∏ j ∈ Finset.univ.erase ℓ, (omegaPoly α M.1).eval (t j) / (t j - t ℓ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hSe : S.erase (t ℓ) = M.1.image α ∪ (Finset.univ.erase ℓ).image t := by
      ext z; simp only [S, Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, ⟨a, ha, rfl⟩ | ⟨j, rfl⟩⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨j, ⟨fun (h : j = ℓ) => hne (h ▸ rfl), trivial⟩, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨j, ⟨hne, _⟩, rfl⟩)
        · exact ⟨hdisj a ha ℓ, Or.inl ⟨a, ha, rfl⟩⟩
        · exact ⟨ht_inj.ne hne, Or.inr ⟨j, rfl⟩⟩
    have hdisj_e : Disjoint (M.1.image α) ((Finset.univ.erase ℓ).image t) :=
      Finset.disjoint_of_subset_right (Finset.image_subset_image (Finset.erase_subset ℓ _)) hS_disj
    have hden : ∏ v ∈ S.erase (t ℓ), (t ℓ - v) =
        (omegaPoly α M.1).eval (t ℓ) * ((-1 : ℂ) ^ (m - 1) * ∏ j ∈ Finset.univ.erase ℓ, (t j - t ℓ)) := by
      rw [hSe, Finset.prod_union hdisj_e, Finset.prod_image (fun _ _ _ _ h => hα h),
        Finset.prod_image (fun _ _ _ _ h => ht_inj h), omegaPoly_eval]
      congr 1
      have hce : (Finset.univ.erase ℓ).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
      rw [show (-1 : ℂ) ^ (m - 1) = ∏ _j ∈ Finset.univ.erase ℓ, (-1 : ℂ) by rw [Finset.prod_const, hce],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    have hnum_prod : ∏ j : Fin m, (omegaPoly α M.1).eval (t j) =
        (omegaPoly α M.1).eval (t ℓ) * ∏ j ∈ Finset.univ.erase ℓ, (omegaPoly α M.1).eval (t j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ)).symm
    have hne1 : (omegaPoly α M.1).eval (t ℓ) ≠ 0 := by
      rw [omegaPoly_eval]; exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hdisj a ha ℓ).symm
    have hne2 : ∏ j ∈ Finset.univ.erase ℓ, (t j - t ℓ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ht_inj.ne (Finset.ne_of_mem_erase hj))
    have hm_pow : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m - 1)) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ]; ring
    have hne3 : (-1 : ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hden, hnum_prod, Finset.prod_div_distrib, hm_pow]
    simp only [H, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hne1, hne2, hne3]
  rw [hpart1, hpart2] at hmul0
  exact eq_of_sub_eq_zero (by linear_combination hmul0)

/-- **Theorem 3.11(2b) (Cauchy-residue master identity for `T_r^{signless}`, all distinct `t_1, …, t_m ∈ ℂ`).** -/
theorem theorem_3_11_residue_master {q r m : ℕ} (hm : 1 ≤ m) {α : Fin q → ℂ}
    (hα : Function.Injective α) (M : SubFin q (r + 1)) (t : Fin m → ℂ)
    (ht_inj : Function.Injective t) :
    ∑ a ∈ M.1,
      (∑ b ∈ M.1.erase a, (α a - α b)⁻¹) * (∏ j : Fin m, (omegaPoly α (M.1.erase a)).eval (t j)) =
    (2 : ℂ)⁻¹ * ∑ ℓ : Fin m,
      (Polynomial.derivative^[2] (omegaPoly α M.1)).eval (t ℓ) *
        ∏ j ∈ Finset.univ.erase ℓ, (omegaPoly α M.1).eval (t j) / (t j - t ℓ) := by
  classical
  -- Both sides at shifted parameters `t j + c` are evaluations of univariate polynomials `P_L, P_R : ℂ[X]` at `c`,
  -- because `(t j + c) - (t ℓ + c) = t j - t ℓ` is independent of `c`!
  let shiftP (P : ℂ[X]) (z : ℂ) : ℂ[X] := P.comp (Polynomial.X + Polynomial.C z)
  have hshift_eval : ∀ (P : ℂ[X]) (z c : ℂ), (shiftP P z).eval c = P.eval (c + z) := fun P z c => by
    simp [shiftP, Polynomial.eval_comp]
  let P_L : ℂ[X] :=
    ∑ a ∈ M.1,
      Polynomial.C (∑ b ∈ M.1.erase a, (α a - α b)⁻¹) *
        ∏ j : Fin m, shiftP (omegaPoly α (M.1.erase a)) (t j)
  let P_R : ℂ[X] :=
    Polynomial.C (2 : ℂ)⁻¹ * ∑ ℓ : Fin m,
      shiftP (Polynomial.derivative^[2] (omegaPoly α M.1)) (t ℓ) *
        ∏ j ∈ Finset.univ.erase ℓ,
          Polynomial.C (t j - t ℓ)⁻¹ * shiftP (omegaPoly α M.1) (t j)
  have hPeval : ∀ c : ℂ,
      P_L.eval c = ∑ a ∈ M.1,
        (∑ b ∈ M.1.erase a, (α a - α b)⁻¹) * (∏ j : Fin m, (omegaPoly α (M.1.erase a)).eval (t j + c)) ∧
      P_R.eval c = (2 : ℂ)⁻¹ * ∑ ℓ : Fin m,
        (Polynomial.derivative^[2] (omegaPoly α M.1)).eval (t ℓ + c) *
          ∏ j ∈ Finset.univ.erase ℓ, (omegaPoly α M.1).eval (t j + c) / (t j - t ℓ) := fun c => by
    constructor
    · change Polynomial.evalRingHom c P_L = _
      simp only [P_L, map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        hshift_eval, add_comm c]
    · change Polynomial.evalRingHom c P_R = _
      simp only [P_R, map_mul, map_sum, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        hshift_eval, add_comm c]
      congr 1; refine Finset.sum_congr rfl fun ℓ _ => ?_; congr 1
      refine Finset.prod_congr rfl fun j _ => ?_; ring
  let bad : Finset ℂ := M.1.biUnion fun a => Finset.univ.image fun j : Fin m => α a - t j
  have hEqPoly : P_L = P_R := by
    by_contra hne
    have hsub_ne : P_L - P_R ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨c, hc_not⟩ := Infinite.exists_notMem_finset (bad ∪ (P_L - P_R).roots.toFinset)
    rw [Finset.mem_union, not_or] at hc_not
    have hdisj : ∀ a ∈ M.1, ∀ j : Fin m, α a ≠ t j + c := fun a ha j heq =>
      hc_not.1 (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by linear_combination heq⟩⟩)
    have ht_c_inj : Function.Injective (fun j : Fin m => t j + c) := fun j₁ j₂ h =>
      ht_inj (add_right_cancel h)
    have hval := theorem_3_11_residue_master_disj hm hα M (fun j => t j + c) ht_c_inj hdisj
    have hsub_tc : ∀ j ℓ : Fin m, (t j + c) - (t ℓ + c) = t j - t ℓ := fun j ℓ => by ring
    simp_rw [hsub_tc] at hval
    have hzero : (P_L - P_R).eval c = 0 := by
      rw [Polynomial.eval_sub, (hPeval c).1, (hPeval c).2, hval, sub_self]
    exact hc_not.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr hzero))
  have h0 : P_L.eval 0 = P_R.eval 0 := congrArg (Polynomial.eval 0) hEqPoly
  rw [(hPeval 0).1, (hPeval 0).2] at h0
  simpa only [add_zero] using h0

/-- Elementary cumulative-sum list for partition prefix encoding. -/
private def prefixSums : List ℕ → ℕ → List ℕ
  | [], a => [a]
  | x :: xs, a => a :: prefixSums xs (a + x)

private lemma prefixSums_ne_nil (M : List ℕ) (a : ℕ) : prefixSums M a ≠ [] := by
  cases M <;> simp [prefixSums]

private lemma prefixSums_getLast (M : List ℕ) (a : ℕ) :
    (prefixSums M a).getLast (prefixSums_ne_nil M a) = a + M.sum := by
  induction M generalizing a with
  | nil => simp [prefixSums]
  | cons x xs ih =>
    simp only [prefixSums, List.getLast_cons (prefixSums_ne_nil xs (a + x)), ih (a + x), List.sum_cons]
    omega

private lemma prefixSums_pairwise (M : List ℕ) (a : ℕ) (hpos : ∀ x ∈ M, 0 < x) :
    (prefixSums M a).Pairwise (· < ·) := by
  induction M generalizing a with
  | nil => simp [prefixSums]
  | cons x xs ih =>
    have hx : 0 < x := hpos x (by simp)
    have hpw := ih (a + x) (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    simp only [prefixSums, List.pairwise_cons]
    refine ⟨fun z hz => ?_, hpw⟩
    cases xs with
    | nil => simp [prefixSums] at hz; omega
    | cons y ys =>
      simp only [prefixSums, List.mem_cons] at hz
      rcases hz with rfl | hzt
      · omega
      · exact lt_trans (by omega) ((List.pairwise_cons.mp hpw).1 z hzt)

private lemma prefixSums_zipWith (M : List ℕ) (a : ℕ) :
    M = (prefixSums M a).dropLast.zipWith (fun u v => v - u) (prefixSums M a).tail := by
  induction M generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have hdl : (a :: prefixSums xs (a + x)).dropLast = a :: (prefixSums xs (a + x)).dropLast :=
      List.dropLast_cons_of_ne_nil (prefixSums_ne_nil xs (a + x))
    have hsc_head : ∃ tl, prefixSums xs (a + x) = (a + x) :: tl := by
      cases xs <;> exact ⟨_, rfl⟩
    obtain ⟨tl, htl⟩ := hsc_head
    simp only [prefixSums, hdl, List.tail_cons]
    conv_rhs => arg 3; rw [htl]
    rw [List.zipWith_cons_cons, show a + x - a = x by omega]
    congr 1
    have htail_eq : tl = (prefixSums xs (a + x)).tail := by rw [htl]; rfl
    rw [htail_eq]
    exact ih (a + x)

/-- **Theorem 3.11(3) (Partition-number ceiling `p(r) < C_r` for all `r ≥ 3`, ruling out the `Δ^2`-shuffle route).** -/
theorem theorem_3_11_shuffle_bound (r : ℕ) (hr : 3 ≤ r) :
    Fintype.card (Nat.Partition r) < catalan r := by
  -- Step 1: `p(r) ≤ 2^(r - 1)` via injective encoding of partitions into subsets of `Fin (r - 1)` (partial sums of parts!).
  have hp_le : Fintype.card (Nat.Partition r) ≤ 2 ^ (r - 1) := by
    let enc : Nat.Partition r → Finset (Fin (r - 1)) := fun lam =>
      let L : List ℕ := lam.parts.sort (· ≥ ·)
      let psums : List ℕ := (prefixSums L 0).tail.dropLast
      Finset.univ.filter fun i : Fin (r - 1) => (i.1 + 1) ∈ psums
    have henc_inj : Function.Injective enc := by
      intro lam₁ lam₂ hEq
      have hrec : ∀ lam : Nat.Partition r,
          let L := lam.parts.sort (· ≥ ·)
          let psums := (prefixSums L 0).tail.dropLast
          psums.Pairwise (· < ·) ∧ (∀ x ∈ psums, 1 ≤ x ∧ x ≤ r - 1) ∧
          L = (0 :: psums).zipWith (fun a b => b - a) (psums ++ [r]) := by
        intro lam
        let L := lam.parts.sort (· ≥ ·)
        have hpos : ∀ a ∈ L, 0 < a := fun a ha => lam.parts_pos ((Multiset.mem_sort _).mp ha)
        have hsum : L.sum = r := by
          have hs : L.sum = lam.parts.sum := by
            dsimp only [L]
            rw [← Multiset.sum_coe, Multiset.sort_eq]
          rw [hs]; exact lam.parts_sum
        have hne : L ≠ [] := fun hemp => by rw [hemp, List.sum_nil] at hsum; omega
        obtain ⟨x0, xs0, hL_cons⟩ : ∃ x0 xs0, L = x0 :: xs0 := List.exists_cons_of_ne_nil hne
        have hpw := prefixSums_pairwise L 0 hpos
        have hzip := prefixSums_zipWith L 0
        have hsc_eq : prefixSums L 0 = 0 :: prefixSums xs0 x0 := by rw [hL_cons]; simp [prefixSums]
        have htl_eq : (prefixSums L 0).tail = prefixSums xs0 x0 := by rw [hsc_eq]; rfl
        have htl_ne : (prefixSums L 0).tail ≠ [] := by rw [htl_eq]; exact prefixSums_ne_nil xs0 x0
        have htl_last : (prefixSums L 0).tail = (prefixSums L 0).tail.dropLast ++ [r] := by
          have h1 := List.dropLast_append_getLast htl_ne
          have h2 : (prefixSums L 0).tail.getLast htl_ne = r := by
            have h3 := prefixSums_getLast xs0 x0
            have h4 : x0 + xs0.sum = r := by rw [← List.sum_cons, ← hL_cons]; exact hsum
            have h5 : (prefixSums L 0).tail.getLast htl_ne = (prefixSums xs0 x0).getLast (prefixSums_ne_nil xs0 x0) := by
              congr 1
            rw [h5, h3, h4]
          rw [h2] at h1; exact h1.symm
        have hdl_eq : (prefixSums L 0).dropLast = 0 :: (prefixSums L 0).tail.dropLast := by
          rw [hsc_eq, List.dropLast_cons_of_ne_nil (prefixSums_ne_nil xs0 x0), List.tail_cons]
        refine ⟨?_, ?_, ?_⟩
        · have h1 := (List.pairwise_cons.mp (hsc_eq ▸ hpw)).2
          rw [← htl_eq, htl_last] at h1
          exact (List.pairwise_append.mp h1).1
        · intro x hx
          have h1 := List.pairwise_cons.mp (hsc_eq ▸ hpw)
          have hmem_tl : x ∈ prefixSums xs0 x0 := by rw [← htl_eq, htl_last]; exact List.mem_append_left _ hx
          have hgt0 : 0 < x := h1.1 x hmem_tl
          have h2 := h1.2
          rw [← htl_eq, htl_last] at h2
          have hlt_r : x < r := (List.pairwise_append.mp h2).2.2 x hx r (List.mem_singleton_self r)
          omega
        · change L = (0 :: (prefixSums L 0).tail.dropLast).zipWith (fun a b => b - a) ((prefixSums L 0).tail.dropLast ++ [r])
          rw [← hdl_eq, ← htl_last]
          exact hzip
      obtain ⟨hpw1, hbd1, hL1⟩ := hrec lam₁
      obtain ⟨hpw2, hbd2, hL2⟩ := hrec lam₂
      have hps_mem : ∀ x, x ∈ (prefixSums (lam₁.parts.sort (· ≥ ·)) 0).tail.dropLast ↔
          x ∈ (prefixSums (lam₂.parts.sort (· ≥ ·)) 0).tail.dropLast := fun x => by
        constructor
        · intro hx1
          have ⟨hlo, hhi⟩ := hbd1 x hx1
          have hmem1 : (⟨x - 1, by omega⟩ : Fin (r - 1)) ∈ enc lam₁ := by
            simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, show x - 1 + 1 = x by omega]; exact hx1
          rw [hEq] at hmem1
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, show x - 1 + 1 = x by omega] at hmem1
          exact hmem1
        · intro hx2
          have ⟨hlo, hhi⟩ := hbd2 x hx2
          have hmem2 : (⟨x - 1, by omega⟩ : Fin (r - 1)) ∈ enc lam₂ := by
            simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, show x - 1 + 1 = x by omega]; exact hx2
          rw [← hEq] at hmem2
          simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, show x - 1 + 1 = x by omega] at hmem2
          exact hmem2
      -- Two strictly increasing lists with the same elements are equal!
      have hlist_eq : ∀ (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
        intro A
        induction A with
        | nil =>
          intro B _ _ hiff; cases B with
          | nil => rfl
          | cons b bs => exact absurd ((hiff b).mpr (by simp)) (by simp)
        | cons a as ih =>
          intro B hA hB hiff
          cases B with
          | nil => exact absurd ((hiff a).mp (by simp)) (by simp)
          | cons b bs =>
            have hA' := List.pairwise_cons.mp hA
            have hB' := List.pairwise_cons.mp hB
            have hab : a = b := by
              have haB := (hiff a).mp (by simp)
              have hbA := (hiff b).mpr (by simp)
              rcases List.mem_cons.mp haB with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hbA with rfl | hbas
                · rfl
                · exfalso; exact lt_asymm (hA'.1 b hbas) (hB'.1 a habs)
            subst hab
            congr 1
            refine ih bs hA'.2 hB'.2 fun x => ?_
            constructor
            · intro hx
              have hne : x ≠ a := (ne_of_lt (hA'.1 x hx)).symm
              exact (List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
            · intro hx
              have hne : x ≠ a := (ne_of_lt (hB'.1 x hx)).symm
              exact (List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne
      have hps_eq := hlist_eq _ _ hpw1 hpw2 hps_mem
      have hsort_eq : lam₁.parts.sort (· ≥ ·) = lam₂.parts.sort (· ≥ ·) := by rw [hL1, hL2, hps_eq]
      apply Nat.Partition.ext
      have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hsort_eq
      simpa using this
    calc Fintype.card (Nat.Partition r)
        ≤ Fintype.card (Finset (Fin (r - 1))) := Fintype.card_le_of_injective enc henc_inj
      _ = 2 ^ (r - 1) := by rw [Fintype.card_finset, Fintype.card_fin]
  -- Step 2: `2^(r - 1) < C_r` for all `r ≥ 3` (base `r = 3`: `4 < 5`; step `C_{n+1} ≥ 2 C_n` for `n ≥ 1`)!
  have hcat_gt : ∀ n : ℕ, 3 ≤ n → 2 ^ (n - 1) < catalan n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn3 : n = 2
      · subst hn3
        have h3 : catalan 3 = 5 := by
          rw [catalan_eq_centralBinom_div 3, Nat.centralBinom_eq_two_mul_choose]
          decide
        rw [show 2 + 1 = 3 by rfl, h3]; norm_num
      · have hn_ge3 : 3 ≤ n := by omega
        have hstep : 2 * catalan n ≤ catalan (n + 1) := by
          have h1 : (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
            have hc1 : catalan n * (n + 1) = Nat.choose (2 * n) n := by
              have := catalan_eq_centralBinom_div n
              rw [Nat.centralBinom_eq_two_mul_choose] at this
              have hdvd : (n + 1) ∣ Nat.choose (2 * n) n := by
                have := Nat.succ_dvd_centralBinom n
                rwa [Nat.centralBinom_eq_two_mul_choose] at this
              rw [this, Nat.div_mul_cancel hdvd]
            have hc2 : catalan (n + 1) * (n + 2) = Nat.choose (2 * (n + 1)) (n + 1) := by
              have := catalan_eq_centralBinom_div (n + 1)
              rw [Nat.centralBinom_eq_two_mul_choose] at this
              have hdvd : (n + 2) ∣ Nat.choose (2 * (n + 1)) (n + 1) := by
                have := Nat.succ_dvd_centralBinom (n + 1)
                rwa [Nat.centralBinom_eq_two_mul_choose] at this
              rw [this, Nat.div_mul_cancel hdvd]
            have hcb : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = (4 * n + 2) * Nat.choose (2 * n) n := by
              have h5 : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
                rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]; congr 1; omega
              have h7 : Nat.choose (2 * n) (n + 1) * (n + 1) = Nat.choose (2 * n) n * n := by
                have := Nat.choose_succ_right_eq (2 * n) n
                have hsub : 2 * n - n = n := by omega
                rw [hsub] at this; linarith
              rw [show 2 * (n + 1) = 2 * n + 2 by omega]
              have h8 : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
                rw [Nat.choose_succ_succ (2 * n + 1) n, h5]; ring
              have h9 : Nat.choose (2 * n + 1) n * (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
                have hsym2 : Nat.choose (2 * n) (n - 1) = Nat.choose (2 * n) (n + 1) := by
                  rw [← Nat.choose_symm (by omega : n - 1 ≤ 2 * n)]; congr 1; omega
                have hrec2 : Nat.choose (2 * n + 1) n = Nat.choose (2 * n) n + Nat.choose (2 * n) (n - 1) := by
                  cases n with
                  | zero => omega
                  | succ m =>
                    change Nat.choose (2 * (m + 1) + 1) (m + 1) = Nat.choose (2 * (m + 1)) (m + 1) + Nat.choose (2 * (m + 1)) m
                    rw [Nat.choose_succ_succ, add_comm]
                rw [hrec2, hsym2, add_mul, h7]; ring
              rw [h8]; linarith
            nlinarith
          nlinarith
        have hih := ih hn_ge3
        have hp2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have : n = (n - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel]
        omega
  exact lt_of_le_of_lt hp_le (hcat_gt r hr)

end

end FlatteningBarriers




