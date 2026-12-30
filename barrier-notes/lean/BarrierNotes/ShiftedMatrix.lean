import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Section 2 Preliminaries: Shifted Boolean Separation Matrices and Dual Ratios

This module formalizes Section 2 of
*Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank*:
- Boolean functions `BoolFunc n`, positive/negative fibers `PosSet f`, `NegSet f`,
  Hamming distance `hammingDist`, separation matrix `sepMat f`, strata `Q_k f`,
  and shifted separation matrix `shiftedMat f ε`;
- Hypercube connectivity (`nonconstant_Q1_nonempty`) and nonnegativity characterization
  (`shiftedMat_nonneg_iff`);
- Canonical rank-one factors `L_ia` (Eq. (2.1)), `sepMat_eq_sum_Lia` (`rkp (sepMat f) ≤ 2n`),
  and `shifted1_rkp_le_min` (`rkp (M(f) - J) ≤ min(|A|, |B|) ≤ 2^(n-1)`);
- Exact equivalence between nonnegative outer-product rank-one matrices and nonnegative matrices
  of linear-algebraic rank `≤ 1` (`isNonnegRankOne_iff_rank_le_one`);
- Nonnegative rank `rkp`, rank-one box `RankOneBox`, fractional nonnegative rank `rkpFrac`,
  light-class dual supremum `alphaL`, Rothvoß ratio `rrRatio`, weak duality
  (`rr_le_rkpFrac`, `rkpFrac_le_rkp`, Eq. (2.2)), and stratum mass functionals
  (`mu_k`, `l1Norm`, `linfNorm`, `tauMass`, `tauK`, `tauInfty`, `tauEdge`).
-/

open scoped BigOperators
open Finset

namespace BarrierNotes

/-! ## Section 2.1: Boolean Functions, Hamming Distance, and Shifted Separation Matrix -/

abbrev BoolVec (n : ℕ) := Fin n → Bool
abbrev BoolFunc (n : ℕ) := BoolVec n → Bool

abbrev PosSet {n : ℕ} (f : BoolFunc n) := {x : BoolVec n // f x = true}
abbrev NegSet {n : ℕ} (f : BoolFunc n) := {y : BoolVec n // f y = false}

def IsNonconstant {n : ℕ} (f : BoolFunc n) : Prop :=
  (∃ x : BoolVec n, f x = true) ∧ (∃ y : BoolVec n, f y = false)

lemma IsNonconstant.nonempty_pos {n : ℕ} {f : BoolFunc n} (hf : IsNonconstant f) :
    Nonempty (PosSet f) :=
  let ⟨x, hx⟩ := hf.1; ⟨⟨x, hx⟩⟩

lemma IsNonconstant.nonempty_neg {n : ℕ} {f : BoolFunc n} (hf : IsNonconstant f) :
    Nonempty (NegSet f) :=
  let ⟨y, hy⟩ := hf.2; ⟨⟨y, hy⟩⟩

lemma card_pos_add_card_neg {n : ℕ} (f : BoolFunc n) :
    Fintype.card (PosSet f) + Fintype.card (NegSet f) = 2 ^ n := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hneg : (univ.filter fun y : BoolVec n => f y = false) =
      (univ.filter fun x : BoolVec n => ¬ (f x = true)) := by
    ext x; cases f x <;> simp
  rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma min_card_pos_neg_le {n : ℕ} (hn : 1 ≤ n) (f : BoolFunc n) :
    min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) ≤ 2 ^ (n - 1) := by
  have hsum := card_pos_add_card_neg f
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  omega

/-- Hamming distance on `{0, 1}^n`. -/
def hammingDist {n : ℕ} (x y : BoolVec n) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

lemma hammingDist_self {n : ℕ} (x : BoolVec n) : hammingDist x x = 0 := by
  simp [hammingDist]

lemma hammingDist_comm {n : ℕ} (x y : BoolVec n) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

lemma hammingDist_eq_zero_iff {n : ℕ} (x y : BoolVec n) : hammingDist x y = 0 ↔ x = y := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hne; exact h (mem_univ i) hne
  · intro h i _; simp [h]

lemma hammingDist_pos_of_ne {n : ℕ} {x y : BoolVec n} (h : x ≠ y) : 1 ≤ hammingDist x y := by
  by_contra hlt
  have h0 : hammingDist x y = 0 := by omega
  exact h ((hammingDist_eq_zero_iff x y).mp h0)

lemma hammingDist_le {n : ℕ} (x y : BoolVec n) : hammingDist x y ≤ n := by
  unfold hammingDist
  calc (univ.filter fun i : Fin n => x i ≠ y i).card ≤ (univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

lemma hammingDist_pos_of_pos_neg {n : ℕ} {f : BoolFunc n} (x : PosSet f) (y : NegSet f) :
    1 ≤ hammingDist x.1 y.1 := by
  apply hammingDist_pos_of_ne
  intro hxy
  have h1 := x.2
  have h2 := y.2
  rw [hxy] at h1
  simp [h1] at h2

lemma hammingDist_triangle {n : ℕ} (x y z : BoolVec n) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  calc (univ.filter fun i : Fin n => x i ≠ z i).card
      ≤ ((univ.filter fun i : Fin n => x i ≠ y i) ∪
         (univ.filter fun i : Fin n => y i ≠ z i)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
        by_contra hnot
        push_neg at hnot
        exact hi (hnot.1.trans hnot.2)
    _ ≤ (univ.filter fun i : Fin n => x i ≠ y i).card +
        (univ.filter fun i : Fin n => y i ≠ z i).card :=
        Finset.card_union_le _ _

/-- Hamming-distance strata `Q_k(f) = {(x, y) ∈ A × B : d_H(x, y) = k}`. -/
def Q_k {n : ℕ} (f : BoolFunc n) (k : ℕ) : Finset (PosSet f × NegSet f) :=
  univ.filter fun p => hammingDist p.1.1 p.2.1 = k

/-- Separation matrix `M(f)_{x,y} = d_H(x, y)`. -/
def sepMat {n : ℕ} (f : BoolFunc n) : Matrix (PosSet f) (NegSet f) ℝ :=
  fun x y => (hammingDist x.1 y.1 : ℝ)

/-- All-ones matrix `J` on `A × B`. -/
def allOnesMat {n : ℕ} (f : BoolFunc n) : Matrix (PosSet f) (NegSet f) ℝ :=
  fun _ _ => 1

/-- Shifted separation matrix `M^ε = M(f) - ε J`. -/
def shiftedMat {n : ℕ} (f : BoolFunc n) (ε : ℝ) : Matrix (PosSet f) (NegSet f) ℝ :=
  fun x y => (hammingDist x.1 y.1 : ℝ) - ε

lemma shiftedMat_eq_sub {n : ℕ} (f : BoolFunc n) (ε : ℝ) :
    shiftedMat f ε = sepMat f - ε • allOnesMat f := by
  ext x y; simp [shiftedMat, sepMat, allOnesMat]

/-- Connectivity of the hypercube `Q_n`: every nonconstant Boolean function has `Q_1 ≠ ∅`. -/
theorem nonconstant_Q1_nonempty {n : ℕ} {f : BoolFunc n} (hf : IsNonconstant f) :
    (Q_k f 1).Nonempty := by
  have haux : ∀ d : ℕ, ∀ x y : BoolVec n, f x = true → f y = false →
      hammingDist x y = d → (Q_k f 1).Nonempty := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x y hx hy hd
      have hpos : 1 ≤ hammingDist x y := hammingDist_pos_of_pos_neg ⟨x, hx⟩ ⟨y, hy⟩
      by_cases h1 : d = 1
      · refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
        simp [Q_k, hd, h1]
      · have hge2 : 2 ≤ d := by omega
        have hne_set : (univ.filter fun i : Fin n => x i ≠ y i).Nonempty :=
          Finset.card_pos.mp (by unfold hammingDist at hpos; omega)
        obtain ⟨i₀, hi₀⟩ := hne_set
        simp only [mem_filter, mem_univ, true_and] at hi₀
        let z : BoolVec n := Function.update x i₀ (y i₀)
        have hxz : hammingDist x z = 1 := by
          unfold hammingDist
          have hfilt : (univ.filter fun i : Fin n => x i ≠ z i) = {i₀} := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_singleton, z]
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · simp [hi]
          rw [hfilt, Finset.card_singleton]
        have hzy : hammingDist z y = d - 1 := by
          unfold hammingDist at hd ⊢
          have hfilt : (univ.filter fun i : Fin n => z i ≠ y i) =
              (univ.filter fun i : Fin n => x i ≠ y i).erase i₀ := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_erase, z]
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi]
          rw [hfilt, Finset.card_erase_of_mem (by simp [hi₀]), hd]
        cases hfz : f z
        · refine ⟨(⟨x, hx⟩, ⟨z, hfz⟩), ?_⟩
          simp [Q_k, hxz]
        · exact ih (d - 1) (by omega) z y hfz hy hzy
  obtain ⟨x, hx⟩ := hf.1
  obtain ⟨y, hy⟩ := hf.2
  exact haux (hammingDist x y) x y hx hy rfl

lemma shiftedMat_nonneg_of_le_one {n : ℕ} (f : BoolFunc n) {ε : ℝ} (hε : ε ≤ 1) :
    ∀ x y, 0 ≤ shiftedMat f ε x y := by
  intro x y
  simp only [shiftedMat]
  have hd : (1 : ℝ) ≤ (hammingDist x.1 y.1 : ℝ) := by
    exact_mod_cast hammingDist_pos_of_pos_neg x y
  linarith

theorem shiftedMat_nonneg_iff {n : ℕ} {f : BoolFunc n} (hf : IsNonconstant f) (ε : ℝ) :
    (∀ x y, 0 ≤ shiftedMat f ε x y) ↔ ε ≤ 1 := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy⟩ := nonconstant_Q1_nonempty hf
    simp only [Q_k, mem_filter, mem_univ, true_and] at hxy
    have h0 := h x y
    simp only [shiftedMat, hxy, Nat.cast_one] at h0
    linarith
  · exact shiftedMat_nonneg_of_le_one f

/-! ## Section 2.2: Nonnegative Rank, Rank-One Box, Fractional Rank, and Weak Duality -/

def IsNonneg {α β : Type*} (M : Matrix α β ℝ) : Prop :=
  ∀ x y, 0 ≤ M x y

def MatLe {α β : Type*} (R M : Matrix α β ℝ) : Prop :=
  ∀ x y, R x y ≤ M x y

def IsNonnegRankOne {α β : Type*} (R : Matrix α β ℝ) : Prop :=
  ∃ (u : α → ℝ) (v : β → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ y, 0 ≤ v y) ∧ R = Matrix.vecMulVec u v

lemma IsNonnegRankOne.isNonneg {α β : Type*} {R : Matrix α β ℝ} (h : IsNonnegRankOne R) :
    IsNonneg R := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  intro x y
  exact mul_nonneg (hu x) (hv y)

lemma IsNonnegRankOne.smul {α β : Type*} {R : Matrix α β ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : IsNonnegRankOne R) : IsNonnegRankOne (c • R) := by
  rcases h with ⟨u, v, hu, hv, rfl⟩
  refine ⟨fun x => c * u x, v, fun x => mul_nonneg hc (hu x), hv, ?_⟩
  ext x y; simp [Matrix.vecMulVec, mul_assoc]

lemma isNonnegRankOne_zero {α β : Type*} : IsNonnegRankOne (0 : Matrix α β ℝ) :=
  ⟨0, 0, fun _ => le_refl 0, fun _ => le_refl 0, by ext x y; simp [Matrix.vecMulVec]⟩

/-- Equivalence between nonnegative outer-product rank-one matrices and nonnegative matrices
of linear-algebraic rank `≤ 1`. -/
theorem isNonnegRankOne_iff_rank_le_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (R : Matrix α β ℝ) :
    IsNonnegRankOne R ↔ IsNonneg R ∧ R.rank ≤ 1 := by
  constructor
  · intro h
    refine ⟨h.isNonneg, ?_⟩
    rcases h with ⟨u, v, _, _, rfl⟩
    unfold Matrix.rank
    have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span ℝ {u} := by
      rintro _ ⟨w, rfl⟩
      have hvec : (Matrix.vecMulVec u v).mulVecLin w = (∑ y : β, v y * w y) • u := by
        ext x
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec u v).mulVecLin)
        ≤ Module.finrank ℝ (Submodule.span ℝ {u}) := Submodule.finrank_mono hle
      _ ≤ 1 := by
          by_cases hu : u = 0
          · subst hu; rw [Submodule.span_zero_singleton]; simp
          · rw [finrank_span_singleton hu]
  · rintro ⟨hnn, hrk⟩
    by_cases h0 : R = 0
    · subst h0; exact isNonnegRankOne_zero
    · have hex : ∃ x₀ y₀, R x₀ y₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact h0 (Matrix.ext hall)
      obtain ⟨x₀, y₀, hne⟩ := hex
      have hpos : 0 < R x₀ y₀ := lt_of_le_of_ne (hnn x₀ y₀) (Ne.symm hne)
      let c₀ : α → ℝ := fun x => R x y₀
      have hc₀_ne : c₀ ≠ 0 := fun hc => hne (congrFun hc x₀)
      have hc₀_mem : c₀ ∈ LinearMap.range R.mulVecLin := by
        refine ⟨Pi.single y₀ 1, ?_⟩
        ext x
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, c₀]
      have hspan_le : Submodule.span ℝ {c₀} ≤ LinearMap.range R.mulVecLin :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc₀_mem)
      have hfin1 : Module.finrank ℝ (Submodule.span ℝ {c₀}) = 1 :=
        finrank_span_singleton hc₀_ne
      have hrange_eq : LinearMap.range R.mulVecLin = Submodule.span ℝ {c₀} := by
        exact (Submodule.eq_of_le_of_finrank_le hspan_le (by rw [hfin1]; exact hrk)).symm
      refine ⟨fun x => R x y₀ / R x₀ y₀, fun y => R x₀ y,
        fun x => div_nonneg (hnn x y₀) hpos.le, fun y => hnn x₀ y, ?_⟩
      ext x y
      have hcol_mem : (fun x' => R x' y) ∈ Submodule.span ℝ {c₀} := by
        rw [← hrange_eq]
        refine ⟨Pi.single y 1, ?_⟩
        ext x'
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Submodule.mem_span_singleton] at hcol_mem
      obtain ⟨s, hs⟩ := hcol_mem
      have hsx₀ : s * R x₀ y₀ = R x₀ y := by
        have := congrFun hs x₀
        simpa [c₀, smul_eq_mul] using this
      have hs_eq : s = R x₀ y / R x₀ y₀ := eq_div_of_mul_eq hpos.ne' hsx₀
      have hsx : s * R x y₀ = R x y := by
        have := congrFun hs x
        simpa [c₀, smul_eq_mul] using this
      simp only [Matrix.vecMulVec_apply]
      rw [← hsx, hs_eq]
      ring

/-- Existence of a length-`r` nonnegative rank-one decomposition. -/
def HasNonnegRankLe {α β : Type*} (M : Matrix α β ℝ) (r : ℕ) : Prop :=
  ∃ R : Fin r → Matrix α β ℝ, (∀ j, IsNonnegRankOne (R j)) ∧ M = ∑ j, R j

/-- Nonnegative rank `rk_+(M)` (with empty-sum convention `rkp 0 = 0`). -/
noncomputable def rkp {α β : Type*} (M : Matrix α β ℝ) : ℕ :=
  sInf {r : ℕ | HasNonnegRankLe M r}

lemma rkp_le_of_hasNonnegRankLe {α β : Type*} {M : Matrix α β ℝ} {r : ℕ}
    (h : HasNonnegRankLe M r) : rkp M ≤ r :=
  Nat.sInf_le h

lemma rkp_zero {α β : Type*} : rkp (0 : Matrix α β ℝ) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply rkp_le_of_hasNonnegRankLe
  exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

lemma hasNonnegRankLe_card_rows {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    HasNonnegRankLe M (Fintype.card α) := by
  let e := (Fintype.equivFin α).symm
  refine ⟨fun j => Matrix.vecMulVec (fun x => if x = e j then 1 else 0) (fun y => M (e j) y),
    fun j => ⟨fun x => if x = e j then 1 else 0, fun y => M (e j) y,
      fun x => by dsimp only; split_ifs <;> norm_num, fun y => hM (e j) y, rfl⟩, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (Fintype.equivFin α x)]
  · simp [e]
  · intro j _ hj
    have hne : x ≠ e j := by
      intro h; apply hj
      have := congrArg (Fintype.equivFin α) h
      simpa [e] using this.symm
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

lemma hasNonnegRankLe_card_cols {α β : Type*} [Fintype β] [DecidableEq β]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    HasNonnegRankLe M (Fintype.card β) := by
  let e := (Fintype.equivFin β).symm
  refine ⟨fun j => Matrix.vecMulVec (fun x => M x (e j)) (fun y => if y = e j then 1 else 0),
    fun j => ⟨fun x => M x (e j), fun y => if y = e j then 1 else 0,
      fun x => hM x (e j), fun y => by dsimp only; split_ifs <;> norm_num, rfl⟩, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (Fintype.equivFin β y)]
  · simp [e]
  · intro j _ hj
    have hne : y ≠ e j := by
      intro h; apply hj
      have := congrArg (Fintype.equivFin β) h
      simpa [e] using this.symm
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

lemma hasNonnegRankLe_rkp {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    HasNonnegRankLe M (rkp M) :=
  Nat.sInf_mem (s := {r : ℕ | HasNonnegRankLe M r}) ⟨Fintype.card α, hasNonnegRankLe_card_rows hM⟩

lemma rkp_le_min_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    rkp M ≤ min (Fintype.card α) (Fintype.card β) :=
  le_min (rkp_le_of_hasNonnegRankLe (hasNonnegRankLe_card_rows hM))
         (rkp_le_of_hasNonnegRankLe (hasNonnegRankLe_card_cols hM))

/-! ### Canonical Rank-One Factors `L_{i,a}` (Eq. (2.1)) -/

/-- Canonical coordinate separation rank-one factor `L_{i,a}` (Eq. (2.1)). -/
def L_ia {n : ℕ} (f : BoolFunc n) (i : Fin n) (a : Bool) :
    Matrix (PosSet f) (NegSet f) ℝ :=
  Matrix.vecMulVec
    (fun x => if x.1 i = a then 1 else 0)
    (fun y => if y.1 i = !a then 1 else 0)

lemma L_ia_isNonnegRankOne {n : ℕ} (f : BoolFunc n) (i : Fin n) (a : Bool) :
    IsNonnegRankOne (L_ia f i a) :=
  ⟨fun x => if x.1 i = a then 1 else 0,
   fun y => if y.1 i = !a then 1 else 0,
   fun x => by dsimp only; split_ifs <;> norm_num,
   fun y => by dsimp only; split_ifs <;> norm_num,
   rfl⟩

/-- Exact decomposition `M(f) = ∑_{i=1}^n ∑_{a ∈ {0,1}} L_{i,a}`. -/
theorem sepMat_eq_sum_Lia {n : ℕ} (f : BoolFunc n) :
    sepMat f = ∑ i : Fin n, ∑ a : Bool, L_ia f i a := by
  ext x y
  simp only [sepMat, Matrix.sum_apply, L_ia, Fintype.sum_bool]
  unfold hammingDist
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : x.1 i <;> cases hy : y.1 i <;> simp [Matrix.vecMulVec_apply, hx, hy]

/-- `rk_+(M(f)) ≤ 2n`. -/
theorem sepMat_rkp_le {n : ℕ} (f : BoolFunc n) : rkp (sepMat f) ≤ 2 * n := by
  apply rkp_le_of_hasNonnegRankLe
  let e : Fin (2 * n) ≃ Fin n × Bool :=
    (Fintype.equivOfCardEq (by simp [Fintype.card_prod, mul_comm])).symm
  refine ⟨fun j => L_ia f (e j).1 (e j).2, fun j => L_ia_isNonnegRankOne f _ _, ?_⟩
  rw [sepMat_eq_sum_Lia]
  have h1 : (∑ i : Fin n, ∑ a : Bool, L_ia f i a) = ∑ p : Fin n × Bool, L_ia f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Bool => L_ia f p.1 p.2)).symm
  rw [h1]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- `rk_+(M(f) - J) ≤ min(|A|, |B|)`. -/
theorem shifted1_rkp_le_min {n : ℕ} (f : BoolFunc n) :
    rkp (shiftedMat f 1) ≤ min (Fintype.card (PosSet f)) (Fintype.card (NegSet f)) :=
  rkp_le_min_card (shiftedMat_nonneg_of_le_one f le_rfl)

/-- `rk_+(M(f) - J) ≤ 2^(n-1)` for `n ≥ 1`. -/
theorem shifted1_rkp_le_pow {n : ℕ} (hn : 1 ≤ n) (f : BoolFunc n) :
    rkp (shiftedMat f 1) ≤ 2 ^ (n - 1) :=
  (shifted1_rkp_le_min f).trans (min_card_pos_neg_le hn f)

/-! ### Fractional Nonnegative Rank, Dual Supremum, and Weak Duality (Eq. (2.2)) -/

def RankOneBox {α β : Type*} (M : Matrix α β ℝ) : Set (Matrix α β ℝ) :=
  {R | IsNonnegRankOne R ∧ MatLe R M}

lemma RankOneBox.isNonneg {α β : Type*} {M R : Matrix α β ℝ} (h : R ∈ RankOneBox M) :
    IsNonneg R := h.1.isNonneg

lemma zero_mem_rankOneBox {α β : Type*} {M : Matrix α β ℝ} (hM : IsNonneg M) :
    (0 : Matrix α β ℝ) ∈ RankOneBox M :=
  ⟨isNonnegRankOne_zero, fun x y => hM x y⟩

def FracDecompSum {α β : Type*} (M : Matrix α β ℝ) (s : ℝ) : Prop :=
  ∃ (m : ℕ) (lam : Fin m → ℝ) (R : Fin m → Matrix α β ℝ),
    (∀ j, 0 ≤ lam j) ∧ (∀ j, R j ∈ RankOneBox M) ∧
    M = ∑ j, lam j • R j ∧ s = ∑ j, lam j

/-- Fractional nonnegative rank `rk_+^{frac}(M)`. -/
noncomputable def rkpFrac {α β : Type*} (M : Matrix α β ℝ) : ℝ :=
  sInf {s : ℝ | FracDecompSum M s}

lemma bddBelow_fracDecompSum {α β : Type*} (M : Matrix α β ℝ) :
    BddBelow {s : ℝ | FracDecompSum M s} := by
  refine ⟨0, ?_⟩
  rintro s ⟨m, lam, R, hlam, _, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => hlam j

lemma fracDecompSum_of_hasNonnegRankLe {α β : Type*} {M : Matrix α β ℝ} {r : ℕ}
    (h : HasNonnegRankLe M r) : FracDecompSum M (r : ℝ) := by
  rcases h with ⟨R, hR, hsum⟩
  refine ⟨r, fun _ => 1, R, fun _ => zero_le_one, fun j => ⟨hR j, ?_⟩, ?_, ?_⟩
  · intro x y
    rw [hsum, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun k => R k x y) (fun k _ => (hR k).isNonneg x y) (mem_univ j)
  · simp [hsum]
  · simp

lemma nonempty_fracDecompSum {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    {s : ℝ | FracDecompSum M s}.Nonempty :=
  ⟨(rkp M : ℝ), fracDecompSum_of_hasNonnegRankLe (hasNonnegRankLe_rkp hM)⟩

lemma rkpFrac_le_of_decomp {α β : Type*} {M : Matrix α β ℝ} {s : ℝ}
    (h : FracDecompSum M s) : rkpFrac M ≤ s :=
  csInf_le (bddBelow_fracDecompSum M) h

lemma rkpFrac_nonneg {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) : 0 ≤ rkpFrac M := by
  apply le_csInf (nonempty_fracDecompSum hM)
  rintro s ⟨m, lam, R, hlam, _, _, rfl⟩
  exact Finset.sum_nonneg fun j _ => hlam j

lemma rkpFrac_zero {α β : Type*} : rkpFrac (0 : Matrix α β ℝ) = 0 := by
  apply le_antisymm
  · apply rkpFrac_le_of_decomp
    exact ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp, by simp⟩
  · have hne : {s : ℝ | FracDecompSum (0 : Matrix α β ℝ) s}.Nonempty :=
      ⟨0, 0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, by simp, by simp⟩
    apply le_csInf hne
    rintro s ⟨m, lam, R, hlam, _, _, rfl⟩
    exact Finset.sum_nonneg fun j _ => hlam j

/-- Right inequality of Eq. (2.2): `rk_+^{frac}(M) ≤ rk_+(M)`. -/
theorem rkpFrac_le_rkp {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) :
    rkpFrac M ≤ (rkp M : ℝ) :=
  rkpFrac_le_of_decomp (fracDecompSum_of_hasNonnegRankLe (hasNonnegRankLe_rkp hM))

/-- Frobenius matrix inner product `⟨W, R⟩ = ∑_{x,y} W_{x,y} R_{x,y}`. -/
def matInner {α β : Type*} [Fintype α] [Fintype β] (W R : Matrix α β ℝ) : ℝ :=
  ∑ x : α, ∑ y : β, W x y * R x y

lemma matInner_add_right {α β : Type*} [Fintype α] [Fintype β]
    (W R₁ R₂ : Matrix α β ℝ) :
    matInner W (R₁ + R₂) = matInner W R₁ + matInner W R₂ := by
  simp only [matInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma matInner_smul_right {α β : Type*} [Fintype α] [Fintype β]
    (W R : Matrix α β ℝ) (c : ℝ) :
    matInner W (c • R) = c * matInner W R := by
  simp only [matInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma matInner_sum_right {α β ι : Type*} [Fintype α] [Fintype β]
    (s : Finset ι) (W : Matrix α β ℝ) (R : ι → Matrix α β ℝ) :
    matInner W (∑ j ∈ s, R j) = ∑ j ∈ s, matInner W (R j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, matInner_add_right, ih, Finset.sum_insert ha]

/-- Light-class dual supremum `α_L(W) = sup_{R ∈ L} ⟨W, R⟩`. -/
noncomputable def alphaL {α β : Type*} [Fintype α] [Fintype β]
    (L : Set (Matrix α β ℝ)) (W : Matrix α β ℝ) : ℝ :=
  sSup (matInner W '' L)

/-- Full rank-one box dual supremum `α(W; M)`. -/
noncomputable def alphaBox {α β : Type*} [Fintype α] [Fintype β]
    (W M : Matrix α β ℝ) : ℝ :=
  alphaL (RankOneBox M) W

/-- Rothvoß ratio `RR(W; M) = ⟨W, M⟩ / α(W; M)`. -/
noncomputable def rrRatio {α β : Type*} [Fintype α] [Fintype β]
    (W M : Matrix α β ℝ) : ℝ :=
  matInner W M / alphaBox W M

lemma bddAbove_matInner_of_subset_box {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α β ℝ} {L : Set (Matrix α β ℝ)}
    (hL : L ⊆ RankOneBox M) (W : Matrix α β ℝ) :
    BddAbove (matInner W '' L) := by
  refine ⟨∑ x : α, ∑ y : β, |W x y| * M x y, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  have hbox := hL hR
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc W x y * R x y ≤ |W x y| * R x y :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hbox.1.isNonneg x y)
    _ ≤ |W x y| * M x y :=
        mul_le_mul_of_nonneg_left (hbox.2 x y) (abs_nonneg _)

lemma matInner_le_alphaL {α β : Type*} [Fintype α] [Fintype β]
    {M R : Matrix α β ℝ} {L : Set (Matrix α β ℝ)}
    (hL : L ⊆ RankOneBox M) (hR : R ∈ L) (W : Matrix α β ℝ) :
    matInner W R ≤ alphaL L W :=
  le_csSup (bddAbove_matInner_of_subset_box hL W) ⟨R, hR, rfl⟩

lemma matInner_le_alphaBox {α β : Type*} [Fintype α] [Fintype β]
    {M R : Matrix α β ℝ} (hR : R ∈ RankOneBox M) (W : Matrix α β ℝ) :
    matInner W R ≤ alphaBox W M :=
  matInner_le_alphaL Set.Subset.rfl hR W

/-- Weak duality (left inequality of Eq. (2.2)): `RR(W; M) ≤ rk_+^{frac}(M)`. -/
theorem rr_le_rkpFrac {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {M : Matrix α β ℝ} (hM : IsNonneg M) (W : Matrix α β ℝ)
    (hα : 0 < alphaBox W M) :
    rrRatio W M ≤ rkpFrac M := by
  unfold rrRatio
  apply le_csInf (nonempty_fracDecompSum hM)
  rintro s ⟨m, lam, R, hlam, hbox, hsum, rfl⟩
  rw [div_le_iff₀ hα]
  conv_lhs => rw [hsum]
  rw [matInner_sum_right]
  calc ∑ j : Fin m, matInner W (lam j • R j)
      = ∑ j : Fin m, lam j * matInner W (R j) := by
        refine Finset.sum_congr rfl fun j _ => matInner_smul_right W (R j) (lam j)
    _ ≤ ∑ j : Fin m, lam j * alphaBox W M := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (matInner_le_alphaBox (hbox j) W) (hlam j)
    _ = (∑ j : Fin m, lam j) * alphaBox W M := (Finset.sum_mul _ _ _).symm

/-! ## Section 2.3: Stratum Mass Functionals and Heavy-on-`Q_1` Ratios -/

/-- Stratum mass `μ_k(R) = ∑_{(x,y) ∈ Q_k} R_{x,y}`. -/
def mu_k {n : ℕ} (f : BoolFunc n) (k : ℕ) (R : Matrix (PosSet f) (NegSet f) ℝ) : ℝ :=
  ∑ p ∈ Q_k f k, R p.1 p.2

/-- Entrywise `ℓ_1` norm `‖R‖_1 = ∑_{x,y} |R_{x,y}|`. -/
def l1Norm {α β : Type*} [Fintype α] [Fintype β] (R : Matrix α β ℝ) : ℝ :=
  ∑ x : α, ∑ y : β, |R x y|

/-- Entrywise `ℓ_∞` norm `‖R‖_∞ = max_{x,y} |R_{x,y}|` (or `0` on empty matrices). -/
noncomputable def linfNorm {α β : Type*} [Fintype α] [Fintype β] (R : Matrix α β ℝ) : ℝ := by
  classical
  exact if h : Nonempty (α × β) then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun p : α × β => |R p.1 p.2|)
  else 0

lemma l1Norm_of_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {R : Matrix α β ℝ} (hR : IsNonneg R) :
    l1Norm R = ∑ x : α, ∑ y : β, R x y := by
  unfold l1Norm
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => abs_of_nonneg (hR x y)

lemma l1Norm_nonneg {α β : Type*} [Fintype α] [Fintype β] (R : Matrix α β ℝ) :
    0 ≤ l1Norm R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mu_k_nonneg {n : ℕ} (f : BoolFunc n) (k : ℕ)
    {R : Matrix (PosSet f) (NegSet f) ℝ} (hR : IsNonneg R) :
    0 ≤ mu_k f k R :=
  Finset.sum_nonneg fun p _ => hR p.1 p.2

lemma mu_k_add {n : ℕ} (f : BoolFunc n) (k : ℕ) (R₁ R₂ : Matrix (PosSet f) (NegSet f) ℝ) :
    mu_k f k (R₁ + R₂) = mu_k f k R₁ + mu_k f k R₂ := by
  simp [mu_k, Finset.sum_add_distrib]

lemma mu_k_smul {n : ℕ} (f : BoolFunc n) (k : ℕ) (c : ℝ) (R : Matrix (PosSet f) (NegSet f) ℝ) :
    mu_k f k (c • R) = c * mu_k f k R := by
  simp [mu_k, Finset.mul_sum]

lemma mu_k_sum {n : ℕ} {ι : Type*} (f : BoolFunc n) (k : ℕ) (s : Finset ι)
    (R : ι → Matrix (PosSet f) (NegSet f) ℝ) :
    mu_k f k (∑ j ∈ s, R j) = ∑ j ∈ s, mu_k f k (R j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mu_k]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, mu_k_add, ih, Finset.sum_insert ha]

lemma mu_k_shiftedMat {n : ℕ} (f : BoolFunc n) (k : ℕ) (ε : ℝ) :
    mu_k f k (shiftedMat f ε) = ((k : ℝ) - ε) * ((Q_k f k).card : ℝ) := by
  unfold mu_k
  have hconst : ∀ p ∈ Q_k f k, shiftedMat f ε p.1 p.2 = (k : ℝ) - ε := by
    intro p hp
    simp only [Q_k, mem_filter, mem_univ, true_and] at hp
    simp [shiftedMat, hp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma l1Norm_eq_sum_mu_k {n : ℕ} (f : BoolFunc n)
    {R : Matrix (PosSet f) (NegSet f) ℝ} (hR : IsNonneg R) :
    l1Norm R = ∑ k ∈ Finset.Icc 1 n, mu_k f k R := by
  rw [l1Norm_of_nonneg hR, ← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => R p.1 p.2)]
  unfold mu_k Q_k
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_univ, mem_biUnion, mem_Icc, mem_filter, true_and, true_iff]
    exact ⟨hammingDist p.1.1 p.2.1,
      ⟨hammingDist_pos_of_pos_neg p.1 p.2, hammingDist_le p.1.1 p.2.1⟩, rfl⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact hne (h1.symm.trans h2)

lemma mu_k_le_l1Norm {n : ℕ} (f : BoolFunc n) (k : ℕ)
    {R : Matrix (PosSet f) (NegSet f) ℝ} (hR : IsNonneg R) :
    mu_k f k R ≤ l1Norm R := by
  rw [l1Norm_of_nonneg hR, ← Fintype.sum_prod_type (fun p : PosSet f × NegSet f => R p.1 p.2)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun p => hR p.1 p.2)

lemma abs_entry_le_linfNorm {α β : Type*} [Fintype α] [Fintype β]
    (R : Matrix α β ℝ) (x : α) (y : β) :
    |R x y| ≤ linfNorm R := by
  classical
  unfold linfNorm
  rw [dif_pos ⟨(x, y)⟩]
  exact Finset.le_sup' (fun p : α × β => |R p.1 p.2|) (mem_univ (x, y))

lemma entry_le_linfNorm {α β : Type*} [Fintype α] [Fintype β]
    {R : Matrix α β ℝ} (hR : IsNonneg R) (x : α) (y : β) :
    R x y ≤ linfNorm R := by
  simpa [abs_of_nonneg (hR x y)] using abs_entry_le_linfNorm R x y

lemma linfNorm_le {α β : Type*} [Fintype α] [Fintype β]
    {R : Matrix α β ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x y, |R x y| ≤ B) :
    linfNorm R ≤ B := by
  classical
  unfold linfNorm
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun p _ => h p.1 p.2
  · exact hB

lemma linfNorm_nonneg {α β : Type*} [Fintype α] [Fintype β] (R : Matrix α β ℝ) :
    0 ≤ linfNorm R := by
  classical
  unfold linfNorm
  split_ifs with hne
  · obtain ⟨p⟩ := hne
    exact le_trans (abs_nonneg (R p.1 p.2)) (Finset.le_sup' (fun q : α × β => |R q.1 q.2|) (mem_univ p))
  · exact le_refl 0

lemma linfNorm_vecMulVec {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    {M₁ M₂ : ℝ} (hM₁ : ∀ x, u x ≤ M₁) (hM₂ : ∀ y, v y ≤ M₂)
    (h1 : 0 ≤ M₁) (h2 : 0 ≤ M₂) :
    linfNorm (Matrix.vecMulVec u v) ≤ M₁ * M₂ := by
  apply linfNorm_le (mul_nonneg h1 h2)
  intro x y
  simp only [Matrix.vecMulVec_apply, abs_of_nonneg (mul_nonneg (hu x) (hv y))]
  exact mul_le_mul (hM₁ x) (hM₂ y) (hv y) h1

/-- Heavy-on-`Q_1` ratios `τ_mass`, `τ_k`, `τ_∞`, `τ_edge`. -/
noncomputable def tauMass {n : ℕ} (f : BoolFunc n) (R : Matrix (PosSet f) (NegSet f) ℝ) : ℝ :=
  mu_k f 1 R / l1Norm R

noncomputable def tauK {n : ℕ} (f : BoolFunc n) (k : ℕ) (R : Matrix (PosSet f) (NegSet f) ℝ) : ℝ :=
  mu_k f 1 R / mu_k f k R

noncomputable def tauInfty {n : ℕ} (f : BoolFunc n) (R : Matrix (PosSet f) (NegSet f) ℝ) : ℝ :=
  mu_k f 1 R / linfNorm R

noncomputable def tauEdge {n : ℕ} (f : BoolFunc n) (R : Matrix (PosSet f) (NegSet f) ℝ) : ℝ :=
  mu_k f 1 R / (((Q_k f 1).card : ℝ) * linfNorm R)

end BarrierNotes
