import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Theorem 4.1: Universal Iterated-Koszul Flattening Ceiling

This module formalizes Theorem 4.1 of
*Dual-Witness and Iterated-Flattening Barriers for Shifted Nonnegative Rank and Tensor Border Rank*
as a 100% standalone module (taking the companion paper's base inequality Eq. (4.1),
`FlatteningBarriers.KKData.theorem14_ratio`, as an explicit hypothesis `hbase`):
- Exact basis representation of 3-way flattenings `flatV`, `flatW` and exterior-multiplication
  Koszul flattenings `koszulFlat` over `ℂ`;
- Single-step crossing inequality (`theorem_4_1_part1_crossing`, Eq. (4.3)) via primal and dual
  matrix factorizations and binomial ratios `C(d, p)/C(d-1, p) = d/(d-p)` and
  `C(d, p+1)/C(d-1, p) = d/(p+1)`;
- Recursive `t`-nested Koszul sequences `(T^{(s)}, P_s)_{s=0}^t` on multi-factor tensors
  (`TensorState`, `KoszulStep`, `NestedKoszulSeq`) and inductive ceiling
  (`theorem_4_1_part2_ceiling`, Eq. (4.4)) handling both same-side and opposite-side bipartitions;
- Chromatic polynomial lower bound `(r - k + 1)^k ≤ F_G(r)` and border-rank cap
  (`theorem_4_1_border_rank_cap`, Eq. (4.5)), plus exact asymptotic corollaries
  (`theorem_4_1_cor_t1_lt_3n`, `theorem_4_1_cor_general_lt_3n`,
  `theorem_4_1_cor_general_lt_6n_minus_4`).
-/

open scoped BigOperators Matrix
open Finset

namespace BarrierNotes

/-! ## Linear-Algebraic Rank Helpers over `ℂ` -/

/-- Every matrix `M : Matrix m n ℂ` factors as `M = C * D` through `Fin M.rank`. -/
lemma exists_mul_eq_of_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ∃ (C : Matrix m (Fin M.rank) ℂ) (D : Matrix (Fin M.rank) n ℂ), M = C * D := by
  let b := Module.finBasis ℂ (LinearMap.range M.mulVecLin)
  have hfin : Module.finrank ℂ (LinearMap.range M.mulVecLin) = M.rank := rfl
  let e : Fin (Module.finrank ℂ (LinearMap.range M.mulVecLin)) ≃ Fin M.rank := finCongr hfin
  let C : Matrix m (Fin M.rank) ℂ := fun i k => (b (e.symm k)).1 i
  let D : Matrix (Fin M.rank) n ℂ := fun k j =>
    b.repr ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ (e.symm k)
  refine ⟨C, D, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hcol : M.mulVecLin (Pi.single j 1) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol]
  have hlin := b.sum_repr ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have hval := congrArg (fun v : LinearMap.range M.mulVecLin => v.1 i) hlin
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hval
  rw [← hval]
  exact Fintype.sum_equiv e
    (fun k => (b.repr ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩) k * (b k).1 i)
    (fun k => C i k * D k j)
    (fun k => by simp only [C, D, Equiv.symm_apply_apply]; ring)

/-- Rank bound for Kronecker product with an identity matrix: `rank (1_ι ⊗ M) ≤ |ι| · rank M`. -/
lemma rank_kronecker_one_le {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq ι] [DecidableEq m] [DecidableEq n] (M : Matrix m n ℂ) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) M).rank ≤ Fintype.card ι * M.rank := by
  obtain ⟨C, D, hM⟩ := exists_mul_eq_of_rank M
  have hfac : Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) M =
      Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) C *
      Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) D := by
    conv_lhs => rw [hM]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hfac]
  calc (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) C *
        Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) D).rank
      ≤ (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) D).rank :=
        Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (ι × Fin M.rank) := Matrix.rank_le_card_height _
    _ = Fintype.card ι * M.rank := by simp

private lemma rank_submatrix_equiv_le {a₁ a₂ b₁ b₂ : Type*}
    [Fintype a₁] [Fintype a₂] [Fintype b₁] [Fintype b₂]
    [DecidableEq a₁] [DecidableEq a₂] [DecidableEq b₁] [DecidableEq b₂]
    (A : Matrix a₁ b₁ ℂ) (ea : a₂ ≃ a₁) (eb : b₂ ≃ b₁) :
    (A.submatrix ea eb).rank ≤ A.rank := by
  let P : Matrix a₂ a₁ ℂ := fun i j => if ea i = j then 1 else 0
  let Q : Matrix b₁ b₂ ℂ := fun i j => if i = eb j then 1 else 0
  have hmul : A.submatrix ea eb = P * A * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q]
    rw [Finset.sum_eq_single (eb j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (ea i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (mem_univ _) h
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (mem_univ _) h
  rw [hmul]
  exact (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)

/-- Matrix rank is invariant under bijective reindexing of rows and columns. -/
lemma rank_submatrix_equiv_eq {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    (M : Matrix m₁ n₁ ℂ) (em : m₂ ≃ m₁) (en : n₂ ≃ n₁) :
    (M.submatrix em en).rank = M.rank := by
  apply le_antisymm (rank_submatrix_equiv_le M em en)
  have hback : M = (M.submatrix em en).submatrix em.symm en.symm := by
    ext i j; simp
  conv_lhs => rw [hback]
  exact rank_submatrix_equiv_le (M.submatrix em en) em.symm en.symm

/-! ## Exterior-Basis Representation and Single-Step Crossing Inequality (Eq. (4.3)) -/

/-- Standard basis index type `{I ⊆ ι : |I| = p}` for `⋀^p ℂ^ι`. -/
abbrev ExtBasis (ι : Type*) (p : ℕ) := {I : Finset ι // I.card = p}

lemma card_extBasis (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) :
    Fintype.card (ExtBasis ι p) = Nat.choose (Fintype.card ι) p := by
  have heq : ExtBasis ι p ≃ Finset.powersetCard p (univ : Finset ι) :=
    { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Matrix coefficient of exterior multiplication `e_u ∧ e_I = ± e_J`. -/
noncomputable def wedgeCoeff {ι : Type*} [DecidableEq ι] [LinearOrder ι]
    (u : ι) {p : ℕ} (I : ExtBasis ι p) (J : ExtBasis ι (p + 1)) : ℂ :=
  if u ∉ I.1 ∧ insert u I.1 = J.1 then
    (-1 : ℂ) ^ (I.1.filter fun a => a < u).card
  else 0

/-- Flattening `Φ_{V, U ⊗ W}(S) : V^* → U ⊗ W`. -/
def flatV {ιU ιV ιW : Type*} (S : ιU → ιV → ιW → ℂ) : Matrix (ιU × ιW) ιV ℂ :=
  fun uw v => S uw.1 v uw.2

/-- Flattening `Φ_{W, U ⊗ V}(S) : W^* → U ⊗ V`. -/
def flatW {ιU ιV ιW : Type*} (S : ιU → ιV → ιW → ℂ) : Matrix (ιU × ιV) ιW ℂ :=
  fun uv w => S uv.1 uv.2 w

/-- Degree-`p` Koszul flattening `K_p(S) : ⋀^p U ⊗ V^* → ⋀^{p+1} U ⊗ W`. -/
noncomputable def koszulFlat {ιU ιV ιW : Type*} [Fintype ιU] [DecidableEq ιU] [LinearOrder ιU]
    (p : ℕ) (S : ιU → ιV → ιW → ℂ) :
    Matrix (ExtBasis ιU (p + 1) × ιW) (ExtBasis ιU p × ιV) ℂ :=
  fun Jw Iv => ∑ u : ιU, wedgeCoeff u Iv.1 Jw.1 * S u Iv.2 Jw.2

lemma choose_ratio_sub_p {d p : ℕ} (hp : p < d) :
    (d - p) * Nat.choose d p = d * Nat.choose (d - 1) p := by
  have h1 := Nat.add_one_mul_choose_eq (d - 1) (d - 1 - p)
  have hda : d - 1 + 1 = d := by omega
  have hdp : d - 1 - p + 1 = d - p := by omega
  rw [hda, hdp] at h1
  rw [← Nat.choose_symm (by omega : p ≤ d), ← Nat.choose_symm (by omega : p ≤ d - 1), mul_comm]
  exact h1.symm

lemma choose_ratio_p_succ {d p : ℕ} (hp : p < d) :
    (p + 1) * Nat.choose d (p + 1) = d * Nat.choose (d - 1) p := by
  have h1 := Nat.add_one_mul_choose_eq (d - 1) p
  have hda : d - 1 + 1 = d := by omega
  rw [hda] at h1
  rw [mul_comm]
  exact h1.symm

/-- Theorem 4.1(1) (Eq. (4.3)): single-step Koszul crossing inequality. -/
theorem theorem_4_1_part1_crossing {ιU ιV ιW : Type*}
    [Fintype ιU] [DecidableEq ιU] [LinearOrder ιU]
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    (S : ιU → ιV → ιW → ℂ) {p : ℕ} (hp : p < Fintype.card ιU)
    {P : ℝ} (hP : 0 < P) :
    let dU := Fintype.card ιU
    ((koszulFlat p S).rank : ℝ) / (P * (Nat.choose (dU - 1) p : ℝ)) ≤
      min (((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P))
          (((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P)) ∧
    min (((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P))
        (((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P)) ≤
      ((dU : ℝ) / ((dU : ℝ) + 1)) *
        (((flatV S).rank : ℝ) / P + ((flatW S).rank : ℝ) / P) := by
  intro dU
  -- Primal factorization `koszulFlat p S = A1 * (1_{⋀^p U} ⊗ flatV S)`.
  let A1 : Matrix (ExtBasis ιU (p + 1) × ιW) (ExtBasis ιU p × (ιU × ιW)) ℂ :=
    fun Jw Iuw => if Jw.2 = Iuw.2.2 then wedgeCoeff Iuw.2.1 Iuw.1 Jw.1 else 0
  let B1 := Matrix.kroneckerMap (· * ·) (1 : Matrix (ExtBasis ιU p) (ExtBasis ιU p) ℂ) (flatV S)
  have hfac1 : koszulFlat p S = A1 * B1 := by
    ext ⟨J, w⟩ ⟨I, v⟩
    simp only [koszulFlat, Matrix.mul_apply, A1, B1, Matrix.kroneckerMap_apply, Matrix.one_apply, flatV]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single I]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw'; simp [Ne.symm hw']
      · intro h; exact absurd (mem_univ _) h
    · intro I' _ hI'
      refine Finset.sum_eq_zero fun uw _ => ?_
      simp [hI']
    · intro h; exact absurd (mem_univ _) h
  have hrk1 : (koszulFlat p S).rank ≤ Nat.choose dU p * (flatV S).rank := by
    rw [hfac1]
    calc (A1 * B1).rank ≤ B1.rank := Matrix.rank_mul_le_right A1 B1
      _ ≤ Fintype.card (ExtBasis ιU p) * (flatV S).rank := rank_kronecker_one_le (flatV S)
      _ = Nat.choose dU p * (flatV S).rank := by rw [card_extBasis]
  -- Dual factorization `(koszulFlat p S)ᵀ = A2 * (1_{⋀^{p+1} U} ⊗ flatW S)`.
  let A2 : Matrix (ExtBasis ιU p × ιV) (ExtBasis ιU (p + 1) × (ιU × ιV)) ℂ :=
    fun Iv Juv => if Iv.2 = Juv.2.2 then wedgeCoeff Juv.2.1 Iv.1 Juv.1 else 0
  let B2 := Matrix.kroneckerMap (· * ·) (1 : Matrix (ExtBasis ιU (p + 1)) (ExtBasis ιU (p + 1)) ℂ) (flatW S)
  have hfac2 : (koszulFlat p S)ᵀ = A2 * B2 := by
    ext ⟨I, v⟩ ⟨J, w⟩
    simp only [Matrix.transpose_apply, koszulFlat, Matrix.mul_apply, A2, B2,
      Matrix.kroneckerMap_apply, Matrix.one_apply, flatW]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single J]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro h; exact absurd (mem_univ _) h
    · intro J' _ hJ'
      refine Finset.sum_eq_zero fun uv _ => ?_
      simp [hJ']
    · intro h; exact absurd (mem_univ _) h
  have hrk2 : (koszulFlat p S).rank ≤ Nat.choose dU (p + 1) * (flatW S).rank := by
    rw [← Matrix.rank_transpose, hfac2]
    calc (A2 * B2).rank ≤ B2.rank := Matrix.rank_mul_le_right A2 B2
      _ ≤ Fintype.card (ExtBasis ιU (p + 1)) * (flatW S).rank := rank_kronecker_one_le (flatW S)
      _ = Nat.choose dU (p + 1) * (flatW S).rank := by rw [card_extBasis]
  have hch_pos : (0 : ℝ) < (Nat.choose (dU - 1) p : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : p ≤ dU - 1)
  have hdp_pos : (0 : ℝ) < (dU : ℝ) - (p : ℝ) := by
    have : (p : ℝ) < (dU : ℝ) := by exact_mod_cast hp
    linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hrat1 : (Nat.choose dU p : ℝ) / (Nat.choose (dU - 1) p : ℝ) =
      (dU : ℝ) / ((dU : ℝ) - (p : ℝ)) := by
    rw [div_eq_div_iff hch_pos.ne' hdp_pos.ne']
    have hnat : ((dU - p : ℕ) : ℝ) * (Nat.choose dU p : ℝ) =
        (dU : ℝ) * (Nat.choose (dU - 1) p : ℝ) := by exact_mod_cast choose_ratio_sub_p hp
    rw [Nat.cast_sub (by omega : p ≤ dU)] at hnat
    linarith
  have hrat2 : (Nat.choose dU (p + 1) : ℝ) / (Nat.choose (dU - 1) p : ℝ) =
      (dU : ℝ) / ((p : ℝ) + 1) := by
    rw [div_eq_div_iff hch_pos.ne' hp1_pos.ne']
    have hnat : ((p + 1 : ℕ) : ℝ) * (Nat.choose dU (p + 1) : ℝ) =
        (dU : ℝ) * (Nat.choose (dU - 1) p : ℝ) := by exact_mod_cast choose_ratio_p_succ hp
    push_cast at hnat
    linarith
  have hbound1 : ((koszulFlat p S).rank : ℝ) / (P * (Nat.choose (dU - 1) p : ℝ)) ≤
      ((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P) := by
    have hr1 : ((koszulFlat p S).rank : ℝ) ≤ (Nat.choose dU p : ℝ) * ((flatV S).rank : ℝ) := by
      exact_mod_cast hrk1
    calc ((koszulFlat p S).rank : ℝ) / (P * (Nat.choose (dU - 1) p : ℝ))
        ≤ ((Nat.choose dU p : ℝ) * ((flatV S).rank : ℝ)) / (P * (Nat.choose (dU - 1) p : ℝ)) :=
          div_le_div_of_nonneg_right hr1 (by positivity)
      _ = ((Nat.choose dU p : ℝ) / (Nat.choose (dU - 1) p : ℝ)) * (((flatV S).rank : ℝ) / P) := by
          ring
      _ = ((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P) := by rw [hrat1]
  have hbound2 : ((koszulFlat p S).rank : ℝ) / (P * (Nat.choose (dU - 1) p : ℝ)) ≤
      ((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P) := by
    have hr2 : ((koszulFlat p S).rank : ℝ) ≤ (Nat.choose dU (p + 1) : ℝ) * ((flatW S).rank : ℝ) := by
      exact_mod_cast hrk2
    calc ((koszulFlat p S).rank : ℝ) / (P * (Nat.choose (dU - 1) p : ℝ))
        ≤ ((Nat.choose dU (p + 1) : ℝ) * ((flatW S).rank : ℝ)) / (P * (Nat.choose (dU - 1) p : ℝ)) :=
          div_le_div_of_nonneg_right hr2 (by positivity)
      _ = ((Nat.choose dU (p + 1) : ℝ) / (Nat.choose (dU - 1) p : ℝ)) * (((flatW S).rank : ℝ) / P) := by
          ring
      _ = ((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P) := by rw [hrat2]
  refine ⟨le_min hbound1 hbound2, ?_⟩
  set m := min (((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P))
               (((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P))
  have hm1 : m * ((dU : ℝ) - (p : ℝ)) ≤ (dU : ℝ) * (((flatV S).rank : ℝ) / P) := by
    have h := min_le_left (((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P))
                          (((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P))
    have hmul := mul_le_mul_of_nonneg_right h hdp_pos.le
    have hsimp : ((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P) *
        ((dU : ℝ) - (p : ℝ)) = (dU : ℝ) * (((flatV S).rank : ℝ) / P) := by
      field_simp [hdp_pos.ne']
    linarith
  have hm2 : m * ((p : ℝ) + 1) ≤ (dU : ℝ) * (((flatW S).rank : ℝ) / P) := by
    have h := min_le_right (((dU : ℝ) / ((dU : ℝ) - (p : ℝ))) * (((flatV S).rank : ℝ) / P))
                           (((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P))
    have hmul := mul_le_mul_of_nonneg_right h hp1_pos.le
    have hsimp : ((dU : ℝ) / ((p : ℝ) + 1)) * (((flatW S).rank : ℝ) / P) *
        ((p : ℝ) + 1) = (dU : ℝ) * (((flatW S).rank : ℝ) / P) := by
      field_simp [hp1_pos.ne']
    linarith
  have hsum : m * ((dU : ℝ) + 1) ≤
      (dU : ℝ) * (((flatV S).rank : ℝ) / P + ((flatW S).rank : ℝ) / P) := by
    linarith
  have hd1_pos : (0 : ℝ) < (dU : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd1_pos]
  exact hsum

/-! ## Multi-Factor Tensor States and `t`-Nested Koszul Sequences (Theorem 4.1(2)) -/

/-- A multi-factor complex tensor in `⨂_{a : Fin m} ℂ^{dim a}`. -/
structure TensorState where
  m : ℕ
  dim : Fin m → ℕ
  dim_pos : ∀ a, 1 ≤ dim a
  entries : ((a : Fin m) → Fin (dim a)) → ℂ

/-- Classical flattening `Φ_{X, Y}(S)` of a `TensorState` along a bipartition `side : Fin m → Bool`. -/
def flatState (S : TensorState) (side : Fin S.m → Bool) :
    Matrix ((a : {a : Fin S.m // side a = true}) → Fin (S.dim a.1))
           ((a : {a : Fin S.m // side a = false}) → Fin (S.dim a.1)) ℂ :=
  fun wY wX =>
    S.entries fun a =>
      if h : side a = true then wY ⟨a, h⟩
      else wX ⟨a, Bool.eq_false_iff.mpr h⟩

/-- Data for a single exterior-multiplication Koszul step on a subset `sel` of factors of `S`. -/
structure KoszulStep (S : TensorState) where
  sel : Finset (Fin S.m)
  sel_ne : sel.Nonempty
  p : ℕ
  hp : p < ∏ a ∈ sel, S.dim a

namespace KoszulStep

def dU {S : TensorState} (st : KoszulStep S) : ℕ := ∏ a ∈ st.sel, S.dim a

lemma hp_dU {S : TensorState} (st : KoszulStep S) : st.p < st.dU := st.hp

lemma dU_pos {S : TensorState} (st : KoszulStep S) : 1 ≤ st.dU := by
  unfold dU
  exact Finset.one_le_prod' fun a _ => S.dim_pos a

/-- Remaining factors outside `st.sel`. -/
abbrev RemFac {S : TensorState} (st : KoszulStep S) := {a : Fin S.m // a ∉ st.sel}

/-- Canonical numbering of `st.sel` assignments into `Fin st.dU`. -/
noncomputable def equivU {S : TensorState} (st : KoszulStep S) :
    ((a : {a : Fin S.m // a ∈ st.sel}) → Fin (S.dim a.1)) ≃ Fin st.dU :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_fin, dU]
    rw [← Finset.prod_subtype st.sel (fun _ => Iff.rfl) S.dim])

/-- Canonical numbering of `ExtBasis (Fin st.dU) q` into `Fin (C(dU, q))`. -/
noncomputable def equivExt {S : TensorState} (st : KoszulStep S) (q : ℕ) :
    ExtBasis (Fin st.dU) q ≃ Fin (Nat.choose st.dU q) :=
  Fintype.equivFinOfCardEq (by rw [card_extBasis, Fintype.card_fin])

/-- Canonical numbering of remaining factors `RemFac st` into `Fin (Fintype.card (RemFac st))`. -/
noncomputable def equivRem {S : TensorState} (st : KoszulStep S) :
    st.RemFac ≃ Fin (Fintype.card st.RemFac) :=
  Fintype.equivFin st.RemFac

/-- Dimension function of the stepped tensor `(M_{∧, s} ⊗ Id)(S)`:
factor `0` is `E^+ = ⋀^{p+1} U`, factor `1` is `E^- = ⋀^p U^*`, and factors `j + 2` are `RemFac`. -/
noncomputable def nextDim {S : TensorState} (st : KoszulStep S) :
    Fin (Fintype.card st.RemFac + 2) → ℕ :=
  fun i =>
    if h0 : i.1 = 0 then Nat.choose st.dU (st.p + 1)
    else if h1 : i.1 = 1 then Nat.choose st.dU st.p
    else S.dim (st.equivRem.symm ⟨i.1 - 2, by omega⟩).1

lemma nextDim_pos {S : TensorState} (st : KoszulStep S) (i : Fin (Fintype.card st.RemFac + 2)) :
    1 ≤ st.nextDim i := by
  unfold nextDim
  split_ifs
  · exact Nat.choose_pos (by have := st.hp_dU; omega)
  · exact Nat.choose_pos (by have := st.hp_dU; omega)
  · exact S.dim_pos _

/-- Combine a `u : Fin st.dU` assignment on `st.sel` with remaining factor assignments. -/
noncomputable def combineIdx {S : TensorState} (st : KoszulStep S)
    (u : Fin st.dU) (w : (i : Fin (Fintype.card st.RemFac + 2)) → Fin (st.nextDim i))
    (a : Fin S.m) : Fin (S.dim a) :=
  if ha : a ∈ st.sel then
    st.equivU.symm u ⟨a, ha⟩
  else
    let rIdx : Fin (Fintype.card st.RemFac) := st.equivRem ⟨a, ha⟩
    let iNew : Fin (Fintype.card st.RemFac + 2) := ⟨rIdx.1 + 2, by omega⟩
    have hdim : st.nextDim iNew = S.dim a := by
      simp only [nextDim, iNew, show rIdx.1 + 2 ≠ 0 by omega, show rIdx.1 + 2 ≠ 1 by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
      have hfin : (⟨rIdx.1, rIdx.2⟩ : Fin (Fintype.card st.RemFac)) = rIdx := Fin.eta rIdx _
      rw [hfin]
      simp [rIdx]
    cast (congrArg Fin hdim) (w iNew)

/-- Resulting tensor state `T^{(s)} = (M_{∧, s} ⊗ Id)(T^{(s-1)})`. -/
noncomputable def next {S : TensorState} (st : KoszulStep S) : TensorState where
  m := Fintype.card st.RemFac + 2
  dim := st.nextDim
  dim_pos := st.nextDim_pos
  entries := fun w =>
    let idx0 : Fin (Fintype.card st.RemFac + 2) := ⟨0, by omega⟩
    let idx1 : Fin (Fintype.card st.RemFac + 2) := ⟨1, by omega⟩
    have h0 : st.nextDim idx0 = Nat.choose st.dU (st.p + 1) := by simp [nextDim, idx0]
    have h1 : st.nextDim idx1 = Nat.choose st.dU st.p := by simp [nextDim, idx1]
    let J : ExtBasis (Fin st.dU) (st.p + 1) := (st.equivExt (st.p + 1)).symm (cast (congrArg Fin h0) (w idx0))
    let I : ExtBasis (Fin st.dU) st.p := (st.equivExt st.p).symm (cast (congrArg Fin h1) (w idx1))
    ∑ u : Fin st.dU, wedgeCoeff u I J * S.entries (st.combineIdx u w)

/-- Single-step inductive rank bound covering both same-side and opposite-side bipartitions. -/
theorem step_rank_bound {S : TensorState} (st : KoszulStep S)
    {P C : ℝ} (hP : 0 < P) (hC : 0 < C)
    (hprev : ∀ side : Fin S.m → Bool, ((flatState S side).rank : ℝ) / P < C)
    (side' : Fin st.next.m → Bool) :
    ((flatState st.next side').rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ)) <
      ((2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1)) * C := by
  let idx0 : Fin st.next.m := ⟨0, by dsimp [next]; omega⟩
  let idx1 : Fin st.next.m := ⟨1, by dsimp [next]; omega⟩
  have hdU1 : 1 ≤ st.dU := st.dU_pos
  have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (st.dU - 1) st.p : ℝ) := by
    exact_mod_cast Nat.choose_pos (by have := st.hp_dU; omega : st.p ≤ st.dU - 1)
  have hfactor_ge1 : (1 : ℝ) ≤ (2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (st.dU : ℝ) := by exact_mod_cast hdU1
    linarith
  -- Helper: flipping `side'` transposes `flatState` and preserves rank.
  have hflip_rank : ∀ (T : TensorState) (sd : Fin T.m → Bool),
      (flatState T (fun a => !(sd a))).rank = (flatState T sd).rank := by
    intro T sd
    let eR : ((a : {a : Fin T.m // (!sd a) = true}) → Fin (T.dim a.1)) ≃
        ((a : {a : Fin T.m // sd a = false}) → Fin (T.dim a.1)) :=
      { toFun := fun f a => f ⟨a.1, by simp [a.2]⟩
        invFun := fun f a => f ⟨a.1, by have h := a.2; cases hc : sd a.1 <;> simp [hc] at h ⊢⟩
        left_inv := fun f => by funext a; rfl
        right_inv := fun f => by funext a; rfl }
    let eC : ((a : {a : Fin T.m // (!sd a) = false}) → Fin (T.dim a.1)) ≃
        ((a : {a : Fin T.m // sd a = true}) → Fin (T.dim a.1)) :=
      { toFun := fun f a => f ⟨a.1, by simp [a.2]⟩
        invFun := fun f a => f ⟨a.1, by have h := a.2; cases hc : sd a.1 <;> simp [hc] at h ⊢⟩
        left_inv := fun f => by funext a; rfl
        right_inv := fun f => by funext a; rfl }
    have hsub : flatState T (fun a => !(sd a)) = (flatState T sd)ᵀ.submatrix eR eC := by
      ext wY wX
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, flatState]
      congr 1; funext a
      by_cases h : sd a = true
      · have hnot' : (!sd a) ≠ true := by simp [h]
        simp only [dif_neg hnot', dif_pos h, eC, Equiv.coe_fn_mk]
      · have hf : sd a = false := Bool.eq_false_iff.mpr h
        have hnot : (!sd a) = true := by simp [hf]
        simp only [dif_pos hnot, dif_neg h, eR, Equiv.coe_fn_mk]
    rw [hsub, rank_submatrix_equiv_eq, Matrix.rank_transpose]
  have hcast_fin_val : ∀ {a b : ℕ} {h : a = b} (x : Fin a), (cast (congrArg Fin h) x).1 = x.1 := by
    intro a b h x; subst h; rfl
  have hdep_fin_val : ∀ {α : Type} {d : α → ℕ} (f : (a : α) → Fin (d a)) {a b : α},
      a = b → (f a).1 = (f b).1 := by
    intro α d f a b h; subst h; rfl
  have hnm : st.next.m = Fintype.card st.RemFac + 2 := rfl
  have rem_lt_next : ∀ (r : st.RemFac), (st.equivRem r).1 + 2 < st.next.m := fun r =>
    Nat.add_lt_add_right (st.equivRem r).2 2
  have hequivRem_symm : ∀ (r : st.RemFac) (h : (st.equivRem r).1 < Fintype.card st.RemFac),
      st.equivRem.symm ⟨(st.equivRem r).1, h⟩ = r := fun r _ => by
    rw [Fin.eta]; exact st.equivRem.symm_apply_apply r
  have hnextDim_rem : ∀ (r : st.RemFac),
      st.next.dim ⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ = S.dim r.1 := fun r => by
    simp only [next, nextDim, show (st.equivRem r).1 + 2 ≠ 0 by omega,
      show (st.equivRem r).1 + 2 ≠ 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hequivRem_symm]
  -- Helper to reconstruct the full assignment `w` from `(wY, wX)`.
  let mkW (sd : Fin st.next.m → Bool)
      (wY : (i : {i : Fin st.next.m // sd i = true}) → Fin (st.next.dim i.1))
      (wX : (i : {i : Fin st.next.m // sd i = false}) → Fin (st.next.dim i.1)) :
      (i : Fin st.next.m) → Fin (st.next.dim i) :=
    fun i => if h : sd i = true then wY ⟨i, h⟩ else wX ⟨i, Bool.eq_false_iff.mpr h⟩
  by_cases hsame : side' idx0 = side' idx1
  · -- Same-side case: WLOG `side' idx0 = side' idx1 = true` by transpose symmetry.
    suffices htrue : ∀ (sd : Fin st.next.m → Bool), sd idx0 = true → sd idx1 = true →
        ((flatState st.next sd).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ)) <
          ((2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1)) * C by
      cases h0 : side' idx0
      · have h1 : side' idx1 = false := by rw [← hsame, h0]
        rw [← hflip_rank st.next side']
        exact htrue (fun i => !(side' i)) (by simp [h0]) (by simp [h1])
      · exact htrue side' h0 (by rw [← hsame, h0])
    intro sd h0 h1
    let sdPrev : Fin S.m → Bool := fun a =>
      if ha : a ∈ st.sel then true
      else sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, rem_lt_next ⟨a, ha⟩⟩
    -- Factor `flatState st.next sd = M_wedge * flatState S sdPrev` (up to X-reindexing).
    let eX : {i : Fin st.next.m // sd i = false} ≃ {a : Fin S.m // sdPrev a = false} :=
      { toFun := fun i =>
          have hi0 : i.1.1 ≠ 0 := fun h => by
            have heq : i.1 = idx0 := Fin.ext h
            have hsd := i.2; rw [heq, h0] at hsd; exact absurd hsd (by decide)
          have hi1 : i.1.1 ≠ 1 := fun h => by
            have heq : i.1 = idx1 := Fin.ext h
            have hsd := i.2; rw [heq, h1] at hsd; exact absurd hsd (by decide)
          let r : st.RemFac := st.equivRem.symm ⟨i.1.1 - 2, by have := i.1.2; omega⟩
          ⟨r.1, by
            simp only [sdPrev, dif_neg r.2]
            have hfin : (⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ : Fin st.next.m) = i.1 := by
              ext; simp only [r, Equiv.apply_symm_apply]; omega
            rw [hfin]; exact i.2⟩
        invFun := fun a =>
          have ha : a.1 ∉ st.sel := fun h => by
            have := a.2; simp [sdPrev, h] at this
          ⟨⟨(st.equivRem ⟨a.1, ha⟩).1 + 2, rem_lt_next ⟨a.1, ha⟩⟩, by
            have := a.2; simpa [sdPrev, dif_neg ha] using this⟩
        left_inv := fun i => by
          apply Subtype.ext; apply Fin.ext; dsimp only
          have hi0 : i.1.1 ≠ 0 := fun h => by
            have heq : i.1 = idx0 := Fin.ext h
            have hsd := i.2; rw [heq, h0] at hsd; exact absurd hsd (by decide)
          have hi1 : i.1.1 ≠ 1 := fun h => by
            have heq : i.1 = idx1 := Fin.ext h
            have hsd := i.2; rw [heq, h1] at hsd; exact absurd hsd (by decide)
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply]; omega
        right_inv := fun a => by
          apply Subtype.ext; dsimp only
          have ha : a.1 ∉ st.sel := fun h => by have := a.2; simp [sdPrev, h] at this
          have hfin : (⟨(st.equivRem ⟨a.1, ha⟩).1 + 2 - 2, by omega⟩ :
              Fin (Fintype.card st.RemFac)) = st.equivRem ⟨a.1, ha⟩ :=
            Fin.ext (Nat.add_sub_cancel _ 2)
          have hr : st.equivRem.symm ⟨(st.equivRem ⟨a.1, ha⟩).1 + 2 - 2, by omega⟩ = ⟨a.1, ha⟩ := by
            rw [hfin, Equiv.symm_apply_apply]
          exact congrArg Subtype.val hr }
    have hXdim : ∀ i : {i : Fin st.next.m // sd i = false}, st.next.dim i.1 = S.dim (eX i).1 := by
      intro i
      have hi0 : i.1.1 ≠ 0 := fun h => by
        have heq : i.1 = idx0 := Fin.ext h
        have hsd := i.2; rw [heq, h0] at hsd; exact absurd hsd (by decide)
      have hi1 : i.1.1 ≠ 1 := fun h => by
        have heq : i.1 = idx1 := Fin.ext h
        have hsd := i.2; rw [heq, h1] at hsd; exact absurd hsd (by decide)
      simp only [next, nextDim, dif_neg hi0, dif_neg hi1]
      rfl
    let eXpi : ((i : {i : Fin st.next.m // sd i = false}) → Fin (st.next.dim i.1)) ≃
        ((a : {a : Fin S.m // sdPrev a = false}) → Fin (S.dim a.1)) :=
      { toFun := fun wX a => cast (congrArg Fin (by simpa using hXdim (eX.symm a))) (wX (eX.symm a))
        invFun := fun wX' i => cast (congrArg Fin (hXdim i).symm) (wX' (eX i))
        left_inv := fun wX => by
          funext i; apply Fin.ext
          rw [hcast_fin_val (h := (hXdim i).symm),
              hcast_fin_val (h := by simpa using hXdim (eX.symm (eX i)))]
          exact hdep_fin_val wX (eX.symm_apply_apply i)
        right_inv := fun wX' => by
          funext a; apply Fin.ext
          rw [hcast_fin_val (h := by simpa using hXdim (eX.symm a)),
              hcast_fin_val (h := (hXdim (eX.symm a)).symm)]
          exact hdep_fin_val wX' (eX.apply_symm_apply a) }
    -- Construct `M_wedge` mapping `Y_prev` to `Y_next`.
    let hdim0 : st.next.dim idx0 = Nat.choose st.dU (st.p + 1) := by simp [next, nextDim, idx0]
    let hdim1 : st.next.dim idx1 = Nat.choose st.dU st.p := by simp [next, nextDim, idx1]
    let yMatch (wY : (i : {i : Fin st.next.m // sd i = true}) → Fin (st.next.dim i.1))
        (wYprev : (a : {a : Fin S.m // sdPrev a = true}) → Fin (S.dim a.1)) : Prop :=
      ∀ (a : {a : Fin S.m // sdPrev a = true}) (ha : a.1 ∉ st.sel),
        let iNew : Fin st.next.m := ⟨(st.equivRem ⟨a.1, ha⟩).1 + 2, rem_lt_next ⟨a.1, ha⟩⟩
        have hsd : sd iNew = true := by have := a.2; simpa [sdPrev, dif_neg ha] using this
        cast (congrArg Fin (hnextDim_rem ⟨a.1, ha⟩)) (wY ⟨iNew, hsd⟩) = wYprev a
    classical
    let Mwedge : Matrix ((i : {i : Fin st.next.m // sd i = true}) → Fin (st.next.dim i.1))
                        ((a : {a : Fin S.m // sdPrev a = true}) → Fin (S.dim a.1)) ℂ :=
      fun wY wYprev =>
        if yMatch wY wYprev then
          let J := (st.equivExt (st.p + 1)).symm (cast (congrArg Fin hdim0) (wY ⟨idx0, h0⟩))
          let I := (st.equivExt st.p).symm (cast (congrArg Fin hdim1) (wY ⟨idx1, h1⟩))
          let u : Fin st.dU := st.equivU (fun a => wYprev ⟨a.1, by simp [sdPrev, a.2]⟩)
          wedgeCoeff u I J
        else 0
    have hfac : flatState st.next sd = (Mwedge * flatState S sdPrev).submatrix (Equiv.refl _) eXpi := by
      ext wY wX
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply, Mwedge, flatState, next]
      -- For fixed `wY`, the `wYprev` matching `yMatch wY wYprev` are parameterized by `u : Fin st.dU`.
      let buildYprev (u : Fin st.dU) : (a : {a : Fin S.m // sdPrev a = true}) → Fin (S.dim a.1) :=
        fun a =>
          if ha : a.1 ∈ st.sel then st.equivU.symm u ⟨a.1, ha⟩
          else
            let iNew : Fin st.next.m := ⟨(st.equivRem ⟨a.1, ha⟩).1 + 2, rem_lt_next ⟨a.1, ha⟩⟩
            have hsd : sd iNew = true := by have := a.2; simpa [sdPrev, dif_neg ha] using this
            cast (congrArg Fin (hnextDim_rem ⟨a.1, ha⟩)) (wY ⟨iNew, hsd⟩)
      have h0' : (if h : sd idx0 = true then wY ⟨idx0, h⟩
          else wX ⟨idx0, Bool.eq_false_iff.mpr h⟩) = wY ⟨idx0, h0⟩ := dif_pos h0
      have h1' : (if h : sd idx1 = true then wY ⟨idx1, h⟩
          else wX ⟨idx1, Bool.eq_false_iff.mpr h⟩) = wY ⟨idx1, h1⟩ := dif_pos h1
      simp only [idx0, idx1] at h0' h1' ⊢
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := yMatch wY)]
      symm
      refine Finset.sum_bij (fun u _ => buildYprev u) ?_ ?_ ?_ ?_
      · intro u _
        rw [mem_filter]
        refine ⟨mem_univ _, fun a ha => ?_⟩
        simp [buildYprev, dif_neg ha]
      · intro u₁ _ u₂ _ heq
        apply st.equivU.symm.injective
        funext a
        have := congrFun heq ⟨a.1, by simp [sdPrev, a.2]⟩
        simpa [buildYprev, dif_pos a.2] using this
      · intro wYprev hw
        rw [mem_filter] at hw
        refine ⟨st.equivU (fun a => wYprev ⟨a.1, by simp [sdPrev, a.2]⟩), mem_univ _, ?_⟩
        funext a
        by_cases ha : a.1 ∈ st.sel
        · simp [buildYprev, dif_pos ha]
        · simp only [buildYprev, dif_neg ha]
          exact hw.2 a ha
      · intro u _
        have hu_eq : st.equivU (fun a => buildYprev u ⟨a.1, by simp [sdPrev, a.2]⟩) = u := by
          have : (fun a : {a : Fin S.m // a ∈ st.sel} => buildYprev u ⟨a.1, by simp [sdPrev, a.2]⟩) =
              st.equivU.symm u := by
            funext a; simp [buildYprev, dif_pos a.2]
          rw [this, Equiv.apply_symm_apply]
        rw [hu_eq, h0', h1']
        congr 1; congr 1; funext a
        by_cases ha : a ∈ st.sel
        · have hsdP : sdPrev a = true := by simp [sdPrev, ha]
          simp [combineIdx, dif_pos ha, dif_pos hsdP, buildYprev]
        · simp only [combineIdx, dif_neg ha]
          by_cases hsdP : sdPrev a = true
          · simp only [dif_pos hsdP, buildYprev, dif_neg ha]
            let iNew : Fin st.next.m := ⟨(st.equivRem ⟨a, ha⟩).1 + 2, rem_lt_next ⟨a, ha⟩⟩
            have hsd' : sd iNew = true := by simpa [sdPrev, dif_neg ha] using hsdP
            simp [iNew, hsd']
          · simp only [dif_neg hsdP]
            have hsd_ne : sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, rem_lt_next ⟨a, ha⟩⟩ ≠ true := by
              simpa [sdPrev, dif_neg ha] using hsdP
            apply Fin.ext
            simp only [eXpi, Equiv.coe_fn_mk, dif_neg hsd_ne]
            rw [hcast_fin_val (h := hnextDim_rem ⟨a, ha⟩),
                hcast_fin_val (h := by simpa using hXdim (eX.symm ⟨a, Bool.eq_false_iff.mpr hsdP⟩))]
            exact hdep_fin_val wX (Subtype.ext (Fin.ext rfl))
    have hrk_le : (flatState st.next sd).rank ≤ (flatState S sdPrev).rank := by
      rw [hfac, rank_submatrix_equiv_eq]
      exact Matrix.rank_mul_le_right Mwedge (flatState S sdPrev)
    have hprev_lt := hprev sdPrev
    calc ((flatState st.next sd).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ))
        ≤ ((flatState S sdPrev).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hrk_le) (by positivity)
      _ ≤ ((flatState S sdPrev).rank : ℝ) / P := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hP
          nlinarith
      _ < C := hprev_lt
      _ ≤ ((2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1)) * C := by nlinarith
  · -- Opposite-side case: WLOG `side' idx0 = true` and `side' idx1 = false` by transpose symmetry.
    suffices hopp : ∀ (sd : Fin st.next.m → Bool), sd idx0 = true → sd idx1 = false →
        ((flatState st.next sd).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ)) <
          ((2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1)) * C by
      cases h0 : side' idx0
      · have h1 : side' idx1 = true := by
          cases h1' : side' idx1
          · exact absurd (h0.trans h1'.symm) hsame
          · rfl
        rw [← hflip_rank st.next side']
        exact hopp (fun i => !(side' i)) (by simp [h0]) (by simp [h1])
      · have h1 : side' idx1 = false := by
          cases h1' : side' idx1
          · rfl
          · exact absurd (h0.trans h1'.symm) hsame
        exact hopp side' h0 h1
    intro sd h0 h1
    -- Split remaining factors into `V` (`sd = false`) and `W` (`sd = true`).
    let ιV := (r : {r : st.RemFac // sd ⟨(st.equivRem r).1 + 2, by dsimp [next]; omega⟩ = false}) →
      Fin (S.dim r.1.1)
    let ιW := (r : {r : st.RemFac // sd ⟨(st.equivRem r).1 + 2, by dsimp [next]; omega⟩ = true}) →
      Fin (S.dim r.1.1)
    let S3 : Fin st.dU → ιV → ιW → ℂ := fun u v w =>
      S.entries fun a =>
        if ha : a ∈ st.sel then st.equivU.symm u ⟨a, ha⟩
        else
          let r : st.RemFac := ⟨a, ha⟩
          if hsd : sd ⟨(st.equivRem r).1 + 2, by dsimp [next]; omega⟩ = true then w ⟨r, hsd⟩
          else v ⟨r, Bool.eq_false_iff.mpr hsd⟩
    let hdim0 : st.next.dim idx0 = Nat.choose st.dU (st.p + 1) := by simp [next, nextDim, idx0]
    let hdim1 : st.next.dim idx1 = Nat.choose st.dU st.p := by simp [next, nextDim, idx1]
    -- Reindex `flatState st.next sd` to `koszulFlat st.p S3`.
    let eRow : ((i : {i : Fin st.next.m // sd i = true}) → Fin (st.next.dim i.1)) ≃
        (ExtBasis (Fin st.dU) (st.p + 1) × ιW) :=
      { toFun := fun wY =>
          ((st.equivExt (st.p + 1)).symm (cast (congrArg Fin hdim0) (wY ⟨idx0, h0⟩)),
           fun r =>
             let iNew : Fin st.next.m := ⟨(st.equivRem r.1).1 + 2, rem_lt_next r.1⟩
             cast (congrArg Fin (hnextDim_rem r.1)) (wY ⟨iNew, r.2⟩))
        invFun := fun ⟨J, w⟩ i =>
          if hi0 : i.1.1 = 0 then
            have heq : i.1 = idx0 := Fin.ext hi0
            have hdi : Nat.choose st.dU (st.p + 1) = st.next.dim i.1 := by rw [heq, hdim0]
            cast (congrArg Fin hdi) (st.equivExt (st.p + 1) J)
          else if hi1 : i.1.1 = 1 then
            False.elim (by
              have heq : i.1 = idx1 := Fin.ext hi1
              have hsd := i.2; rw [heq, h1] at hsd; exact absurd hsd (by decide))
          else
            let r : st.RemFac := st.equivRem.symm ⟨i.1.1 - 2, by have := i.1.2; omega⟩
            have hsd_r : sd ⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ = true := by
              have hfin : (⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ : Fin st.next.m) = i.1 := by
                ext; simp only [r, Equiv.apply_symm_apply]; omega
              rw [hfin]; exact i.2
            have hd : S.dim r.1 = st.next.dim i.1 := by
              simp only [next, nextDim, dif_neg hi0, dif_neg hi1, r]
            cast (congrArg Fin hd) (w ⟨r, hsd_r⟩)
        left_inv := fun wY => by
          funext i
          by_cases hi0 : i.1.1 = 0
          · have heq : i = ⟨idx0, h0⟩ := Subtype.ext (Fin.ext hi0)
            subst heq; simp [idx0]
          · have hi1 : i.1.1 ≠ 1 := fun h => by
              have heq : i.1 = idx1 := Fin.ext h
              have hsd := i.2; rw [heq, h1] at hsd; exact absurd hsd (by decide)
            simp only [dif_neg hi0, dif_neg hi1]
            let r : st.RemFac := st.equivRem.symm ⟨i.1.1 - 2, by have := i.1.2; omega⟩
            have hfin : (⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ : Fin st.next.m) = i.1 := by
              ext; simp only [r, Equiv.apply_symm_apply]; omega
            apply Fin.ext
            rw [hcast_fin_val (h := by simp only [next, nextDim, dif_neg hi0, dif_neg hi1]),
                hcast_fin_val (h := hnextDim_rem r)]
            have hsub : (⟨⟨(st.equivRem r).1 + 2, rem_lt_next r⟩, by rw [hfin]; exact i.2⟩ :
                {j : Fin st.next.m // sd j = true}) = i := Subtype.ext hfin
            exact hdep_fin_val wY hsub
        right_inv := fun ⟨J, w⟩ => by
          apply Prod.ext
          · simp [idx0]
          · funext r
            have hne0 : (st.equivRem r.1).1 + 2 ≠ 0 := by omega
            have hne1 : (st.equivRem r.1).1 + 2 ≠ 1 := by omega
            simp only [dif_neg hne0, dif_neg hne1]
            apply Fin.ext
            rw [hcast_fin_val (h := hnextDim_rem r.1),
                hcast_fin_val (h := by simp only [next, nextDim, dif_neg hne0, dif_neg hne1])]
            have hr_eq : (st.equivRem.symm ⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩) = r.1 := by
              have hfin : (⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩ :
                  Fin (Fintype.card st.RemFac)) = st.equivRem r.1 :=
                Fin.ext (Nat.add_sub_cancel _ 2)
              rw [hfin, Equiv.symm_apply_apply]
            have hsub : (⟨st.equivRem.symm ⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩,
                Eq.trans (congrArg sd (Fin.ext (congrArg (fun x : st.RemFac => (st.equivRem x).1 + 2) hr_eq))) r.2⟩ :
                {r : st.RemFac // sd ⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ = true}) = r :=
              Subtype.ext hr_eq
            exact hdep_fin_val w hsub }
    let eCol : ((i : {i : Fin st.next.m // sd i = false}) → Fin (st.next.dim i.1)) ≃
        (ExtBasis (Fin st.dU) st.p × ιV) :=
      { toFun := fun wX =>
          ((st.equivExt st.p).symm (cast (congrArg Fin hdim1) (wX ⟨idx1, h1⟩)),
           fun r =>
             let iNew : Fin st.next.m := ⟨(st.equivRem r.1).1 + 2, rem_lt_next r.1⟩
             cast (congrArg Fin (hnextDim_rem r.1)) (wX ⟨iNew, r.2⟩))
        invFun := fun ⟨I, v⟩ i =>
          if hi0 : i.1.1 = 0 then
            False.elim (by
              have heq : i.1 = idx0 := Fin.ext hi0
              have hsd := i.2; rw [heq, h0] at hsd; exact absurd hsd (by decide))
          else if hi1 : i.1.1 = 1 then
            have heq : i.1 = idx1 := Fin.ext hi1
            have hdi : Nat.choose st.dU st.p = st.next.dim i.1 := by rw [heq, hdim1]
            cast (congrArg Fin hdi) (st.equivExt st.p I)
          else
            let r : st.RemFac := st.equivRem.symm ⟨i.1.1 - 2, by have := i.1.2; omega⟩
            have hsd_r : sd ⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ = false := by
              have hfin : (⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ : Fin st.next.m) = i.1 := by
                ext; simp only [r, Equiv.apply_symm_apply]; omega
              rw [hfin]; exact i.2
            have hd : S.dim r.1 = st.next.dim i.1 := by
              simp only [next, nextDim, dif_neg hi0, dif_neg hi1, r]
            cast (congrArg Fin hd) (v ⟨r, hsd_r⟩)
        left_inv := fun wX => by
          funext i
          have hi0 : i.1.1 ≠ 0 := fun h => by
            have heq : i.1 = idx0 := Fin.ext h
            have hsd := i.2; rw [heq, h0] at hsd; exact absurd hsd (by decide)
          by_cases hi1 : i.1.1 = 1
          · have heq : i = ⟨idx1, h1⟩ := Subtype.ext (Fin.ext hi1)
            subst heq; simp [idx1]
          · simp only [dif_neg hi0, dif_neg hi1]
            let r : st.RemFac := st.equivRem.symm ⟨i.1.1 - 2, by have := i.1.2; omega⟩
            have hfin : (⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ : Fin st.next.m) = i.1 := by
              ext; simp only [r, Equiv.apply_symm_apply]; omega
            apply Fin.ext
            rw [hcast_fin_val (h := by simp only [next, nextDim, dif_neg hi0, dif_neg hi1]),
                hcast_fin_val (h := hnextDim_rem r)]
            have hsub : (⟨⟨(st.equivRem r).1 + 2, rem_lt_next r⟩, by rw [hfin]; exact i.2⟩ :
                {j : Fin st.next.m // sd j = false}) = i := Subtype.ext hfin
            exact hdep_fin_val wX hsub
        right_inv := fun ⟨I, v⟩ => by
          apply Prod.ext
          · simp [idx1]
          · funext r
            have hne0 : (st.equivRem r.1).1 + 2 ≠ 0 := by omega
            have hne1 : (st.equivRem r.1).1 + 2 ≠ 1 := by omega
            simp only [dif_neg hne0, dif_neg hne1]
            apply Fin.ext
            rw [hcast_fin_val (h := hnextDim_rem r.1),
                hcast_fin_val (h := by simp only [next, nextDim, dif_neg hne0, dif_neg hne1])]
            have hr_eq : (st.equivRem.symm ⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩) = r.1 := by
              have hfin : (⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩ :
                  Fin (Fintype.card st.RemFac)) = st.equivRem r.1 :=
                Fin.ext (Nat.add_sub_cancel _ 2)
              rw [hfin, Equiv.symm_apply_apply]
            have hsub : (⟨st.equivRem.symm ⟨(st.equivRem r.1).1 + 2 - 2, by omega⟩,
                Eq.trans (congrArg sd (Fin.ext (congrArg (fun x : st.RemFac => (st.equivRem x).1 + 2) hr_eq))) r.2⟩ :
                {r : st.RemFac // sd ⟨(st.equivRem r).1 + 2, rem_lt_next r⟩ = false}) = r :=
              Subtype.ext hr_eq
            exact hdep_fin_val v hsub }
    have hkoszul_eq : flatState st.next sd = (koszulFlat st.p S3).submatrix eRow eCol := by
      ext wY wX
      simp only [Matrix.submatrix_apply, flatState, next, koszulFlat, eRow, eCol, Equiv.coe_fn_mk]
      have h0' : (if h : sd idx0 = true then wY ⟨idx0, h⟩
          else wX ⟨idx0, Bool.eq_false_iff.mpr h⟩) = wY ⟨idx0, h0⟩ := dif_pos h0
      have h1' : (if h : sd idx1 = true then wY ⟨idx1, h⟩
          else wX ⟨idx1, Bool.eq_false_iff.mpr h⟩) = wX ⟨idx1, h1⟩ := dif_neg (by simp [h1])
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [idx0, idx1] at h0' h1'
      rw [h0', h1']
      congr 1; congr 1; funext a
      by_cases ha : a ∈ st.sel
      · simp [combineIdx, dif_pos ha]
      · simp only [combineIdx, dif_neg ha]
        by_cases hsd : sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, rem_lt_next ⟨a, ha⟩⟩ = true
        · simp [dif_pos hsd]
        · simp [dif_neg hsd]
    -- Reindex `flatV S3` to `flatState S sideV` and `flatW S3` to `flatState S sideW`.
    let sideV : Fin S.m → Bool := fun a =>
      if ha : a ∈ st.sel then true
      else sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, by dsimp [next]; omega⟩
    let sideW : Fin S.m → Bool := fun a =>
      if ha : a ∈ st.sel then true
      else !(sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, by dsimp [next]; omega⟩)
    let eVR : (Fin st.dU × ιW) ≃ ((a : {a : Fin S.m // sideV a = true}) → Fin (S.dim a.1)) :=
      { toFun := fun ⟨u, w⟩ a =>
          if ha : a.1 ∈ st.sel then st.equivU.symm u ⟨a.1, ha⟩
          else w ⟨⟨a.1, ha⟩, by have := a.2; simpa [sideV, dif_neg ha] using this⟩
        invFun := fun f =>
          (st.equivU (fun a => f ⟨a.1, by simp [sideV, a.2]⟩),
           fun r => f ⟨r.1.1, by simp [sideV, dif_neg r.1.2, r.2]⟩)
        left_inv := fun ⟨u, w⟩ => by
          apply Prod.ext
          · dsimp only
            trans st.equivU (st.equivU.symm u)
            · congr 1; funext a; exact dif_pos a.2
            · exact st.equivU.apply_symm_apply u
          · funext r; simp [dif_neg r.1.2]
        right_inv := fun f => by
          funext a
          by_cases ha : a.1 ∈ st.sel <;> simp [ha] }
    let eVC : ιV ≃ ((a : {a : Fin S.m // sideV a = false}) → Fin (S.dim a.1)) :=
      { toFun := fun v a =>
          have ha : a.1 ∉ st.sel := fun h => by have := a.2; simp [sideV, h] at this
          v ⟨⟨a.1, ha⟩, by have := a.2; simpa [sideV, dif_neg ha] using this⟩
        invFun := fun f r => f ⟨r.1.1, by simp [sideV, dif_neg r.1.2, r.2]⟩
        left_inv := fun v => by funext r; simp
        right_inv := fun f => by funext a; simp }
    have hflatV_eq : flatV S3 = (flatState S sideV).submatrix eVR eVC := by
      ext ⟨u, w⟩ v
      simp only [Matrix.submatrix_apply, flatV, flatState, S3, eVR, eVC, Equiv.coe_fn_mk]
      congr 1; funext a
      by_cases ha : a ∈ st.sel
      · have hsd : sideV a = true := by simp [sideV, ha]
        simp [dif_pos ha, dif_pos hsd]
      · by_cases hsd : sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, by dsimp [next]; omega⟩ = true
        · have hsdV : sideV a = true := by simp [sideV, dif_neg ha, hsd]
          simp [dif_neg ha, dif_pos hsd, dif_pos hsdV]
        · have hsdV : sideV a ≠ true := by simp [sideV, dif_neg ha, hsd]
          simp [dif_neg ha, dif_neg hsd, dif_neg hsdV]
    let eWR : (Fin st.dU × ιV) ≃ ((a : {a : Fin S.m // sideW a = true}) → Fin (S.dim a.1)) :=
      { toFun := fun ⟨u, v⟩ a =>
          if ha : a.1 ∈ st.sel then st.equivU.symm u ⟨a.1, ha⟩
          else v ⟨⟨a.1, ha⟩, by
            have := a.2; simp only [sideW, dif_neg ha] at this
            cases h : sd ⟨(st.equivRem ⟨a.1, ha⟩).1 + 2, by dsimp [next]; omega⟩ <;> simp_all⟩
        invFun := fun f =>
          (st.equivU (fun a => f ⟨a.1, by simp [sideW, a.2]⟩),
           fun r => f ⟨r.1.1, by simp [sideW, dif_neg r.1.2, r.2]⟩)
        left_inv := fun ⟨u, v⟩ => by
          apply Prod.ext
          · dsimp only
            trans st.equivU (st.equivU.symm u)
            · congr 1; funext a; exact dif_pos a.2
            · exact st.equivU.apply_symm_apply u
          · funext r; simp [dif_neg r.1.2]
        right_inv := fun f => by
          funext a
          by_cases ha : a.1 ∈ st.sel <;> simp [ha] }
    let eWC : ιW ≃ ((a : {a : Fin S.m // sideW a = false}) → Fin (S.dim a.1)) :=
      { toFun := fun w a =>
          have ha : a.1 ∉ st.sel := fun h => by have := a.2; simp [sideW, h] at this
          w ⟨⟨a.1, ha⟩, by
            have := a.2; simp only [sideW, dif_neg ha] at this
            cases h : sd ⟨(st.equivRem ⟨a.1, ha⟩).1 + 2, by dsimp [next]; omega⟩ <;> simp_all⟩
        invFun := fun f r => f ⟨r.1.1, by simp [sideW, dif_neg r.1.2, r.2]⟩
        left_inv := fun w => by funext r; simp
        right_inv := fun f => by funext a; simp }
    have hflatW_eq : flatW S3 = (flatState S sideW).submatrix eWR eWC := by
      ext ⟨u, v⟩ w
      simp only [Matrix.submatrix_apply, flatW, flatState, S3, eWR, eWC, Equiv.coe_fn_mk]
      congr 1; funext a
      by_cases ha : a ∈ st.sel
      · have hsd : sideW a = true := by simp [sideW, ha]
        simp [dif_pos ha, dif_pos hsd]
      · by_cases hsd : sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, by dsimp [next]; omega⟩ = true
        · have hsdW : sideW a ≠ true := by simp [sideW, dif_neg ha, hsd]
          simp [dif_neg ha, dif_pos hsd, dif_neg hsdW]
        · have hsdW : sideW a = true := by
            simp only [sideW, dif_neg ha]
            cases h : sd ⟨(st.equivRem ⟨a, ha⟩).1 + 2, by dsimp [next]; omega⟩ <;> simp_all
          simp [dif_neg ha, dif_neg hsd, dif_pos hsdW]
    have hcross := theorem_4_1_part1_crossing S3 (by simpa [Fintype.card_fin] using st.hp) hP
    have hle_sum : ((koszulFlat st.p S3).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ)) ≤
        ((st.dU : ℝ) / ((st.dU : ℝ) + 1)) *
          (((flatV S3).rank : ℝ) / P + ((flatW S3).rank : ℝ) / P) := by
      have h1 := hcross.1.trans hcross.2
      simpa [Fintype.card_fin] using h1
    rw [hkoszul_eq, rank_submatrix_equiv_eq]
    rw [hflatV_eq, rank_submatrix_equiv_eq, hflatW_eq, rank_submatrix_equiv_eq] at hle_sum
    have hV_lt := hprev sideV
    have hW_lt := hprev sideW
    have hdU_pos_r : (0 : ℝ) < (st.dU : ℝ) / ((st.dU : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (st.dU : ℝ) := by exact_mod_cast hdU1
      positivity
    calc ((koszulFlat st.p S3).rank : ℝ) / (P * (Nat.choose (st.dU - 1) st.p : ℝ))
        ≤ ((st.dU : ℝ) / ((st.dU : ℝ) + 1)) *
            (((flatState S sideV).rank : ℝ) / P + ((flatState S sideW).rank : ℝ) / P) := hle_sum
      _ < ((st.dU : ℝ) / ((st.dU : ℝ) + 1)) * (C + C) :=
          mul_lt_mul_of_pos_left (add_lt_add hV_lt hW_lt) hdU_pos_r
      _ = ((2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1)) * C := by ring

end KoszulStep

/-- A `t`-nested Koszul sequence `(T^{(s)}, P_s)_{s=0}^t` anchored at an explicit base `(T0, P0)`. -/
inductive NestedKoszulFrom (T0 : TensorState) (P0 : ℝ) : ℕ → TensorState → ℝ → List ℕ → Prop
  | base (hP0 : 0 < P0) :
      NestedKoszulFrom T0 P0 0 T0 P0 []
  | step {t : ℕ} {S : TensorState} {P : ℝ} {dims : List ℕ}
      (hseq : NestedKoszulFrom T0 P0 t S P dims) (st : KoszulStep S) :
      NestedKoszulFrom T0 P0 (t + 1) st.next (P * (Nat.choose (st.dU - 1) st.p : ℝ)) (st.dU :: dims)

lemma NestedKoszulFrom.P_pos {T0 : TensorState} {P0 : ℝ} {t : ℕ} {S : TensorState}
    {P : ℝ} {dims : List ℕ} (h : NestedKoszulFrom T0 P0 t S P dims) : 0 < P := by
  induction h with
  | base hP0 => exact hP0
  | step _ st ih =>
    have hch : (0 : ℝ) < (Nat.choose (st.dU - 1) st.p : ℝ) := by
      exact_mod_cast Nat.choose_pos (by have := st.hp_dU; omega : st.p ≤ st.dU - 1)
    exact mul_pos ih hch

/-- Theorem 4.1(2) (Eq. (4.4)): universal `t`-nested Koszul ceiling anchored at `(T0, P0)`,
taking the companion paper's base inequality Eq. (4.1) (`FlatteningBarriers.KKData.theorem14_ratio`)
as the explicit hypothesis `hbase`. -/
theorem theorem_4_1_part2_ceiling {n k t : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k)
    {T0 Tt : TensorState} {P0 Pt : ℝ} {dims : List ℕ}
    (hseq : NestedKoszulFrom T0 P0 t Tt Pt dims)
    (hbase : ∀ side : Fin T0.m → Bool,
      ((flatState T0 side).rank : ℝ) / P0 <
        (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k)
    (side : Fin Tt.m → Bool) :
    ((flatState Tt side).rank : ℝ) / Pt <
      (dims.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod *
        (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k ∧
    (dims.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod *
        (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k ≤
      (2 : ℝ) ^ t * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_pos : 0 < (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := by positivity
  suffices hboth :
      (∀ sd : Fin Tt.m → Bool,
        ((flatState Tt sd).rank : ℝ) / Pt <
          (dims.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod *
            (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k) ∧
      (dims.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod ≤ (2 : ℝ) ^ t by
    exact ⟨hboth.1 side, mul_le_mul_of_nonneg_right hboth.2 hB_pos.le⟩
  clear side
  induction hseq with
  | base hP0 =>
    refine ⟨fun sd => by simpa using hbase sd, by simp⟩
  | @step t' S P dims' hprev st ih =>
    have hprod_pos : 0 < (dims'.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod := by
      clear ih st
      induction hprev with
      | base => simp
      | step _ st' ih' =>
        simp only [List.map_cons, List.prod_cons]
        have hd : (1 : ℝ) ≤ (st'.dU : ℝ) := by exact_mod_cast st'.dU_pos
        exact mul_pos (by positivity) ih'
    have hC_pos : 0 < (dims'.map fun d : ℕ => (2 * (d : ℝ)) / ((d : ℝ) + 1)).prod *
        (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := mul_pos hprod_pos hB_pos
    refine ⟨fun sd => ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc]
      exact st.step_rank_bound hprev.P_pos hC_pos ih.1 sd
    · simp only [List.map_cons, List.prod_cons, pow_succ']
      have hfac_le2 : (2 * (st.dU : ℝ)) / ((st.dU : ℝ) + 1) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul hfac_le2 ih.2 hprod_pos.le (by norm_num)

/-! ## Chromatic-Polynomial Lower Bound and Border-Rank Cap (Eq. (4.5)) -/

/-- Chromatic polynomial evaluation `F_G(r) ≥ (r - k + 1)^k` for any graph `G` on `Fin k`
and any `r ≥ k`. -/
lemma chromatic_ge_pow_general {k r : ℕ} (G : SimpleGraph (Fin k)) (hr : k ≤ r) :
    (r - k + 1) ^ k ≤ Fintype.card (G.Coloring (Fin r)) := by
  classical
  let inj : (Fin k ↪ Fin r) → G.Coloring (Fin r) := fun f =>
    SimpleGraph.Coloring.mk f fun h => f.injective.ne (G.ne_of_adj h)
  have hinj : Function.Injective inj := by
    intro f₁ f₂ h; ext t
    exact congrArg Fin.val (congrFun (congrArg DFunLike.coe h) t)
  have h1 : Fintype.card (Fin k ↪ Fin r) ≤ Fintype.card (G.Coloring (Fin r)) :=
    Fintype.card_le_of_injective inj hinj
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at h1
  have hdesc : ∀ a c : ℕ, ∏ ℓ ∈ range c, (a - ℓ) = Nat.descFactorial a c := by
    intro a c
    induction c with
    | zero => simp
    | succ c ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]; ring
  have h2 : (r - k + 1) ^ k ≤ r.descFactorial k := by
    rw [← hdesc, show (r - k + 1) ^ k = ∏ _ℓ ∈ range k, (r - k + 1) by simp]
    refine Finset.prod_le_prod' fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ; omega
  exact h2.trans h1

/-- Theorem 4.1 (Eq. (4.5)): any `r ≥ 1` satisfying the `t`-nested certification criterion (4.2)
obeys `r < 2^{t/k} · 2n(1 + 1/n)^2 + k - 1`. -/
theorem theorem_4_1_border_rank_cap {n k t r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (_hr : 1 ≤ r)
    {T0 Tt : TensorState} {P0 Pt : ℝ} {dims : List ℕ}
    (hseq : NestedKoszulFrom T0 P0 t Tt Pt dims)
    (hbase : ∀ side : Fin T0.m → Bool,
      ((flatState T0 side).rank : ℝ) / P0 <
        (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k)
    (G : SimpleGraph (Fin k))
    (side : Fin Tt.m → Bool)
    (hcert : (Fintype.card (G.Coloring (Fin r)) : ℝ) * Pt < ((flatState Tt side).rank : ℝ)) :
    (r : ℝ) < (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) + (k : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hrk : r < k
  · have hlt_r : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show r + 1 ≤ k by omega)
    have hpos : 0 < (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) := by
      positivity
    linarith
  · push_neg at hrk
    have hPt_pos : 0 < Pt := hseq.P_pos
    have hceil := theorem_4_1_part2_ceiling hn hk hseq hbase side
    have hrat_lt : ((flatState Tt side).rank : ℝ) / Pt <
        (2 : ℝ) ^ t * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k :=
      hceil.1.trans_le hceil.2
    have hfg : ((r - k + 1 : ℕ) : ℝ) ^ k ≤ (Fintype.card (G.Coloring (Fin r)) : ℝ) := by
      exact_mod_cast chromatic_ge_pow_general G hrk
    have hrhs_pow : ((2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2)) ^ k =
        (2 : ℝ) ^ t * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) ^ k := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((t : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hk_pos.ne',
        Real.rpow_natCast]
    have hlt_pow : ((r - k + 1 : ℕ) : ℝ) ^ k <
        ((2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2)) ^ k := by
      rw [hrhs_pow]
      exact hfg.trans_lt (((lt_div_iff₀ hPt_pos).mpr hcert).trans hrat_lt)
    have hlt : ((r - k + 1 : ℕ) : ℝ) <
        (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) := by
      by_contra hge; push_neg at hge
      exact not_le_of_gt hlt_pow (pow_le_pow_left₀ (by positivity) hge k)
    have hcast : ((r - k + 1 : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrk, Nat.cast_one]
    linarith

/-! ## Asymptotic Corollaries of Theorem 4.1 -/

/-- Helper: whenever `c < A`, the bound `c * n * (1 + 1/n)^2 + k - 1` lies strictly below
`A * n - B` for all sufficiently large `n`. -/
lemma eventually_iter_bound_lt {c A B : ℝ} {k : ℕ} (hc : 0 < c) (hlt : c < A) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 + (k : ℝ) - 1 < A * (n : ℝ) - B := by
  let δ : ℝ := A - c
  have hδ : 0 < δ := sub_pos.mpr hlt
  -- Expand: `c * n * (1 + 1/n)^2 + k - 1 = c * n + 2c + c/n + k - 1`.
  -- Need `2c + c/n + k - 1 + B < δ * n`; for `n ≥ 1`, `c/n ≤ c`, so `3c + k + |B| < δ * n` suffices.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((3 * c + (k : ℝ) + |B|) / δ)
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N₁ 1) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnN : (3 * c + (k : ℝ) + |B|) / δ < (n : ℝ) := by
    have h1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left N₁ 1) hn)
    linarith
  have hδn : 3 * c + (k : ℝ) + |B| < δ * (n : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hnN]
  have hexp : c * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 = c * (n : ℝ) + 2 * c + c / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have hcn : c / (n : ℝ) ≤ c := by rw [div_le_iff₀ hn_pos]; nlinarith
  have hB : B ≤ |B| := le_abs_self B
  rw [hexp]
  dsimp [δ] at hδn
  linarith

/-- Corollary of Theorem 4.1: for `t = 1` and every fixed `k ≥ 2`, the ceiling stays strictly
below `3n` for all sufficiently large `n`. -/
theorem theorem_4_1_cor_t1_lt_3n {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) + (k : ℝ) - 1 <
        3 * (n : ℝ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_r
  have hpow_le : (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le
  have h2sqrt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 < 3 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (Real.sqrt 2 * 2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hcoeff : (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * 2 < 3 := by nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_iter_bound_lt (c := (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * 2)
    (A := 3) (B := 0) (k := k) (by positivity) hcoeff
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  linarith [show (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) =
    ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * 2) * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 by ring]

/-- Corollary of Theorem 4.1: for general fixed `t ≥ 1` and `k > t / log_2(3/2)`, the ceiling
stays strictly below `3n` for all sufficiently large `n`. -/
theorem theorem_4_1_cor_general_lt_3n {t k : ℕ} (_ht : 1 ≤ t) (hk : 1 ≤ k)
    (hkt : (t : ℝ) / Real.logb 2 (3 / 2) < (k : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) + (k : ℝ) - 1 <
        3 * (n : ℝ) := by
  have hlog_pos : 0 < Real.logb 2 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_lt : (t : ℝ) / (k : ℝ) < Real.logb 2 (3 / 2) := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hlog_pos).mp hkt
    linarith
  have hpow_lt : (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) < 3 / 2 := by
    calc (2 : ℝ) ^ ((t : ℝ) / (k : ℝ))
        < (2 : ℝ) ^ (Real.logb 2 (3 / 2)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      _ = 3 / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hcoeff : (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2 < 3 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_iter_bound_lt (c := (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2)
    (A := 3) (B := 0) (k := k) (by positivity) hcoeff
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  linarith [show (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) =
    ((2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2) * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 by ring]

/-- Corollary of Theorem 4.1: for general fixed `t ≥ 1` and `k > t / log_2 3`, the ceiling
stays strictly below `6n - 4` for all sufficiently large `n`. -/
theorem theorem_4_1_cor_general_lt_6n_minus_4 {t k : ℕ} (_ht : 1 ≤ t) (hk : 1 ≤ k)
    (hkt : (t : ℝ) / Real.logb 2 3 < (k : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) + (k : ℝ) - 1 <
        6 * (n : ℝ) - 4 := by
  have hlog_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp_lt : (t : ℝ) / (k : ℝ) < Real.logb 2 3 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hlog_pos).mp hkt
    linarith
  have hpow_lt : (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) < 3 := by
    calc (2 : ℝ) ^ ((t : ℝ) / (k : ℝ))
        < (2 : ℝ) ^ (Real.logb 2 3) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      _ = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hcoeff : (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2 < 6 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_iter_bound_lt (c := (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2)
    (A := 6) (B := 4) (k := k) (by positivity) hcoeff
  refine ⟨N₀, fun n hn => ?_⟩
  have h := hN₀ n hn
  linarith [show (2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * (2 * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2) =
    ((2 : ℝ) ^ ((t : ℝ) / (k : ℝ)) * 2) * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ 2 by ring]

end BarrierNotes
