import FlatteningBarriers.AlgebraicCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-!
# Shared Tensor Definitions, Lemma 2.2 (Border Substitution), and Proposition 1.2

This file formalizes, with zero `sorry` and zero custom axioms:
- Core 3-tensor definitions (`Tensor3`, `rankOne`, `tensorRankLe`, `borderRankLe`,
  `isAConcise`, `restrictA`, `zeroPad`);
- Lower semicontinuity of matrix rank (`isClosed_rank_le`) via the minor
  characterization (also reused in Lemma 3.1);
- Definition 2.1 (`koszulFlat`) and Proposition 2.3 (`koszul_rankOne_le`,
  `koszul_borderRank_bound`, `koszul_directSum_rank`);
- Lemma 2.2 (`lemma_border_substitution`), proved via compactness of the Stiefel
  manifold of `q' × n_A` row-orthonormal matrices;
- Proposition 1.2 (`prop12_explicit_rectangular`): explicit rectangular tensor
  `T_{e, m_A, m_B}`, `A`-conciseness via Vandermonde, filtration pigeonhole,
  distinct-degree monic polynomial extraction (Lovitz Lemma 3.4), block
  upper-triangular rank bound, and the final border-rank lower bound (1.3),
  taking Lovitz's kernel-dimension lemma (`arXiv:2610.08504v1`, Lemma 3.3) as
  an explicit theorem hypothesis `hLovitz33`.
-/

open scoped BigOperators Matrix
open Finset Filter Topology

namespace FlatteningBarriers

/-! ## Section 1: Matrix-rank utilities (lower semicontinuity and block upper-triangularity) -/

/-- A complex matrix of rank `r` has an invertible `r × r` submatrix. -/
lemma exists_invertible_submatrix_of_rank {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (f : Fin A.rank ↪ m) (g : Fin A.rank ↪ n), (A.submatrix f g).det ≠ 0 := by
  classical
  -- Choose `A.rank` linearly independent columns `g`.
  have hcol : Module.finrank ℂ (Submodule.span ℂ (Set.range A.col)) = A.rank :=
    (Matrix.rank_eq_finrank_span_cols A).symm
  obtain ⟨sC, hsC_sub, hsC_span, hsC_li⟩ :=
    exists_linearIndependent ℂ (Set.range A.col)
  have hsC_fin : sC.Finite := (Set.toFinite _).subset hsC_sub
  let embC0 : hsC_fin.toFinset → sC := fun x => ⟨x.1, hsC_fin.mem_toFinset.mp x.2⟩
  have hembC0_inj : Function.Injective embC0 := fun _ _ h => Subtype.ext (congrArg (fun z : sC => z.1) h)
  have hcr := finrank_span_eq_card (hsC_li.comp embC0 hembC0_inj)
  have hrange_eq : Set.range ((fun x : sC => (x : m → ℂ)) ∘ embC0) = sC := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact hsC_fin.mem_toFinset.mp y.2
    · intro hx; exact ⟨⟨x, hsC_fin.mem_toFinset.mpr hx⟩, rfl⟩
  rw [hrange_eq, hsC_span, hcol] at hcr
  let eC : Fin A.rank ≃ hsC_fin.toFinset := (Fintype.equivFinOfCardEq hcr.symm).symm
  choose g₀ hg₀ using fun x : hsC_fin.toFinset => hsC_sub (hsC_fin.mem_toFinset.mp x.2)
  have hg₀_inj : Function.Injective (fun k : Fin A.rank => g₀ (eC k)) := by
    intro k₁ k₂ h
    have heq : (eC k₁ : m → ℂ) = (eC k₂ : m → ℂ) :=
      (hg₀ (eC k₁)).symm.trans ((congrArg A.col h).trans (hg₀ (eC k₂)))
    exact eC.injective (Subtype.ext heq)
  let g : Fin A.rank ↪ n := ⟨fun k => g₀ (eC k), hg₀_inj⟩
  -- Form the `m × A.rank` matrix `B = A.submatrix id g`, which has full rank `A.rank`.
  let B : Matrix m (Fin A.rank) ℂ := A.submatrix id g
  have hB_li : LinearIndependent ℂ B.col := by
    have h1 := hsC_li.comp (embC0 ∘ eC) (hembC0_inj.comp eC.injective)
    convert h1 using 1
    ext k i; exact congrFun (hg₀ (eC k)) i
  have hB_rank : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hB_li, Fintype.card_fin]
  -- Choose `A.rank` linearly independent rows `f` of `B`.
  have hrow : Module.finrank ℂ (Submodule.span ℂ (Set.range B.row)) = A.rank := by
    rw [← Matrix.rank_eq_finrank_span_row, hB_rank]
  obtain ⟨sR, hsR_sub, hsR_span, hsR_li⟩ := exists_linearIndependent ℂ (Set.range B.row)
  have hsR_fin : sR.Finite := (Set.toFinite _).subset hsR_sub
  let embR0 : hsR_fin.toFinset → sR := fun x => ⟨x.1, hsR_fin.mem_toFinset.mp x.2⟩
  have hembR0_inj : Function.Injective embR0 := fun _ _ h => Subtype.ext (congrArg (fun z : sR => z.1) h)
  have hcrR := finrank_span_eq_card (hsR_li.comp embR0 hembR0_inj)
  have hrangeR_eq : Set.range ((fun x : sR => (x : Fin A.rank → ℂ)) ∘ embR0) = sR := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact hsR_fin.mem_toFinset.mp y.2
    · intro hx; exact ⟨⟨x, hsR_fin.mem_toFinset.mpr hx⟩, rfl⟩
  rw [hrangeR_eq, hsR_span, hrow] at hcrR
  let eR : Fin A.rank ≃ hsR_fin.toFinset := (Fintype.equivFinOfCardEq hcrR.symm).symm
  choose f₀ hf₀ using fun x : hsR_fin.toFinset => hsR_sub (hsR_fin.mem_toFinset.mp x.2)
  have hf₀_inj : Function.Injective (fun k : Fin A.rank => f₀ (eR k)) := by
    intro k₁ k₂ h
    have heq : (eR k₁ : Fin A.rank → ℂ) = (eR k₂ : Fin A.rank → ℂ) :=
      (hf₀ (eR k₁)).symm.trans ((congrArg B.row h).trans (hf₀ (eR k₂)))
    exact eR.injective (Subtype.ext heq)
  let f : Fin A.rank ↪ m := ⟨fun k => f₀ (eR k), hf₀_inj⟩
  refine ⟨f, g, ?_⟩
  have hsub_li : LinearIndependent ℂ (A.submatrix f g).row := by
    have h1 := hsR_li.comp (embR0 ∘ eR) (hembR0_inj.comp eR.injective)
    convert h1 using 1
    ext k j; exact congrFun (hf₀ (eR k)) j
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_rows_iff_isUnit.mp hsub_li

/-- A rank-`r` complex matrix factors as `(m × Fin r) * (Fin r × n)`. -/
lemma exists_rank_factorization_sub {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (U : Matrix m (Fin A.rank) ℂ) (V : Matrix (Fin A.rank) n ℂ), A = U * V := by
  classical
  have hcol : Module.finrank ℂ (Submodule.span ℂ (Set.range A.col)) = A.rank :=
    (Matrix.rank_eq_finrank_span_cols A).symm
  let b := (Module.finBasis ℂ (Submodule.span ℂ (Set.range A.col))).reindex (finCongr hcol)
  let U : Matrix m (Fin A.rank) ℂ := fun i k => (b k : m → ℂ) i
  let V : Matrix (Fin A.rank) n ℂ := fun k j => b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ k
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hsum := congrFun (congrArg Subtype.val (b.sum_repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩)) i
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply] at hsum
  simpa [U, V, mul_comm] using hsum.symm

/-- Taking any submatrix (arbitrary maps `f : m₀ → m` and `g : n₀ → n`) cannot increase rank. -/
lemma rank_submatrix_le_any {m n m₀ n₀ : Type*} [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (f : m₀ → m) (g : n₀ → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  obtain ⟨U, V, hA⟩ := exists_rank_factorization_sub A
  have heq : A.submatrix f g = U.submatrix f id * V.submatrix id g := by
    ext i j; simp [hA, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [heq]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (U.submatrix f id))

/-- Subadditivity of matrix rank: `rank (A + B) ≤ rank A + rank B`. -/
lemma rank_add_le_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A B : Matrix m n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, show (A + B).mulVecLin = A.mulVecLin + B.mulVecLin from map_add _ A B]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A matrix has rank `≤ k` if and only if every `(k + 1) × (k + 1)` minor vanishes. -/
lemma rank_le_iff_minors_zero {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (k : ℕ) :
    A.rank ≤ k ↔ ∀ (f : Fin (k + 1) ↪ m) (g : Fin (k + 1) ↪ n), (A.submatrix f g).det = 0 := by
  constructor
  · intro hle f g
    by_contra hne
    have h1 : (A.submatrix f g).rank = k + 1 := by
      have hu : IsUnit (A.submatrix f g) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      simpa using Matrix.rank_of_isUnit _ hu
    have h2 : (A.submatrix f g).rank ≤ A.rank := rank_submatrix_le_any A f g
    omega
  · intro hall
    by_contra hgt
    have hge : k + 1 ≤ A.rank := by omega
    obtain ⟨f, g, hdet⟩ := exists_invertible_submatrix_of_rank A
    let inc : Fin (k + 1) ↪ Fin A.rank := ⟨Fin.castLE hge, Fin.castLE_injective hge⟩
    let C : Matrix (Fin A.rank) (Fin (k + 1)) ℂ := (A.submatrix f g).submatrix id inc
    have hli_cols : LinearIndependent ℂ (A.submatrix f g).col :=
      Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hC_li : LinearIndependent ℂ C.col := by
      simpa [C] using hli_cols.comp inc inc.injective
    have hC_rk : C.rank = k + 1 := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hC_li, Fintype.card_fin]
    obtain ⟨f', g', hdet'⟩ := exists_invertible_submatrix_of_rank C
    let eRk : Fin C.rank ≃ Fin (k + 1) := finCongr hC_rk
    let fE : Fin (k + 1) ↪ m := ⟨fun i => f (f' (eRk.symm i)),
      f.injective.comp (f'.injective.comp eRk.symm.injective)⟩
    let gE : Fin (k + 1) ↪ n := ⟨fun j => g (inc (g' (eRk.symm j))),
      g.injective.comp (inc.injective.comp (g'.injective.comp eRk.symm.injective))⟩
    have hsub_eq : (C.submatrix f' g').reindex eRk eRk = A.submatrix fE gE := by
      ext i j; rfl
    exact hdet' (by
      rw [← Matrix.det_reindex_self eRk (C.submatrix f' g'), hsub_eq]
      exact hall fE gE)

/-- Lower semicontinuity of matrix rank: `{A | A.rank ≤ k}` is closed. -/
lemma isClosed_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (k : ℕ) : IsClosed {A : Matrix m n ℂ | A.rank ≤ k} := by
  have heq : {A : Matrix m n ℂ | A.rank ≤ k} =
      ⋂ (f : Fin (k + 1) ↪ m) (g : Fin (k + 1) ↪ n),
        {A : Matrix m n ℂ | (A.submatrix f g).det = 0} := by
    ext A; simp [rank_le_iff_minors_zero]
  rw [heq]
  refine isClosed_iInter fun f => isClosed_iInter fun g => ?_
  refine isClosed_eq ?_ continuous_const
  exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (g j)).comp (continuous_apply (f i)))

/-- Rank of a block upper-triangular matrix is at least the sum of ranks of its diagonal blocks. -/
lemma rank_block_upper_tri {L : ℕ} {α : Fin L → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (M : Matrix (Σ j, α j) (Σ j, α j) ℂ)
    (hup : ∀ j' j : Fin L, j < j' → ∀ x y, M ⟨j', x⟩ ⟨j, y⟩ = 0) :
    ∑ j : Fin L, Matrix.rank (fun x y : α j => M ⟨j, x⟩ ⟨j, y⟩) ≤ M.rank := by
  classical
  -- For each `j`, pick `r_j` linearly independent columns of the `j`-th diagonal block.
  let diag (j : Fin L) : Matrix (α j) (α j) ℂ := fun x y => M ⟨j, x⟩ ⟨j, y⟩
  choose f g hdet using fun j : Fin L => exists_invertible_submatrix_of_rank (diag j)
  let cols : (Σ j : Fin L, Fin (diag j).rank) → (Σ j, α j) → ℂ :=
    fun p => M.col ⟨p.1, g p.1 p.2⟩
  have hli : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    -- Strong induction on `p.1` from `L - 1` down to `0` (via `L - 1 - p.1`).
    suffices ∀ d : ℕ, ∀ j : Fin L, L - 1 - j.1 = d → ∀ t : Fin (diag j).rank, c ⟨j, t⟩ = 0 from
      this (L - 1 - p.1) p.1 rfl p.2
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hd
      have hvec : ∀ t' : Fin (diag j).rank,
          ∑ t : Fin (diag j).rank, c ⟨j, t⟩ * diag j (f j t') (g j t) = 0 := by
        intro t'
        have h0 := congrFun hc ⟨j, f j t'⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols,
          Matrix.col_apply, Fintype.sum_sigma] at h0
        have htrim : ∀ j' : Fin L, j' ≠ j →
            ∑ t : Fin (diag j').rank, c ⟨j', t⟩ * M ⟨j, f j t'⟩ ⟨j', g j' t⟩ = 0 := by
          intro j' hne
          refine Finset.sum_eq_zero fun t _ => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hup j j' hlt, mul_zero]
          · have hcz := ih (L - 1 - j'.1) (by omega) j' rfl t
            rw [hcz, zero_mul]
        rw [Finset.sum_eq_single j (fun j' _ hne => htrim j' hne) (fun h => absurd (mem_univ j) h)] at h0
        exact h0
      have hmul : ((diag j).submatrix (f j) (g j)).mulVec (fun t => c ⟨j, t⟩) = 0 := by
        ext t'; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
        simpa [mul_comm] using hvec t'
      have hz := Matrix.eq_zero_of_mulVec_eq_zero (hdet j) hmul
      exact congrFun hz
  have hsub : Submodule.span ℂ (Set.range cols) ≤ Submodule.span ℂ (Set.range M.col) := by
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨p.1, g p.1 p.2⟩, rfl⟩
  have hfr := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_sigma, ← Matrix.rank_eq_finrank_span_cols] at hfr
  simpa [diag] using hfr

/-! ## Section 2: 3-Tensors, border rank, and Koszul flattenings -/

abbrev Tensor3 (nA nB nC : ℕ) := Fin nA → Fin nB → Fin nC → ℂ

def rankOne {nA nB nC : ℕ} (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ) :
    Tensor3 nA nB nC :=
  fun i j k => a i * b j * c k

def tensorRankLe {nA nB nC : ℕ} (r : ℕ) (T : Tensor3 nA nB nC) : Prop :=
  ∃ (a : Fin r → Fin nA → ℂ) (b : Fin r → Fin nB → ℂ) (c : Fin r → Fin nC → ℂ),
    T = fun i j k => ∑ t : Fin r, a t i * b t j * c t k

/-- Border rank `R̲(T) ≤ r` defined via the Euclidean closure (equivalent to Zariski closure over `ℂ`). -/
def borderRankLe {nA nB nC : ℕ} (r : ℕ) (T : Tensor3 nA nB nC) : Prop :=
  ∃ seq : ℕ → Tensor3 nA nB nC, (∀ m, tensorRankLe r (seq m)) ∧ Tendsto seq atTop (nhds T)

def isAConcise {nA nB nC : ℕ} (T : Tensor3 nA nB nC) : Prop :=
  ∀ φ : Fin nA → ℂ, (∀ j k, ∑ i : Fin nA, φ i * T i j k = 0) → φ = 0

/-- Restriction `T|_W` represented by `q'` covectors `Φ : Fin q' → Fin nA → ℂ`. -/
noncomputable def restrictA {nA nB nC q' : ℕ} (Φ : Fin q' → Fin nA → ℂ) (T : Tensor3 nA nB nC) :
    Tensor3 q' nB nC :=
  fun ℓ j k => ∑ i : Fin nA, Φ ℓ i * T i j k

lemma tensorRankLe_restrictA {nA nB nC q' r : ℕ} (Φ : Fin q' → Fin nA → ℂ)
    {T : Tensor3 nA nB nC} (hT : tensorRankLe r T) :
    tensorRankLe r (restrictA Φ T) := by
  rcases hT with ⟨a, b, c, rfl⟩
  refine ⟨fun t ℓ => ∑ i : Fin nA, Φ ℓ i * a t i, b, c, ?_⟩
  funext ℓ j k
  simp only [restrictA, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

lemma borderRankLe_restrictA {nA nB nC q' r : ℕ} (Φ : Fin q' → Fin nA → ℂ)
    {T : Tensor3 nA nB nC} (hT : borderRankLe r T) :
    borderRankLe r (restrictA Φ T) := by
  rcases hT with ⟨seq, hr, htend⟩
  refine ⟨fun m => restrictA Φ (seq m), fun m => tensorRankLe_restrictA Φ (hr m), ?_⟩
  have hcont : Continuous (restrictA Φ : Tensor3 nA nB nC → Tensor3 q' nB nC) :=
    continuous_pi fun ℓ => continuous_pi fun j => continuous_pi fun k =>
      continuous_finset_sum _ fun i _ =>
        continuous_const.mul ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i)))
  exact (hcont.tendsto T).comp htend

/-- Zero-padding a tensor on all three factors preserves `borderRankLe`. -/
def zeroPad {nA nB nC mA mB mC : ℕ} (_hA : nA ≤ mA) (_hB : nB ≤ mB) (_hC : nC ≤ mC)
    (T : Tensor3 nA nB nC) : Tensor3 mA mB mC :=
  fun i j k => if h : i.1 < nA ∧ j.1 < nB ∧ k.1 < nC then T ⟨i.1, h.1⟩ ⟨j.1, h.2.1⟩ ⟨k.1, h.2.2⟩ else 0

lemma borderRankLe_of_zeroPad {nA nB nC mA mB mC r : ℕ}
    (hA : nA ≤ mA) (hB : nB ≤ mB) (hC : nC ≤ mC)
    {T : Tensor3 nA nB nC} (hT : borderRankLe r (zeroPad hA hB hC T)) :
    borderRankLe r T := by
  let proj : Tensor3 mA mB mC → Tensor3 nA nB nC :=
    fun S i j k => S (Fin.castLE hA i) (Fin.castLE hB j) (Fin.castLE hC k)
  rcases hT with ⟨seq, hr, htend⟩
  refine ⟨fun m => proj (seq m), fun m => ?_, ?_⟩
  · rcases hr m with ⟨a, b, c, hseq⟩
    exact ⟨fun t i => a t (Fin.castLE hA i), fun t j => b t (Fin.castLE hB j),
      fun t k => c t (Fin.castLE hC k), by funext i j k; simp [proj, hseq]⟩
  · have heq : proj (zeroPad hA hB hC T) = T := by
      funext i j k; simp [proj, zeroPad, i.2, j.2, k.2]
    have hcont : Continuous proj := continuous_pi fun i => continuous_pi fun j =>
      continuous_pi fun k => (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
    simpa [heq] using (hcont.tendsto _).comp htend

/-- Definition 2.1: degree-`p` Koszul flattening `𝒦_p(T) : ⋀^p A ⊗ B^* → ⋀^{p+1} A ⊗ C`. -/
abbrev SubFin (n p : ℕ) := {S : Finset (Fin n) // S.card = p}

noncomputable def koszulFlat {nA nB nC : ℕ} (p : ℕ) (T : Tensor3 nA nB nC) :
    Matrix (SubFin nA (p + 1) × Fin nC) (SubFin nA p × Fin nB) ℂ :=
  fun ⟨J, c⟩ ⟨I, b⟩ =>
    ∑ a : Fin nA, if a ∉ I.1 ∧ insert a I.1 = J.1 then
      (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * T a b c
    else 0

lemma koszulFlat_linear_sum {nA nB nC r : ℕ} (p : ℕ)
    (a : Fin r → Fin nA → ℂ) (b : Fin r → Fin nB → ℂ) (c : Fin r → Fin nC → ℂ) :
    koszulFlat p (fun i j k => ∑ t : Fin r, a t i * b t j * c t k) =
      ∑ t : Fin r, koszulFlat p (rankOne (a t) (b t) (c t)) := by
  ext ⟨J, c₀⟩ ⟨I, b₀⟩
  simp only [koszulFlat, rankOne, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- Proposition 2.3 (Landsberg--Ottaviani, Thm. 2.1): `rank 𝒦_p(a ⊗ b ⊗ c) ≤ C(n_A - 1, p)`. -/
lemma koszul_rankOne_le {nA nB nC : ℕ} (_hnA : 1 ≤ nA) (p : ℕ) (_hp : p < nA)
    (a : Fin nA → ℂ) (b : Fin nB → ℂ) (c : Fin nC → ℂ) :
    (koszulFlat p (rankOne a b c)).rank ≤ Nat.choose (nA - 1) p := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hz : koszulFlat p (rankOne (0 : Fin nA → ℂ) b c) = 0 := by
      ext ⟨J, c₀⟩ ⟨I, b₀⟩; simp [koszulFlat, rankOne]
    simp [hz]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  change a i₀ ≠ 0 at hi₀
  -- Define the wedge-by-`a` vector `w(S) ∈ ⋀^{p+1} A` on any `S : Finset (Fin nA)`.
  let wS (S : Finset (Fin nA)) (J : SubFin nA (p + 1)) : ℂ :=
    ∑ i : Fin nA, if i ∉ S ∧ insert i S = J.1 then
      (-1 : ℂ) ^ (S.filter fun x => x < i).card * a i
    else 0
  let w (I : SubFin nA p) (J : SubFin nA (p + 1)) : ℂ := wS I.1 J
  -- Generating set: `{w(I) ⊗ c | i₀ ∉ I.1}` of size `C(nA - 1, p)`.
  let Gen := {I : SubFin nA p // i₀ ∉ I.1}
  let gvec (I : Gen) : SubFin nA (p + 1) × Fin nC → ℂ := fun q => w I.1 q.1 * c q.2
  have hw_span : ∀ I : SubFin nA p, (fun q : SubFin nA (p + 1) × Fin nC => w I q.1 * c q.2) ∈
      Submodule.span ℂ (Set.range gvec) := by
    intro I
    by_cases hmem : i₀ ∈ I.1
    · -- Use `a ∧ (a ∧ e_K) = 0` for `K = I \ {i₀}` to express `w(I)` in `span gvec`.
      let K := I.1.erase i₀
      have hi₀K : i₀ ∉ K := notMem_erase _ _
      have hIK : insert i₀ K = I.1 := insert_erase hmem
      have hK_card : K.card + 1 = p := by
        have := card_insert_of_notMem hi₀K; rw [hIK, I.2] at this; exact this.symm
      let sgn (x : Fin nA) (S : Finset (Fin nA)) : ℕ := (S.filter fun z => z < x).card
      have hsgn_ins : ∀ {x y : Fin nA}, x ∉ K → y ∉ K → x ≠ y →
          sgn y (insert x K) = sgn y K + if x < y then 1 else 0 := by
        intro x y hx _ _
        simp only [sgn, filter_insert]
        split_ifs with hxy
        · rw [card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
        · rfl
      -- For every `J`, the antisymmetric double sum `∑_{i, j ∉ K} ...` vanishes (via `2 * S = 0`).
      have hzero : ∀ J : SubFin nA (p + 1),
          ∑ i : {i : Fin nA // i ∉ K},
            (-1 : ℂ) ^ sgn i.1 K * a i.1 * wS (insert i.1 K) J = 0 := by
        intro J
        let F (i j : Fin nA) : ℂ :=
          if i ∉ K ∧ j ∉ K ∧ i ≠ j ∧ insert j (insert i K) = J.1 then
            (-1 : ℂ) ^ (sgn i K + sgn j K + if i < j then 1 else 0) * (a i * a j)
          else 0
        have hF_skew : ∀ i j : Fin nA, F i j + F j i = 0 := by
          intro i j
          simp only [F]
          by_cases h : i ∉ K ∧ j ∉ K ∧ i ≠ j ∧ insert j (insert i K) = J.1
          · have h' : j ∉ K ∧ i ∉ K ∧ j ≠ i ∧ insert i (insert j K) = J.1 :=
              ⟨h.2.1, h.1, h.2.2.1.symm, by rw [insert_comm, h.2.2.2]⟩
            rw [if_pos h, if_pos h']
            rcases lt_or_gt_of_ne h.2.2.1 with hlt | hgt
            · have hng : ¬ j < i := not_lt.mpr hlt.le
              rw [if_pos hlt, if_neg hng, add_zero, pow_succ]; ring
            · have hnl : ¬ i < j := not_lt.mpr hgt.le
              rw [if_pos hgt, if_neg hnl, add_zero, add_comm (sgn j K) (sgn i K), pow_succ]; ring
          · have h' : ¬ (j ∉ K ∧ i ∉ K ∧ j ≠ i ∧ insert i (insert j K) = J.1) := fun h' =>
              h ⟨h'.2.1, h'.1, h'.2.2.1.symm, by rw [insert_comm, h'.2.2.2]⟩
            rw [if_neg h, if_neg h', add_zero]
        have hsum_F : ∑ i : Fin nA, ∑ j : Fin nA, F i j = 0 := by
          have h2 : (∑ i : Fin nA, ∑ j : Fin nA, F i j) + (∑ i : Fin nA, ∑ j : Fin nA, F j i) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun j _ => hF_skew i j
          rw [Finset.sum_comm (f := fun i j => F j i)] at h2
          linear_combination h2 / 2
        have hsub_K : (∑ i : {i : Fin nA // i ∉ K},
              (-1 : ℂ) ^ sgn i.1 K * a i.1 * wS (insert i.1 K) J) =
            ∑ i : Fin nA, if i ∉ K then (-1 : ℂ) ^ sgn i K * a i * wS (insert i K) J else 0 := by
          let fs : Finset (Fin nA) := univ.filter fun i : Fin nA => i ∉ K
          let gK : Fin nA → ℂ := fun i => (-1 : ℂ) ^ sgn i K * a i * wS (insert i K) J
          have h1 : (∑ i : {i : Fin nA // i ∉ K}, gK i.1) = ∑ i ∈ fs, gK i := by
            rw [← Finset.sum_coe_sort fs]
            let eK : {i : Fin nA // i ∉ K} ≃ fs :=
              { toFun := fun i => ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩
                invFun := fun i => ⟨i.1, (mem_filter.mp i.2).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv eK _ _ fun _ => rfl
          rw [h1]
          exact Finset.sum_filter (fun i => i ∉ K) gK
        rw [hsub_K]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_F
        by_cases hi : i ∉ K
        · rw [if_pos hi]
          simp only [wS, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [F]
          by_cases hj : j ∉ insert i K ∧ insert j (insert i K) = J.1
          · have hji : j ≠ i := fun heq => hj.1 (heq ▸ mem_insert_self i K)
            have hjK : j ∉ K := fun h => hj.1 (mem_insert_of_mem h)
            have hcond : i ∉ K ∧ j ∉ K ∧ i ≠ j ∧ insert j (insert i K) = J.1 :=
              ⟨hi, hjK, hji.symm, hj.2⟩
            rw [if_pos hj, if_pos hcond]
            have hsgn' : ({x ∈ insert i K | x < j}).card = sgn j K + if i < j then 1 else 0 :=
              hsgn_ins hi hjK hji.symm
            rw [hsgn', pow_add, pow_add]; ring
          · have hnot : ¬ (i ∉ K ∧ j ∉ K ∧ i ≠ j ∧ insert j (insert i K) = J.1) := fun h =>
              hj ⟨by rw [mem_insert, not_or]; exact ⟨h.2.2.1.symm, h.2.1⟩, h.2.2.2⟩
            rw [if_neg hj, if_neg hnot, mul_zero]
        · rw [if_neg hi]
          have hzF : ∑ j : Fin nA, F i j = 0 := Finset.sum_eq_zero fun j _ => by
            dsimp only [F]; rw [if_neg (fun h => hi h.1)]
          exact hzF.symm
      let coeff (i : {i : Fin nA // i ∉ I.1}) : ℂ :=
        -(a i.1 / a i₀) * (-1 : ℂ) ^ (sgn i.1 K + sgn i₀ K)
      let I' (i : {i : Fin nA // i ∉ I.1}) : Gen :=
        ⟨⟨insert i.1 K, by
          rw [card_insert_of_notMem (fun h => i.2 (mem_of_mem_erase h)), hK_card]⟩,
         by rw [mem_insert, not_or]; exact ⟨fun h => i.2 (h ▸ hmem), hi₀K⟩⟩
      have hvec_eq : (fun q : SubFin nA (p + 1) × Fin nC => w I q.1 * c q.2) =
          ∑ i : {i : Fin nA // i ∉ I.1}, coeff i • gvec (I' i) := by
        ext ⟨J, c₀⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gvec]
        have hw_lin : w I J = ∑ i : {i : Fin nA // i ∉ I.1}, coeff i * w (I' i).1 J := by
          have hz := hzero J
          rw [← Finset.add_sum_erase _ _ (mem_univ (⟨i₀, hi₀K⟩ : {i // i ∉ K})),
            show wS (insert i₀ K) J = w I J from congrArg (fun S => wS S J) hIK] at hz
          have hrest : (∑ x ∈ univ.erase (⟨i₀, hi₀K⟩ : {i // i ∉ K}),
                (-1 : ℂ) ^ sgn x.1 K * a x.1 * wS (insert x.1 K) J) =
              ∑ i : {i : Fin nA // i ∉ I.1}, (-1 : ℂ) ^ sgn i.1 K * a i.1 * w (I' i).1 J := by
            let e : {i : Fin nA // i ∉ I.1} ≃ (univ.erase (⟨i₀, hi₀K⟩ : {i : Fin nA // i ∉ K})) :=
              { toFun := fun i => ⟨⟨i.1, fun h => i.2 (mem_of_mem_erase h)⟩,
                  mem_erase.mpr ⟨fun h => i.2 ((congrArg Subtype.val h) ▸ hmem), mem_univ _⟩⟩
                invFun := fun x => ⟨x.1.1, by
                  rw [← hIK, mem_insert, not_or]
                  exact ⟨fun h => (mem_erase.mp x.2).1 (Subtype.ext h), x.1.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Finset.sum_coe_sort (univ.erase (⟨i₀, hi₀K⟩ : {i : Fin nA // i ∉ K}))]
            exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
          have hsign_sq : ((-1 : ℂ) ^ sgn i₀ K) * ((-1 : ℂ) ^ sgn i₀ K) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hmul_c : (-1 : ℂ) ^ sgn i₀ K * a i₀ *
              (∑ i : {i : Fin nA // i ∉ I.1}, coeff i * w (I' i).1 J) =
              -(∑ i : {i : Fin nA // i ∉ I.1}, (-1 : ℂ) ^ sgn i.1 K * a i.1 * w (I' i).1 J) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (-1 : ℂ) ^ sgn i₀ K * a i₀ * (-(a i.1 / a i₀) * (-1 : ℂ) ^ (sgn i.1 K + sgn i₀ K)) =
                -((-1 : ℂ) ^ sgn i₀ K * (-1 : ℂ) ^ sgn i₀ K) * (-1 : ℂ) ^ sgn i.1 K * a i.1 := by
              rw [pow_add]; field_simp [hi₀]
            dsimp only [coeff]
            rw [← mul_assoc _ _ (w (I' i).1 J), h1, hsign_sq]
            ring
          have hnz : (-1 : ℂ) ^ sgn i₀ K * a i₀ ≠ 0 := mul_ne_zero (by simp) hi₀
          apply mul_left_cancel₀ hnz
          rw [hmul_c, ← hrest]
          exact eq_neg_of_add_eq_zero_left hz
        rw [hw_lin, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hvec_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨I' i, rfl⟩)
    · exact Submodule.subset_span ⟨⟨I, hmem⟩, rfl⟩
  have hcol_sub : Submodule.span ℂ (Set.range (koszulFlat p (rankOne a b c)).col) ≤
      Submodule.span ℂ (Set.range gvec) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨I, b₀⟩, rfl⟩
    have hsm : (koszulFlat p (rankOne a b c)).col (I, b₀) =
        b b₀ • (fun q : SubFin nA (p + 1) × Fin nC => w I q.1 * c q.2) := by
      ext ⟨J, c₀⟩
      simp only [Matrix.col_apply, koszulFlat, rankOne, Pi.smul_apply, smul_eq_mul, w, wS,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsm]
    exact Submodule.smul_mem _ _ (hw_span I)
  have hcard_gen : Fintype.card Gen = Nat.choose (nA - 1) p := by
    let e : Gen ≃ Finset.powersetCard p (univ.erase i₀) :=
      { toFun := fun I => ⟨I.1.1, mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _, I.2⟩, I.1.2⟩⟩
        invFun := fun S => ⟨⟨S.1, (mem_powersetCard.mp S.2).2⟩, (subset_erase.mp (mem_powersetCard.mp S.2).1).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ i₀),
      card_univ, Fintype.card_fin]
  calc (koszulFlat p (rankOne a b c)).rank
      = Module.finrank ℂ (Submodule.span ℂ (Set.range (koszulFlat p (rankOne a b c)).col)) :=
        Matrix.rank_eq_finrank_span_cols _
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range gvec)) := Submodule.finrank_mono hcol_sub
    _ ≤ (Set.range gvec).toFinset.card := finrank_span_le_card (Set.range gvec)
    _ ≤ Fintype.card Gen := by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    _ = Nat.choose (nA - 1) p := hcard_gen

/-- Subadditivity + lower semicontinuity of `rank` gives `rank 𝒦_p(T) ≤ r * C(nA - 1, p)` on `σ_r`. -/
theorem koszul_borderRank_bound {nA nB nC p r : ℕ} (hnA : 1 ≤ nA) (hp : p < nA)
    {T : Tensor3 nA nB nC} (hT : borderRankLe r T) :
    (koszulFlat p T).rank ≤ r * Nat.choose (nA - 1) p := by
  classical
  have hsum_rk : ∀ {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (s : Finset ι) (f : ι → Matrix m n ℂ) (B : ℕ),
      (∀ i ∈ s, (f i).rank ≤ B) → (∑ i ∈ s, f i).rank ≤ s.card * B := by
    intro m n ι _ _ _ _ s f B hB
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, add_mul, one_mul]
      have h1 := rank_add_le_add (f x) (∑ i ∈ s, f i)
      have h2 := hB x (mem_insert_self x s)
      have h3 := ih fun i hi => hB i (mem_insert_of_mem hi)
      omega
  rcases hT with ⟨seq, hr, htend⟩
  have hcont : Continuous (koszulFlat p : Tensor3 nA nB nC → _) :=
    continuous_pi fun ⟨J, c₀⟩ => continuous_pi fun ⟨I, b₀⟩ =>
      continuous_finset_sum _ fun a _ => by
        split_ifs
        · exact continuous_const.mul ((continuous_apply c₀).comp ((continuous_apply b₀).comp (continuous_apply a)))
        · exact continuous_const
  have hmem : ∀ m, koszulFlat p (seq m) ∈ {M | M.rank ≤ r * Nat.choose (nA - 1) p} := by
    intro m
    rcases hr m with ⟨a, b, c, hseq⟩
    rw [Set.mem_setOf_eq, hseq, koszulFlat_linear_sum]
    simpa using hsum_rk univ (fun t => koszulFlat p (rankOne (a t) (b t) (c t)))
      (Nat.choose (nA - 1) p) fun t _ => koszul_rankOne_le hnA p hp (a t) (b t) (c t)
  exact (isClosed_rank_le (r * Nat.choose (nA - 1) p)).mem_of_tendsto
    ((hcont.tendsto T).comp htend) (Eventually.of_forall hmem)

/-- Shared-`A` direct sum `T₁ ⊕ T₂ ∈ ℂ^q ⊗ ℂ^{n₁+n₂} ⊗ ℂ^{n₁+n₂}` acts block-diagonally under `𝒦_p`. -/
def sharedADirectSum {q n₁ n₂ : ℕ} (T₁ : Tensor3 q n₁ n₁) (T₂ : Tensor3 q n₂ n₂) :
    Tensor3 q (n₁ + n₂) (n₁ + n₂) :=
  fun i j k =>
    if hj : j.1 < n₁ then
      if hk : k.1 < n₁ then T₁ i ⟨j.1, hj⟩ ⟨k.1, hk⟩ else 0
    else
      if hk : k.1 < n₁ then 0 else T₂ i ⟨j.1 - n₁, by omega⟩ ⟨k.1 - n₁, by omega⟩

/-- If `𝒦_p(T₁)` and `𝒦_p(T₂)` have nonzero determinant (are full rank), so does `𝒦_p(T₁ ⊕ T₂)`. -/
lemma koszul_sharedADirectSum_rank {q p n₁ n₂ : ℕ}
    (T₁ : Tensor3 q n₁ n₁) (T₂ : Tensor3 q n₂ n₂) :
    (koszulFlat p T₁).rank + (koszulFlat p T₂).rank ≤
      (koszulFlat p (sharedADirectSum T₁ T₂)).rank := by
  classical
  let e1 : SubFin q (p + 1) × Fin n₁ ⊕ SubFin q (p + 1) × Fin n₂ ≃ SubFin q (p + 1) × Fin (n₁ + n₂) :=
    (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongrRight fun _ => finSumFinEquiv)
  let e2 : SubFin q p × Fin n₁ ⊕ SubFin q p × Fin n₂ ≃ SubFin q p × Fin (n₁ + n₂) :=
    (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongrRight fun _ => finSumFinEquiv)
  let M := (koszulFlat p (sharedADirectSum T₁ T₂)).submatrix e1 e2
  have hM : M = Matrix.fromBlocks (koszulFlat p T₁) 0 0 (koszulFlat p T₂) := by
    ext (⟨J, c⟩ | ⟨J, c⟩) (⟨I, b⟩ | ⟨I, b⟩) <;>
      simp [M, e1, e2, koszulFlat, sharedADirectSum, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, b.2, c.2]
  let Z12 : Matrix (SubFin q (p + 1) × Fin n₁) (SubFin q p × Fin n₂) ℂ := 0
  let Z21 : Matrix (SubFin q (p + 1) × Fin n₂) (SubFin q p × Fin n₁) ℂ := 0
  let Z11 : Matrix (SubFin q (p + 1) × Fin n₁) (SubFin q p × Fin n₁) ℂ := 0
  let Z22 : Matrix (SubFin q (p + 1) × Fin n₂) (SubFin q p × Fin n₂) ℂ := 0
  have hrk : (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)).rank =
      (koszulFlat p T₁).rank + (koszulFlat p T₂).rank := by
    obtain ⟨f₁, g₁, hd₁⟩ := exists_invertible_submatrix_of_rank (koszulFlat p T₁)
    obtain ⟨f₂, g₂, hd₂⟩ := exists_invertible_submatrix_of_rank (koszulFlat p T₂)
    have hge : (koszulFlat p T₁).rank + (koszulFlat p T₂).rank ≤
        (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)).rank := by
      let f := Function.Embedding.sumMap f₁ f₂
      let g := Function.Embedding.sumMap g₁ g₂
      have hsub : (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)).submatrix f g =
          Matrix.fromBlocks ((koszulFlat p T₁).submatrix f₁ g₁) 0 0 ((koszulFlat p T₂).submatrix f₂ g₂) := by
        ext (i | i) (j | j) <;> rfl
      have hdet : ((Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)).submatrix f g).det ≠ 0 := by
        rw [hsub, Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero hd₁ hd₂
      have hr := rank_submatrix_le_any (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)) f g
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hr
      exact hr
    have hle : (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂)).rank ≤
        (koszulFlat p T₁).rank + (koszulFlat p T₂).rank := by
      have hsp : Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂) =
          Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 Z22 +
          Matrix.fromBlocks Z11 Z12 Z21 (koszulFlat p T₂) := by
        ext (i | i) (j | j) <;> simp [Z11, Z12, Z21, Z22]
      rw [hsp]
      have ha := rank_add_le_add
        (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 Z22)
        (Matrix.fromBlocks Z11 Z12 Z21 (koszulFlat p T₂))
      have h1 : (Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 Z22).rank ≤ (koszulFlat p T₁).rank := by
        let iR : Matrix (SubFin q (p + 1) × Fin n₁ ⊕ SubFin q (p + 1) × Fin n₂) (SubFin q (p + 1) × Fin n₁) ℂ :=
          fun i j => match i with | .inl x => if x = j then 1 else 0 | .inr _ => 0
        let iC : Matrix (SubFin q p × Fin n₁) (SubFin q p × Fin n₁ ⊕ SubFin q p × Fin n₂) ℂ :=
          fun i j => match j with | .inl x => if i = x then 1 else 0 | .inr _ => 0
        have : Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 Z22 = iR * koszulFlat p T₁ * iC := by
          ext (i | i) (j | j) <;> simp [Z12, Z21, Z22, iR, iC, Matrix.mul_apply]
        rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      have h2 : (Matrix.fromBlocks Z11 Z12 Z21 (koszulFlat p T₂)).rank ≤ (koszulFlat p T₂).rank := by
        let iR : Matrix (SubFin q (p + 1) × Fin n₁ ⊕ SubFin q (p + 1) × Fin n₂) (SubFin q (p + 1) × Fin n₂) ℂ :=
          fun i j => match i with | .inr x => if x = j then 1 else 0 | .inl _ => 0
        let iC : Matrix (SubFin q p × Fin n₂) (SubFin q p × Fin n₁ ⊕ SubFin q p × Fin n₂) ℂ :=
          fun i j => match j with | .inr x => if i = x then 1 else 0 | .inl _ => 0
        have : Matrix.fromBlocks Z11 Z12 Z21 (koszulFlat p T₂) = iR * koszulFlat p T₂ * iC := by
          ext (i | i) (j | j) <;> simp [Z11, Z12, Z21, iR, iC, Matrix.mul_apply]
        rw [this]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      omega
    omega
  rw [← hrk, show Matrix.fromBlocks (koszulFlat p T₁) Z12 Z21 (koszulFlat p T₂) = M from hM.symm]
  exact rank_submatrix_le_any _ e1 e2

/-! ## Section 3: Lemma 2.2 (Border substitution via Stiefel compactness) -/

/-- The set of `A`-concise tensors is open in `Tensor3 nA nB nC`. -/
lemma isOpen_isAConcise (nA nB nC : ℕ) : IsOpen {T : Tensor3 nA nB nC | isAConcise T} := by
  rw [← isClosed_compl_iff]
  let S : Set (Fin nA → ℂ) := {φ | ∀ i, ‖φ i‖ ≤ 1} ∩ {φ | ∃ i, ‖φ i‖ = 1}
  have hS_comp : IsCompact S := by
    have hbox : IsCompact {φ : Fin nA → ℂ | ∀ i, ‖φ i‖ ≤ 1} := by
      have : {φ : Fin nA → ℂ | ∀ i, ‖φ i‖ ≤ 1} = Set.univ.pi fun _ => Metric.closedBall 0 1 := by
        ext φ; simp [Metric.mem_closedBall]
      rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    have hcl : IsClosed {φ : Fin nA → ℂ | ∃ i, ‖φ i‖ = 1} := by
      have : {φ : Fin nA → ℂ | ∃ i, ‖φ i‖ = 1} = ⋃ i : Fin nA, {φ | ‖φ i‖ = 1} := by ext φ; simp
      rw [this]; exact isClosed_iUnion_of_finite fun i =>
        isClosed_eq (continuous_norm.comp (continuous_apply i)) continuous_const
    exact hbox.inter_right hcl
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  let F : Set (Tensor3 nA nB nC × S) :=
    {p | ∀ j k, ∑ i : Fin nA, p.2.1 i * p.1 i j k = 0}
  have hF_cl : IsClosed F := by
    change IsClosed {p : Tensor3 nA nB nC × S | ∀ j k, ∑ i : Fin nA, p.2.1 i * p.1 i j k = 0}
    rw [show {p : Tensor3 nA nB nC × S | ∀ j k, ∑ i : Fin nA, p.2.1 i * p.1 i j k = 0} =
        ⋂ j : Fin nB, ⋂ k : Fin nC, {p : Tensor3 nA nB nC × S | ∑ i : Fin nA, p.2.1 i * p.1 i j k = 0} from
      by ext p; simp]
    refine isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_eq (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).mul
          ((continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))))
        continuous_const
  have hproj : {T : Tensor3 nA nB nC | isAConcise T}ᶜ = Prod.fst '' F := by
    ext T
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, isAConcise, not_forall, Set.mem_image, F,
      Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨φ, hφ0, hφne⟩
      have hne : (univ : Finset (Fin nA)).Nonempty := by
        obtain ⟨i, _⟩ := Function.ne_iff.mp hφne; exact ⟨i, mem_univ i⟩
      obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image univ (fun i => ‖φ i‖) hne
      have hi₀pos : 0 < ‖φ i₀‖ := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hφne
        exact lt_of_lt_of_le (norm_pos_iff.mpr hi) (hi₀max i (mem_univ i))
      let ψ : Fin nA → ℂ := fun i => φ i / φ i₀
      have hψ_mem : ψ ∈ S := ⟨fun i => by simp only [ψ, norm_div]; exact (div_le_one hi₀pos).mpr (hi₀max i (mem_univ i)),
        i₀, by simp only [ψ, norm_div, div_self hi₀pos.ne']⟩
      refine ⟨T, ψ, hψ_mem, fun j k => ?_, rfl⟩
      simp only [ψ, div_mul_eq_mul_div, ← Finset.sum_div, hφ0 j k, zero_div]
    · rintro ⟨_, φ, hφ_mem, hT0, rfl⟩
      refine ⟨φ, hT0, fun hz => ?_⟩
      obtain ⟨i₀, hi₀⟩ := hφ_mem.2
      simp [hz] at hi₀
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hF_cl

/-- Lemma 2.2 (Border substitution): if `T ∈ ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC}` is `A`-concise
with `R̲(T) ≤ r`, then for every `q' ≤ nA` there exist `q'` row-orthonormal (hence
linearly independent) covectors `Φ : Fin q' → Fin nA → ℂ` with `nA - q' ≤ r` and
`R̲(T|_Φ) ≤ r - (nA - q')`. -/
theorem lemma_border_substitution {nA nB nC q' r : ℕ} (hq' : q' ≤ nA)
    {T : Tensor3 nA nB nC} (hconc : isAConcise T) (hT : borderRankLe r T) :
    nA - q' ≤ r ∧
    ∃ Φ : Fin q' → Fin nA → ℂ,
      (∀ ℓ₁ ℓ₂, ∑ i : Fin nA, Φ ℓ₁ i * star (Φ ℓ₂ i) = if ℓ₁ = ℓ₂ then 1 else 0) ∧
      LinearIndependent ℂ Φ ∧
      borderRankLe (r - (nA - q')) (restrictA Φ T) := by
  classical
  rcases hT with ⟨seq, hr_seq, htend⟩
  have hev : ∀ᶠ m in atTop, isAConcise (seq m) :=
    (isOpen_isAConcise nA nB nC).mem_nhds hconc |> htend.eventually
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  -- Helper: from any `A`-concise tensor `S` with `tensorRankLe r S`, find row-orthonormal `Φ`.
  have hstep : ∀ S : Tensor3 nA nB nC, isAConcise S → tensorRankLe r S →
      nA ≤ r ∧ ∃ Φ : Fin q' → Fin nA → ℂ,
        (∀ ℓ₁ ℓ₂, ∑ i : Fin nA, Φ ℓ₁ i * star (Φ ℓ₂ i) = if ℓ₁ = ℓ₂ then 1 else 0) ∧
        tensorRankLe (r - (nA - q')) (restrictA Φ S) := by
    intro S hS_c ⟨a, b, c, hS⟩
    have hspan : Submodule.span ℂ (Set.range a) = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℂ (Submodule.span ℂ (Set.range a)) < nA := by
        simpa using Submodule.finrank_lt hne
      -- Take orthogonal complement in `EuclideanSpace ℂ (Fin nA)`.
      let eLp := (WithLp.linearEquiv 2 ℂ (Fin nA → ℂ)).symm
      let V : Submodule ℂ (EuclideanSpace ℂ (Fin nA)) :=
        (Submodule.span ℂ (Set.range a)).map (eLp : _ →ₗ[ℂ] _)
      have hV_ne : Vᗮ ≠ ⊥ := by
        intro hbot
        have htop : V = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
        have hfr : Module.finrank ℂ V = nA := by rw [htop, finrank_top, finrank_euclideanSpace_fin]
        have hfr' : Module.finrank ℂ V = Module.finrank ℂ (Submodule.span ℂ (Set.range a)) :=
          LinearEquiv.finrank_map_eq eLp _
        omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
      let φ : Fin nA → ℂ := fun i => star (v.ofLp i)
      have hφ0 : ∀ t : Fin r, ∑ i : Fin nA, φ i * a t i = 0 := by
        intro t
        have hin := (Submodule.mem_orthogonal V v).mp hv_mem (eLp (a t))
          (Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩))
        have hst := congrArg star hin
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum, star_mul',
          star_zero] at hst
        simpa [φ, eLp, mul_comm] using hst
      have hφ_zero : φ = 0 := hS_c φ fun j k => by
        simp only [hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun t _ => ?_
        have : ∑ i : Fin nA, φ i * (a t i * b t j * c t k) = (∑ i, φ i * a t i) * (b t j * c t k) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hφ0 t, zero_mul]
      exact hv_ne (by ext i; simpa [φ] using congrFun hφ_zero i)
    obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent ℂ (Set.range a)
    have hs_fin : s.Finite := (Set.toFinite _).subset hs_sub
    let emb0 : hs_fin.toFinset → s := fun x => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩
    have hemb0_inj : Function.Injective emb0 := fun _ _ h => Subtype.ext (congrArg (fun z : s => z.1) h)
    have h1 := finrank_span_eq_card (hs_li.comp emb0 hemb0_inj)
    have hrange0 : Set.range ((fun x : s => (x : Fin nA → ℂ)) ∘ emb0) = s := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact hs_fin.mem_toFinset.mp y.2
      · intro hx; exact ⟨⟨x, hs_fin.mem_toFinset.mpr hx⟩, rfl⟩
    rw [hrange0, hs_sp, hspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    let eS : Fin nA ≃ hs_fin.toFinset := (Fintype.equivFinOfCardEq h1.symm).symm
    choose idx hidx using fun x : hs_fin.toFinset => hs_sub (hs_fin.mem_toFinset.mp x.2)
    have hidx_inj : Function.Injective (fun u : Fin nA => idx (eS u)) := by
      intro u₁ u₂ h
      exact eS.injective (Subtype.ext ((hidx (eS u₁)).symm.trans ((congrArg a h).trans (hidx (eS u₂)))))
    have hnr : nA ≤ r := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hidx_inj
    -- Let `kill` be the first `nA - q'` indices of `idx ∘ eS`.
    let vecU : Fin (nA - q') → EuclideanSpace ℂ (Fin nA) := fun u =>
      (WithLp.equiv 2 (Fin nA → ℂ)).symm (a (idx (eS ⟨u.1, by omega⟩)))
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin nA)) :=
      Submodule.span ℂ (Set.range vecU)
    have hU_le : Module.finrank ℂ U ≤ nA - q' := by
      refine (finrank_span_le_card (Set.range vecU)).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hU_orth : q' ≤ Module.finrank ℂ Uᗮ := by
      have := U.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at this
      omega
    let onb := stdOrthonormalBasis ℂ Uᗮ
    let Φ : Fin q' → Fin nA → ℂ := fun ℓ i => star ((onb ⟨ℓ.1, by omega⟩ : EuclideanSpace ℂ (Fin nA)).ofLp i)
    refine ⟨hnr, Φ, ?_, ?_⟩
    · intro ℓ₁ ℓ₂
      have ho' := orthonormal_iff_ite.mp onb.orthonormal ⟨ℓ₁.1, by omega⟩ ⟨ℓ₂.1, by omega⟩
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at ho'
      have h_el (x y : ℂ) : star x * star (star y) = y * star x := by rw [star_star, mul_comm]
      have hterm : (∑ i : Fin nA, Φ ℓ₁ i * star (Φ ℓ₂ i)) =
          ∑ i : Fin nA, (onb ⟨ℓ₂.1, by omega⟩ : EuclideanSpace ℂ (Fin nA)).ofLp i *
            star ((onb ⟨ℓ₁.1, by omega⟩ : EuclideanSpace ℂ (Fin nA)).ofLp i) :=
        Finset.sum_congr rfl fun i _ => h_el _ _
      have hite : (if (⟨ℓ₁.1, by omega⟩ : Fin (Module.finrank ℂ Uᗮ)) = ⟨ℓ₂.1, by omega⟩ then (1 : ℂ) else 0) =
          if ℓ₁ = ℓ₂ then 1 else 0 := by
        by_cases h12 : ℓ₁ = ℓ₂
        · subst h12; rw [if_pos rfl, if_pos rfl]
        · have hne : (⟨ℓ₁.1, by omega⟩ : Fin (Module.finrank ℂ Uᗮ)) ≠ ⟨ℓ₂.1, by omega⟩ := fun h =>
            h12 (Fin.ext (congrArg (fun z : Fin (Module.finrank ℂ Uᗮ) => z.1) h))
          rw [if_neg hne, if_neg h12]
      exact hterm.trans (ho'.trans hite)
    · let killed : Finset (Fin r) := univ.image fun u : Fin (nA - q') => idx (eS ⟨u.1, by omega⟩)
      have hkill_card : killed.card = nA - q' := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_fin _
        · intro u₁ u₂ h; exact Fin.ext (by
            have := congrArg Fin.val (hidx_inj (show idx (eS ⟨u₁.1, by omega⟩) = idx (eS ⟨u₂.1, by omega⟩) from h))
            exact this)
      let surv := univ \ killed
      have hsurv_card : surv.card = r - (nA - q') := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hkill_card]
      let eSurv : Fin (r - (nA - q')) ≃ surv :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hsurv_card)).symm
      refine ⟨fun u ℓ => ∑ i, Φ ℓ i * a (eSurv u).1 i, fun u => b (eSurv u).1, fun u => c (eSurv u).1, ?_⟩
      funext ℓ j k
      simp only [restrictA, hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin r, ∑ i, Φ ℓ i * (a t i * b t j * c t k) =
          (∑ i, Φ ℓ i * a t i) * b t j * c t k := by
        intro t; simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm]
      rw [← Finset.sum_sdiff (subset_univ killed),
        show ∑ t ∈ killed, (∑ i, Φ ℓ i * a t i) * b t j * c t k = 0 from
          Finset.sum_eq_zero fun t ht => by
            rcases mem_image.mp ht with ⟨u, _, rfl⟩
            have horth' := congrArg star ((onb ⟨ℓ.1, by omega⟩).2 _ (Submodule.subset_span ⟨u, rfl⟩))
            have h_el (x y : ℂ) : star x * y = star (x * star y) := by rw [star_mul', star_star]
            have : ∑ i, Φ ℓ i * a (idx (eS ⟨u.1, by omega⟩)) i = 0 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum, star_zero] at horth'
              refine (Finset.sum_congr rfl fun i _ => ?_).trans horth'
              exact h_el ((onb ⟨ℓ.1, by omega⟩ : EuclideanSpace ℂ (Fin nA)).ofLp i)
                (a (idx (eS ⟨u.1, by omega⟩)) i)
            simp [this],
        add_zero]
      rw [← Finset.sum_coe_sort surv]
      exact (Fintype.sum_equiv eSurv _ _ fun _ => rfl).symm
  choose hnr Φseq hΦ_orth hΦ_rk using fun m : ℕ => hstep (seq (m + N₀)) (hN₀ _ (by omega)) (hr_seq _)
  let Stiefel : Set (Fin q' → Fin nA → ℂ) :=
    {Φ | ∀ ℓ₁ ℓ₂, ∑ i : Fin nA, Φ ℓ₁ i * star (Φ ℓ₂ i) = if ℓ₁ = ℓ₂ then 1 else 0}
  have hSt_comp : IsCompact Stiefel := by
    have hsub : Stiefel ⊆ Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1 := by
      intro Φ hΦ ℓ _ i _
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hdiag := congrArg Complex.re (hΦ ℓ ℓ)
      rw [if_pos rfl, Complex.one_re, Complex.re_sum] at hdiag
      have hnorm : ∀ x : Fin nA, (Φ ℓ x * star (Φ ℓ x)).re = ‖Φ ℓ x‖ ^ 2 := fun x => by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hdiag' : (∑ i' : Fin nA, ‖Φ ℓ i'‖ ^ 2) = 1 :=
        (Finset.sum_congr rfl fun i' _ => (hnorm i').symm).trans hdiag
      have hle : ‖Φ ℓ i‖ ^ 2 ≤ ∑ i' : Fin nA, ‖Φ ℓ i'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ‖Φ ℓ i'‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith [norm_nonneg (Φ ℓ i)]
    have hcl : IsClosed Stiefel := by
      have : Stiefel = ⋂ ℓ₁ : Fin q', ⋂ ℓ₂ : Fin q',
          {Φ | ∑ i : Fin nA, Φ ℓ₁ i * star (Φ ℓ₂ i) = if ℓ₁ = ℓ₂ then 1 else 0} := by ext Φ; simp [Stiefel]
      rw [this]
      refine isClosed_iInter fun ℓ₁ => isClosed_iInter fun ℓ₂ =>
        isClosed_eq (continuous_finset_sum _ fun i _ =>
          ((continuous_apply i).comp (continuous_apply ℓ₁)).mul
            (continuous_star.comp ((continuous_apply i).comp (continuous_apply ℓ₂))))
          continuous_const
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  obtain ⟨Φ, hΦ_mem, σ, hσ_mono, hσ_tend⟩ := hSt_comp.tendsto_subseq hΦ_orth
  have hΦ_li : LinearIndependent ℂ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ℓ₀
    have h0 := congrArg (fun v : Fin nA → ℂ => ∑ i, v i * star (Φ ℓ₀ i)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    have hterm : ∀ ℓ, ∑ i, c ℓ * Φ ℓ i * star (Φ ℓ₀ i) = c ℓ * (if ℓ = ℓ₀ then 1 else 0) := by
      intro ℓ; rw [← hΦ_mem ℓ ℓ₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm] at h0
    simpa using h0
  have hseq_sub : Tendsto (fun m => seq (σ m + N₀)) atTop (nhds T) :=
    htend.comp ((tendsto_add_atTop_nat N₀).comp hσ_mono.tendsto_atTop)
  have hres_tend : Tendsto (fun m => restrictA (Φseq (σ m)) (seq (σ m + N₀))) atTop (nhds (restrictA Φ T)) := by
    rw [tendsto_pi_nhds]; intro ℓ
    rw [tendsto_pi_nhds]; intro j
    rw [tendsto_pi_nhds]; intro k
    refine tendsto_finset_sum _ fun i _ => ?_
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hσ_tend ℓ) i)).mul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hseq_sub i) j) k)
  exact ⟨by have := hnr 0; omega, Φ, hΦ_mem, hΦ_li,
    ⟨fun m => restrictA (Φseq (σ m)) (seq (σ m + N₀)), fun m => hΦ_rk (σ m), hres_tend⟩⟩

/-! ## Section 4: Proposition 1.2 (Explicit rectangular tensors beyond `Π(q, n, n)`) -/

/-- Monic polynomial extraction (Lovitz Lemma 3.4): any subspace of `Fin d → ℂ` of
dimension `≥ s` contains `s` vectors with strictly distinct top nonzero indices
(representing `s` monic polynomials of distinct degrees `< d`). -/
lemma exists_distinct_degree_monic {d : ℕ} :
    ∀ {s : ℕ} (U : Submodule ℂ (Fin d → ℂ)), s ≤ Module.finrank ℂ U →
    ∃ (deg : Fin s ↪ Fin d) (v : Fin s → Fin d → ℂ),
      (∀ ℓ, v ℓ ∈ U) ∧
      (∀ ℓ, v ℓ (deg ℓ) = 1) ∧
      (∀ ℓ (α : Fin d), deg ℓ < α → v ℓ α = 0) := by
  classical
  intro s
  induction s with
  | zero => intro _ _; exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ s ih =>
    intro U hU
    have hU_ne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hU; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    -- Pick a vector `u ∈ U` maximizing its top nonzero coordinate.
    have htop : ∃ x : Fin d → ℂ, x ∈ U ∧ ∃ k : Fin d, x k ≠ 0 ∧ ∀ α, k < α → x α = 0 := by
      have hne : (univ.filter fun α : Fin d => u α ≠ 0).Nonempty := by
        obtain ⟨α, hα⟩ := Function.ne_iff.mp hu_ne
        change u α ≠ 0 at hα
        exact ⟨α, mem_filter.mpr ⟨mem_univ _, hα⟩⟩
      obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image _ id hne
      exact ⟨u, hu_mem, k, (mem_filter.mp hk_mem).2, fun α hα => by
        by_contra hne'; exact not_le_of_gt hα (hk_max α (mem_filter.mpr ⟨mem_univ _, hne'⟩))⟩
    obtain ⟨k₀, hk₀_ex, hk₀_max⟩ := Finset.exists_max_image
      (univ.filter fun k : Fin d => ∃ x ∈ U, x k ≠ 0 ∧ ∀ α, k < α → x α = 0) id
      (by rcases htop with ⟨x, hx, k, hk1, hk2⟩; exact ⟨k, mem_filter.mpr ⟨mem_univ _, x, hx, hk1, hk2⟩⟩)
    obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_hi⟩ := (mem_filter.mp hk₀_ex).2
    let v₀ : Fin d → ℂ := (x₀ k₀)⁻¹ • x₀
    have hv₀_mem : v₀ ∈ U := U.smul_mem _ hx₀_mem
    have hv₀_one : v₀ k₀ = 1 := by simp [v₀, inv_mul_cancel₀ hx₀_ne]
    have hv₀_hi : ∀ α, k₀ < α → v₀ α = 0 := fun α hα => by simp [v₀, hx₀_hi α hα]
    -- Restrict to the kernel `U' = {x ∈ U | x k₀ = 0}`, which has dimension `≥ s`.
    let ev : U →ₗ[ℂ] ℂ :=
      { toFun := fun x => x.1 k₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let U' : Submodule ℂ (Fin d → ℂ) := (LinearMap.ker ev).map U.subtype
    have hU'_fr : s ≤ Module.finrank ℂ U' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      have h2 : Module.finrank ℂ (LinearMap.range ev) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range ev)
      have h3 : Module.finrank ℂ U' = Module.finrank ℂ (LinearMap.ker ev) :=
        Submodule.finrank_map_subtype_eq U (LinearMap.ker ev)
      omega
    obtain ⟨deg', v', hv'_mem, hv'_one, hv'_hi⟩ := ih U' hU'_fr
    have hdeg_ne : ∀ ℓ : Fin s, deg' ℓ ≠ k₀ := by
      intro ℓ heq
      obtain ⟨⟨y, hyU⟩, hyker, hyv⟩ := hv'_mem ℓ
      have h0 : v' ℓ k₀ = 0 := by rw [← hyv]; exact hyker
      have h1 := hv'_one ℓ
      rw [heq, h0] at h1
      exact zero_ne_one h1
    have hcons_inj : Function.Injective (Fin.cons k₀ deg' : Fin (s + 1) → Fin d) := by
      intro a b h
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h (Ne.symm (hdeg_ne j))
      | succ i =>
        induction b using Fin.cases with
        | zero => exact absurd h (hdeg_ne i)
        | succ j => exact congrArg Fin.succ (deg'.injective h)
    refine ⟨⟨Fin.cons k₀ deg', hcons_inj⟩, Fin.cons v₀ v', ?_, ?_, ?_⟩
    · intro ℓ; refine Fin.cases hv₀_mem (fun j => ?_) ℓ
      obtain ⟨⟨y, hyU⟩, _, hyv⟩ := hv'_mem j
      rw [Fin.cons_succ, ← hyv]; exact hyU
    · intro ℓ; exact Fin.cases hv₀_one hv'_one ℓ
    · intro ℓ; exact Fin.cases hv₀_hi hv'_hi ℓ

/-- Lovitz's rectangular tensor `T_{e, m_A, m_B}` of equation (4.1), indexed by
`Fin mA × Fin (e^2)`, `Fin (mB * e) × Fin e`, and `Fin (mB * e) × Fin e`. -/
def rectExpTensor (e mA mB : ℕ) :
    Tensor3 (mA * e ^ 2) ((mB * e) * e) ((mB * e) * e) :=
  fun i' j' k' =>
    let p := finProdFinEquiv.symm i'
    let q := finProdFinEquiv.symm j'
    let r := finProdFinEquiv.symm k'
    if r.1.1 = p.1.1 + q.1.1 then (2 : ℂ) ^ (p.2.1 * (q.1.1 + q.2.1 + r.2.1)) else 0

/-- Lovitz's polynomial tensor `Q_f(t)` and square matrix `M_f(t) = 𝒦_{e-1}(Q_f(t))`
(Lovitz Definition 3.2), where `f : Fin s → Fin (e^2) → ℂ` lists polynomial coefficients. -/
noncomputable def lovitzMf (e s : ℕ) (f : Fin s → Fin (e ^ 2) → ℂ) (t : ℂ) :
    Matrix (SubFin s e × Fin e) (SubFin s (e - 1) × Fin e) ℂ :=
  let Q : Tensor3 s e e := fun ℓ u v =>
    ∑ α : Fin (e ^ 2), f ℓ α * ((2 : ℂ) ^ (u.1 + v.1) * t) ^ α.1
  if he : 1 ≤ e then
    Matrix.submatrix (koszulFlat (e - 1) Q)
      (fun x => (⟨x.1.1, by rw [x.1.2]; omega⟩, x.2)) id
  else 0

/-- `T_{e, m_A, m_B}` is `A`-concise whenever `e ≥ 2`, `1 ≤ mA ≤ mB`, and `e^2 ≤ mB`. -/
lemma rectExpTensor_concise {e mA mB : ℕ} (he : 2 ≤ e) (hmA : mA ≤ mB) (hmB : e ^ 2 ≤ mB) :
    isAConcise (rectExpTensor e mA mB) := by
  intro φ hφ
  have hrange : ∀ (i : Fin mA) (j : Fin (e ^ 2)), i.1 + j.1 < mB * e := by
    intro i j
    have : mA + e ^ 2 ≤ mB * e := by nlinarith
    omega
  funext i'
  have he_pos : 0 < e := by omega
  set i := (finProdFinEquiv.symm i').1
  set α₀ := (finProdFinEquiv.symm i').2
  -- Show `ψ α := φ (finProdFinEquiv (i, α))` lies in the kernel of the Vandermonde matrix `[2^{j α}]`.
  let v : Fin (e ^ 2) → ℂ := fun j => (2 : ℂ) ^ j.1
  have hV_det : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro j₁ j₂ heq
    have hnorm : ∀ a : ℕ, ‖(2 : ℂ) ^ a‖ = (2 : ℝ) ^ a := fun a => by simp
    have := congrArg norm heq
    simp only [v, hnorm] at this
    exact Fin.ext (by exact_mod_cast (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective this)
  have hmul : (Matrix.vandermonde v).mulVec (fun α => φ (finProdFinEquiv (i, α))) = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, v]
    have h0 := hφ (finProdFinEquiv (⟨j.1, by have := hrange i j; omega⟩, ⟨0, he_pos⟩))
                  (finProdFinEquiv (⟨i.1 + j.1, hrange i j⟩, ⟨0, he_pos⟩))
    rw [← Equiv.sum_comp finProdFinEquiv] at h0
    rw [Fintype.sum_prod_type] at h0
    simp only [rectExpTensor, Equiv.symm_apply_apply, add_zero] at h0
    rw [Finset.sum_eq_single i] at h0
    · have h0' : (∑ α : Fin (e ^ 2), ((2 : ℂ) ^ j.1) ^ α.1 * φ (finProdFinEquiv (i, α))) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with heq
        · rw [← pow_mul, mul_comm j.1 α.1, mul_comm]
        · exact absurd rfl heq
      exact h0'
    · intro i₁ _ hne
      refine Finset.sum_eq_zero fun α _ => ?_
      have hne_idx : i.1 + j.1 ≠ i₁.1 + j.1 := fun h => hne (Fin.ext (by omega))
      rw [if_neg hne_idx, mul_zero]
    · intro h; exact absurd (mem_univ i) h
  have hψ0 := Matrix.eq_zero_of_mulVec_eq_zero hV_det hmul
  have hzero : (fun α => φ (finProdFinEquiv (i, α))) α₀ = 0 := congrFun hψ0 α₀
  exact (Equiv.apply_symm_apply finProdFinEquiv i') ▸ hzero

/-- Proposition 1.2: explicit rectangular tensor `T_{q,n} ∈ ℂ^q ⊗ ℂ^n ⊗ ℂ^n` satisfying
`R̲(T_{q,n}) > 2n + q - (9/2) n^{3/4} - 6 q n^{-1/4} ≥ 2n + q - (21/2) n^{3/4}`,
taking Lovitz's Lemma 3.3 (`arXiv:2610.08504v1`) as an explicit hypothesis `hLovitz33`. -/
theorem prop12_explicit_rectangular {n q e r : ℕ}
    (hn : 16 ≤ n) (he4 : e ^ 4 ≤ n) (hnlt : n < (e + 1) ^ 4)
    (hq_lo : e ^ 2 ≤ q) (hq_hi : q ≤ n)
    (hLovitz33 : ∀ (f : Fin (2 * e - 1) → Fin (e ^ 2) → ℂ) (deg : Fin (2 * e - 1) ↪ Fin (e ^ 2)),
      (∀ ℓ, f ℓ (deg ℓ) = 1) → (∀ ℓ α, deg ℓ < α → f ℓ α = 0) →
      ∀ (L : ℕ) (pts : Fin L ↪ ℂ),
        ∑ j : Fin L, (e * Nat.choose (2 * e - 1) (e - 1) - (lovitzMf e (2 * e - 1) f (pts j)).rank) ≤
          e * Nat.choose (2 * e - 1) (e - 1) * (e ^ 2 - 1))
    (hr : borderRankLe r (zeroPad
      (show (q / e ^ 2) * e ^ 2 ≤ q from Nat.div_mul_le_self q (e ^ 2))
      (show ((n / e ^ 2) * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (show ((n / e ^ 2) * e) * e ≤ n by rw [mul_assoc, ← sq]; exact Nat.div_mul_le_self n (e ^ 2))
      (rectExpTensor e (q / e ^ 2) (n / e ^ 2)))) :
    (r : ℝ) > 2 * (n : ℝ) + q - (9 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) -
      6 * (q : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  have he2 : 2 ≤ e := by
    by_contra hlt; have he1 : e + 1 ≤ 2 := by omega
    have h4 : (e + 1) ^ 4 ≤ 2 ^ 4 := Nat.pow_le_pow_left he1 4
    omega
  set mA := q / e ^ 2
  set mB := n / e ^ 2
  set s := 2 * e - 1
  have hmA_le : mA ≤ mB := Nat.div_le_div_right hq_hi
  have hmA_pos : 1 ≤ mA := Nat.div_pos hq_lo (by positivity)
  have hmB_ge : e ^ 2 ≤ mB := by
    have : e ^ 2 * e ^ 2 ≤ n := by rw [← pow_add]; exact he4
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
  have hs_le : s ≤ e ^ 2 := by
    have : 2 * e ≤ e * e := Nat.mul_le_mul_right e he2
    have : e ^ 2 = e * e := sq e
    omega
  have hmBe_gt : mA + e ^ 2 ≤ mB * e := by
    have h2 : mB * 2 ≤ mB * e := Nat.mul_le_mul_left mB he2
    linarith
  have hT_br : borderRankLe r (rectExpTensor e mA mB) := borderRankLe_of_zeroPad _ _ _ hr
  have hconc := rectExpTensor_concise he2 hmA_le hmB_ge
  obtain ⟨hr_ge, Φ, _, hΦ_li, hres_br⟩ :=
    lemma_border_substitution (q' := mA * s) (Nat.mul_le_mul_left mA hs_le) hconc hT_br
  -- Filtration pigeonhole on `W = span Φ`.
  let W : Submodule ℂ (Fin mA × Fin (e ^ 2) → ℂ) :=
    Submodule.span ℂ (Set.range fun ℓ : Fin (mA * s) => fun p => Φ ℓ (finProdFinEquiv p))
  have hW_fr : Module.finrank ℂ W = mA * s := by
    have hli : LinearIndependent ℂ (fun ℓ : Fin (mA * s) => fun p => Φ ℓ (finProdFinEquiv p)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hΦ_li c
      ext i'
      have hc' := congrFun hc (finProdFinEquiv.symm i')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc'
      have hsm : ∑ x : Fin (mA * s), c x * Φ x i' =
          ∑ x : Fin (mA * s), c x * Φ x (finProdFinEquiv (finProdFinEquiv.symm i')) :=
        Finset.sum_congr rfl fun x _ => by rw [finProdFinEquiv.apply_symm_apply]
      simpa using hsm.trans hc'
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let filt (k : ℕ) : Submodule ℂ (Fin mA × Fin (e ^ 2) → ℂ) :=
    { carrier := {w | w ∈ W ∧ ∀ p : Fin mA × Fin (e ^ 2), k ≤ p.1.1 → w p = 0}
      add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, fun p hp => by simp [ha.2 p hp, hb.2 p hp]⟩
      zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c _ ha => ⟨W.smul_mem c ha.1, fun p hp => by simp [ha.2 p hp]⟩ }
  let projI (i : Fin mA) : filt (i.1 + 1) →ₗ[ℂ] (Fin (e ^ 2) → ℂ) :=
    { toFun := fun w α => w.1 (i, α)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hstep_dim : ∀ i : Fin mA,
      Module.finrank ℂ (LinearMap.range (projI i)) + Module.finrank ℂ (filt i.1) =
        Module.finrank ℂ (filt (i.1 + 1)) := by
    intro i
    have hker : (LinearMap.ker (projI i)).map (filt (i.1 + 1)).subtype = filt i.1 := by
      ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, filt,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, projI, LinearMap.coe_mk,
        AddHom.coe_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨⟨hwW, hwhi⟩, hw0⟩
        refine ⟨hwW, fun p hp => ?_⟩
        by_cases heq : p.1 = i
        · rw [show p = (i, p.2) from Prod.ext heq rfl]; exact congrFun hw0 p.2
        · exact hwhi p (by omega)
      · rintro ⟨hwW, hwhi⟩
        exact ⟨⟨hwW, fun p hp => hwhi p (by omega)⟩, funext fun α => hwhi (i, α) le_rfl⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (projI i)
    rw [← Submodule.finrank_map_subtype_eq (filt (i.1 + 1)), hker] at h1
    exact h1
  have hf0 : Module.finrank ℂ (filt 0) = 0 := by
    have : filt 0 = ⊥ := by
      ext w; simp only [filt, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq, Nat.zero_le, forall_const, Submodule.mem_bot]
      exact ⟨fun h => funext h.2, fun h => h ▸ ⟨W.zero_mem, fun _ => rfl⟩⟩
    rw [this, finrank_bot]
  have hfm : Module.finrank ℂ (filt mA) = mA * s := by
    have : filt mA = W := by
      ext w; simp only [filt, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun p hp => absurd hp (not_le.mpr p.1.2)⟩⟩
    rw [this, hW_fr]
  have hsum_ran : ∑ i : Fin mA, Module.finrank ℂ (LinearMap.range (projI i)) = mA * s := by
    have htel : ∀ k : ℕ, k ≤ mA →
        ∑ i ∈ range k, (if hi : i < mA then Module.finrank ℂ (LinearMap.range (projI ⟨i, hi⟩)) else 0) =
          Module.finrank ℂ (filt k) := by
      intro k
      induction k with
      | zero => intro _; simp [hf0]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega)]
        have hlt : k < mA := by omega
        simp only [hlt, ↓reduceDIte]
        have := hstep_dim ⟨k, hlt⟩
        dsimp only at this ⊢
        omega
    have h := htel mA le_rfl
    rw [hfm, ← Fin.sum_univ_eq_sum_range] at h
    simpa using h
  have hex_i : ∃ i : Fin mA, s ≤ Module.finrank ℂ (LinearMap.range (projI i)) := by
    by_contra hall; push_neg at hall
    have hlt : ∑ i : Fin mA, Module.finrank ℂ (LinearMap.range (projI i)) < ∑ _i : Fin mA, s :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hmA_pos⟩, mem_univ _⟩ fun i _ => hall i
    simp [hsum_ran] at hlt
  obtain ⟨i, hi_dim⟩ := hex_i
  obtain ⟨deg, f, hf_mem, hf_one, hf_hi⟩ := exists_distinct_degree_monic _ hi_dim
  -- Lift each `f ℓ` back to `φ ℓ ∈ W ∩ F_i` expressed as a linear combination of `Φ`.
  choose wℓ hwℓ_eq using fun ℓ : Fin s => hf_mem ℓ
  let φ_vec (ℓ : Fin s) : Fin (mA * e ^ 2) → ℂ := fun i' => (wℓ ℓ).1 (finProdFinEquiv.symm i')
  have hS_br : borderRankLe (r - (mA * e ^ 2 - mA * s)) (restrictA φ_vec (rectExpTensor e mA mB)) := by
    -- Each `(wℓ ℓ).1 ∈ W = span Φ`, so there exists `C : Fin s → Fin (mA * s) → ℂ`.
    have hmem : ∀ ℓ : Fin s, ∃ c : Fin (mA * s) → ℂ, φ_vec ℓ = fun i' => ∑ u, c u * Φ u i' := by
      intro ℓ
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (wℓ ℓ).2.1
      refine ⟨fun u => c u, funext fun i' => ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hc
      have := congrFun hc (finProdFinEquiv.symm i')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      have hsm : (∑ u : Fin (mA * s), c u * Φ u i') =
          ∑ u : Fin (mA * s), c u * Φ u (finProdFinEquiv (finProdFinEquiv.symm i')) :=
        Finset.sum_congr rfl fun u _ => by rw [finProdFinEquiv.apply_symm_apply]
      exact (hsm.trans this).symm
    choose C hC using hmem
    have heq : restrictA φ_vec (rectExpTensor e mA mB) =
        restrictA C (restrictA Φ (rectExpTensor e mA mB)) := by
      funext ℓ j k
      simp only [restrictA, hC, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [heq]; exact borderRankLe_restrictA C hres_br
  -- Extract the `L × L` block upper-triangular submatrix `N` of `𝒦_{e-1}(S)` with `L = mB * e - i`.
  set L := mB * e - i.1
  let rowEmb : (Fin L × (SubFin s e × Fin e)) ↪ (SubFin s (e - 1 + 1) × Fin ((mB * e) * e)) :=
    { toFun := fun ⟨j', J, v⟩ =>
        (⟨J.1, by rw [J.2]; omega⟩, finProdFinEquiv (⟨j'.1 + i.1, by omega⟩, v))
      inj' := fun ⟨j₁, J₁, v₁⟩ ⟨j₂, J₂, v₂⟩ h => by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        have hp := finProdFinEquiv.injective h.2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hp
        have hjeq : j₁ = j₂ := Fin.ext (by
          have := hp.1
          omega)
        exact Prod.ext hjeq (Prod.ext (Subtype.ext h.1) hp.2) }
  let colEmb : (Fin L × (SubFin s (e - 1) × Fin e)) ↪ (SubFin s (e - 1) × Fin ((mB * e) * e)) :=
    { toFun := fun ⟨j, I, u⟩ => (I, finProdFinEquiv (⟨j.1, by omega⟩, u))
      inj' := fun ⟨j₁, I₁, u₁⟩ ⟨j₂, I₂, u₂⟩ h => by
        simp only [Prod.mk.injEq] at h
        have hp := finProdFinEquiv.injective h.2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hp
        exact Prod.ext (Fin.ext hp.1) (Prod.ext h.1 hp.2) }
  let N : Matrix (Σ _ : Fin L, SubFin s e × Fin e) (Σ _ : Fin L, SubFin s (e - 1) × Fin e) ℂ :=
    fun a b => koszulFlat (e - 1) (restrictA φ_vec (rectExpTensor e mA mB))
      (rowEmb (a.1, a.2)) (colEmb (b.1, b.2))
  -- Rewrite column/row index spaces cleanly using `Equiv.sigmaEquivProd` to invoke `rank_block_upper_tri`
  -- only after converting `SubFin s e ≃ SubFin s (e - 1)` (Wait: `SubFin s e` has same card `C(s, e) = C(s, e-1)`!).
  have hcard_eq : Fintype.card (SubFin s e) = Fintype.card (SubFin s (e - 1)) := by
    have hsub : ∀ m, Fintype.card (SubFin s m) = Nat.choose s m := fun m => by
      let eqv : SubFin s m ≃ Finset.powersetCard m (univ : Finset (Fin s)) :=
        { toFun := fun X => ⟨X.1, mem_powersetCard.mpr ⟨subset_univ _, X.2⟩⟩
          invFun := fun X => ⟨X.1, (mem_powersetCard.mp X.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    rw [hsub, hsub, ← Nat.choose_symm (by omega : e ≤ s)]
    congr 1; omega
  let eSub : SubFin s e × Fin e ≃ SubFin s (e - 1) × Fin e :=
    Equiv.prodCongrLeft fun _ => Fintype.equivOfCardEq hcard_eq
  let N' : Matrix (Σ _ : Fin L, SubFin s e × Fin e) (Σ _ : Fin L, SubFin s e × Fin e) ℂ :=
    fun a b => N a ⟨b.1, eSub b.2⟩
  have hN'_up : ∀ j' j : Fin L, j < j' → ∀ x y, N' ⟨j', x⟩ ⟨j, y⟩ = 0 := by
    intro j' j hlt ⟨J, v⟩ ⟨I, u⟩
    simp only [N', N, koszulFlat, rowEmb, colEmb, restrictA]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    split_ifs
    · apply mul_eq_zero_of_right
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun α _ => ?_
      simp only [rectExpTensor, Equiv.symm_apply_apply]
      by_cases hi₁ : i.1 + 1 ≤ i₁.1
      · have h0 := (wℓ ℓ).2.2 (i₁, α) hi₁
        have hsym := congrArg (wℓ ℓ).1 (finProdFinEquiv.symm_apply_apply (i₁, α))
        change (wℓ ℓ).1 (finProdFinEquiv.symm (finProdFinEquiv (i₁, α))) = (wℓ ℓ).1 (i₁, α) at hsym
        change φ_vec ℓ (finProdFinEquiv (i₁, α)) * _ = 0
        rw [show φ_vec ℓ (finProdFinEquiv (i₁, α)) = (wℓ ℓ).1 (i₁, α) from hsym, h0, zero_mul]
      · have hne : j'.1 + i.1 ≠ i₁.1 + j.1 := by omega
        rw [if_neg hne, mul_zero]
    · rfl
  have hN'_diag : ∀ j : Fin L,
      Matrix.rank (fun x y => N' ⟨j, x⟩ ⟨j, y⟩) = (lovitzMf e s f ((2 : ℂ) ^ j.1)).rank := by
    intro j
    have heq : (fun x y => N' ⟨j, x⟩ ⟨j, y⟩) =
        (lovitzMf e s f ((2 : ℂ) ^ j.1)).submatrix id eSub := by
      ext ⟨J, v⟩ ⟨I, u⟩
      simp only [N', N, Matrix.submatrix_apply, id_eq, lovitzMf, show 1 ≤ e by omega, ↓reduceDIte,
        koszulFlat, rowEmb, colEmb, restrictA]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs
      · congr 1
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun α _ => ?_
          simp only [rectExpTensor, Equiv.symm_apply_apply]
          have hidx : j.1 + i.1 = i.1 + j.1 := by omega
          rw [if_pos hidx]
          have hf_eq : φ_vec ℓ (finProdFinEquiv (i, α)) = f ℓ α := by
            have hsym := congrArg (wℓ ℓ).1 (finProdFinEquiv.symm_apply_apply (i, α))
            change (wℓ ℓ).1 (finProdFinEquiv.symm (finProdFinEquiv (i, α))) = (wℓ ℓ).1 (i, α) at hsym
            exact hsym.trans (congrFun (hwℓ_eq ℓ) α)
          rw [hf_eq, ← pow_add, ← pow_mul]
          congr 2; ring
        · intro i₁ _ hne
          refine Finset.sum_eq_zero fun α _ => ?_
          simp only [rectExpTensor, Equiv.symm_apply_apply]
          have hne_idx : j.1 + i.1 ≠ i₁.1 + j.1 := fun h => hne (Fin.ext (by omega))
          rw [if_neg hne_idx, mul_zero]
        · intro h; exact absurd (mem_univ i) h
      · rfl
    rw [heq]
    exact Matrix.rank_reindex (Equiv.refl _) eSub.symm _
  let pts : Fin L ↪ ℂ :=
    { toFun := fun j => (2 : ℂ) ^ j.1
      inj' := fun j₁ j₂ h => Fin.ext (by
        have := congrArg norm h; simp only [norm_pow, Complex.norm_ofNat] at this
        exact_mod_cast (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective this) }
  have hker := hLovitz33 f deg hf_one hf_hi L pts
  have hN'_le_K : N'.rank ≤ (koszulFlat (e - 1) (restrictA φ_vec (rectExpTensor e mA mB))).rank := by
    let eR : (Σ _ : Fin L, SubFin s e × Fin e) ↪ _ :=
      (Equiv.sigmaEquivProd _ _).toEmbedding.trans rowEmb
    let eC : (Σ _ : Fin L, SubFin s e × Fin e) ↪ _ :=
      ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongrRight fun _ => eSub)).toEmbedding.trans colEmb
    have hN'_sub : N' = (koszulFlat (e - 1) (restrictA φ_vec (rectExpTensor e mA mB))).submatrix eR eC := by
      ext ⟨j', J, v⟩ ⟨j, I, u⟩; rfl
    rw [hN'_sub]
    exact rank_submatrix_le_any _ eR eC
  have hdiag_le : ∀ j : Fin L, (lovitzMf e s f (pts j)).rank ≤ e * Nat.choose s (e - 1) := by
    intro j
    have h := Matrix.rank_le_card_width (lovitzMf e s f (pts j))
    have hsub : Fintype.card (SubFin s (e - 1)) = Nat.choose s (e - 1) := by
      let eqv : SubFin s (e - 1) ≃ Finset.powersetCard (e - 1) (univ : Finset (Fin s)) :=
        { toFun := fun X => ⟨X.1, mem_powersetCard.mpr ⟨subset_univ _, X.2⟩⟩
          invFun := fun X => ⟨X.1, (mem_powersetCard.mp X.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    simpa [hsub, mul_comm] using h
  set B := e * Nat.choose s (e - 1)
  have hsum_rk : ∑ j : Fin L, (lovitzMf e s f (pts j)).rank +
      ∑ j : Fin L, (B - (lovitzMf e s f (pts j)).rank) = L * B := by
    rw [← Finset.sum_add_distrib]
    simp only [show ∀ j, (lovitzMf e s f (pts j)).rank + (B - (lovitzMf e s f (pts j)).rank) = B
      from fun j => Nat.add_sub_of_le (hdiag_le j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hK_ge : B * (mB * e - mA - e ^ 2) ≤
      (koszulFlat (e - 1) (restrictA φ_vec (rectExpTensor e mA mB))).rank := by
    have h1 := rank_block_upper_tri N' hN'_up
    simp_rw [hN'_diag] at h1
    have h2 : L * B - B * (e ^ 2 - 1) ≤ ∑ j : Fin L, (lovitzMf e s f (pts j)).rank := by
      dsimp only [pts, Function.Embedding.coeFn_mk] at hker hsum_rk ⊢
      omega
    have h3 : B * (mB * e - mA - e ^ 2) ≤ L * B - B * (e ^ 2 - 1) := by
      have hi_lt : i.1 + 1 ≤ mA := i.2
      have hL_ge : e ^ 2 - 1 ≤ L := by omega
      have hB_le : B * (e ^ 2 - 1) ≤ L * B := by
        rw [mul_comm L B]; exact Nat.mul_le_mul_left B hL_ge
      have hgap : mB * e - mA - e ^ 2 ≤ L - (e ^ 2 - 1) := by omega
      calc B * (mB * e - mA - e ^ 2)
          ≤ B * (L - (e ^ 2 - 1)) := Nat.mul_le_mul_left B hgap
        _ = L * B - B * (e ^ 2 - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_comm B L]
    exact h3.trans (h2.trans (h1.trans hN'_le_K))
  have hK_le := koszul_borderRank_bound (by omega : 1 ≤ s) (by omega : e - 1 < s) hS_br
  have hrho : s * Nat.choose (s - 1) (e - 1) = B := by
    have h := Nat.add_one_mul_choose_eq (s - 1) (e - 1)
    have h1 : s - 1 + 1 = s := by omega
    have h2 : e - 1 + 1 = e := by omega
    rw [h1, h2] at h
    have hsym : Nat.choose s e = Nat.choose s (e - 1) := by
      rw [← Nat.choose_symm (by omega : e ≤ s)]; congr 1; omega
    rw [hsym] at h; simpa [B, mul_comm] using h
  have hrho_pos : 0 < Nat.choose (s - 1) (e - 1) := Nat.choose_pos (by omega)
  have hres_ge : s * (mB * e - mA - e ^ 2) ≤ r - (mA * e ^ 2 - mA * s) := by
    apply Nat.le_of_mul_le_mul_right _ hrho_pos
    calc s * (mB * e - mA - e ^ 2) * Nat.choose (s - 1) (e - 1)
        = B * (mB * e - mA - e ^ 2) := by rw [← hrho]; ring
      _ ≤ (r - (mA * e ^ 2 - mA * s)) * Nat.choose (s - 1) (e - 1) := hK_ge.trans hK_le
  have hr_nat : mA * e ^ 2 - mA * s + s * (mB * e - mA - e ^ 2) ≤ r := by omega
  have hr_real : ((mA * e ^ 2 : ℝ) - mA * s + s * ((mB * e : ℝ) - mA - e ^ 2)) ≤ (r : ℝ) := by
    have h1 : mA * s ≤ mA * e ^ 2 := Nat.mul_le_mul_left mA hs_le
    have h2 : mA ≤ mB * e := by omega
    have h3 : e ^ 2 ≤ mB * e - mA := by omega
    have hr_int := hr_nat
    zify [h1, h3, h2] at hr_int
    have hr_real' : ((mA : ℤ) * (e : ℤ) ^ 2 - (mA : ℤ) * (s : ℤ) +
        (s : ℤ) * ((mB : ℤ) * (e : ℤ) - (mA : ℤ) - (e : ℤ) ^ 2) : ℤ) ≤ (r : ℤ) := hr_int
    exact_mod_cast hr_real'
  have hfin := (prop12_final_ineq hn he4 hnlt hq_lo hq_hi rfl rfl ⟨hs_le, hmBe_gt⟩).1
  linarith

end FlatteningBarriers
