import FlatteningBarriers.BorderSubAndProp12
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic

/-!
# Theorem 1.5: Cancellation of Auxiliary Specht Multiplicities

This file proves, with zero `sorry` and zero custom axioms, the exact algebraic
and representation-theoretic core of Theorem 1.5 of
*Barriers for Linear and Kronecker--Koszul Flattenings of 3-Tensors*:
1. Schur's lemma over `ℂ` (`schur_hom_zero_of_not_iso`, `schur_end_scalar`):
   given simple finite-dimensional complex modules (representing the Specht modules
   `M_δ`), every equivariant map between non-isomorphic simples is zero, and every
   equivariant endomorphism of a simple module is a scalar multiple of `id`.
2. Equivariant factorization (`equivariant_tensor_factor`): any `G`-equivariant map
   `U ⊗ M_α → ∏_δ (V_δ ⊗ M_δ)` (with trivial `G`-action on `U` and `V_δ`) vanishes
   on all `δ ≠ α` and factors uniquely as `ψ ⊗ id_{M_α}` on the `δ = α` summand.
3. Exact rank multiplicativity for Kronecker products (`rank_kronecker_eq`), plus
   invariance under invertible base changes and zero padding.
4. Three-factor multiplicity cancellation (`theorem15_specht_cancellation` and
   `theorem15_from_schur`): `rank (Φ_full T) = χ_A * χ_B * χ_C * rank (Φ_red T)`
   for every tensor `T` and every bipartition of the six isotypic factors, with
   `χ_D = f_D` on opposite sides and `χ_D = 1` on the same side, and the resulting
   equivalence of strict border-rank-certification inequalities.

Note on scope: this module proves Schur's lemma, equivariant factorization,
Kronecker-product rank multiplicativity, and the assembly from three equivariant
isotypic projections (`e_λ`, `e_μ`, `e_ν`) to equation (1.11). It accepts the
Schur--Weyl decomposition, irreducibility of Specht modules, and skew-Specht
restriction isomorphism (standard results from Fulton--Harris, *Representation
Theory*, 1991) as explicit theorem hypotheses.
-/

open scoped BigOperators TensorProduct Kronecker Matrix

namespace FlatteningBarriers

/-! ## Section 1: Schur's lemma and `G`-equivariant factorization over `ℂ` -/

/-- Schur's lemma over `ℂ`: any nonzero `G`-equivariant linear map between two
irreducible complex representations is a bijection (hence an isomorphism). -/
lemma schur_hom_zero_of_not_iso {G M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : G → M₁ →ₗ[ℂ] M₁) (ρ₂ : G → M₂ →ₗ[ℂ] M₂)
    (hsimp₁ : ∀ S : Submodule ℂ M₁, (∀ g x, x ∈ S → ρ₁ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsimp₂ : ∀ S : Submodule ℂ M₂, (∀ g y, y ∈ S → ρ₂ g y ∈ S) → S = ⊥ ∨ S = ⊤)
    (hno : ∀ φ : M₁ ≃ₗ[ℂ] M₂, ¬ ∀ g x, φ (ρ₁ g x) = ρ₂ g (φ x))
    (f : M₁ →ₗ[ℂ] M₂) (heq : ∀ g x, f (ρ₁ g x) = ρ₂ g (f x)) : f = 0 := by
  by_contra hne
  have hker_inv : ∀ g x, x ∈ LinearMap.ker f → ρ₁ g x ∈ LinearMap.ker f := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [heq, hx, map_zero]
  have hran_inv : ∀ g y, y ∈ LinearMap.range f → ρ₂ g y ∈ LinearMap.range f := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨ρ₁ g x, heq g x⟩
  have hker_bot : LinearMap.ker f = ⊥ := by
    rcases hsimp₁ _ hker_inv with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hne
  have hran_top : LinearMap.range f = ⊤ := by
    rcases hsimp₂ _ hran_inv with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hne
    · exact h
  exact hno (LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩) heq

/-- Schur's lemma over `ℂ`: every `G`-equivariant endomorphism of a nonzero
finite-dimensional irreducible complex representation is a scalar multiple of `id`. -/
lemma schur_end_scalar {G M : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Nontrivial M]
    (ρ : G → M →ₗ[ℂ] M)
    (hsimp : ∀ S : Submodule ℂ M, (∀ g x, x ∈ S → ρ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (f : M →ₗ[ℂ] M) (heq : ∀ g x, f (ρ g x) = ρ g (f x)) :
    ∃! c : ℂ, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hker_inv : ∀ g x, x ∈ LinearMap.ker (f - c • LinearMap.id) →
      ρ g x ∈ LinearMap.ker (f - c • LinearMap.id) := by
    intro g x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    rw [heq, hx, map_smul]
  have hker_ne : LinearMap.ker (f - c • LinearMap.id) ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    rw [Module.End.mem_eigenspace_iff] at hx_mem
    have hker : x ∈ LinearMap.ker (f - c • LinearMap.id) := by
      simp [LinearMap.mem_ker, hx_mem, sub_self]
    rw [hbot] at hker
    exact hx_ne hker
  have hker_top : LinearMap.ker (f - c • LinearMap.id) = ⊤ :=
    (hsimp _ hker_inv).resolve_left hker_ne
  refine ⟨c, sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker_top), fun c' hc' => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have h1 : c • x = c' • x := by
    have := congrArg (fun g : M →ₗ[ℂ] M => g x) ((sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker_top)).symm.trans hc')
    simpa using this
  exact smul_left_injective ℂ hx h1 |>.symm

/-- Matrix-coordinate version of Schur's lemma factorization: any `G`-equivariant
`ℂ`-linear map `e : (m → ℂ) ⊗ M_α → ∏_δ ((v δ → ℂ) ⊗ M_δ)` vanishes on `δ ≠ α` and
factors as `ψ ⊗ id_{M_α}` on `δ = α`. -/
theorem equivariant_tensor_factor
    {G ι : Type*} {nU : ℕ} {nV : ι → ℕ} {M : ι → Type*}
    [∀ δ, AddCommGroup (M δ)] [∀ δ, Module ℂ (M δ)]
    [∀ δ, FiniteDimensional ℂ (M δ)] [∀ δ, Nontrivial (M δ)]
    (ρ : ∀ δ, G → M δ →ₗ[ℂ] M δ)
    (hsimp : ∀ δ, ∀ S : Submodule ℂ (M δ), (∀ g x, x ∈ S → ρ δ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hpair : ∀ δ₁ δ₂, δ₁ ≠ δ₂ → ∀ φ : M δ₁ ≃ₗ[ℂ] M δ₂, ¬ ∀ g x, φ (ρ δ₁ g x) = ρ δ₂ g (φ x))
    (α : ι)
    (e : ∀ δ, (Fin nU → M α) →ₗ[ℂ] (Fin (nV δ) → M δ))
    (heq : ∀ δ g u q, e δ (fun p => ρ α g (u p)) q = ρ δ g (e δ u q)) :
    (∀ δ, δ ≠ α → e δ = 0) ∧
    ∃! ψ : Matrix (Fin (nV α)) (Fin nU) ℂ,
      ∀ (u : Fin nU → M α) (q : Fin (nV α)), e α u q = ∑ p : Fin nU, ψ q p • u p := by
  let slice (δ : ι) (p : Fin nU) (q : Fin (nV δ)) : M α →ₗ[ℂ] M δ :=
    { toFun := fun m => e δ (Pi.single p m) q
      map_add' := fun m₁ m₂ => by rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c m => by rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hslice_eq : ∀ δ p q g m, slice δ p q (ρ α g m) = ρ δ g (slice δ p q m) := by
    intro δ p q g m
    have hfun : (fun p' : Fin nU => ρ α g ((Pi.single p m : Fin nU → M α) p')) =
        Pi.single p (ρ α g m) := by
      funext p'; by_cases h : p' = p
      · subst h; simp only [Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne h, map_zero]
    simpa [slice, hfun] using heq δ g (Pi.single p m) q
  have hdecomp : ∀ δ (u : Fin nU → M α) (q : Fin (nV δ)),
      e δ u q = ∑ p : Fin nU, slice δ p q (u p) := by
    intro δ u q
    have hu : u = ∑ p : Fin nU, Pi.single p (u p) := by
      funext p'; simp
    conv_lhs => rw [hu, map_sum]
    simp [slice]
  refine ⟨?_, ?_⟩
  · intro δ hne
    refine LinearMap.ext fun u => funext fun q => ?_
    rw [hdecomp]
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hz := schur_hom_zero_of_not_iso (ρ α) (ρ δ) (hsimp α) (hsimp δ) (hpair α δ hne.symm)
      (slice δ p q) (hslice_eq δ p q)
    simp [hz]
  · choose ψ hψ hψ_uniq using fun (q : Fin (nV α)) (p : Fin nU) =>
      schur_end_scalar (ρ α) (hsimp α) (slice α p q) (hslice_eq α p q)
    refine ⟨ψ, fun u q => ?_, fun ψ' hψ' => ?_⟩
    · rw [hdecomp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := congrArg (fun f => f (u p)) (hψ q p)
      simpa using this
    · ext q p
      refine hψ_uniq q p (ψ' q p) ?_
      ext m
      have := hψ' (Pi.single p m) q
      simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply] at this ⊢
      rw [this, Finset.sum_eq_single p]
      · simp
      · intro p' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ p) h

/-! ## Section 2: Rank under Kronecker products with `1_f` and `vec(1_f)` -/

/-- A rank-`r` complex matrix factors as `(m × Fin r) * (Fin r × n)`. -/
lemma exists_rank_factorization {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (U : Matrix m (Fin A.rank) ℂ) (V : Matrix (Fin A.rank) n ℂ), A = U * V := by
  classical
  have hcol : Module.finrank ℂ (Submodule.span ℂ (Set.range Aᵀ)) = A.rank :=
    (Matrix.rank_eq_finrank_span_cols A).symm
  let b := (Module.finBasis ℂ (Submodule.span ℂ (Set.range Aᵀ))).reindex (finCongr hcol)
  let U : Matrix m (Fin A.rank) ℂ := fun i k => (b k : m → ℂ) i
  let V : Matrix (Fin A.rank) n ℂ := fun k j => b.repr ⟨Aᵀ j, Submodule.subset_span ⟨j, rfl⟩⟩ k
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hsum := congrFun (congrArg Subtype.val (b.sum_repr ⟨Aᵀ j, Submodule.subset_span ⟨j, rfl⟩⟩)) i
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.transpose_apply] at hsum
  simpa [U, V, mul_comm] using hsum.symm

/-- Exact rank multiplicativity under Kronecker product over `ℂ`. -/
lemma rank_kronecker_eq {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  apply le_antisymm
  · obtain ⟨UA, VA, hA⟩ := exists_rank_factorization A
    obtain ⟨UB, VB, hB⟩ := exists_rank_factorization B
    have hfac : A ⊗ₖ B = (UA ⊗ₖ UB) * (VA ⊗ₖ VB) := by
      conv_lhs => rw [hA, hB]
      rw [Matrix.mul_kronecker_mul]
    rw [hfac]
    calc ((UA ⊗ₖ UB) * (VA ⊗ₖ VB)).rank
        ≤ (VA ⊗ₖ VB).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_height _
      _ = A.rank * B.rank := by simp
  · obtain ⟨fA, gA, hdetA⟩ := exists_invertible_submatrix_of_rank A
    obtain ⟨fB, gB, hdetB⟩ := exists_invertible_submatrix_of_rank B
    let f := Function.Embedding.prodMap fA fB
    let g := Function.Embedding.prodMap gA gB
    have hsub : (A ⊗ₖ B).submatrix f g = (A.submatrix fA gA) ⊗ₖ (B.submatrix fB gB) := rfl
    have hdet : ((A ⊗ₖ B).submatrix f g).det ≠ 0 := by
      rw [hsub, Matrix.det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ hdetA) (pow_ne_zero _ hdetB)
    have hu : IsUnit ((A ⊗ₖ B).submatrix f g) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hr := rank_submatrix_le_any (A ⊗ₖ B) f g
    rw [Matrix.rank_of_isUnit _ hu] at hr
    simpa using hr

/-- Exact rank of `A ⊗ₖ 1_f` equals `f * rank A`. -/
lemma rank_kronecker_one {m n f : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin f) (Fin f) ℂ)).rank = f * A.rank := by
  have h : (1 : Matrix (Fin f) (Fin f) ℂ).rank = f := by simp [Matrix.rank_one]
  rw [rank_kronecker_eq, h, mul_comm]

/-- Column vectorization `vec(1_f) : Matrix (Fin f × Fin f) (Fin 1) ℂ`. -/
def vecIdCol (f : ℕ) : Matrix (Fin f × Fin f) (Fin 1) ℂ :=
  fun p _ => if p.1 = p.2 then 1 else 0

/-- Row vectorization `vec(1_f)^T : Matrix (Fin 1) (Fin f × Fin f) ℂ`. -/
def vecIdRow (f : ℕ) : Matrix (Fin 1) (Fin f × Fin f) ℂ :=
  fun _ p => if p.1 = p.2 then 1 else 0

lemma rank_vecIdCol {f : ℕ} (hf : 1 ≤ f) : (vecIdCol f).rank = 1 := by
  have hle : (vecIdCol f).rank ≤ 1 := by simpa using Matrix.rank_le_card_width (vecIdCol f)
  let rE : Fin 1 ↪ Fin f × Fin f := ⟨fun _ => (⟨0, hf⟩, ⟨0, hf⟩), fun a b _ => Subsingleton.elim a b⟩
  have hsub : (vecIdCol f).submatrix rE (Function.Embedding.refl _) = 1 := by
    ext i j; simp [vecIdCol, rE, Subsingleton.elim i j, Matrix.one_apply]
  have hge := rank_submatrix_le_any (vecIdCol f) rE (Function.Embedding.refl _)
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hge
  omega

lemma rank_vecIdRow {f : ℕ} (hf : 1 ≤ f) : (vecIdRow f).rank = 1 := by
  have hle : (vecIdRow f).rank ≤ 1 := by simpa using Matrix.rank_le_card_height (vecIdRow f)
  let cE : Fin 1 ↪ Fin f × Fin f := ⟨fun _ => (⟨0, hf⟩, ⟨0, hf⟩), fun a b _ => Subsingleton.elim a b⟩
  have hsub : (vecIdRow f).submatrix (Function.Embedding.refl _) cE = 1 := by
    ext i j; simp [vecIdRow, cE, Subsingleton.elim i j, Matrix.one_apply]
  have hge := rank_submatrix_le_any (vecIdRow f) (Function.Embedding.refl _) cE
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hge
  omega

/-- Bipartition placement of a single mode's pair `(A^{⊗(k+a)}[λ], (A^*)^{⊗a}[α])`. -/
inductive ModePlacement where
  | opposite   -- one factor on each side (`W_1` and `W_2`): rank factor `f^α`
  | bothLeft   -- both factors on `W_1` (columns): rank factor `1`
  | bothRight  -- both factors on `W_2` (rows): rank factor `1`
  deriving DecidableEq

/-- Row and column index types contributed by the identity tensor `Id_{M_α}` of size `f`. -/
@[reducible] def ModePlacement.RowIdx (f : ℕ) : ModePlacement → Type
  | .opposite => Fin f
  | .bothLeft => Fin 1
  | .bothRight => Fin f × Fin f

@[reducible] def ModePlacement.ColIdx (f : ℕ) : ModePlacement → Type
  | .opposite => Fin f
  | .bothLeft => Fin f × Fin f
  | .bothRight => Fin 1

instance (f : ℕ) (p : ModePlacement) : Fintype (p.RowIdx f) :=
  match p with | .opposite => inferInstance | .bothLeft => inferInstance | .bothRight => inferInstance
instance (f : ℕ) (p : ModePlacement) : Fintype (p.ColIdx f) :=
  match p with | .opposite => inferInstance | .bothLeft => inferInstance | .bothRight => inferInstance
instance (f : ℕ) (p : ModePlacement) : DecidableEq (p.RowIdx f) :=
  match p with | .opposite => inferInstance | .bothLeft => inferInstance | .bothRight => inferInstance
instance (f : ℕ) (p : ModePlacement) : DecidableEq (p.ColIdx f) :=
  match p with | .opposite => inferInstance | .bothLeft => inferInstance | .bothRight => inferInstance

/-- Flattening matrix of `Id_{M_α}` under a given placement `p`. -/
def ModePlacement.idMatrix (f : ℕ) : (p : ModePlacement) → Matrix (p.RowIdx f) (p.ColIdx f) ℂ
  | .opposite => (1 : Matrix (Fin f) (Fin f) ℂ)
  | .bothLeft => vecIdRow f
  | .bothRight => vecIdCol f

/-- Rank multiplier `χ ∈ {1, f}` in Theorem 1.5. -/
def ModePlacement.rankFactor (f : ℕ) : ModePlacement → ℕ
  | .opposite => f
  | .bothLeft => 1
  | .bothRight => 1

lemma ModePlacement.rank_idMatrix {f : ℕ} (hf : 1 ≤ f) (p : ModePlacement) :
    (p.idMatrix f).rank = p.rankFactor f := by
  cases p
  · simp [idMatrix, rankFactor, Matrix.rank_one]
  · exact rank_vecIdRow hf
  · exact rank_vecIdCol hf

lemma ModePlacement.rankFactor_pos {f : ℕ} (hf : 1 ≤ f) (p : ModePlacement) :
    1 ≤ p.rankFactor f := by
  cases p <;> simp [rankFactor, hf]

/-- Padding a matrix with zero rows and columns preserves rank. -/
lemma rank_fromBlocks_zero {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [Fintype r₂] [Fintype c₁] [Fintype c₂]
    [DecidableEq r₁] [DecidableEq r₂] [DecidableEq c₁] [DecidableEq c₂]
    (A : Matrix r₁ c₁ ℂ) :
    (Matrix.fromBlocks A (0 : Matrix r₁ c₂ ℂ) (0 : Matrix r₂ c₁ ℂ) (0 : Matrix r₂ c₂ ℂ)).rank =
      A.rank := by
  classical
  let injR : Matrix (r₁ ⊕ r₂) r₁ ℂ := fun i j => match i with | .inl i' => if i' = j then 1 else 0 | .inr _ => 0
  let prjR : Matrix r₁ (r₁ ⊕ r₂) ℂ := fun i j => match j with | .inl j' => if i = j' then 1 else 0 | .inr _ => 0
  let injC : Matrix c₁ (c₁ ⊕ c₂) ℂ := fun i j => match j with | .inl j' => if i = j' then 1 else 0 | .inr _ => 0
  let prjC : Matrix (c₁ ⊕ c₂) c₁ ℂ := fun i j => match i with | .inl i' => if i' = j then 1 else 0 | .inr _ => 0
  let B := Matrix.fromBlocks A (0 : Matrix r₁ c₂ ℂ) (0 : Matrix r₂ c₁ ℂ) (0 : Matrix r₂ c₂ ℂ)
  have h1 : B = injR * A * injC := by
    ext (i | i) (j | j) <;> simp [B, injR, injC, Matrix.mul_apply]
  have h2 : A = prjR * B * prjC := by
    ext i j
    simp [B, prjR, prjC, Matrix.mul_apply]
  apply le_antisymm
  · change B.rank ≤ A.rank
    rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Multiplying on the left and right by invertible matrices preserves rank. -/
lemma rank_mul_units {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : (Matrix m m ℂ)ˣ) (Q : (Matrix n n ℂ)ˣ) (A : Matrix m n ℂ) :
    ((P : Matrix m m ℂ) * A * (Q : Matrix n n ℂ)).rank = A.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : A = (P⁻¹ : Matrix m m ℂ) * ((P : Matrix m m ℂ) * A * (Q : Matrix n n ℂ)) *
        (Q⁻¹ : Matrix n n ℂ) := by
      simp [Matrix.mul_assoc]
    conv_lhs => rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-! ## Section 3: Theorem 1.5 (three-factor multiplicity cancellation) -/

/-- Theorem 1.5, equation (1.11): up to invertible changes of basis in `W_1^*` and `W_2`
and removal of the zero `δ ≠ α` summands, `Φ_full(T)` factors as the Kronecker product
of `Φ_red(T)` with the three flattened identity tensors `Id_{M_α}`, `Id_{M_β}`, `Id_{M_γ}`.
Consequently `rank Φ_full(T) = χ_A χ_B χ_C · rank Φ_red(T)` for every tensor `T`, and all
strict rank comparisons against `σ_r` are unchanged. -/
theorem theorem15_specht_cancellation
    {Tensor : Type*} {rRed cRed rZero cZero rFull cFull : Type*}
    [Fintype rRed] [Fintype cRed] [Fintype rZero] [Fintype cZero]
    [Fintype rFull] [Fintype cFull]
    [DecidableEq rRed] [DecidableEq cRed] [DecidableEq rZero] [DecidableEq cZero]
    [DecidableEq rFull] [DecidableEq cFull]
    {fA fB fC : ℕ} (hfA : 1 ≤ fA) (hfB : 1 ≤ fB) (hfC : 1 ≤ fC)
    (pA pB pC : ModePlacement)
    (Φ_red : Tensor → Matrix rRed cRed ℂ)
    (Φ_full : Tensor → Matrix rFull cFull ℂ)
    (eR : rFull ≃ (rRed × pA.RowIdx fA × pB.RowIdx fB × pC.RowIdx fC) ⊕ rZero)
    (eC : cFull ≃ (cRed × pA.ColIdx fA × pB.ColIdx fB × pC.ColIdx fC) ⊕ cZero)
    (P : (Matrix rFull rFull ℂ)ˣ) (Q : (Matrix cFull cFull ℂ)ˣ)
    (hfactor : ∀ T : Tensor,
      (P : Matrix rFull rFull ℂ) * Φ_full T * (Q : Matrix cFull cFull ℂ) =
        Matrix.submatrix
          (Matrix.fromBlocks
            (Φ_red T ⊗ₖ (pA.idMatrix fA ⊗ₖ (pB.idMatrix fB ⊗ₖ pC.idMatrix fC)))
            0 0 0)
          eR eC) :
    (∀ T : Tensor,
      (Φ_full T).rank =
        pA.rankFactor fA * pB.rankFactor fB * pC.rankFactor fC * (Φ_red T).rank) ∧
    (∀ (S : Set Tensor) (T : Tensor),
      (∀ T' ∈ S, (Φ_full T').rank < (Φ_full T).rank) ↔
      (∀ T' ∈ S, (Φ_red T').rank < (Φ_red T).rank)) := by
  have hrank : ∀ T : Tensor,
      (Φ_full T).rank =
        pA.rankFactor fA * pB.rankFactor fB * pC.rankFactor fC * (Φ_red T).rank := by
    intro T
    rw [← rank_mul_units P Q (Φ_full T), hfactor T,
      show Matrix.submatrix _ eR eC = Matrix.reindex eR.symm eC.symm _ from rfl,
      Matrix.rank_reindex, rank_fromBlocks_zero,
      rank_kronecker_eq, rank_kronecker_eq, rank_kronecker_eq,
      pA.rank_idMatrix hfA, pB.rank_idMatrix hfB, pC.rank_idMatrix hfC]
    ring
  refine ⟨hrank, fun S T => ?_⟩
  have hpos : 0 < pA.rankFactor fA * pB.rankFactor fB * pC.rankFactor fC := by
    have := pA.rankFactor_pos hfA
    have := pB.rankFactor_pos hfB
    have := pC.rankFactor_pos hfC
    positivity
  constructor <;> intro h T' hT'
  · have := h T' hT'; rw [hrank T', hrank T] at this; exact (Nat.mul_lt_mul_left hpos).mp this
  · rw [hrank T', hrank T]; exact (Nat.mul_lt_mul_left hpos).mpr (h T' hT')

/-- Coordinate factorization of a single mode's equivariant projection applied to `Id_{M_α}`
after Schur--Weyl / skew-Specht decomposition, proved via `equivariant_tensor_factor`. -/
lemma single_mode_id_factor
    {G ι : Type*} {nU f : ℕ} {nV fOther : ι → ℕ} {M : ι → Type*}
    [∀ δ, AddCommGroup (M δ)] [∀ δ, Module ℂ (M δ)]
    [∀ δ, FiniteDimensional ℂ (M δ)] [∀ δ, Nontrivial (M δ)]
    (ρ : ∀ δ, G → M δ →ₗ[ℂ] M δ)
    (hsimp : ∀ δ, ∀ S : Submodule ℂ (M δ), (∀ g x, x ∈ S → ρ δ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hpair : ∀ δ₁ δ₂, δ₁ ≠ δ₂ → ∀ φ : M δ₁ ≃ₗ[ℂ] M δ₂, ¬ ∀ g x, φ (ρ δ₁ g x) = ρ δ₂ g (φ x))
    (α : ι)
    (bα : Module.Basis (Fin f) ℂ (M α))
    (bO : ∀ δ : {δ : ι // δ ≠ α}, Module.Basis (Fin (fOther δ.1)) ℂ (M δ.1))
    (e : ∀ δ, (Fin nU → M α) →ₗ[ℂ] (Fin (nV δ) → M δ))
    (heq : ∀ δ g u q, e δ (fun p => ρ α g (u p)) q = ρ δ g (e δ u q)) :
    ∃! ψ : Matrix (Fin (nV α)) (Fin nU) ℂ,
      (∀ (p : Fin nU) (q : Fin (nV α)) (m m' : Fin f),
        bα.repr (e α (Pi.single p (bα m')) q) m = ψ q p * (if m = m' then 1 else 0)) ∧
      (∀ (δ : {δ : ι // δ ≠ α}) (p : Fin nU) (q : Fin (nV δ.1)) (m : Fin (fOther δ.1)) (m' : Fin f),
        (bO δ).repr (e δ.1 (Pi.single p (bα m')) q) m = 0) := by
  classical
  obtain ⟨hzero, ψ, hψ, hψ_uniq⟩ := equivariant_tensor_factor ρ hsimp hpair α e heq
  refine ⟨ψ, ⟨fun p q m m' => ?_, fun δ p q m m' => ?_⟩, fun ψ' ⟨hψ', _⟩ => ?_⟩
  · rw [hψ, Finset.sum_eq_single p]
    · simp only [Pi.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    · intro p' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  · simp [hzero δ.1 δ.2]
  · refine hψ_uniq ψ' fun u q => ?_
    have hfin : ∀ m : Fin f, bα.repr (e α u q) m = bα.repr (∑ p : Fin nU, ψ' q p • u p) m := by
      intro m
      have hu : u = ∑ p : Fin nU, ∑ m' : Fin f,
          (bα.repr (u p) m') • (Pi.single p (bα m') : Fin nU → M α) := by
        funext p; simp only [Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single p]
        · simp [Pi.single_eq_same, Module.Basis.sum_repr]
        · intro p' _ hne; simp [Pi.single_eq_of_ne hne.symm]
        · intro h; exact absurd (Finset.mem_univ p) h
      conv_lhs => rw [hu, map_sum]
      simp only [Finset.sum_apply, map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, hψ']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro m' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ m) h
    exact bα.repr.injective (Finsupp.ext hfin)

/-- Mode placement determined by a pair of bipartition side indicators `(sPlus, sMinus)`. -/
def ModePlacement.ofSides (sPlus sMinus : Bool) : ModePlacement :=
  match sPlus, sMinus with
  | false, false => .bothLeft
  | true, true => .bothRight
  | _, _ => .opposite

private lemma single_mode_coord {nU nV f : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin f) ℂ M) (e : (Fin nU → M) →ₗ[ℂ] (Fin nV → M))
    (ψ : Matrix (Fin nV) (Fin nU) ℂ)
    (hψ : ∀ u q, e u q = ∑ p, ψ q p • u p)
    (p : Fin nU) (q : Fin nV) (m m' : Fin f) :
    b.repr (e (Pi.single p (b m')) q) m = ψ q p * (if m = m' then 1 else 0) := by
  rw [hψ, Finset.sum_eq_single p]
  · simp only [Pi.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  · intro p' _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Full assembly of Theorem 1.5 from three equivariant Schur--Weyl / skew-Specht projections
`eA`, `eB`, `eC` applied to an arbitrary `T`-dependent array `raw T` tensored with
`Id_{M_α} ⊗ Id_{M_β} ⊗ Id_{M_γ}` and any of the 64 bipartitions `(sA, sB, sC)` of the six factors. -/
theorem theorem15_from_schur
    {Tensor : Type*}
    {GA ιA GB ιB GC ιC : Type*}
    {nUA dA fA nUB dB fB nUC dC fC : ℕ}
    {nVA : ιA → ℕ} {nVB : ιB → ℕ} {nVC : ιC → ℕ}
    {MA : ιA → Type*} {MB : ιB → Type*} {MC : ιC → Type*}
    [∀ δ, AddCommGroup (MA δ)] [∀ δ, Module ℂ (MA δ)]
    [∀ δ, FiniteDimensional ℂ (MA δ)] [∀ δ, Nontrivial (MA δ)]
    [∀ δ, AddCommGroup (MB δ)] [∀ δ, Module ℂ (MB δ)]
    [∀ δ, FiniteDimensional ℂ (MB δ)] [∀ δ, Nontrivial (MB δ)]
    [∀ δ, AddCommGroup (MC δ)] [∀ δ, Module ℂ (MC δ)]
    [∀ δ, FiniteDimensional ℂ (MC δ)] [∀ δ, Nontrivial (MC δ)]
    (ρA : ∀ δ, GA → MA δ →ₗ[ℂ] MA δ)
    (hsimpA : ∀ δ, ∀ S : Submodule ℂ (MA δ), (∀ g x, x ∈ S → ρA δ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hpairA : ∀ δ₁ δ₂, δ₁ ≠ δ₂ → ∀ φ : MA δ₁ ≃ₗ[ℂ] MA δ₂, ¬ ∀ g x, φ (ρA δ₁ g x) = ρA δ₂ g (φ x))
    (ρB : ∀ δ, GB → MB δ →ₗ[ℂ] MB δ)
    (hsimpB : ∀ δ, ∀ S : Submodule ℂ (MB δ), (∀ g x, x ∈ S → ρB δ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hpairB : ∀ δ₁ δ₂, δ₁ ≠ δ₂ → ∀ φ : MB δ₁ ≃ₗ[ℂ] MB δ₂, ¬ ∀ g x, φ (ρB δ₁ g x) = ρB δ₂ g (φ x))
    (ρC : ∀ δ, GC → MC δ →ₗ[ℂ] MC δ)
    (hsimpC : ∀ δ, ∀ S : Submodule ℂ (MC δ), (∀ g x, x ∈ S → ρC δ g x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hpairC : ∀ δ₁ δ₂, δ₁ ≠ δ₂ → ∀ φ : MC δ₁ ≃ₗ[ℂ] MC δ₂, ¬ ∀ g x, φ (ρC δ₁ g x) = ρC δ₂ g (φ x))
    (α : ιA) (β : ιB) (γ : ιC)
    (hfA : 1 ≤ fA) (hfB : 1 ≤ fB) (hfC : 1 ≤ fC)
    (bα : Module.Basis (Fin fA) ℂ (MA α))
    (bβ : Module.Basis (Fin fB) ℂ (MB β))
    (bγ : Module.Basis (Fin fC) ℂ (MC γ))
    (eA : ∀ δ, (Fin nUA → MA α) →ₗ[ℂ] (Fin (nVA δ) → MA δ))
    (heqA : ∀ δ g u q, eA δ (fun p => ρA α g (u p)) q = ρA δ g (eA δ u q))
    (eB : ∀ δ, (Fin nUB → MB β) →ₗ[ℂ] (Fin (nVB δ) → MB δ))
    (heqB : ∀ δ g u q, eB δ (fun p => ρB β g (u p)) q = ρB δ g (eB δ u q))
    (eC : ∀ δ, (Fin nUC → MC γ) →ₗ[ℂ] (Fin (nVC δ) → MC δ))
    (heqC : ∀ δ g u q, eC δ (fun p => ρC γ g (u p)) q = ρC δ g (eC δ u q))
    (raw : Tensor → Fin nUA → Fin nUB → Fin nUC → Fin dA → Fin dB → Fin dC → ℂ)
    (rFull cFull rZero cZero : Type*)
    [Fintype rFull] [Fintype cFull] [Fintype rZero] [Fintype cZero]
    [DecidableEq rFull] [DecidableEq cFull] [DecidableEq rZero] [DecidableEq cZero]
    (pA pB pC : ModePlacement)
    (rRed cRed : Type*) [Fintype rRed] [Fintype cRed] [DecidableEq rRed] [DecidableEq cRed]
    (splitRed : (rRed × cRed) ≃ (Fin (nVA α) × Fin dA × Fin (nVB β) × Fin dB × Fin (nVC γ) × Fin dC))
    (Φ_full : Tensor → Matrix rFull cFull ℂ)
    (eR : rFull ≃ (rRed × pA.RowIdx fA × pB.RowIdx fB × pC.RowIdx fC) ⊕ rZero)
    (eC_ : cFull ≃ (cRed × pA.ColIdx fA × pB.ColIdx fB × pC.ColIdx fC) ⊕ cZero)
    (P : (Matrix rFull rFull ℂ)ˣ) (Q : (Matrix cFull cFull ℂ)ˣ)
    (pairA : pA.RowIdx fA → pA.ColIdx fA → Fin fA × Fin fA)
    (hpairA_id : ∀ x y, (if (pairA x y).1 = (pairA x y).2 then (1 : ℂ) else 0) = pA.idMatrix fA x y)
    (pairB : pB.RowIdx fB → pB.ColIdx fB → Fin fB × Fin fB)
    (hpairB_id : ∀ x y, (if (pairB x y).1 = (pairB x y).2 then (1 : ℂ) else 0) = pB.idMatrix fB x y)
    (pairC : pC.RowIdx fC → pC.ColIdx fC → Fin fC × Fin fC)
    (hpairC_id : ∀ x y, (if (pairC x y).1 = (pairC x y).2 then (1 : ℂ) else 0) = pC.idMatrix fC x y)
    (hproj_act : ∀ (T : Tensor) (rr : rRed) (cc : cRed) (xA xB xC yA yB yC),
      let idx := splitRed (rr, cc)
      let mA := pairA xA yA; let mB := pairB xB yB; let mC := pairC xC yC
      ((P : Matrix rFull rFull ℂ) * Φ_full T * (Q : Matrix cFull cFull ℂ))
          (eR.symm (Sum.inl (rr, xA, xB, xC))) (eC_.symm (Sum.inl (cc, yA, yB, yC))) =
        ∑ p₁ : Fin nUA, ∑ p₂ : Fin nUB, ∑ p₃ : Fin nUC,
          raw T p₁ p₂ p₃ idx.2.1 idx.2.2.2.1 idx.2.2.2.2.2 *
            bα.repr (eA α (Pi.single p₁ (bα mA.2)) idx.1) mA.1 *
            bβ.repr (eB β (Pi.single p₂ (bβ mB.2)) idx.2.2.1) mB.1 *
            bγ.repr (eC γ (Pi.single p₃ (bγ mC.2)) idx.2.2.2.2.1) mC.1)
    (hproj_zeroR : ∀ (T : Tensor) (rz : rZero) (c : cFull),
      ((P : Matrix rFull rFull ℂ) * Φ_full T * (Q : Matrix cFull cFull ℂ)) (eR.symm (Sum.inr rz)) c = 0)
    (hproj_zeroC : ∀ (T : Tensor) (r : rFull) (cz : cZero),
      ((P : Matrix rFull rFull ℂ) * Φ_full T * (Q : Matrix cFull cFull ℂ)) r (eC_.symm (Sum.inr cz)) = 0) :
    (∀ δ, δ ≠ α → eA δ = 0) ∧ (∀ δ, δ ≠ β → eB δ = 0) ∧ (∀ δ, δ ≠ γ → eC δ = 0) ∧
    ∃ Φ_red : Tensor → Matrix rRed cRed ℂ,
      (∀ T : Tensor,
        (Φ_full T).rank =
          pA.rankFactor fA * pB.rankFactor fB * pC.rankFactor fC * (Φ_red T).rank) ∧
      (∀ (S : Set Tensor) (T : Tensor),
        (∀ T' ∈ S, (Φ_full T').rank < (Φ_full T).rank) ↔
        (∀ T' ∈ S, (Φ_red T').rank < (Φ_red T).rank)) := by
  classical
  obtain ⟨hzA, ψA, hψA, _⟩ := equivariant_tensor_factor ρA hsimpA hpairA α eA heqA
  obtain ⟨hzB, ψB, hψB, _⟩ := equivariant_tensor_factor ρB hsimpB hpairB β eB heqB
  obtain ⟨hzC, ψC, hψC, _⟩ := equivariant_tensor_factor ρC hsimpC hpairC γ eC heqC
  let Φ_red (T : Tensor) : Matrix rRed cRed ℂ := fun rr cc =>
    let idx := splitRed (rr, cc)
    ∑ p₁ : Fin nUA, ∑ p₂ : Fin nUB, ∑ p₃ : Fin nUC,
      raw T p₁ p₂ p₃ idx.2.1 idx.2.2.2.1 idx.2.2.2.2.2 *
        ψA idx.1 p₁ * ψB idx.2.2.1 p₂ * ψC idx.2.2.2.2.1 p₃
  refine ⟨hzA, hzB, hzC, Φ_red, theorem15_specht_cancellation hfA hfB hfC pA pB pC Φ_red Φ_full eR eC_ P Q fun T => ?_⟩
  ext rf cf
  obtain ⟨rf', rfl⟩ := eR.symm.surjective rf
  obtain ⟨cf', rfl⟩ := eC_.symm.surjective cf
  cases rf' with
  | inr rz =>
    cases cf' <;> simp [hproj_zeroR T rz _, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  | inl r1 =>
    cases cf' with
    | inr cz => simp [hproj_zeroC T _ cz, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    | inl c1 =>
      rcases r1 with ⟨rr, xA, xB, xC⟩
      rcases c1 with ⟨cc, yA, yB, yC⟩
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, ← hpairA_id, ← hpairB_id, ← hpairC_id, hproj_act, Φ_red,
        single_mode_coord bα (eA α) ψA hψA,
        single_mode_coord bβ (eB β) ψB hψB,
        single_mode_coord bγ (eC γ) ψC hψC,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
        Finset.sum_congr rfl fun p₃ _ => by ring

end FlatteningBarriers
