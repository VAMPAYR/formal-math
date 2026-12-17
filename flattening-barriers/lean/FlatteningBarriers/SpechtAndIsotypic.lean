import FlatteningBarriers.Theorem15
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Specht Modules, Central Idempotents, Isotypic Decomposition, and End-to-End Theorem 1.5

This file eliminates the Schur--Weyl / skew-Specht hypotheses of `Theorem15.lean` by
formalizing from scratch (using only Mathlib and standard Lean axioms):
1. **Finite-group representation theory over `ℂ`:** Maschke's theorem, semisimple
   decomposition into irreducibles, character orthogonality (via Schur's lemma and
   the Reynolds operator), and characterization of isotypic components via central
   idempotents `e_λ = (f^λ / n!) ∑_σ χ^λ(σ) σ`.
2. **Specht modules `SpechtModule λ` for `S_n` (`λ : Nat.Partition n`):** constructed
   via Young symmetrizers `c_λ = a_λ * b_λ ∈ ℂ[S_n]`, proved nonzero, irreducible,
   pairwise non-isomorphic (via Fulton--Harris Lemma 4.23 / 4.26), and complete (via
   `Equiv.Perm.partition_eq_of_isConj` and character orthogonality), together with
   `χ^λ(σ⁻¹) = χ^λ(σ)` (via `Equiv.Perm.cycleType_inv`).
3. **Single-mode isotypic factorization (`single_mode_isotypic_factor`):** for any
   `n, k, a : ℕ`, `α : Nat.Partition a`, `λ : Nat.Partition (k + a)`, applying
   `e_λ ⊗ e_α` to `X ⊗ Id_A^{⊗ a}` (`X ∈ A^{⊗ k}`) decomposes the space into
   `(S_λ A ⊗ M_{λ/α}) ⊗ S_α A^*` tensored with `Id_{M_α}` (plus zero blocks), where
   `S_λ A := Hom_{S_{k+a}}(M_λ, A^{⊗(k+a)})`, `S_α A := Hom_{S_a}(M_α, A^{⊗ a})`, and
   `M_{λ/α} := Hom_{S_a}(M_α, M_λ|_{S_a})`.
4. **End-to-end Theorem 1.5 (`theorem15_end_to_end`):** for every `k ≥ 1`, `a, b, c ≥ 0`,
   partitions `α, β, γ, λ, μ, ν`, and every bipartition `side : Fin 6 → Bool` of the
   six factors of `W_iso`, the classical flattening of
   `Π_iso(T^{⊗ k} ⊗ Id_A^{⊗ a} ⊗ Id_B^{⊗ b} ⊗ Id_C^{⊗ c})` satisfies
   `rank Φ_full(T) = χ_A χ_B χ_C * rank Φ_red(T)` for all `T ∈ ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC}`,
   with `Φ_red(T)` acting on the reduced six-factor space and `χ_D ∈ {1, f^δ}`.
-/

open scoped BigOperators Matrix Kronecker
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Finite-group complex representations, Maschke, and character orthogonality -/

/-- A complex linear representation of a group `G` is a monoid homomorphism `G →* End_ℂ(V)`. -/
abbrev CRep (G V : Type*) [Group G] [AddCommGroup V] [Module ℂ V] := G →* (V →ₗ[ℂ] V)

/-- The subspace of `G`-equivariant linear maps `V → W`. -/
def EqHom {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρV : CRep G V) (ρW : CRep G W) : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := {f | ∀ g x, f (ρV g x) = ρW g (f x)}
  add_mem' hf hg g x := by simp [hf g x, hg g x]
  zero_mem' g x := by simp
  smul_mem' c f hf g x := by simp [hf g x]

/-- Character of a finite-dimensional complex representation. -/
def repChar {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : CRep G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

/-- Irreducibility of a complex representation (matches `Theorem15.lean`). -/
def IsIrrep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : CRep G V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule ℂ V, (∀ g x, x ∈ S → ρ g x ∈ S) → S = ⊥ ∨ S = ⊤

/-- Two representations are isomorphic if there is a `G`-equivariant `ℂ`-linear equivalence. -/
def RepIso {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρV : CRep G V) (ρW : CRep G W) : Prop :=
  ∃ φ : V ≃ₗ[ℂ] W, ∀ g x, φ (ρV g x) = ρW g (φ x)

/-- Restriction of a representation to a `G`-invariant subspace. -/
def subRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : CRep G V) (S : Submodule ℂ V) (hS : ∀ g x, x ∈ S → ρ g x ∈ S) : CRep G S where
  toFun g := (ρ g).restrict (fun x hx => hS g x hx)
  map_one' := by ext ⟨x, hx⟩; simp
  map_mul' g h := by ext ⟨x, hx⟩; simp

lemma repChar_conj {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep G V) (g h : G) :
    repChar ρ (h * g * h⁻¹) = repChar ρ g := by
  simp only [repChar, map_mul]
  rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma repChar_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep G V) :
    repChar ρ 1 = (Module.finrank ℂ V : ℂ) := by
  simp [repChar]

lemma repChar_of_iso {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρV : CRep G V} {ρW : CRep G W} (h : RepIso ρV ρW) :
    repChar ρV = repChar ρW := by
  obtain ⟨φ, hφ⟩ := h
  funext g
  simp only [repChar]
  have heq : ρV g = φ.symm.toLinearMap ∘ₗ (ρW g ∘ₗ φ.toLinearMap) := by
    ext x; simp [← hφ g x]
  rw [heq, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hid : φ.toLinearMap ∘ₗ φ.symm.toLinearMap = LinearMap.id := by ext y; simp
  rw [hid, LinearMap.comp_id]

/-- Reynolds average `|G|⁻¹ ∑_g ρW g ∘ f ∘ ρV g⁻¹` is `G`-equivariant. -/
def reynolds {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : CRep G V) (ρW : CRep G W) (f : V →ₗ[ℂ] W) : V →ₗ[ℂ] W :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρW g ∘ₗ f ∘ₗ ρV g⁻¹

lemma reynolds_equiv {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : CRep G V) (ρW : CRep G W) (f : V →ₗ[ℂ] W) (h : G) (x : V) :
    reynolds ρV ρW f (ρV h x) = ρW h (reynolds ρV ρW f x) := by
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
  congr 2; group

/-- Maschke's theorem for finite-group complex representations. -/
lemma maschke_compl {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : CRep G V) (U : Submodule ℂ V) (hU : ∀ g x, x ∈ U → ρ g x ∈ U) :
    ∃ W : Submodule ℂ V, (∀ g x, x ∈ W → ρ g x ∈ W) ∧ IsCompl U W := by
  classical
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  let π : V →ₗ[ℂ] V := U.subtype ∘ₗ Submodule.linearProjOfIsCompl U U' hUU'
  have hπ_U : ∀ u ∈ U, π u = u := fun u hu => by
    simp [π, Submodule.linearProjOfIsCompl_apply_left hUU' ⟨u, hu⟩]
  have hπ_mem : ∀ v : V, π v ∈ U := fun v => (Submodule.linearProjOfIsCompl U U' hUU' v).2
  let P : V →ₗ[ℂ] V := reynolds ρ ρ π
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP_U : ∀ u ∈ U, P u = u := by
    intro u hu
    simp only [P, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (π (ρ g⁻¹ u)) = u := fun g => by
      rw [hπ_U _ (hU g⁻¹ u hu), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [hterm, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hP_mem : ∀ v : V, P v ∈ U := by
    intro v
    simp only [P, reynolds, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact U.smul_mem _ (U.sum_mem fun g _ => hU g _ (hπ_mem _))
  refine ⟨LinearMap.ker P, ?_, ?_⟩
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [reynolds_equiv, hx, map_zero]
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxU, hxK⟩
      have hx0 : P x = 0 := hxK
      rwa [hP_U x hxU] at hx0
    · rw [Submodule.eq_top_iff']
      intro v
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup (hP_mem v) ?_
      rw [LinearMap.mem_ker, map_sub, hP_U _ (hP_mem v), sub_self]

/-- Any nontrivial invariant subspace contains an irreducible invariant subspace. -/
lemma exists_irrep_sub {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep G V) (U : Submodule ℂ V) (hUne : U ≠ ⊥)
    (hU : ∀ g x, x ∈ U → ρ g x ∈ U) :
    ∃ S : Submodule ℂ V, S ≤ U ∧ ∃ hS : (∀ g x, x ∈ S → ρ g x ∈ S),
      IsIrrep (subRep ρ S hS) := by
  classical
  let P : ℕ → Prop := fun d => ∃ S : Submodule ℂ V, S ≤ U ∧ S ≠ ⊥ ∧
    (∀ g x, x ∈ S → ρ g x ∈ S) ∧ Module.finrank ℂ S = d
  have hex : ∃ d, P d := ⟨Module.finrank ℂ U, U, le_rfl, hUne, hU, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨S, hSU, hSne, hSinv, hSdim⟩ := Nat.find_spec hex
  refine ⟨S, hSU, hSinv, ?_, ?_⟩
  · exact Submodule.nontrivial_iff_ne_bot.mpr hSne
  · intro T hTinv
    by_contra hboth
    push_neg at hboth
    let T' : Submodule ℂ V := T.map S.subtype
    have hT'ne : T' ≠ ⊥ := by
      intro h; apply hboth.1; rw [Submodule.eq_bot_iff]
      intro x hx
      have : (x : V) ∈ T' := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact Subtype.ext this
    have hT'lt : T' < S := lt_of_le_of_ne (Submodule.map_subtype_le S T) fun heq => by
      apply hboth.2; rw [Submodule.eq_top_iff']
      intro x
      have hx : (x : V) ∈ T' := heq.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [Subtype.ext hyx] at hy
    have hT'inv : ∀ g x, x ∈ T' → ρ g x ∈ T' := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨(subRep ρ S hSinv g) x, hTinv g x hx, rfl⟩
    have hlt_dim : Module.finrank ℂ T' < d₀ := by
      dsimp only [d₀]; rw [← hSdim]; exact Submodule.finrank_lt_finrank_of_lt hT'lt
    exact Nat.find_min hex hlt_dim ⟨T', hT'lt.le.trans hSU, hT'ne, hT'inv, rfl⟩

open Classical in
/-- Character orthogonality for finite-group irreducible representations over `ℂ`. -/
lemma char_ortho {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : CRep G V) (ρW : CRep G W) (hV : IsIrrep ρV) (hW : IsIrrep ρW) :
    ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, repChar ρW g * repChar ρV g⁻¹ =
      if RepIso ρV ρW then 1 else 0 := by
  classical
  haveI : Nontrivial V := hV.1
  haveI : Nontrivial W := hW.1
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let bV := Module.finBasis ℂ V
  let bW := Module.finBasis ℂ W
  have htrV : ∀ g : G, repChar ρV g = ∑ i, bV.repr (ρV g (bV i)) i := fun g => by
    rw [repChar, LinearMap.trace_eq_matrix_trace ℂ bV, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have htrW : ∀ g : G, repChar ρW g = ∑ j, bW.repr (ρW g (bW j)) j := fun g => by
    rw [repChar, LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace]
    simp only [Matrix.diag, LinearMap.toMatrix_apply]
  let E (j : Fin (Module.finrank ℂ W)) (i : Fin (Module.finrank ℂ V)) : V →ₗ[ℂ] W :=
    LinearMap.smulRight (bV.coord i) (bW j)
  have hrey_entry : ∀ i j i' j', bW.repr (reynolds ρV ρW (E j i) (bV i')) j' =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, bW.repr (ρW g (bW j)) j' * bV.repr (ρV g⁻¹ (bV i')) i := by
    intro i j i' j'
    simp only [reynolds, E, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, Module.Basis.coord_apply, map_smul, map_sum, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum, Finset.sum_apply, mul_comm]
  split_ifs with hiso
  · rw [← repChar_of_iso hiso]
    -- Reduce to `V = W`.
    let EV (i j : Fin (Module.finrank ℂ V)) : V →ₗ[ℂ] V :=
      LinearMap.smulRight (bV.coord j) (bV i)
    have hd_pos : 0 < Module.finrank ℂ V := Module.finrank_pos
    have hd_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hcoeff : ∀ i j, reynolds ρV ρV (EV i j) =
        ((if i = j then (1 : ℂ) else 0) / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
      intro i j
      obtain ⟨c, hc, _⟩ := schur_end_scalar (fun g => ρV g) hV.2 (reynolds ρV ρV (EV i j))
        (reynolds_equiv ρV ρV (EV i j))
      have htr1 : LinearMap.trace ℂ V (reynolds ρV ρV (EV i j)) = c * (Module.finrank ℂ V : ℂ) := by
        rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul]
      have htr2 : LinearMap.trace ℂ V (reynolds ρV ρV (EV i j)) = if i = j then 1 else 0 := by
        simp only [reynolds, map_smul, map_sum, smul_eq_mul]
        have hg : ∀ g : G, LinearMap.trace ℂ V (ρV g ∘ₗ EV i j ∘ₗ ρV g⁻¹) =
            LinearMap.trace ℂ V (EV i j) := fun g => by
          rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← Module.End.mul_eq_comp (ρV g⁻¹),
            ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id, LinearMap.comp_id]
        simp only [hg, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
        rw [LinearMap.trace_eq_matrix_trace ℂ bV, Matrix.trace]
        simp only [Matrix.diag, LinearMap.toMatrix_apply, EV, LinearMap.smulRight_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp [Finsupp.single_apply]
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (mem_univ j) h
      have hc_eq : c = (if i = j then 1 else 0) / (Module.finrank ℂ V : ℂ) := by
        rw [eq_div_iff hd_ne, ← htr1, htr2]
      rwa [hc_eq] at hc
    calc (Fintype.card G : ℂ)⁻¹ * ∑ g : G, repChar ρV g * repChar ρV g⁻¹
        = ∑ i, ∑ j, (Fintype.card G : ℂ)⁻¹ * ∑ g : G, bV.repr (ρV g (bV i)) i * bV.repr (ρV g⁻¹ (bV j)) j := by
          simp only [htrV, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
          let e : (G × Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ≃
              (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) × G) :=
            { toFun := fun p => ⟨p.2.2, p.2.1, p.1⟩
              invFun := fun p => ⟨p.2.2, p.2.1, p.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ fun ⟨g, i, j⟩ => by dsimp only [e, Equiv.coe_fn_mk]
      _ = ∑ i, ∑ j, bV.repr (reynolds ρV ρV (EV i j) (bV j)) i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [reynolds, EV, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.smulRight_apply, Module.Basis.coord_apply, map_smul, map_sum, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum, Finset.sum_apply, mul_comm]
      _ = ∑ i, ∑ j, ((if i = j then (1 : ℂ) else 0) / (Module.finrank ℂ V : ℂ)) * (if j = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hcoeff i j]; simp [Finsupp.single_apply]
      _ = ∑ _i : Fin (Module.finrank ℂ V), (1 : ℂ) / (Module.finrank ℂ V : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hm; exact absurd (mem_univ i) hm
      _ = 1 := by simp [div_eq_mul_inv, mul_inv_cancel₀ hd_ne]
  · have hno : ∀ φ : V ≃ₗ[ℂ] W, ¬ ∀ g x, φ (ρV g x) = ρW g (φ x) := fun φ h => hiso ⟨φ, h⟩
    have h0 : ∀ i j, reynolds ρV ρW (E j i) = 0 := fun i j =>
      schur_hom_zero_of_not_iso (fun g => ρV g) (fun g => ρW g) hV.2 hW.2 hno
        (reynolds ρV ρW (E j i)) (reynolds_equiv ρV ρW (E j i))
    have hsum : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, repChar ρW g * repChar ρV g⁻¹ =
        ∑ i, ∑ j, bW.repr (reynolds ρV ρW (E j i) (bV i)) j := by
      simp only [hrey_entry, htrV, htrW, Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
      let e : (G × Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ W)) ≃
          (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ W) × G) :=
        { toFun := fun p => ⟨p.2.1, p.2.2, p.1⟩
          invFun := fun p => ⟨p.2.2, p.1, p.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e _ _ fun ⟨g, i, j⟩ => by dsimp only [e, Equiv.coe_fn_mk]
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h0 i j]; simp

/-! ## Section 2: Young symmetrizers and Specht modules of `S_n` -/

abbrev SymGrp (n : ℕ) := Equiv.Perm (Fin n)
abbrev SymAlg (n : ℕ) := MonoidAlgebra ℂ (SymGrp n)

/-- Sorted descending row lengths of a partition `λ ⊢ n`. -/
def rowLens {n : ℕ} (lam : Nat.Partition n) : List ℕ :=
  lam.parts.sort (· ≥ ·)

private lemma rowLens_sum {n : ℕ} (lam : Nat.Partition n) : (rowLens lam).sum = n := by
  rw [rowLens, ← Multiset.sum_coe, Multiset.sort_eq (r := (· ≥ ·)), lam.parts_sum]

private lemma rowLens_sorted {n : ℕ} (lam : Nat.Partition n) : (rowLens lam).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort lam.parts (· ≥ ·)

private lemma rowLens_pos {n : ℕ} (lam : Nat.Partition n) {x : ℕ} (hx : x ∈ rowLens lam) : 0 < x := by
  have : x ∈ lam.parts := (Multiset.mem_sort (· ≥ ·)).mp hx
  exact lam.parts_pos this

private lemma rowLens_ext {n : ℕ} {lam mu : Nat.Partition n} (h : rowLens lam = rowLens mu) : lam = mu := by
  ext1
  rw [← Multiset.sort_eq (r := (· ≥ ·)) (s := lam.parts), ← Multiset.sort_eq (r := (· ≥ ·)) (s := mu.parts)]
  exact congrArg Multiset.ofList h

private lemma list_getD_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [hi]

private lemma list_getD_of_ge (l : List ℕ) (i : ℕ) (hi : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [hi]

/-- Lexicographic strict order on sorted row lengths (pad with zeros via `getD`). -/
def partGt {n : ℕ} (lam mu : Nat.Partition n) : Prop :=
  ∃ i : ℕ, (∀ j < i, (rowLens lam).getD j 0 = (rowLens mu).getD j 0) ∧
    (rowLens mu).getD i 0 < (rowLens lam).getD i 0

private lemma partGt_trichotomy {n : ℕ} (lam mu : Nat.Partition n) :
    partGt lam mu ∨ lam = mu ∨ partGt mu lam := by
  by_cases heq : ∀ i : ℕ, (rowLens lam).getD i 0 = (rowLens mu).getD i 0
  · refine Or.inr (Or.inl (rowLens_ext ?_))
    have hlen : (rowLens lam).length = (rowLens mu).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 := heq (rowLens lam).length
        rw [list_getD_of_ge _ _ le_rfl, list_getD_of_lt _ _ h] at h1
        have := rowLens_pos mu (List.getElem_mem h); omega
      · have h1 := heq (rowLens mu).length
        rw [list_getD_of_ge _ _ le_rfl, list_getD_of_lt _ _ h] at h1
        have := rowLens_pos lam (List.getElem_mem h); omega
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    have := heq i
    rwa [list_getD_of_lt _ _ h1, list_getD_of_lt _ _ h2] at this
  · push_neg at heq
    classical
    let i := Nat.find heq
    have hi : (rowLens lam).getD i 0 ≠ (rowLens mu).getD i 0 := Nat.find_spec heq
    have hlt : ∀ j < i, (rowLens lam).getD j 0 = (rowLens mu).getD j 0 :=
      fun j hj => not_not.mp (Nat.find_min heq hj)
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hlt j hj).symm, h⟩)
    · exact Or.inl ⟨i, hlt, h⟩

private lemma rowLens_getD_antitone {n : ℕ} (lam : Nat.Partition n) {a b : ℕ} (hab : a ≤ b) :
    (rowLens lam).getD b 0 ≤ (rowLens lam).getD a 0 := by
  by_cases hb : b < (rowLens lam).length
  · have ha : a < (rowLens lam).length := lt_of_le_of_lt hab hb
    rw [list_getD_of_lt _ _ ha, list_getD_of_lt _ _ hb]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (rowLens_sorted lam) a b ha hb hlt
  · rw [list_getD_of_ge _ _ (not_lt.mp hb)]; exact Nat.zero_le _

/-- Cells `(row, col)` of the Young diagram of `lam : Nat.Partition n`. -/
def youngCells {n : ℕ} (lam : Nat.Partition n) : Finset (ℕ × ℕ) :=
  (Finset.range (rowLens lam).length).sigma (fun i => Finset.range ((rowLens lam).getD i 0)) |>.map
    ⟨fun x => (x.1, x.2), fun a b h => by
      cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩

private lemma mem_youngCells {n : ℕ} (lam : Nat.Partition n) (p : ℕ × ℕ) :
    p ∈ youngCells lam ↔ p.2 < (rowLens lam).getD p.1 0 := by
  simp only [youngCells, mem_map, mem_sigma, mem_range, Function.Embedding.coeFn_mk, Sigma.exists]
  constructor
  · rintro ⟨i, j, ⟨_, hj⟩, hij⟩; cases hij; exact hj
  · intro hp
    have hi : p.1 < (rowLens lam).length := by
      by_contra h; rw [list_getD_of_ge _ _ (not_lt.mp h)] at hp; omega
    exact ⟨p.1, p.2, ⟨hi, hp⟩, rfl⟩

private lemma card_youngCells {n : ℕ} (lam : Nat.Partition n) : (youngCells lam).card = n := by
  rw [youngCells, Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_range]
  have hsum : ∀ (l : List ℕ), ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
    intro l
    rw [List.sum_eq_foldr]
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        List.foldr_cons]
      rw [ih]; omega
  rw [hsum, rowLens_sum]

/-- Canonical tableau bijection `Fin n ≃ youngCells lam` (row-major by `orderEmbOfFin`). -/
def canonTab {n : ℕ} (lam : Nat.Partition n) : Fin n ≃ {p : ℕ × ℕ // p ∈ youngCells lam} :=
  Fintype.equivOfCardEq (by simp [card_youngCells])

def tabRow {n : ℕ} (lam : Nat.Partition n) (x : Fin n) : ℕ := (canonTab lam x).1.1
def tabCol {n : ℕ} (lam : Nat.Partition n) (x : Fin n) : ℕ := (canonTab lam x).1.2

def rowSet {n : ℕ} (lam : Nat.Partition n) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => tabRow lam x = i

private lemma card_rowSet {n : ℕ} (lam : Nat.Partition n) (i : ℕ) :
    (rowSet lam i).card = (rowLens lam).getD i 0 := by
  have himg : (rowSet lam i).image (tabCol lam) = Finset.range ((rowLens lam).getD i 0) := by
    ext c; simp only [mem_image, rowSet, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨x, hxr, rfl⟩
      have hm := (mem_youngCells lam (canonTab lam x).1).mp (canonTab lam x).2
      rwa [show (canonTab lam x).1.1 = i from hxr] at hm
    · intro hc
      have hm : (i, c) ∈ youngCells lam := (mem_youngCells lam (i, c)).mpr hc
      refine ⟨(canonTab lam).symm ⟨(i, c), hm⟩, ?_, ?_⟩ <;> simp [tabRow, tabCol]
  have hinj : Set.InjOn (tabCol lam) (rowSet lam i) := by
    intro x hx y hy hxy
    simp only [mem_coe, rowSet, mem_filter, mem_univ, true_and] at hx hy
    exact (canonTab lam).injective (Subtype.ext (Prod.ext (hx.trans hy.symm) hxy))
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

def rowGroup {n : ℕ} (lam : Nat.Partition n) : Subgroup (SymGrp n) where
  carrier := {σ | ∀ x, tabRow lam (σ x) = tabRow lam x}
  mul_mem' := fun {σ τ} hσ hτ x => by simp [hσ (τ x), hτ x]
  one_mem' _ := rfl
  inv_mem' := fun {σ} hσ x => by simpa using (hσ (σ⁻¹ x)).symm

def colGroup {n : ℕ} (lam : Nat.Partition n) : Subgroup (SymGrp n) where
  carrier := {σ | ∀ x, tabCol lam (σ x) = tabCol lam x}
  mul_mem' := fun {σ τ} hσ hτ x => by simp [hσ (τ x), hτ x]
  one_mem' _ := rfl
  inv_mem' := fun {σ} hσ x => by simpa using (hσ (σ⁻¹ x)).symm

private lemma row_inter_col {n : ℕ} (lam : Nat.Partition n) {σ : SymGrp n}
    (hr : σ ∈ rowGroup lam) (hc : σ ∈ colGroup lam) : σ = 1 := by
  ext x
  exact congrArg Fin.val ((canonTab lam).injective (Subtype.ext (Prod.ext (hr x) (hc x))))

open Classical in
def youngA {n : ℕ} (lam : Nat.Partition n) : SymAlg n :=
  ∑ p ∈ Finset.univ.filter (· ∈ rowGroup lam), MonoidAlgebra.single p (1 : ℂ)

open Classical in
def youngB {n : ℕ} (lam : Nat.Partition n) : SymAlg n :=
  ∑ q ∈ Finset.univ.filter (· ∈ colGroup lam), MonoidAlgebra.single q ((Equiv.Perm.sign q : ℤ) : ℂ)

def youngC {n : ℕ} (lam : Nat.Partition n) : SymAlg n :=
  youngA lam * youngB lam

private lemma youngA_mul_single {n : ℕ} (lam : Nat.Partition n) {p : SymGrp n}
    (hp : p ∈ rowGroup lam) : youngA lam * MonoidAlgebra.single p 1 = youngA lam := by
  classical
  simp only [youngA, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
  refine Finset.sum_bij (fun x _ => x * p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (rowGroup lam).mul_mem (mem_filter.mp hx).2 hp⟩
  · intro _ _ _ _ h; exact mul_right_cancel h
  · intro y hy; exact ⟨y * p⁻¹, mem_filter.mpr ⟨mem_univ _, (rowGroup lam).mul_mem (mem_filter.mp hy).2
      ((rowGroup lam).inv_mem hp)⟩, by simp⟩

private lemma single_mul_youngB {n : ℕ} (lam : Nat.Partition n) {q : SymGrp n}
    (hq : q ∈ colGroup lam) :
    MonoidAlgebra.single q 1 * youngB lam = ((Equiv.Perm.sign q : ℤ) : ℂ) • youngB lam := by
  classical
  simp only [youngB, Finset.mul_sum, Finset.smul_sum, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.smul_single, one_mul, smul_eq_mul]
  refine Finset.sum_bij (fun x _ => q * x) ?_ ?_ ?_ ?_
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (colGroup lam).mul_mem hq (mem_filter.mp hx).2⟩
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro y hy; exact ⟨q⁻¹ * y, mem_filter.mpr ⟨mem_univ _, (colGroup lam).mul_mem
      ((colGroup lam).inv_mem hq) (mem_filter.mp hy).2⟩, by simp⟩
  · intro x _; congr 1
    simp only [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc]
    have hsqz : (Equiv.Perm.sign q : ℤ) * (Equiv.Perm.sign q : ℤ) = 1 :=
      congrArg Units.val (Int.units_mul_self (Equiv.Perm.sign q))
    have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
      exact_mod_cast hsqz
    rw [hsq, one_mul]

private lemma youngC_coeff_one {n : ℕ} (lam : Nat.Partition n) : youngC lam 1 = 1 := by
  classical
  have heq : youngC lam = ∑ p ∈ Finset.univ.filter (· ∈ rowGroup lam),
      ∑ q ∈ Finset.univ.filter (· ∈ colGroup lam),
        MonoidAlgebra.single (p * q) ((Equiv.Perm.sign q : ℤ) : ℂ) := by
    simp only [youngC, youngA, youngB, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    rw [Finset.sum_comm]
  rw [heq]
  have hsum_app : ∀ (s : Finset (SymGrp n)) (f : SymGrp n → SymAlg n),
      (∑ i ∈ s, f i) 1 = ∑ i ∈ s, f i 1 := fun s f => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (f a 1 + ·) ih
  rw [hsum_app]
  simp_rw [hsum_app]
  have hsing : ∀ (σ : SymGrp n) (c : ℂ), MonoidAlgebra.single σ c 1 = if σ = 1 then c else 0 :=
    fun σ c => MonoidAlgebra.single_apply
  simp_rw [hsing]
  rw [Finset.sum_eq_single (1 : SymGrp n)]
  · rw [Finset.sum_eq_single (1 : SymGrp n)]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ _, (colGroup lam).one_mem⟩) h
  · intro p hp hp1
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [if_neg]; intro hpq
    have hqin : p⁻¹ ∈ colGroup lam := by
      have : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
      rw [← this]; exact (mem_filter.mp hq).2
    exact hp1 (inv_injective (by simpa using row_inter_col lam ((rowGroup lam).inv_mem (mem_filter.mp hp).2) hqin))
  · intro h; exact absurd (mem_filter.mpr ⟨mem_univ _, (rowGroup lam).one_mem⟩) h

/-- Fulton--Harris combinatorial alignment lemma (Lemmas 4.23 and 4.26): if `h` sends no two
elements of the same row of `lam` into the same column of `mu`, then whenever `lam` and `mu`
agree on rows `< k`, there exists `q ∈ colGroup mu` placing every row `j < k` of `lam` into
row `j` of `mu`, and moreover `rowLens lam[k] ≤ rowLens mu[k]`. -/
private lemma young_align_ind {n : ℕ} (lam mu : Nat.Partition n) (h : SymGrp n)
    (hsep : ∀ x y : Fin n, x ≠ y → tabRow lam x = tabRow lam y → tabCol mu (h x) ≠ tabCol mu (h y)) :
    ∀ k : ℕ, (∀ j < k, (rowLens lam).getD j 0 = (rowLens mu).getD j 0) →
      ∃ q : SymGrp n, q ∈ colGroup mu ∧ ∀ j < k, ∀ x : Fin n, tabRow lam x = j → tabRow mu (q (h x)) = j := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, (colGroup mu).one_mem, fun j hj => by omega⟩
  | succ k ih =>
    intro hagree
    obtain ⟨q₀, hq₀, hprev⟩ := ih fun j hj => hagree j (by omega)
    have hprev_iff : ∀ j < k, ∀ x : Fin n, tabRow mu (q₀ (h x)) = j → tabRow lam x = j := by
      intro j hj x hx
      have hmaps : (rowSet lam j).image (fun y => q₀ (h y)) ⊆ rowSet mu j := by
        intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hprev j hj y (mem_filter.mp hy).2⟩
      have heq : (rowSet lam j).image (fun y => q₀ (h y)) = rowSet mu j := by
        refine Finset.eq_of_subset_of_card_le hmaps ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => h.injective (q₀.injective hab)),
          card_rowSet, card_rowSet, hagree j (by omega)]
      have hmem : q₀ (h x) ∈ (rowSet lam j).image (fun y => q₀ (h y)) :=
        heq.symm ▸ mem_filter.mpr ⟨mem_univ _, hx⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
      have : y = x := h.injective (q₀.injective hyx)
      exact this ▸ (mem_filter.mp hy).2
    -- Build vertical swaps inside each column of `mu` for elements `x ∈ rowSet lam k`.
    have hcol_inj : ∀ x y : Fin n, x ∈ rowSet lam k → y ∈ rowSet lam k →
        tabCol mu (q₀ (h x)) = tabCol mu (q₀ (h y)) → x = y := by
      intro x y hx hy hcc
      by_contra hne
      rw [hq₀ (h x), hq₀ (h y)] at hcc
      exact hsep x y hne ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hcc
    have hstep : ∀ S : Finset (Fin n), S ⊆ rowSet lam k →
        ∃ q₁ : SymGrp n, q₁ ∈ colGroup mu ∧
          (∀ z : Fin n, tabRow mu z < k → q₁ z = z) ∧
          (∀ x ∈ S, tabRow mu (q₁ (q₀ (h x))) = k) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact ⟨1, (colGroup mu).one_mem, fun _ _ => rfl, fun _ hx => by simp at hx⟩
      | @insert x₀ S hx₀ ihS =>
        intro hsub
        obtain ⟨q₁, hq₁, hfix, hS⟩ := ihS (fun y hy => hsub (mem_insert_of_mem hy))
        have hx₀k : x₀ ∈ rowSet lam k := hsub (mem_insert_self x₀ S)
        set z := q₁ (q₀ (h x₀))
        set c := tabCol mu z
        have hc_eq : c = tabCol mu (q₀ (h x₀)) := hq₁ _
        have hz_ge : k ≤ tabRow mu z := by
          by_contra hlt
          push_neg at hlt
          have hpre : tabRow mu (q₀ (h x₀)) < k := by
            by_contra hge; push_neg at hge
            have : q₁⁻¹ z = z := by
              have hf := hfix z hlt
              exact q₁.injective (by simpa using hf.symm)
            have heqz : q₀ (h x₀) = z := by simpa [z] using this
            rw [heqz] at hge; omega
          have := hprev_iff _ hpre x₀ rfl
          have := (mem_filter.mp hx₀k).2
          omega
        have hcell_kc : (k, c) ∈ youngCells mu := by
          rw [mem_youngCells]
          have hm := (mem_youngCells mu (canonTab mu z).1).mp (canonTab mu z).2
          exact lt_of_lt_of_le hm (rowLens_getD_antitone mu hz_ge)
        let w : Fin n := (canonTab mu).symm ⟨(k, c), hcell_kc⟩
        have hwr : tabRow mu w = k := by simp [w, tabRow]
        have hwc : tabCol mu w = c := by simp [w, tabCol]
        let sw : SymGrp n := Equiv.swap z w
        have hsw_col : sw ∈ colGroup mu := by
          intro u
          by_cases huz : u = z
          · subst huz; simp [sw, hwc, c]
          · by_cases huw : u = w
            · subst huw; simp [sw, hwc, c]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne huz huw]
        refine ⟨sw * q₁, (colGroup mu).mul_mem hsw_col hq₁, ?_, ?_⟩
        · intro u hu
          simp only [Equiv.Perm.mul_apply, hfix u hu]
          have huz : u ≠ z := fun heq => by rw [heq] at hu; omega
          have huw : u ≠ w := fun heq => by rw [heq] at hu; omega
          exact Equiv.swap_apply_of_ne_of_ne huz huw
        · intro y hy
          simp only [mem_insert] at hy
          rcases hy with rfl | hyS
          · simp [sw, z, hwr]
          · have hyk : y ∈ rowSet lam k := hsub (mem_insert_of_mem hyS)
            have hne_c : tabCol mu (q₁ (q₀ (h y))) ≠ c := by
              rw [hq₁, hc_eq]
              intro heq; exact hx₀ ((hcol_inj y x₀ hyk hx₀k heq) ▸ hyS)
            have hnez : q₁ (q₀ (h y)) ≠ z := fun heq => hne_c (by rw [heq])
            have hnew : q₁ (q₀ (h y)) ≠ w := fun heq => hne_c (by rw [heq, hwc])
            simp only [Equiv.Perm.mul_apply, sw, Equiv.swap_apply_of_ne_of_ne hnez hnew]
            exact hS y hyS
    obtain ⟨q₁, hq₁, hfix, hrowk⟩ := hstep (rowSet lam k) Subset.rfl
    refine ⟨q₁ * q₀, (colGroup mu).mul_mem hq₁ hq₀, ?_⟩
    intro j hj x hx
    simp only [Equiv.Perm.mul_apply]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · have hp := hprev j hlt x hx
      rw [hfix _ (hp.symm ▸ hlt), hp]
    · exact hrowk x (mem_filter.mpr ⟨mem_univ _, hx⟩)

private lemma youngA_single_youngB_of_partGt {n : ℕ} {lam mu : Nat.Partition n}
    (hgt : partGt lam mu) (g : SymGrp n) :
    youngA lam * MonoidAlgebra.single g 1 * youngB mu = 0 := by
  by_cases hpair : ∃ x y : Fin n, x ≠ y ∧ tabRow lam x = tabRow lam y ∧ tabCol mu (g⁻¹ x) = tabCol mu (g⁻¹ y)
  · obtain ⟨x, y, hxy, hrx, hcy⟩ := hpair
    set x' := g⁻¹ x
    set y' := g⁻¹ y
    let t : SymGrp n := Equiv.swap x y
    let s : SymGrp n := Equiv.swap x' y'
    have ht : t ∈ rowGroup lam := by
      intro u
      by_cases hux : u = x
      · subst hux; simp [t, hrx]
      · by_cases huy : u = y
        · subst huy; simp [t, hrx.symm]
        · simp [t, Equiv.swap_apply_of_ne_of_ne hux huy]
    have hs : s ∈ colGroup mu := by
      intro u
      by_cases hux : u = x'
      · subst hux; simp [s, hcy]
      · by_cases huy : u = y'
        · subst huy; simp [s, hcy.symm]
        · simp [s, Equiv.swap_apply_of_ne_of_ne hux huy]
    have htg : t * g = g * s := by
      ext u; congr 1
      change t (g u) = g (s u)
      simp only [t, s, Equiv.swap_apply_def]
      by_cases h1 : g u = x
      · have h1' : u = x' := by dsimp only [x']; rw [← h1]; exact (g.symm_apply_apply u).symm
        rw [if_pos h1, if_pos h1']
        exact (g.apply_symm_apply y).symm
      · by_cases h2 : g u = y
        · have h2' : u = y' := by dsimp only [y']; rw [← h2]; exact (g.symm_apply_apply u).symm
          have hne1' : u ≠ x' := fun h => h1 (by rw [h]; exact g.apply_symm_apply x)
          rw [if_neg h1, if_pos h2, if_neg hne1', if_pos h2']
          exact (g.apply_symm_apply x).symm
        · have hne1' : u ≠ x' := fun h => h1 (by rw [h]; exact g.apply_symm_apply x)
          have hne2' : u ≠ y' := fun h => h2 (by rw [h]; exact g.apply_symm_apply y)
          rw [if_neg h1, if_neg h2, if_neg hne1', if_neg hne2']
    have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (g⁻¹.injective.ne hxy)
    have hneg : youngA lam * MonoidAlgebra.single g 1 * youngB mu =
        -(youngA lam * MonoidAlgebra.single g 1 * youngB mu) := by
      calc youngA lam * MonoidAlgebra.single g 1 * youngB mu
          = (youngA lam * MonoidAlgebra.single t 1) * MonoidAlgebra.single g 1 * youngB mu := by
            rw [youngA_mul_single lam ht]
        _ = youngA lam * (MonoidAlgebra.single t 1 * MonoidAlgebra.single g 1) * youngB mu := by
            simp only [mul_assoc]
        _ = youngA lam * (MonoidAlgebra.single g 1 * MonoidAlgebra.single s 1) * youngB mu := by
            rw [MonoidAlgebra.single_mul_single, htg, ← MonoidAlgebra.single_mul_single]
        _ = youngA lam * MonoidAlgebra.single g 1 * (MonoidAlgebra.single s 1 * youngB mu) := by
            simp only [mul_assoc]
        _ = -(youngA lam * MonoidAlgebra.single g 1 * youngB mu) := by
            rw [single_mul_youngB mu hs, hs_sign]; simp
    have h2 : (2 : ℂ) • (youngA lam * MonoidAlgebra.single g 1 * youngB mu) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · push_neg at hpair
    obtain ⟨i, hagree, hlt⟩ := hgt
    obtain ⟨q, hq, hprev⟩ := young_align_ind lam mu g⁻¹ hpair i hagree
    have hprev_iff : ∀ j < i, ∀ x : Fin n, tabRow mu (q (g⁻¹ x)) = j → tabRow lam x = j := by
      intro j hj x hx
      have hmaps : (rowSet lam j).image (fun y => q (g⁻¹ y)) ⊆ rowSet mu j := by
        intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hprev j hj y (mem_filter.mp hy).2⟩
      have heq := Finset.eq_of_subset_of_card_le hmaps (by
        rw [Finset.card_image_of_injective _ (fun a b hab => g⁻¹.injective (q.injective hab)),
          card_rowSet, card_rowSet, hagree j hj])
      have hmx : q (g⁻¹ x) ∈ rowSet mu j := mem_filter.mpr ⟨mem_univ _, hx⟩
      rw [← heq] at hmx
      obtain ⟨y, hy, hyx⟩ := mem_image.mp hmx
      have hyx' : y = x := g⁻¹.injective (q.injective hyx)
      exact hyx' ▸ (mem_filter.mp hy).2
    have hcol_sub : (rowSet lam i).image (fun x => tabCol mu (q (g⁻¹ x))) ⊆
        Finset.range ((rowLens mu).getD i 0) := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rw [mem_range]
      have hge : i ≤ tabRow mu (q (g⁻¹ x)) := by
        by_contra h; push_neg at h
        have := hprev_iff _ h x rfl
        have := (mem_filter.mp hx).2; omega
      have hm := (mem_youngCells mu (canonTab mu (q (g⁻¹ x))).1).mp (canonTab mu (q (g⁻¹ x))).2
      exact lt_of_lt_of_le hm (rowLens_getD_antitone mu hge)
    have hinj : Set.InjOn (fun x => tabCol mu (q (g⁻¹ x))) (rowSet lam i) := by
      intro x hx y hy hcc
      dsimp only at hcc
      by_contra hne
      have hqx : tabCol mu (q (g⁻¹ x)) = tabCol mu (g⁻¹ x) := hq (g⁻¹ x)
      have hqy : tabCol mu (q (g⁻¹ y)) = tabCol mu (g⁻¹ y) := hq (g⁻¹ y)
      rw [hqx, hqy] at hcc
      exact hpair x y hne ((mem_filter.mp (mem_coe.mp hx)).2.trans (mem_filter.mp (mem_coe.mp hy)).2.symm) hcc
    have hle := Finset.card_le_card hcol_sub
    rw [Finset.card_image_of_injOn hinj, card_rowSet, Finset.card_range] at hle
    omega

private lemma youngA_mul_youngB_of_partGt {n : ℕ} {lam mu : Nat.Partition n}
    (hgt : partGt lam mu) (x : SymAlg n) : youngA lam * x * youngB mu = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | hM g => exact youngA_single_youngB_of_partGt hgt g
  | hadd f g hf hg => rw [mul_add, add_mul, hf, hg, add_zero]
  | hsmul r f hf => rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

private lemma youngA_single_youngB_same {n : ℕ} (lam : Nat.Partition n) (g : SymGrp n) :
    ∃ c : ℂ, youngA lam * MonoidAlgebra.single g 1 * youngB lam = c • youngC lam := by
  by_cases hpair : ∃ x y : Fin n, x ≠ y ∧ tabRow lam x = tabRow lam y ∧ tabCol lam (g⁻¹ x) = tabCol lam (g⁻¹ y)
  · obtain ⟨x, y, hxy, hrx, hcy⟩ := hpair
    set x' := g⁻¹ x
    set y' := g⁻¹ y
    let t : SymGrp n := Equiv.swap x y
    let s : SymGrp n := Equiv.swap x' y'
    have ht : t ∈ rowGroup lam := by
      intro u; by_cases h1 : u = x; · subst h1; simp [t, hrx]
      by_cases h2 : u = y; · subst h2; simp [t, hrx.symm]
      simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hs : s ∈ colGroup lam := by
      intro u; by_cases h1 : u = x'; · subst h1; simp [s, hcy]
      by_cases h2 : u = y'; · subst h2; simp [s, hcy.symm]
      simp [s, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have htg : t * g = g * s := by
      ext u; congr 1
      change t (g u) = g (s u)
      simp only [t, s, Equiv.swap_apply_def]
      by_cases h1 : g u = x
      · have h1' : u = x' := by dsimp only [x']; rw [← h1]; exact (g.symm_apply_apply u).symm
        rw [if_pos h1, if_pos h1']
        exact (g.apply_symm_apply y).symm
      · by_cases h2 : g u = y
        · have h2' : u = y' := by dsimp only [y']; rw [← h2]; exact (g.symm_apply_apply u).symm
          have hne1' : u ≠ x' := fun h => h1 (by rw [h]; exact g.apply_symm_apply x)
          rw [if_neg h1, if_pos h2, if_neg hne1', if_pos h2']
          exact (g.apply_symm_apply x).symm
        · have hne1' : u ≠ x' := fun h => h1 (by rw [h]; exact g.apply_symm_apply x)
          have hne2' : u ≠ y' := fun h => h2 (by rw [h]; exact g.apply_symm_apply y)
          rw [if_neg h1, if_neg h2, if_neg hne1', if_neg hne2']
    have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (g⁻¹.injective.ne hxy)
    have hneg : youngA lam * MonoidAlgebra.single g 1 * youngB lam =
        -(youngA lam * MonoidAlgebra.single g 1 * youngB lam) := by
      calc _ = (youngA lam * MonoidAlgebra.single t 1) * MonoidAlgebra.single g 1 * youngB lam := by
            rw [youngA_mul_single lam ht]
        _ = youngA lam * (MonoidAlgebra.single t 1 * MonoidAlgebra.single g 1) * youngB lam := by
            simp only [mul_assoc]
        _ = youngA lam * (MonoidAlgebra.single g 1 * MonoidAlgebra.single s 1) * youngB lam := by
            rw [MonoidAlgebra.single_mul_single, htg, ← MonoidAlgebra.single_mul_single]
        _ = youngA lam * MonoidAlgebra.single g 1 * (MonoidAlgebra.single s 1 * youngB lam) := by
            simp only [mul_assoc]
        _ = _ := by rw [single_mul_youngB lam hs, hs_sign]; simp
    have h2 : (2 : ℂ) • (youngA lam * MonoidAlgebra.single g 1 * youngB lam) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    exact ⟨0, by rw [zero_smul]; exact (smul_eq_zero.mp h2).resolve_left (by norm_num)⟩
  · push_neg at hpair
    obtain ⟨q, hq, hall⟩ := young_align_ind lam lam g⁻¹ hpair (rowLens lam).length (fun _ _ => rfl)
    have hp : (q * g⁻¹)⁻¹ ∈ rowGroup lam := by
      apply (rowGroup lam).inv_mem
      intro x
      have hlt : tabRow lam x < (rowLens lam).length := by
        by_contra h
        have hm := (mem_youngCells lam (canonTab lam x).1).mp (canonTab lam x).2
        have h0 := list_getD_of_ge (rowLens lam) (tabRow lam x) (not_lt.mp h)
        dsimp only [tabRow] at h0; rw [h0] at hm; omega
      exact hall (tabRow lam x) hlt x rfl
    have hg : g = (q * g⁻¹)⁻¹ * q := by group
    refine ⟨((Equiv.Perm.sign q : ℤ) : ℂ), ?_⟩
    conv_lhs => rw [hg]
    calc youngA lam * MonoidAlgebra.single ((q * g⁻¹)⁻¹ * q) 1 * youngB lam
        = youngA lam * (MonoidAlgebra.single (q * g⁻¹)⁻¹ 1 * MonoidAlgebra.single q 1) * youngB lam := by
          rw [MonoidAlgebra.single_mul_single, mul_one]
      _ = (youngA lam * MonoidAlgebra.single (q * g⁻¹)⁻¹ 1) * (MonoidAlgebra.single q 1 * youngB lam) := by
          simp only [mul_assoc]
      _ = ((Equiv.Perm.sign q : ℤ) : ℂ) • youngC lam := by
          rw [youngA_mul_single lam hp, single_mul_youngB lam hq, mul_smul_comm, youngC]

private lemma youngC_mul_youngC {n : ℕ} (lam : Nat.Partition n) (x : SymAlg n) :
    ∃ c : ℂ, youngC lam * x * youngC lam = c • youngC lam := by
  have hall : ∀ y : SymAlg n, ∃ c : ℂ, youngA lam * y * youngB lam = c • youngC lam := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | hM g => exact youngA_single_youngB_same lam g
    | hadd f g hf hg =>
      obtain ⟨cf, hcf⟩ := hf; obtain ⟨cg, hcg⟩ := hg
      exact ⟨cf + cg, by rw [mul_add, add_mul, hcf, hcg, add_smul]⟩
    | hsmul r f hf =>
      obtain ⟨cf, hcf⟩ := hf
      exact ⟨r * cf, by rw [mul_smul_comm, smul_mul_assoc, hcf, mul_smul]⟩
  obtain ⟨c, hc⟩ := hall (youngB lam * x * youngA lam)
  exact ⟨c, by simpa only [youngC, mul_assoc] using hc⟩

private lemma youngC_sq_ne_zero {n : ℕ} (lam : Nat.Partition n) :
    ∃ c : ℂ, c ≠ 0 ∧ youngC lam * youngC lam = c • youngC lam := by
  obtain ⟨c, hc⟩ := youngC_mul_youngC lam 1
  rw [mul_one] at hc
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  let Rc : SymAlg n →ₗ[ℂ] SymAlg n := LinearMap.mulRight ℂ (youngC lam)
  have htr : LinearMap.trace ℂ (SymAlg n) Rc = (Fintype.card (SymGrp n) : ℂ) := by
    let b : Module.Basis (SymGrp n) ℂ (SymAlg n) := Finsupp.basisSingleOne
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    have hdiag : ∀ σ : SymGrp n, (LinearMap.toMatrix b b Rc) σ σ = 1 := by
      intro σ
      rw [LinearMap.toMatrix_apply]
      dsimp only [b, Rc]
      rw [Finsupp.basisSingleOne_repr]
      change (MonoidAlgebra.single σ (1 : ℂ) * youngC lam) σ = 1
      have hmul : (MonoidAlgebra.single σ (1 : ℂ) * youngC lam) σ = youngC lam 1 := by
        rw [MonoidAlgebra.mul_apply, Finsupp.sum_single_index (by simp)]
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        rw [Finset.sum_eq_single (1 : SymGrp n)]
        · simp
        · intro τ _ hτ; simp [hτ]
        · intro hm; exact absurd (mem_univ 1) hm
      rw [hmul, youngC_coeff_one]
    simp [Matrix.diag, hdiag]
  have htr0 : LinearMap.trace ℂ (SymAlg n) Rc = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, by
      apply LinearMap.ext; intro x
      change (x * youngC lam) * youngC lam = 0; rw [mul_assoc, hc, mul_zero]⟩).eq_zero
  rw [htr] at htr0
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htr0

/-- The Specht module `M_λ := ℂ[S_n] · c_λ` as a `ℂ`-subspace of `ℂ[S_n]`. -/
def spechtSub {n : ℕ} (lam : Nat.Partition n) : Submodule ℂ (SymAlg n) where
  carrier := {y | ∃ x : SymAlg n, y = x * youngC lam}
  add_mem' := by rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, (add_mul x₁ x₂ _).symm⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨x, rfl⟩; exact ⟨c • x, by simp⟩

/-- Left regular `S_n`-action on `spechtSub lam`. -/
def spechtRep {n : ℕ} (lam : Nat.Partition n) : CRep (SymGrp n) (spechtSub lam) where
  toFun σ :=
    { toFun := fun y => ⟨MonoidAlgebra.single σ 1 * y.1, by
        obtain ⟨x, hx⟩ := y.2; exact ⟨MonoidAlgebra.single σ 1 * x, by rw [hx, mul_assoc]⟩⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (mul_smul_comm _ _ _) }
  map_one' := by ext ⟨y, _⟩; simp
  map_mul' σ τ := by ext ⟨y, _⟩; simp [mul_assoc]

/-- Dimension `f^λ = dim_ℂ M_λ` of the Specht module for `λ ⊢ n`. -/
def spechtDim {n : ℕ} (lam : Nat.Partition n) : ℕ :=
  Module.finrank ℂ (spechtSub lam)

/-- Regular representation `S_n` on `ℂ[S_n]`. -/
private def regRep (n : ℕ) : CRep (SymGrp n) (SymAlg n) where
  toFun σ := LinearMap.mulLeft ℂ (MonoidAlgebra.single σ 1)
  map_one' := by ext x; simp
  map_mul' σ τ := by ext x; simp [MonoidAlgebra.single_mul_single, mul_assoc]

private def mulSpecht {n : ℕ} {lam : Nat.Partition n} (z : SymAlg n) (w : spechtSub lam) :
    spechtSub lam :=
  ⟨z * w.1, by obtain ⟨x, hx⟩ := w.2; exact ⟨z * x, by rw [hx, mul_assoc]⟩⟩

private lemma specht_isIrrep {n : ℕ} (lam : Nat.Partition n) : IsIrrep (spechtRep lam) := by
  have hc_mem : youngC lam ∈ spechtSub lam := ⟨1, by simp⟩
  have hc_ne : youngC lam ≠ 0 := fun h => by
    have := youngC_coeff_one lam; rw [h] at this; simp at this
  refine ⟨⟨⟨⟨youngC lam, hc_mem⟩, 0, fun h => hc_ne (congrArg Subtype.val h)⟩⟩, ?_⟩
  intro S hSinv
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hmul_S : ∀ (z : SymAlg n) (w : spechtSub lam), w ∈ S → mulSpecht z w ∈ S := by
      intro z w hw
      induction z using MonoidAlgebra.induction_on with
      | hM σ => exact hSinv σ w hw
      | hadd a b ha hb =>
        have heq : mulSpecht (a + b) w = mulSpecht a w + mulSpecht b w := Subtype.ext (add_mul a b w.1)
        exact heq ▸ S.add_mem ha hb
      | hsmul r a ha =>
        have heq : mulSpecht (r • a) w = r • mulSpecht a w := Subtype.ext (smul_mul_assoc r a w.1)
        exact heq ▸ S.smul_mem r ha
    have hcS : (⟨youngC lam, hc_mem⟩ : spechtSub lam) ∈ S := by
      by_cases hex : ∃ w ∈ S, youngC lam * w.1 ≠ 0
      · obtain ⟨w, hwS, hne⟩ := hex
        obtain ⟨x, hx⟩ := w.2
        obtain ⟨c, hc⟩ := youngC_mul_youngC lam x
        rw [hx, ← mul_assoc, hc] at hne
        have hc0 : c ≠ 0 := fun h => hne (by rw [h, zero_smul])
        have hcw := hmul_S (c⁻¹ • youngC lam) w hwS
        have heq : mulSpecht (c⁻¹ • youngC lam) w = ⟨youngC lam, hc_mem⟩ := by
          apply Subtype.ext; change (c⁻¹ • youngC lam) * w.1 = youngC lam
          rw [smul_mul_assoc, hx, ← mul_assoc, hc, ← mul_smul, inv_mul_cancel₀ hc0, one_smul]
        exact heq ▸ hcw
      · push_neg at hex
        let S' : Submodule ℂ (SymAlg n) := S.map (spechtSub lam).subtype
        have hS'inv : ∀ σ : SymGrp n, ∀ v ∈ S', regRep n σ v ∈ S' := by
          rintro σ _ ⟨w, hwS, rfl⟩; exact ⟨spechtRep lam σ w, hSinv σ w hwS, rfl⟩
        obtain ⟨W, hWinv, hSW⟩ := maschke_compl (regRep n) S' hS'inv
        have hmul_W : ∀ z : SymAlg n, ∀ u ∈ W, z * u ∈ W := by
          intro z u hu
          induction z using MonoidAlgebra.induction_on with
          | hM σ => exact hWinv σ u hu
          | hadd a b ha hb => rw [add_mul]; exact W.add_mem ha hb
          | hsmul r a ha => rw [smul_mul_assoc]; exact W.smul_mem r ha
        have h1 : (1 : SymAlg n) ∈ S' ⊔ W := hSW.codisjoint.eq_top.symm ▸ Submodule.mem_top
        obtain ⟨e, heS, f, hfW, hef⟩ := Submodule.mem_sup.mp h1
        obtain ⟨w, hwS, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hwe0 : w.1 * e = 0 := by
          obtain ⟨u, huS, rfl⟩ := heS
          obtain ⟨x, hx⟩ := w.2
          simp only [Submodule.coe_subtype, hx, mul_assoc, hex u huS, mul_zero]
        have hwf_eq : w.1 * f = w.1 := by
          have h := congrArg (w.1 * ·) hef
          dsimp only at h
          rw [mul_add, mul_one, hwe0, zero_add] at h; exact h
        have hwfS : w.1 * f ∈ S' := by rw [hwf_eq]; exact ⟨w, hwS, rfl⟩
        have hwfW : w.1 * f ∈ W := hmul_W w.1 f hfW
        have hwf0 : w.1 * f = 0 := by
          have : w.1 * f ∈ S' ⊓ W := ⟨hwfS, hwfW⟩
          rwa [hSW.disjoint.eq_bot, Submodule.mem_bot] at this
        exact absurd (Subtype.ext (hwf_eq.symm.trans hwf0)) hwne
    intro y
    obtain ⟨x, hx⟩ := y.2
    have heq : mulSpecht x ⟨youngC lam, hc_mem⟩ = y := Subtype.ext hx.symm
    exact heq ▸ hmul_S x ⟨youngC lam, hc_mem⟩ hcS

lemma spechtDim_pos {n : ℕ} (lam : Nat.Partition n) : 1 ≤ spechtDim lam := by
  haveI : Nontrivial (spechtSub lam) := (specht_isIrrep lam).1
  exact Module.finrank_pos

private lemma specht_not_iso {n : ℕ} {lam mu : Nat.Partition n} (hne : lam ≠ mu) :
    ¬ RepIso (spechtRep lam) (spechtRep mu) := by
  have hdir : ∀ {a b : Nat.Partition n}, partGt a b → ¬ RepIso (spechtRep a) (spechtRep b) := by
    rintro a b hgt ⟨φ, hφ⟩
    have hmul_φ : ∀ (z : SymAlg n) (w : spechtSub a), (φ (mulSpecht z w)).1 = z * (φ w).1 := by
      intro z w
      induction z using MonoidAlgebra.induction_on with
      | hM σ => exact congrArg Subtype.val (hφ σ w)
      | hadd u v hu hv =>
        have heq : mulSpecht (u + v) w = mulSpecht u w + mulSpecht v w := Subtype.ext (add_mul u v w.1)
        rw [heq, map_add, Submodule.coe_add, hu, hv, add_mul]
      | hsmul r u hu =>
        have heq : mulSpecht (r • u) w = r • mulSpecht u w := Subtype.ext (smul_mul_assoc r u w.1)
        rw [heq, map_smul, SetLike.val_smul, hu, smul_mul_assoc]
    obtain ⟨c, hc0, hcsq⟩ := youngC_sq_ne_zero a
    have hca : youngC a ∈ spechtSub a := ⟨1, by simp⟩
    obtain ⟨y, hy⟩ := (φ ⟨youngC a, hca⟩).2
    have hval : c • (φ ⟨youngC a, hca⟩).1 = 0 := by
      have h1 := hmul_φ (youngC a) ⟨youngC a, hca⟩
      have h2 : mulSpecht (youngC a) ⟨youngC a, hca⟩ = c • ⟨youngC a, hca⟩ := Subtype.ext hcsq
      rw [h2, map_smul, SetLike.val_smul] at h1
      have hzero : youngC a * (y * youngC b) = 0 := by
        calc youngC a * (y * youngC b) = youngA a * (youngB a * y * youngA b) * youngB b := by
              simp only [youngC, mul_assoc]
          _ = 0 := youngA_mul_youngB_of_partGt hgt _
      rw [← hy] at hzero
      exact h1.trans hzero
    have hphi0 : φ ⟨youngC a, hca⟩ = 0 :=
      Subtype.ext ((smul_eq_zero.mp hval).resolve_left hc0)
    have hca0 : (⟨youngC a, hca⟩ : spechtSub a) = 0 := φ.injective (by simpa using hphi0)
    have := youngC_coeff_one a
    rw [show youngC a = 0 from congrArg Subtype.val hca0] at this
    simp at this
  rcases partGt_trichotomy lam mu with h | rfl | h
  · exact hdir h
  · exact absurd rfl hne
  · rintro ⟨φ, hφ⟩
    exact hdir h ⟨φ.symm, fun g y => by
      have := congrArg φ.symm (hφ g (φ.symm y))
      simpa using this.symm⟩

/-- Completeness of Specht modules: every finite-dimensional irreducible `S_n`-module is
isomorphic to `spechtRep lam` for some `lam : Nat.Partition n`. -/
private lemma specht_complete {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep (SymGrp n) V) (hρ : IsIrrep ρ) :
    ∃ lam : Nat.Partition n, RepIso ρ (spechtRep lam) := by
  classical
  let CF : Submodule ℂ (SymGrp n → ℂ) :=
    { carrier := {f | ∀ σ τ : SymGrp n, IsConj σ τ → f σ = f τ}
      add_mem' ha hb σ τ h := by simp [ha σ τ h, hb σ τ h]
      zero_mem' _ _ _ := rfl
      smul_mem' c f hf σ τ h := by simp [hf σ τ h] }
  let castF : (Fintype.card (Fin n)).Partition → Nat.Partition n :=
    fun p => ⟨p.parts, p.parts_pos, by simpa using p.parts_sum⟩
  let toPart : CF →ₗ[ℂ] (Nat.Partition n → ℂ) :=
    { toFun := fun f lam =>
        if h : ∃ σ : SymGrp n, castF (Equiv.Perm.partition σ) = lam then f.1 h.choose else 0
      map_add' := fun f g => by
        ext lam; dsimp only
        by_cases h : ∃ σ : SymGrp n, castF (Equiv.Perm.partition σ) = lam <;> simp [h]
      map_smul' := fun c f => by
        ext lam; dsimp only [RingHom.id_apply, Pi.smul_apply]
        by_cases h : ∃ σ : SymGrp n, castF (Equiv.Perm.partition σ) = lam <;> simp [h] }
  have htoPart_inj : Function.Injective toPart := by
    intro f g hfg
    apply Subtype.ext; funext σ
    have hlam := congrFun hfg (castF (Equiv.Perm.partition σ))
    have hex : ∃ τ : SymGrp n, castF (Equiv.Perm.partition τ) = castF (Equiv.Perm.partition σ) := ⟨σ, rfl⟩
    simp only [toPart, LinearMap.coe_mk, AddHom.coe_mk, hex, ↓reduceDIte] at hlam
    have hpeq : Equiv.Perm.partition hex.choose = Equiv.Perm.partition σ := by
      ext1; exact congrArg (fun q : Nat.Partition n => q.parts) hex.choose_spec
    have hconj := Equiv.Perm.partition_eq_of_isConj.mpr hpeq
    rw [f.2 _ _ hconj, g.2 _ _ hconj] at hlam
    exact hlam
  have hCF_le : Module.finrank ℂ CF ≤ Fintype.card (Nat.Partition n) := by
    have := LinearMap.finrank_le_finrank_of_injective htoPart_inj
    rwa [Module.finrank_pi] at this
  let χ (lam : Nat.Partition n) : CF :=
    ⟨repChar (spechtRep lam), fun σ τ h => by
      obtain ⟨g, rfl⟩ := isConj_iff.mp h
      exact (repChar_conj (spechtRep lam) σ g).symm⟩
  have hli : LinearIndependent ℂ χ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc lam
    have hsum : (Fintype.card (SymGrp n) : ℂ)⁻¹ *
        ∑ g : SymGrp n, (∑ mu, c mu • repChar (spechtRep mu) g) * repChar (spechtRep lam) g⁻¹ = 0 := by
      refine (mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun g _ => ?_)))
      have hg := congrFun (congrArg Subtype.val hc) g
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        ZeroMemClass.coe_zero, Pi.zero_apply] at hg
      rw [hg, zero_mul]
    have hsimp : (Fintype.card (SymGrp n) : ℂ)⁻¹ *
        ∑ g : SymGrp n, (∑ mu, c mu • repChar (spechtRep mu) g) * repChar (spechtRep lam) g⁻¹ = c lam := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ mu : Nat.Partition n,
          ∑ g : SymGrp n, (Fintype.card (SymGrp n) : ℂ)⁻¹ * (c mu • repChar (spechtRep mu) g * repChar (spechtRep lam) g⁻¹) =
            c mu * (if RepIso (spechtRep lam) (spechtRep mu) then 1 else 0) := by
        intro mu
        rw [← char_ortho (spechtRep lam) (spechtRep mu) (specht_isIrrep lam) (specht_isIrrep mu),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by simp only [smul_eq_mul]; ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single lam]
      · have hrefl : RepIso (spechtRep lam) (spechtRep lam) := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
        simp only [hrefl, ↓reduceIte, mul_one]
      · intro mu _ hne; simp [specht_not_iso hne.symm]
      · intro h; exact absurd (mem_univ lam) h
    exact hsimp.symm.trans hsum
  have hspan : Submodule.span ℂ (Set.range χ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_span_eq_card hli]; exact hCF_le))
  by_contra hnone
  push_neg at hnone
  let χV : CF := ⟨repChar ρ, fun σ τ h => by
    obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (repChar_conj ρ σ g).symm⟩
  have hmem : χV ∈ Submodule.span ℂ (Set.range χ) := hspan.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have horth1 := char_ortho ρ ρ hρ hρ
  simp only [show RepIso ρ ρ from ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩, ↓reduceIte] at horth1
  have horth0 : (Fintype.card (SymGrp n) : ℂ)⁻¹ * ∑ g : SymGrp n, repChar ρ g * repChar ρ g⁻¹ = 0 := by
    have hrew : ∀ g : SymGrp n, repChar ρ g = ∑ lam, c lam * repChar (spechtRep lam) g := by
      intro g
      have hg := congrFun (congrArg Subtype.val hc) g
      simpa [χ, χV, smul_eq_mul] using hg.symm
    have hrew' : ∀ g : SymGrp n, repChar ρ g * repChar ρ g⁻¹ =
        ∑ lam, c lam * (repChar (spechtRep lam) g * repChar ρ g⁻¹) := fun g => by
      rw [hrew g, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hrew', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hl := char_ortho ρ (spechtRep lam) hρ (specht_isIrrep lam)
    simp only [hnone lam, ↓reduceIte] at hl
    calc ∑ g : SymGrp n, (Fintype.card (SymGrp n) : ℂ)⁻¹ * (c lam * (repChar (spechtRep lam) g * repChar ρ g⁻¹))
        = c lam * ((Fintype.card (SymGrp n) : ℂ)⁻¹ * ∑ g : SymGrp n, repChar (spechtRep lam) g * repChar ρ g⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hl, mul_zero]
  rw [horth1] at horth0
  exact one_ne_zero horth0

/-- In `S_n`, `χ^λ(σ⁻¹) = χ^λ(σ)` because `σ⁻¹` is conjugate to `σ`. -/
lemma spechtChar_inv {n : ℕ} (lam : Nat.Partition n) (σ : SymGrp n) :
    repChar (spechtRep lam) σ⁻¹ = repChar (spechtRep lam) σ := by
  have hc : IsConj σ⁻¹ σ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ)
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  conv_rhs => rw [← hg]
  exact (repChar_conj (spechtRep lam) σ⁻¹ g).symm

/-! ## Section 3: Central idempotents `e_λ` and canonical isotypic decomposition -/

/-- Central idempotent `e_λ = (f^λ / n!) ∑_σ χ^λ(σ) ρ(σ)` acting on any `S_n`-module `V`. -/
def centralIdemp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : CRep (SymGrp n) V) (lam : Nat.Partition n) : V →ₗ[ℂ] V :=
  ((spechtDim lam : ℂ) * (Fintype.card (SymGrp n) : ℂ)⁻¹) •
    ∑ σ : SymGrp n, repChar (spechtRep lam) σ • ρ σ

lemma centralIdemp_equiv {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρV : CRep (SymGrp n) V) (ρW : CRep (SymGrp n) W)
    (lam : Nat.Partition n) (φ : V →ₗ[ℂ] W) (hφ : ∀ σ x, φ (ρV σ x) = ρW σ (φ x)) (x : V) :
    φ (centralIdemp ρV lam x) = centralIdemp ρW lam (φ x) := by
  simp only [centralIdemp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hφ]

lemma centralIdemp_comm_rep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : CRep (SymGrp n) V) (lam : Nat.Partition n) (τ : SymGrp n) (x : V) :
    centralIdemp ρ lam (ρ τ x) = ρ τ (centralIdemp ρ lam x) := by
  simp only [centralIdemp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ |>.trans (Equiv.mulLeft τ⁻¹)) _ _ fun σ => ?_
  simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]
  rw [show τ⁻¹ * (σ * τ) = τ⁻¹ * σ * (τ⁻¹)⁻¹ by group, repChar_conj]
  congr 1
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2; group

private lemma centralIdemp_on_specht {n : ℕ} (lam mu : Nat.Partition n) :
    centralIdemp (spechtRep mu) lam = (if lam = mu then (1 : ℂ) else 0) • LinearMap.id := by
  classical
  haveI : Nontrivial (spechtSub mu) := (specht_isIrrep mu).1
  obtain ⟨c, hc, _⟩ := schur_end_scalar (fun σ => spechtRep mu σ) (specht_isIrrep mu).2
    (centralIdemp (spechtRep mu) lam) (centralIdemp_comm_rep (spechtRep mu) lam)
  have htr : LinearMap.trace ℂ (spechtSub mu) (centralIdemp (spechtRep mu) lam) =
      c * (spechtDim mu : ℂ) := by
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul]; rfl
  have htr2 : LinearMap.trace ℂ (spechtSub mu) (centralIdemp (spechtRep mu) lam) =
      (spechtDim lam : ℂ) * (if RepIso (spechtRep lam) (spechtRep mu) then 1 else 0) := by
    rw [← char_ortho (spechtRep lam) (spechtRep mu) (specht_isIrrep lam) (specht_isIrrep mu)]
    simp only [centralIdemp, map_smul, map_sum, smul_eq_mul, repChar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsi := spechtChar_inv lam σ
    simp only [repChar] at hsi
    rw [hsi]; ring
  have hd_ne : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := spechtDim_pos mu; omega)
  have hc_eq : c = if lam = mu then 1 else 0 := by
    split_ifs with heq
    · subst heq
      simp only [show RepIso (spechtRep lam) (spechtRep lam) from ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩,
        ↓reduceIte] at htr2
      rw [mul_comm] at htr2
      exact mul_right_cancel₀ hd_ne (htr.symm.trans htr2)
    · simp only [specht_not_iso heq, ↓reduceIte, mul_zero] at htr2
      exact (mul_eq_zero.mp (htr.symm.trans htr2)).resolve_right hd_ne
  rwa [hc_eq] at hc

/-- Isotypic decomposition of any finite-dimensional `S_n`-module `V` into copies of
`spechtRep δ` (`δ : Nat.Partition n`), under which `centralIdemp ρ α` projects onto `δ = α`. -/
lemma isotypic_decomp.{u} {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep (SymGrp n) V) :
    ∃ (mult : Nat.Partition n → ℕ)
      (Φ : (∀ δ : Nat.Partition n, Fin (mult δ) → spechtSub δ) ≃ₗ[ℂ] V),
      (∀ σ f, ρ σ (Φ f) = Φ (fun δ i => spechtRep δ σ (f δ i))) ∧
      (∀ α f, centralIdemp ρ α (Φ f) = Φ (fun δ i => if δ = α then f δ i else 0)) := by
  classical
  -- Induct on `finrank ℂ V`.
  suffices h : ∀ (d : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (ρU : CRep (SymGrp n) U), Module.finrank ℂ U = d →
      ∃ (mult : Nat.Partition n → ℕ)
        (Φ : (∀ δ : Nat.Partition n, Fin (mult δ) → spechtSub δ) ≃ₗ[ℂ] U),
        (∀ σ f, ρU σ (Φ f) = Φ (fun δ i => spechtRep δ σ (f δ i))) by
    obtain ⟨mult, Φ, hΦ⟩ := h (Module.finrank ℂ V) V ρ rfl
    refine ⟨mult, Φ, hΦ, fun α f => ?_⟩
    have hsum : f = ∑ δ : Nat.Partition n, ∑ i : Fin (mult δ),
        Pi.single δ (Pi.single i (f δ i)) := by
      funext δ' i'
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single δ']
      · simp
      · intro δ _ hne; simp [hne.symm]
      · intro hm; exact absurd (mem_univ δ') hm
    conv_lhs => rw [hsum]
    simp_rw [map_sum]
    have hterm : ∀ δ i, centralIdemp ρ α (Φ (Pi.single δ (Pi.single i (f δ i)))) =
        Φ (Pi.single δ (Pi.single i (if δ = α then f δ i else 0))) := by
      intro δ i
      let emb : spechtSub δ →ₗ[ℂ] V :=
        { toFun := fun v => Φ (Pi.single δ (Pi.single i v))
          map_add' := fun a b => by simp [Pi.single_add]
          map_smul' := fun c a => by simp [Pi.single_smul] }
      have hemb : ∀ σ v, emb (spechtRep δ σ v) = ρ σ (emb v) := by
        intro σ v
        simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, hΦ]
        congr 1; funext δ' i'
        by_cases h1 : δ' = δ
        · subst h1
          by_cases h2 : i' = i
          · subst h2; simp
          · simp [h2]
        · simp [h1]
      have hce := (centralIdemp_equiv (spechtRep δ) ρ α emb hemb (f δ i)).symm
      rw [centralIdemp_on_specht] at hce
      dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at hce
      rw [hce]; by_cases hda : δ = α
      · subst hda; simp
      · simp [hda, Ne.symm hda]
    rw [Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun i _ => hterm δ i]
    simp only [← map_sum]
    congr 1; funext δ' i'
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single δ']
    · simp
    · intro δ _ hne; simp [hne.symm]
    · intro hm; exact absurd (mem_univ δ') hm
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U _ _ _ ρU hd
    by_cases hU0 : (⊤ : Submodule ℂ U) = ⊥
    · refine ⟨fun _ => 0,
        { toFun := fun _ => 0
          invFun := fun _ _ i => Fin.elim0 i
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp
          left_inv := fun _ => by funext _ i; exact Fin.elim0 i
          right_inv := fun u => by
            have : u ∈ (⊥ : Submodule ℂ U) := hU0 ▸ Submodule.mem_top
            exact ((Submodule.mem_bot ℂ).mp this).symm }, fun _ _ => by simp⟩
    · obtain ⟨S, _, hSinv, hSirr⟩ := exists_irrep_sub ρU ⊤ hU0 (fun _ _ _ => Submodule.mem_top)
      obtain ⟨μ, ⟨φS, hφS⟩⟩ := specht_complete (subRep ρU S hSinv) hSirr
      obtain ⟨W, hWinv, hSW⟩ := maschke_compl ρU S hSinv
      have hSpos : 0 < Module.finrank ℂ S := by
        haveI : Nontrivial S := hSirr.1; exact Module.finrank_pos
      have hWlt : Module.finrank ℂ W < d := by
        have := Submodule.finrank_add_eq_of_isCompl hSW; omega
      obtain ⟨mult, ΦW, hΦW⟩ := ih (Module.finrank ℂ W) hWlt W (subRep ρU W hWinv) rfl
      let mult' : Nat.Partition n → ℕ := fun δ => if δ = μ then mult μ + 1 else mult δ
      let eSplit (δ : Nat.Partition n) (f : Fin (mult' δ) → spechtSub δ) : Fin (mult δ) → spechtSub δ :=
        if hδ : δ = μ then fun i => f (Fin.cast (by simp [mult', hδ]) i.succ)
        else fun i => f (Fin.cast (by simp [mult', hδ]) i)
      let eHead (f : ∀ δ, Fin (mult' δ) → spechtSub δ) : spechtSub μ :=
        f μ (Fin.cast (by simp [mult']) (0 : Fin (mult μ + 1)))
      let eCombine (s : spechtSub μ) (g : ∀ δ, Fin (mult δ) → spechtSub δ)
          (δ : Nat.Partition n) (i : Fin (mult' δ)) : spechtSub δ :=
        if hδ : δ = μ then
          hδ ▸ (Fin.cases s (fun j => g μ j) (Fin.cast (by simp [mult', hδ]) i))
        else g δ (Fin.cast (by simp [mult', hδ]) i)
      let Φ : (∀ δ, Fin (mult' δ) → spechtSub δ) ≃ₗ[ℂ] U :=
        { toFun := fun f => (φS.symm (eHead f) : U) + (ΦW (fun δ => eSplit δ (f δ)) : U)
          invFun := fun u =>
            let pw := (Submodule.prodEquivOfIsCompl S W hSW).symm u
            eCombine (φS pw.1) (ΦW.symm pw.2)
          map_add' := fun f g => by
            simp only [eHead, eSplit, Pi.add_apply, map_add, Submodule.coe_add]
            have : (fun δ => if hδ : δ = μ then fun i : Fin (mult δ) =>
                f δ (Fin.cast (by simp [mult', hδ]) i.succ) + g δ (Fin.cast (by simp [mult', hδ]) i.succ)
              else fun i => f δ (Fin.cast (by simp [mult', hδ]) i) + g δ (Fin.cast (by simp [mult', hδ]) i)) =
              (fun δ => if hδ : δ = μ then fun i : Fin (mult δ) => f δ (Fin.cast (by simp [mult', hδ]) i.succ)
                else fun i => f δ (Fin.cast (by simp [mult', hδ]) i)) +
              (fun δ => if hδ : δ = μ then fun i : Fin (mult δ) => g δ (Fin.cast (by simp [mult', hδ]) i.succ)
                else fun i => g δ (Fin.cast (by simp [mult', hδ]) i)) := by
              funext δ i; by_cases hδ : δ = μ
              · subst hδ; simp only [↓reduceDIte, Pi.add_apply]
              · simp [hδ]
            rw [this, map_add, Submodule.coe_add]; abel
          map_smul' := fun c f => by
            simp only [RingHom.id_apply, eHead, eSplit, Pi.smul_apply, map_smul, SetLike.val_smul, smul_add]
            congr 1
            have : (fun δ => if hδ : δ = μ then fun i : Fin (mult δ) =>
                c • f δ (Fin.cast (by simp [mult', hδ]) i.succ)
              else fun i => c • f δ (Fin.cast (by simp [mult', hδ]) i)) =
              c • (fun δ => if hδ : δ = μ then fun i : Fin (mult δ) => f δ (Fin.cast (by simp [mult', hδ]) i.succ)
                else fun i => f δ (Fin.cast (by simp [mult', hδ]) i)) := by
              funext δ i; by_cases hδ : δ = μ
              · subst hδ; simp only [↓reduceDIte, Pi.smul_apply]
              · simp [hδ]
            rw [this, map_smul, SetLike.val_smul]
          left_inv := fun f => by
            have hpw : (Submodule.prodEquivOfIsCompl S W hSW).symm
                ((φS.symm (eHead f) : U) + (ΦW (fun δ => eSplit δ (f δ)) : U)) =
                (φS.symm (eHead f), ΦW (fun δ => eSplit δ (f δ))) := by
              apply (Submodule.prodEquivOfIsCompl S W hSW).injective
              rw [LinearEquiv.apply_symm_apply]; rfl
            dsimp only; rw [hpw, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
            funext δ i
            dsimp only [eCombine, eHead, eSplit]
            by_cases hδ : δ = μ
            · subst hδ; simp only [↓reduceDIte]
              have hcast : ∀ (h₁ : mult' δ = mult δ + 1) (h₂ : mult δ + 1 = mult' δ)
                  (k : Fin (mult' δ)),
                  Fin.cases (f δ (Fin.cast h₂ 0)) (fun j => f δ (Fin.cast h₂ j.succ))
                    (Fin.cast h₁ k) = f δ k := by
                intro h₁ h₂ k
                obtain ⟨m, rfl⟩ : ∃ m : Fin (mult δ + 1), k = Fin.cast h₂ m :=
                  ⟨Fin.cast h₁ k, by ext; rfl⟩
                rw [show Fin.cast h₁ (Fin.cast h₂ m) = m from Fin.ext rfl]
                cases m using Fin.cases with
                | zero => rfl
                | succ j => rfl
              exact hcast _ _ i
            · simp [hδ]
          right_inv := fun u => by
            set pw := (Submodule.prodEquivOfIsCompl S W hSW).symm u
            have h1 : eHead (eCombine (φS pw.1) (ΦW.symm pw.2)) = φS pw.1 := by
              simp [eHead, eCombine]
            have h2 : (fun δ => eSplit δ (eCombine (φS pw.1) (ΦW.symm pw.2) δ)) = ΦW.symm pw.2 := by
              funext δ i; simp only [eSplit, eCombine]
              by_cases hδ : δ = μ
              · subst hδ; simp
              · simp [hδ]
            dsimp only; rw [h1, h2, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
            exact (Submodule.prodEquivOfIsCompl S W hSW).apply_symm_apply u }
      refine ⟨mult', Φ, fun σ f => ?_⟩
      simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add]
      have hS_eq : ρU σ (φS.symm (eHead f) : U) = (φS.symm (spechtRep μ σ (eHead f)) : U) := by
        have := congrArg φS.symm (hφS σ (φS.symm (eHead f)))
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at this
        exact congrArg Subtype.val this
      have hW_eq : ρU σ (ΦW (fun δ => eSplit δ (f δ)) : U) =
          (ΦW (fun δ i => spechtRep δ σ (eSplit δ (f δ) i)) : U) :=
        congrArg Subtype.val (hΦW σ (fun δ => eSplit δ (f δ)))
      rw [hS_eq, hW_eq]
      congr 1
      apply congrArg Subtype.val
      apply congrArg ΦW
      funext δ i
      dsimp only [eSplit]; by_cases hδ : δ = μ
      · subst hδ; simp only [↓reduceDIte]
      · simp [hδ]

/-- Multiplicity `mult δ` in `isotypic_decomp` equals `dim_ℂ Hom_{S_n}(M_δ, V)`. -/
lemma mult_eq_finrank_eqHom {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : CRep (SymGrp n) V)
    (mult : Nat.Partition n → ℕ)
    (Φ : (∀ δ : Nat.Partition n, Fin (mult δ) → spechtSub δ) ≃ₗ[ℂ] V)
    (hΦ : ∀ σ f, ρ σ (Φ f) = Φ (fun δ i => spechtRep δ σ (f δ i)))
    (α : Nat.Partition n) :
    mult α = Module.finrank ℂ (EqHom (spechtRep α) ρ) := by
  classical
  haveI : Nontrivial (spechtSub α) := (specht_isIrrep α).1
  let mkHom (v : Fin (mult α) → ℂ) : EqHom (spechtRep α) ρ :=
    ⟨{ toFun := fun x => Φ (Pi.single α (fun i => v i • x))
       map_add' := fun x y => by
         rw [← map_add]; congr 1; funext δ i
         by_cases h : δ = α
         · subst h; rw [Pi.single_eq_same, Pi.add_apply, Pi.add_apply,
             Pi.single_eq_same, Pi.single_eq_same, smul_add]
         · rw [Pi.single_eq_of_ne h, Pi.add_apply, Pi.add_apply,
             Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.zero_apply, add_zero]
       map_smul' := fun c x => by
         dsimp only [RingHom.id_apply]
         rw [← map_smul]; congr 1; funext δ i
         by_cases h : δ = α
         · subst h; rw [Pi.single_eq_same, Pi.smul_apply, Pi.smul_apply,
             Pi.single_eq_same, smul_comm]
         · rw [Pi.single_eq_of_ne h, Pi.smul_apply, Pi.smul_apply,
             Pi.single_eq_of_ne h, Pi.zero_apply, smul_zero] },
     fun σ x => by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [hΦ]; congr 1; funext δ i
       by_cases h : δ = α
       · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_smul]
       · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.zero_apply, map_zero]⟩
  let mkProj (f : EqHom (spechtRep α) ρ) (δ : Nat.Partition n) (i : Fin (mult δ)) :
      spechtSub α →ₗ[ℂ] spechtSub δ :=
    { toFun := fun x => Φ.symm (f.1 x) δ i
      map_add' := fun x y => by rw [map_add, map_add]; rfl
      map_smul' := fun c x => by rw [map_smul, map_smul]; rfl }
  have hmkProj : ∀ f δ i σ x, mkProj f δ i (spechtRep α σ x) = spechtRep δ σ (mkProj f δ i x) := by
    intro f δ i σ x
    have h1 := f.2 σ x
    have h2 : Φ.symm (ρ σ (f.1 x)) = fun δ' j => spechtRep δ' σ (Φ.symm (f.1 x) δ' j) := by
      apply Φ.injective; rw [LinearEquiv.apply_symm_apply, ← hΦ, LinearEquiv.apply_symm_apply]
    dsimp only [mkProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, h2]
  let getCoeff (f : EqHom (spechtRep α) ρ) (i : Fin (mult α)) : ℂ :=
    (schur_end_scalar (fun σ => spechtRep α σ) (specht_isIrrep α).2
      (mkProj f α i) (hmkProj f α i)).choose
  have hgetCoeff : ∀ f i, mkProj f α i = getCoeff f i • LinearMap.id := fun f i =>
    (schur_end_scalar (fun σ => spechtRep α σ) (specht_isIrrep α).2
      (mkProj f α i) (hmkProj f α i)).choose_spec.1
  let eHom : (Fin (mult α) → ℂ) ≃ₗ[ℂ] EqHom (spechtRep α) ρ :=
    { toFun := mkHom
      invFun := getCoeff
      map_add' := fun u v => by
        apply Subtype.ext; apply LinearMap.ext; intro x
        change Φ (Pi.single α (fun i => (u i + v i) • x)) =
          Φ (Pi.single α (fun i => u i • x)) + Φ (Pi.single α (fun i => v i • x))
        rw [← map_add]; congr 1; funext δ i
        by_cases h : δ = α
        · subst h; rw [Pi.single_eq_same, Pi.add_apply, Pi.add_apply,
            Pi.single_eq_same, Pi.single_eq_same, add_smul]
        · rw [Pi.single_eq_of_ne h, Pi.add_apply, Pi.add_apply,
            Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.zero_apply, add_zero]
      map_smul' := fun c u => by
        apply Subtype.ext; apply LinearMap.ext; intro x
        change Φ (Pi.single α (fun i => (c * u i) • x)) = c • Φ (Pi.single α (fun i => u i • x))
        rw [← map_smul]; congr 1; funext δ i
        by_cases h : δ = α
        · subst h; rw [Pi.single_eq_same, Pi.smul_apply, Pi.smul_apply,
            Pi.single_eq_same, mul_smul]
        · rw [Pi.single_eq_of_ne h, Pi.smul_apply, Pi.smul_apply,
            Pi.single_eq_of_ne h, Pi.zero_apply, smul_zero]
      left_inv := fun v => by
        funext i
        obtain ⟨x, hx⟩ := exists_ne (0 : spechtSub α)
        have hx' := LinearMap.congr_fun (hgetCoeff (mkHom v) i) x
        change Φ.symm (Φ (Pi.single α (fun j => v j • x))) α i = getCoeff (mkHom v) i • x at hx'
        rw [LinearEquiv.symm_apply_apply, Pi.single_eq_same] at hx'
        exact (smul_left_injective ℂ hx hx').symm
      right_inv := fun f => by
        apply Subtype.ext; apply LinearMap.ext; intro x
        change Φ (Pi.single α (fun i => getCoeff f i • x)) = f.1 x
        apply Φ.symm.injective
        rw [LinearEquiv.symm_apply_apply]
        funext δ i
        by_cases hδ : δ = α
        · subst hδ
          rw [Pi.single_eq_same]
          exact (LinearMap.congr_fun (hgetCoeff f i) x).symm
        · rw [Pi.single_eq_of_ne hδ, Pi.zero_apply]
          have h0 := schur_hom_zero_of_not_iso (fun σ => spechtRep α σ) (fun σ => spechtRep δ σ)
            (specht_isIrrep α).2 (specht_isIrrep δ).2 (fun φ h => specht_not_iso (Ne.symm hδ) ⟨φ, h⟩)
            (mkProj f δ i) (hmkProj f δ i)
          exact (LinearMap.congr_fun h0 x).symm }
  rw [← LinearEquiv.finrank_eq eHom, Module.finrank_pi, Fintype.card_fin]

/-! ## Section 4: Tensor power `S_m`-action, Schur/skew-Specht spaces, and single-mode factorization -/

/-- Left `S_m`-representation on `(ℂ^n)^{⊗ m} ≅ (Fin m → Fin n) → ℂ` permuting slots. -/
def tensorPowRep (n m : ℕ) : CRep (SymGrp m) ((Fin m → Fin n) → ℂ) where
  toFun σ :=
    { toFun := fun v f => v (f ∘ σ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v f; rfl
  map_mul' σ τ := by ext v f; rfl

/-- Schur space `S_λ(ℂ^n) := Hom_{S_m}(M_λ, (ℂ^n)^{⊗ m})`. -/
abbrev SchurSpace (n m : ℕ) (lam : Nat.Partition m) :=
  EqHom (spechtRep lam) (tensorPowRep n m)

/-- Embedding `S_a ↪ S_{k+a}` acting on the last `a` slots `{k, ..., k + a - 1}`. -/
def embedTail (k a : ℕ) : SymGrp a →* SymGrp (k + a) where
  toFun σ := (Equiv.refl (Fin k)).sumCongr σ |> finSumFinEquiv.permCongr
  map_one' := by ext x; simp
  map_mul' σ τ := by ext x; cases h : finSumFinEquiv.symm x <;> simp [Equiv.permCongr_apply, h]

/-- Restriction of a Specht module `M_λ` (`λ ⊢ k + a`) to the last-`a` subgroup `S_a`. -/
def restrictTailRep {k a : ℕ} (lam : Nat.Partition (k + a)) : CRep (SymGrp a) (spechtSub lam) :=
  (spechtRep lam).comp (embedTail k a)

/-- Skew Specht module `M_{λ/α} := Hom_{S_a}(M_α, M_λ|_{S_a})`. -/
abbrev SkewSpecht {k a : ℕ} (α : Nat.Partition a) (lam : Nat.Partition (k + a)) :=
  EqHom (spechtRep α) (restrictTailRep lam)

/-- Matrix of the central idempotent `e_λ` on `(Fin m → Fin n) → ℂ` in the standard basis. -/
def idempMat (n m : ℕ) (lam : Nat.Partition m) : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  fun x y => centralIdemp (tensorPowRep n m) lam (Pi.single y 1) x

/-- Because `χ^λ(σ⁻¹) = χ^λ(σ)` and permutation matrices are orthogonal, `idempMat` is symmetric. -/
lemma idempMat_transpose (n m : ℕ) (lam : Nat.Partition m) :
    (idempMat n m lam)ᵀ = idempMat n m lam := by
  ext x y
  simp only [Matrix.transpose_apply, idempMat, centralIdemp, tensorPowRep, LinearMap.smul_apply,
    LinearMap.sum_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  congr 1
  let eInv : SymGrp m ≃ SymGrp m :=
    { toFun := fun σ => σ⁻¹, invFun := fun σ => σ⁻¹, left_inv := inv_inv, right_inv := inv_inv }
  refine Fintype.sum_equiv eInv _ _ fun σ => ?_
  dsimp only [eInv, Equiv.coe_fn_mk]
  simp only [spechtChar_inv]
  have heq : (y ∘ σ = x) ↔ (x ∘ (σ⁻¹ : SymGrp m) = y) := by
    constructor
    · intro h; funext i; rw [← h]; simp
    · intro h; funext i; rw [← h]; simp
  change repChar (spechtRep lam) σ * (if y ∘ σ = x then 1 else 0) =
    repChar (spechtRep lam) σ * (if x ∘ (σ⁻¹ : SymGrp m) = y then 1 else 0)
  simp only [heq]

/-- Helper: `e_α` is idempotent: `e_α^2 = e_α`. -/
lemma idempMat_mul_self (n m : ℕ) (lam : Nat.Partition m) :
    idempMat n m lam * idempMat n m lam = idempMat n m lam := by
  classical
  obtain ⟨mult, Φ, _, hΦe⟩ := isotypic_decomp (tensorPowRep n m)
  have hsq : ∀ v, centralIdemp (tensorPowRep n m) lam (centralIdemp (tensorPowRep n m) lam v) =
      centralIdemp (tensorPowRep n m) lam v := by
    intro v
    conv_lhs => rw [← Φ.apply_symm_apply v]
    conv_rhs => rw [← Φ.apply_symm_apply v]
    rw [hΦe, hΦe]; congr 1; ext δ i; split_ifs <;> rfl
  ext x y
  have hmv : ∀ (A : ((Fin m → Fin n) → ℂ) →ₗ[ℂ] ((Fin m → Fin n) → ℂ)) (v : (Fin m → Fin n) → ℂ) z,
      A v z = ∑ u, A (Pi.single u 1) z * v u := by
    intro A v z
    conv_lhs => rw [show v = ∑ u, v u • (Pi.single u (1 : ℂ) : (Fin m → Fin n) → ℂ) from pi_eq_sum_univ' v]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  simp only [Matrix.mul_apply, idempMat, ← hmv, hsq]

/-- Exact index-concatenation map `(Fin k → Fin n) → (Fin a → Fin n) → (Fin (k + a) → Fin n)`. -/
def concatIdx {n k a : ℕ} (g : Fin k → Fin n) (y : Fin a → Fin n) : Fin (k + a) → Fin n :=
  fun i => Sum.elim g y (finSumFinEquiv.symm i)

/-- Single-mode projected slice `M_mode(g) = e_λ · (|g⟩ ⊗ Id_A^{⊗ a}) · e_α^⊤` (with `e_α^⊤ = e_α`). -/
def modeSlice (n k a : ℕ) (α : Nat.Partition a) (lam : Nat.Partition (k + a))
    (g : Fin k → Fin n) : Matrix (Fin (k + a) → Fin n) (Fin a → Fin n) ℂ :=
  fun x y =>
    ∑ x' : Fin (k + a) → Fin n, ∑ y' : Fin a → Fin n,
      idempMat n (k + a) lam x x' * idempMat n a α y y' *
        if x' = concatIdx g y' then 1 else 0

set_option maxHeartbeats 600000 in
/-- Single-mode factorization lemma: for every `n, k, a`, `α ⊢ a`, `λ ⊢ k + a`, the projected
slice `modeSlice n k a α lam g` factors, up to `g`-independent invertible matrices `U_hi, U_lo`
and zero blocks, as `ψ(g) ⊗ I_{f^α}` where `ψ(g)` has size `(dim S_λ A * dim M_{λ/α}) × dim S_α A`. -/
lemma single_mode_isotypic_factor (n k a : ℕ) (α : Nat.Partition a) (lam : Nat.Partition (k + a)) :
    let dHi := Module.finrank ℂ (SchurSpace n (k + a) lam) * Module.finrank ℂ (SkewSpecht α lam)
    let dLo := Module.finrank ℂ (SchurSpace n a α)
    let f := spechtDim α
    ∃ (ZHi ZLo : Type) (_ : Fintype ZHi) (_ : Fintype ZLo) (_ : DecidableEq ZHi) (_ : DecidableEq ZLo)
      (eHi : (Fin (k + a) → Fin n) ≃ (Fin dHi × Fin f) ⊕ ZHi)
      (eLo : (Fin a → Fin n) ≃ (Fin dLo × Fin f) ⊕ ZLo)
      (UHi UHiInv : Matrix (Fin (k + a) → Fin n) (Fin (k + a) → Fin n) ℂ)
      (ULo ULoInv : Matrix (Fin a → Fin n) (Fin a → Fin n) ℂ)
      (ψ : (Fin k → Fin n) → Matrix (Fin dHi) (Fin dLo) ℂ),
      UHi * UHiInv = 1 ∧ UHiInv * UHi = 1 ∧ ULo * ULoInv = 1 ∧ ULoInv * ULo = 1 ∧
      ∀ g : Fin k → Fin n,
        UHi * modeSlice n k a α lam g * ULo =
          Matrix.submatrix (Matrix.fromBlocks (ψ g ⊗ₖ (1 : Matrix (Fin f) (Fin f) ℂ)) 0 0 0) eHi eLo := by
  classical
  set dHi := Module.finrank ℂ (SchurSpace n (k + a) lam) * Module.finrank ℂ (SkewSpecht α lam)
  set dLo := Module.finrank ℂ (SchurSpace n a α)
  set f := spechtDim α
  -- Decompose `A^{⊗ a}`, `A^{⊗(k+a)}`, and `M_λ|_{S_a}`.
  obtain ⟨mLo, ΦLo, hΦLo_r, hΦLo_e⟩ := isotypic_decomp (tensorPowRep n a)
  obtain ⟨mHi, ΦHi, hΦHi_r, hΦHi_e⟩ := isotypic_decomp (tensorPowRep n (k + a))
  obtain ⟨mSk, ΦSk, hΦSk_r, _⟩ := isotypic_decomp (restrictTailRep lam)
  have hmLo : mLo α = dLo := mult_eq_finrank_eqHom _ mLo ΦLo hΦLo_r α
  have hmHi : mHi lam = Module.finrank ℂ (SchurSpace n (k + a) lam) :=
    mult_eq_finrank_eqHom _ mHi ΦHi hΦHi_r lam
  have hmSk : mSk α = Module.finrank ℂ (SkewSpecht α lam) :=
    mult_eq_finrank_eqHom _ mSk ΦSk hΦSk_r α
  -- Bases of all three spaces.
  let bSp (m : ℕ) (δ : Nat.Partition m) := Module.finBasis ℂ (spechtSub δ)
  let ILo := Σ (δ : Nat.Partition a), Fin (mLo δ) × Fin (spechtDim δ)
  let IHi := (Fin (mHi lam) × (Σ δ : Nat.Partition a, Fin (mSk δ) × Fin (spechtDim δ))) ⊕
    (Σ μ : {μ : Nat.Partition (k + a) // μ ≠ lam}, Fin (mHi μ.1) × Fin (spechtDim μ.1))
  -- Linear equivalences identifying the coordinate bases of `A^{⊗ a}` and `A^{⊗(k+a)}`.
  let baseLoEquiv : (ILo → ℂ) ≃ₗ[ℂ] (∀ δ, Fin (mLo δ) → spechtSub δ) :=
    { toFun := fun c δ j => ∑ t, c ⟨δ, j, t⟩ • bSp a δ t
      invFun := fun v ⟨δ, j, t⟩ => (bSp a δ).repr (v δ j) t
      map_add' := fun u v => by funext δ j; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by funext δ j; simp only [RingHom.id_apply, Pi.smul_apply, mul_smul, Finset.smul_sum, smul_eq_mul]
      left_inv := fun c => by funext ⟨δ, j, t⟩; simp [map_sum, map_smul, Finsupp.single_apply]
      right_inv := fun v => by funext δ j; exact (bSp a δ).sum_repr (v δ j) }
  let BLoEquiv : (ILo → ℂ) ≃ₗ[ℂ] ((Fin a → Fin n) → ℂ) := baseLoEquiv.trans ΦLo
  let baseSkEquiv : ((Σ δ : Nat.Partition a, Fin (mSk δ) × Fin (spechtDim δ)) → ℂ) ≃ₗ[ℂ] spechtSub lam :=
    { toFun := fun c => ΦSk (fun δ j => ∑ t, c ⟨δ, j, t⟩ • bSp a δ t)
      invFun := fun v ⟨δ, j, t⟩ => (bSp a δ).repr (ΦSk.symm v δ j) t
      map_add' := fun u v => by
        rw [← map_add]; congr 1; funext δ j; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; funext δ j
        simp only [Pi.smul_apply, mul_smul, Finset.smul_sum, smul_eq_mul]
      left_inv := fun c => by funext ⟨δ, j, t⟩; simp [map_sum, map_smul, Finsupp.single_apply]
      right_inv := fun v => by
        have h : (fun δ j => ∑ t, (bSp a δ).repr (ΦSk.symm v δ j) t • bSp a δ t) = ΦSk.symm v := by
          funext δ j; exact (bSp a δ).sum_repr _
        exact (congrArg ΦSk h).trans (ΦSk.apply_symm_apply v) }
  let baseHiEquiv : (IHi → ℂ) ≃ₗ[ℂ] (∀ μ, Fin (mHi μ) → spechtSub μ) :=
    { toFun := fun c μ j =>
        if hμ : μ = lam then hμ ▸ baseSkEquiv (fun s => c (Sum.inl (hμ ▸ j, s)))
        else ∑ t, c (Sum.inr ⟨⟨μ, hμ⟩, j, t⟩) • bSp (k + a) μ t
      invFun := fun v x => match x with
        | Sum.inl (j, s) => baseSkEquiv.symm (v lam j) s
        | Sum.inr ⟨⟨μ, _⟩, j, t⟩ => (bSp (k + a) μ).repr (v μ j) t
      map_add' := fun u v => by
        funext μ j; dsimp only [Pi.add_apply]
        by_cases hμ : μ = lam
        · subst hμ; simp only [↓reduceDIte]; exact map_add baseSkEquiv (fun s => u (Sum.inl (j, s))) (fun s => v (Sum.inl (j, s)))
        · simp only [hμ, ↓reduceDIte, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        funext μ j; dsimp only [RingHom.id_apply, Pi.smul_apply]
        by_cases hμ : μ = lam
        · subst hμ; simp only [↓reduceDIte]; exact map_smul baseSkEquiv r (fun s => u (Sum.inl (j, s)))
        · simp only [hμ, ↓reduceDIte, mul_smul, Finset.smul_sum, smul_eq_mul]
      left_inv := fun c => by
        funext x; rcases x with ⟨j, s⟩ | ⟨⟨μ, hμ⟩, j, t⟩
        · dsimp only; simp only [↓reduceDIte, LinearEquiv.symm_apply_apply]
        · dsimp only; simp only [hμ, ↓reduceDIte, map_sum, map_smul, Module.Basis.repr_self,
            Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      right_inv := fun v => by
        funext μ j; dsimp only
        by_cases hμ : μ = lam
        · subst hμ; simp only [↓reduceDIte, LinearEquiv.apply_symm_apply]
        · simp only [hμ, ↓reduceDIte]; exact (bSp (k + a) μ).sum_repr (v μ j) }
  let BHiEquiv : (IHi → ℂ) ≃ₗ[ℂ] ((Fin (k + a) → Fin n) → ℂ) := baseHiEquiv.trans ΦHi
  -- Equivariant `S_a`-maps for each `g : Fin k → Fin n` sending `(Fin (mLo α) → M_α) → (Fin (mHi lam * mSk δ) → M_δ)`.
  let prodHi : Fin (mHi lam) × Fin (mSk α) ≃ Fin dHi :=
    finProdFinEquiv.trans (finCongr (by rw [hmHi, hmSk]))
  let prodLo : Fin (mLo α) ≃ Fin dLo := finCongr hmLo
  let eA (g : Fin k → Fin n) (δ : Nat.Partition a) :
      (Fin (mLo α) → spechtSub α) →ₗ[ℂ] (Fin (mHi lam) × Fin (mSk δ) → spechtSub δ) :=
    { toFun := fun u p =>
        let yVec : (Fin a → Fin n) → ℂ := ΦLo (Pi.single α u)
        let xVec : (Fin (k + a) → Fin n) → ℂ := fun x =>
          ∑ y : Fin a → Fin n, if x = concatIdx g y then yVec y else 0
        ΦSk.symm (ΦHi.symm (centralIdemp (tensorPowRep n (k + a)) lam xVec) lam p.1) δ p.2
      map_add' := fun u v => by
        funext ⟨j, r⟩; dsimp only
        have h1 : (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α (u + v)) y else 0) =
            (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α u) y else 0) +
            (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α v) y else 0) := by
          funext x; simp only [Pi.add_apply, Pi.single_add, map_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        rw [h1, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add]; rfl
      map_smul' := fun c u => by
        funext ⟨j, r⟩; dsimp only [RingHom.id_apply]
        have h1 : (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α (c • u)) y else 0) =
            c • (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α u) y else 0) := by
          funext x; simp only [Pi.smul_apply, Pi.single_smul, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        rw [h1, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, map_smul]; rfl }
  have heA_eq : ∀ g δ σ u p, eA g δ (fun j => spechtRep α σ (u j)) p =
      spechtRep δ σ (eA g δ u p) := by
    intro g δ σ u ⟨j, r⟩
    have hLo_s : ΦLo (Pi.single α (fun j' => spechtRep α σ (u j'))) =
        tensorPowRep n a σ (ΦLo (Pi.single α u)) := by
      rw [hΦLo_r]; congr 1; funext δ' j'; by_cases h : δ' = α
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.zero_apply, Pi.single_eq_of_ne h, Pi.zero_apply, map_zero]
    have hlift : ∀ v : (Fin a → Fin n) → ℂ,
        (fun x => ∑ y, if x = concatIdx g y then tensorPowRep n a σ v y else 0) =
          tensorPowRep n (k + a) (embedTail k a σ) (fun x => ∑ y, if x = concatIdx g y then v y else 0) := by
      intro v; funext x
      simp only [tensorPowRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      let eY : (Fin a → Fin n) ≃ (Fin a → Fin n) :=
        { toFun := fun y i => y (σ i), invFun := fun y i => y (σ⁻¹ i),
          left_inv := fun y => by funext i; simp,
          right_inv := fun y => by funext i; simp }
      refine Fintype.sum_equiv eY _ _ fun y => ?_
      change (if x = concatIdx g y then v (y ∘ σ) else 0) =
        (if x ∘ embedTail k a σ = concatIdx g (y ∘ σ) then v (y ∘ σ) else 0)
      refine if_congr ?_ rfl rfl
      constructor
      · intro hx; funext i; rw [Function.comp_apply, hx]
        simp only [concatIdx, embedTail, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
        cases finSumFinEquiv.symm i <;> rfl
      · intro hx; funext i
        have hinv : (embedTail k a σ).symm i = finSumFinEquiv
            (((Equiv.refl (Fin k)).sumCongr σ.symm) (finSumFinEquiv.symm i)) := by
          apply (embedTail k a σ).injective
          rw [(embedTail k a σ).apply_symm_apply]
          simp only [embedTail, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
            Equiv.symm_apply_apply]
          apply finSumFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          cases finSumFinEquiv.symm i <;> simp
        have hi : x i = concatIdx g (y ∘ σ) ((embedTail k a σ).symm i) := by
          have h := congrFun hx ((embedTail k a σ).symm i)
          rwa [Function.comp_apply, (embedTail k a σ).apply_symm_apply] at h
        rw [hi, hinv]
        simp only [concatIdx, Equiv.symm_apply_apply]
        cases finSumFinEquiv.symm i <;> simp
    have hHi_s : ∀ w, ΦHi.symm (tensorPowRep n (k + a) (embedTail k a σ) w) =
        fun μ j' => spechtRep μ (embedTail k a σ) (ΦHi.symm w μ j') := fun w => by
      apply ΦHi.injective; rw [LinearEquiv.apply_symm_apply, ← hΦHi_r, LinearEquiv.apply_symm_apply]
    have hSk_s : ∀ w, ΦSk.symm (restrictTailRep lam σ w) =
        fun δ' r' => spechtRep δ' σ (ΦSk.symm w δ' r') := fun w => by
      apply ΦSk.injective; rw [LinearEquiv.apply_symm_apply, ← hΦSk_r, LinearEquiv.apply_symm_apply]
    dsimp only [eA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hLo_s, hlift, centralIdemp_comm_rep, hHi_s]
    exact congrFun (congrFun (hSk_s (ΦHi.symm (centralIdemp (tensorPowRep n (k + a)) lam
      (fun x => ∑ y, if x = concatIdx g y then ΦLo (Pi.single α u) y else 0)) lam j)) δ) r
  -- Apply `equivariant_tensor_factor` (Theorem15.lean) to each `eA g`.
  haveI : ∀ δ : Nat.Partition a, Nontrivial (spechtSub δ) := fun δ => (specht_isIrrep δ).1
  have hfac : ∀ g : Fin k → Fin n,
      (∀ δ, δ ≠ α → eA g δ = 0) ∧
      ∃ ψg : Matrix (Fin (mHi lam) × Fin (mSk α)) (Fin (mLo α)) ℂ,
        ∀ p u, eA g α u p = ∑ j : Fin (mLo α), ψg p j • u j := by
    intro g
    obtain ⟨hz, ψg, hψg, _⟩ := equivariant_tensor_factor (fun δ σ => spechtRep δ σ)
      (fun δ => (specht_isIrrep δ).2) (fun δ₁ δ₂ hne φ h => specht_not_iso hne ⟨φ, h⟩)
      α (fun δ =>
        (LinearEquiv.funCongrLeft ℂ (spechtSub δ) finProdFinEquiv.symm).toLinearMap ∘ₗ eA g δ)
      (fun δ σ u q => by simpa using heA_eq g δ σ u (finProdFinEquiv.symm q))
    refine ⟨fun δ hne => by
      apply LinearMap.ext; intro u; funext p
      have := LinearMap.congr_fun (hz δ hne) u
      simpa using congrFun this (finProdFinEquiv p),
      fun p j => ψg (finProdFinEquiv p) j, fun p u => by
        simpa using hψg u (finProdFinEquiv p)⟩
  choose hfac0 ψRaw hψRaw using hfac
  -- Partition `IHi` into `(Fin dHi × Fin f) ⊕ ZHi` and `ILo` into `(Fin dLo × Fin f) ⊕ ZLo`.
  let eIHi : IHi ≃ (Fin dHi × Fin f) ⊕
      ((Fin (mHi lam) × (Σ δ : {δ : Nat.Partition a // δ ≠ α}, Fin (mSk δ.1) × Fin (spechtDim δ.1))) ⊕
       (Σ μ : {μ : Nat.Partition (k + a) // μ ≠ lam}, Fin (mHi μ.1) × Fin (spechtDim μ.1))) :=
    { toFun := fun i => match i with
        | Sum.inl (j, ⟨δ, r, t⟩) =>
          if h : δ = α then
            Sum.inl (prodHi (j, Fin.cast (congrArg mSk h) r), Fin.cast (congrArg spechtDim h) t)
          else Sum.inr (Sum.inl (j, ⟨⟨δ, h⟩, r, t⟩))
        | Sum.inr rest => Sum.inr (Sum.inr rest)
      invFun := fun z => match z with
        | Sum.inl (p, t) => Sum.inl ((prodHi.symm p).1, ⟨α, (prodHi.symm p).2, t⟩)
        | Sum.inr (Sum.inl (j, ⟨⟨δ, _⟩, r, t⟩)) => Sum.inl (j, ⟨δ, r, t⟩)
        | Sum.inr (Sum.inr rest) => Sum.inr rest
      left_inv := fun i => by
        rcases i with ⟨j, ⟨δ, r, t⟩⟩ | rest
        · dsimp only; by_cases h : δ = α
          · subst h; simp only [↓reduceDIte, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
          · simp only [h, ↓reduceDIte]
        · rfl
      right_inv := fun z => by
        rcases z with ⟨p, t⟩ | (⟨j, ⟨⟨δ, h⟩, r, t⟩⟩ | rest)
        · simp only [↓reduceDIte, Fin.cast_refl, id_eq, Prod.mk.eta, prodHi.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
        · rfl }
  let eILo : ILo ≃ (Fin dLo × Fin f) ⊕ {i : ILo // i.1 ≠ α} :=
    { toFun := fun i =>
        if h : i.1 = α then
          Sum.inl (prodLo (Fin.cast (congrArg mLo h) i.2.1), Fin.cast (congrArg spechtDim h) i.2.2)
        else Sum.inr ⟨i, h⟩
      invFun := fun z => match z with
        | Sum.inl (j, t) => ⟨α, prodLo.symm j, t⟩
        | Sum.inr i => i.1
      left_inv := fun ⟨δ, j, t⟩ => by
        dsimp only; by_cases h : δ = α
        · subst h; simp only [↓reduceDIte, Fin.cast_refl, id_eq, prodLo.symm_apply_apply]
        · simp only [h, ↓reduceDIte]
      right_inv := fun z => by
        rcases z with ⟨j, t⟩ | ⟨⟨δ, j, t⟩, h⟩
        · simp only [↓reduceDIte, Fin.cast_refl, id_eq, prodLo.apply_symm_apply]
        · simp only [h, ↓reduceDIte] }
  have hcardHi : Fintype.card (Fin (k + a) → Fin n) = Fintype.card IHi := by
    have := LinearEquiv.finrank_eq BHiEquiv
    simp only [Module.finrank_pi] at this; exact this.symm
  have hcardLo : Fintype.card (Fin a → Fin n) = Fintype.card ILo := by
    have := LinearEquiv.finrank_eq BLoEquiv
    simp only [Module.finrank_pi] at this; exact this.symm
  let eqHi : (Fin (k + a) → Fin n) ≃ IHi := Fintype.equivOfCardEq hcardHi
  let eqLo : (Fin a → Fin n) ≃ ILo := Fintype.equivOfCardEq hcardLo
  let matBHi : Matrix (Fin (k + a) → Fin n) IHi ℂ := fun x i => BHiEquiv (Pi.single i 1) x
  let matBHiInv : Matrix IHi (Fin (k + a) → Fin n) ℂ := fun i x => BHiEquiv.symm (Pi.single x 1) i
  let matBLo : Matrix (Fin a → Fin n) ILo ℂ := fun y j => BLoEquiv (Pi.single j 1) y
  let matBLoInv : Matrix ILo (Fin a → Fin n) ℂ := fun j y => BLoEquiv.symm (Pi.single y 1) j
  have hmap_sum : ∀ {X Y : Type} [Fintype X] [DecidableEq X] (L : (X → ℂ) →ₗ[ℂ] (Y → ℂ))
      (v : X → ℂ) (y : Y), L v y = ∑ x : X, L (Pi.single x 1) y * v x := by
    intro X Y _ _ L v y
    conv_lhs => rw [show v = ∑ x, v x • (Pi.single x (1 : ℂ) : X → ℂ) from pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hBHi_inv : matBHiInv * matBHi = 1 := by
    ext i₁ i₂; simp only [Matrix.mul_apply, matBHiInv, matBHi, Matrix.one_apply]
    have h := (hmap_sum BHiEquiv.symm.toLinearMap (BHiEquiv (Pi.single i₂ 1)) i₁).symm
    dsimp only [LinearEquiv.coe_coe] at h
    rw [h, LinearEquiv.symm_apply_apply, Pi.single_apply, eq_comm]
  have hBHi_inv' : matBHi * matBHiInv = 1 := by
    ext x y; simp only [Matrix.mul_apply, matBHi, matBHiInv, Matrix.one_apply]
    have h := (hmap_sum BHiEquiv.toLinearMap (BHiEquiv.symm (Pi.single y 1)) x).symm
    dsimp only [LinearEquiv.coe_coe] at h
    rw [h, LinearEquiv.apply_symm_apply, Pi.single_apply, eq_comm]
  have hBLo_inv : matBLoInv * matBLo = 1 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, matBLoInv, matBLo, Matrix.one_apply]
    have h := (hmap_sum BLoEquiv.symm.toLinearMap (BLoEquiv (Pi.single j₂ 1)) j₁).symm
    dsimp only [LinearEquiv.coe_coe] at h
    rw [h, LinearEquiv.symm_apply_apply, Pi.single_apply, eq_comm]
  have hBLo_inv' : matBLo * matBLoInv = 1 := by
    ext x y; simp only [Matrix.mul_apply, matBLo, matBLoInv, Matrix.one_apply]
    have h := (hmap_sum BLoEquiv.toLinearMap (BLoEquiv.symm (Pi.single y 1)) x).symm
    dsimp only [LinearEquiv.coe_coe] at h
    rw [h, LinearEquiv.apply_symm_apply, Pi.single_apply, eq_comm]
  let UHi := matBHiInv.submatrix eqHi id
  let UHiInv := matBHi.submatrix id eqHi
  let ULo := matBLo.submatrix id eqLo
  let ULoInv := matBLoInv.submatrix eqLo id
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    eqHi.trans eIHi, eqLo.trans eILo, UHi, UHiInv, ULo, ULoInv,
    fun g p q => ψRaw g (prodHi.symm p) (prodLo.symm q),
    by ext x y; have h := congrFun (congrFun hBHi_inv (eqHi x)) (eqHi y)
       simpa [UHi, UHiInv, Matrix.mul_apply, Matrix.one_apply, eqHi.apply_eq_iff_eq] using h,
    by ext x y; simp only [UHi, UHiInv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
       rw [Equiv.sum_comp eqHi (fun i => matBHi x i * matBHiInv i y)]
       exact congrFun (congrFun hBHi_inv' x) y,
    by ext x y; simp only [ULo, ULoInv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
       rw [Equiv.sum_comp eqLo (fun j => matBLo x j * matBLoInv j y)]
       exact congrFun (congrFun hBLo_inv' x) y,
    by ext x y; have h := congrFun (congrFun hBLo_inv (eqLo x)) (eqLo y)
       simpa [ULo, ULoInv, Matrix.mul_apply, Matrix.one_apply, eqLo.apply_eq_iff_eq] using h,
    fun g => ?_⟩
  ext x y
  set i := eqHi x with hi_eq
  set j := eqLo y with hj_eq
  -- Compute `(matBHiInv * modeSlice g * matBLo) i j`.
  have hlhs : (UHi * modeSlice n k a α lam g * ULo) x y =
      BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
        (fun x' => ∑ y', if x' = concatIdx g y' then
          centralIdemp (tensorPowRep n a) α (BLoEquiv (Pi.single j 1)) y' else 0)) i := by
    have h1 : ∀ v : (Fin (k + a) → Fin n) → ℂ, BHiEquiv.symm v i = ∑ x', matBHiInv i x' * v x' :=
      fun v => hmap_sum BHiEquiv.symm.toLinearMap v i
    have h2 : ∀ v : (Fin a → Fin n) → ℂ, ∀ y',
        centralIdemp (tensorPowRep n a) α v y' = ∑ y₀, idempMat n a α y₀ y' * v y₀ := by
      intro v y'
      rw [hmap_sum (centralIdemp (tensorPowRep n a) α) v y']
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      have := congrFun (congrFun (idempMat_transpose n a α) y') y₀
      simp only [Matrix.transpose_apply] at this
      change idempMat n a α y' y₀ * v y₀ = idempMat n a α y₀ y' * v y₀
      rw [this]
    have h3 : ∀ v : (Fin (k + a) → Fin n) → ℂ, ∀ x₀,
        centralIdemp (tensorPowRep n (k + a)) lam v x₀ = ∑ x', idempMat n (k + a) lam x₀ x' * v x' :=
      fun v x₀ => hmap_sum (centralIdemp (tensorPowRep n (k + a)) lam) v x₀
    have h4 : ∀ (x₀ : Fin (k + a) → Fin n),
        (∑ y', if x₀ = concatIdx g y' then
            ∑ y₀, idempMat n a α y₀ y' * BLoEquiv (Pi.single j 1) y₀ else 0) =
        ∑ y', (∑ y₀, idempMat n a α y₀ y' * BLoEquiv (Pi.single j 1) y₀) *
            if x₀ = concatIdx g y' then 1 else 0 :=
      fun x₀ => Finset.sum_congr rfl fun y' _ => by split_ifs <;> ring
    simp only [UHi, ULo, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, modeSlice,
      h1, h3, h2, h4, matBLo, ← hi_eq, ← hj_eq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y₀ _ => by ring
  -- Wait: rewrite RHS with the exact same `hΦLo_e` and `hfac0` / `hψRaw`.
  have hLo_e : centralIdemp (tensorPowRep n a) α (BLoEquiv (Pi.single j 1)) =
      if j.1 = α then BLoEquiv (Pi.single j 1) else 0 := by
    simp only [BLoEquiv, LinearEquiv.trans_apply, hΦLo_e]
    split_ifs with hj
    · congr 1; funext δ q; simp only [baseLoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hda
      · rfl
      · refine (Finset.sum_eq_zero fun t _ => ?_).symm
        have : (⟨δ, q, t⟩ : ILo) ≠ j := fun h => hda (by rw [← hj, ← h])
        simp [Pi.single_eq_of_ne this]
    · rw [← map_zero ΦLo]; congr 1; funext δ q
      simp only [Pi.zero_apply, baseLoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hda
      · refine Finset.sum_eq_zero fun t _ => ?_
        have : (⟨δ, q, t⟩ : ILo) ≠ j := fun h => hj ((congrArg Sigma.fst h).symm.trans hda)
        simp [Pi.single_eq_of_ne this]
      · rfl
  rw [hlhs, hLo_e]
  rcases j with ⟨δj, qj, tj⟩
  by_cases hj : δj = α
  · subst δj
    have hBLo_j : BLoEquiv (Pi.single ⟨α, qj, tj⟩ 1) = ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) := by
      simp only [BLoEquiv, LinearEquiv.trans_apply]; congr 1; funext δ q
      simp only [baseLoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : δ = α
      · subst δ
        by_cases h2 : q = qj
        · subst qj; simp only [Pi.single_eq_same]
          rw [Finset.sum_eq_single tj]
          · simp
          · intro t _ hnt; have : (⟨α, q, t⟩ : ILo) ≠ ⟨α, q, tj⟩ := fun h => hnt (by simpa using h)
            simp [Pi.single_eq_of_ne this]
          · intro hm; exact absurd (mem_univ tj) hm
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne h2]
          exact Finset.sum_eq_zero fun t _ => by
            have : (⟨α, q, t⟩ : ILo) ≠ ⟨α, qj, tj⟩ := fun h => h2 (by simp at h; exact h.1)
            simp [Pi.single_eq_of_ne this]
      · simp only [Pi.single_eq_of_ne h1, Pi.zero_apply]
        exact Finset.sum_eq_zero fun t _ => by
          have : (⟨δ, q, t⟩ : ILo) ≠ ⟨α, qj, tj⟩ := fun h => h1 (by simpa using congrArg Sigma.fst h)
          simp [Pi.single_eq_of_ne this]
    simp only [↓reduceIte, hBLo_j]
    rcases i with ⟨qi, ⟨δi, ri, ti⟩⟩ | ⟨⟨μi, hμ⟩, qi, wi⟩
    · by_cases hδi : δi = α
      · subst δi
        have hLHS : BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
            (fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0))
            (Sum.inl (qi, ⟨α, ri, ti⟩)) = ψRaw g (qi, ri) qj * (if ti = tj then 1 else 0) := by
          have h1 : BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
              (fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0))
              (Sum.inl (qi, ⟨α, ri, ti⟩)) =
              (bSp a α).repr (eA g α (Pi.single qj (bSp a α tj)) (qi, ri)) ti := rfl
          rw [h1, hψRaw g (qi, ri), Finset.sum_eq_single qj]
          · simp [Pi.single_eq_same, Finsupp.single_apply, eq_comm]
          · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
          · intro hm; exact absurd (mem_univ qj) hm
        rw [hLHS]
        simp only [Matrix.submatrix_apply, Equiv.trans_apply, ← hi_eq, ← hj_eq, eIHi, eILo,
          Equiv.coe_fn_mk, ↓reduceDIte, Fin.cast_refl, id_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.kroneckerMap_apply, Matrix.one_apply, prodHi.symm_apply_apply, prodLo.symm_apply_apply]
      · have hLHS : BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
            (fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0))
            (Sum.inl (qi, ⟨δi, ri, ti⟩)) = 0 := by
          have h1 : BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
              (fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0))
              (Sum.inl (qi, ⟨δi, ri, ti⟩)) =
              (bSp a δi).repr (eA g δi (Pi.single qj (bSp a α tj)) (qi, ri)) ti := rfl
          rw [h1, hfac0 g δi hδi]; simp
        rw [hLHS]
        simp only [Matrix.submatrix_apply, Equiv.trans_apply, ← hi_eq, ← hj_eq, eIHi, eILo,
          Equiv.coe_fn_mk, hδi, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have hLHS : BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam
          (fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0))
          (Sum.inr ⟨⟨μi, hμ⟩, qi, wi⟩) = 0 := by
        set w0 := fun x' => ∑ y', if x' = concatIdx g y' then ΦLo (Pi.single α (Pi.single qj (bSp a α tj))) y' else 0
        have heq : ΦHi.symm (centralIdemp (tensorPowRep n (k + a)) lam w0) =
            fun μ q => if μ = lam then ΦHi.symm w0 μ q else 0 := by
          apply ΦHi.injective; rw [LinearEquiv.apply_symm_apply]
          conv_lhs => rw [← ΦHi.apply_symm_apply w0, hΦHi_e]
        change (bSp (k + a) μi).repr
            (ΦHi.symm (centralIdemp (tensorPowRep n (k + a)) lam w0) μi qi) wi = 0
        rw [heq]; dsimp only; rw [if_neg hμ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [hLHS]
      simp only [Matrix.submatrix_apply, Equiv.trans_apply, ← hi_eq, ← hj_eq, eIHi, eILo,
        Equiv.coe_fn_mk, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · simp only [hj, ↓reduceIte, Pi.zero_apply, ite_self, Finset.sum_const_zero]
    change BHiEquiv.symm (centralIdemp (tensorPowRep n (k + a)) lam 0) i = _
    rw [map_zero, map_zero, Pi.zero_apply, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.trans_apply,
      ← hj_eq]
    have hR : eILo ⟨δj, qj, tj⟩ = Sum.inr ⟨⟨δj, qj, tj⟩, hj⟩ := by simp [eILo, hj]
    rw [hR]
    cases eIHi (eqHi x) <;> rfl

/-! ## Section 5: End-to-end Theorem 1.5 across all 64 bipartitions -/

/-- Index type for each of the 6 factors of `W_iso`:
`0`: `A^{⊗(k+a)}`, `1`: `(A^*)^{⊗ a}`, `2`: `B^{⊗(k+b)}`, `3`: `(B^*)^{⊗ b}`,
`4`: `C^{⊗(k+c)}`, `5`: `(C^*)^{⊗ c}`. -/
def kyFactorIdx (nA nB nC k a b c : ℕ) : Fin 6 → Type
  | 0 => Fin (k + a) → Fin nA
  | 1 => Fin a → Fin nA
  | 2 => Fin (k + b) → Fin nB
  | 3 => Fin b → Fin nB
  | 4 => Fin (k + c) → Fin nC
  | 5 => Fin c → Fin nC

instance (nA nB nC k a b c : ℕ) : (m : Fin 6) → Fintype (kyFactorIdx nA nB nC k a b c m)
  | 0 => inferInstanceAs (Fintype (Fin (k + a) → Fin nA))
  | 1 => inferInstanceAs (Fintype (Fin a → Fin nA))
  | 2 => inferInstanceAs (Fintype (Fin (k + b) → Fin nB))
  | 3 => inferInstanceAs (Fintype (Fin b → Fin nB))
  | 4 => inferInstanceAs (Fintype (Fin (k + c) → Fin nC))
  | 5 => inferInstanceAs (Fintype (Fin c → Fin nC))

instance (nA nB nC k a b c : ℕ) : (m : Fin 6) → DecidableEq (kyFactorIdx nA nB nC k a b c m)
  | 0 => inferInstanceAs (DecidableEq (Fin (k + a) → Fin nA))
  | 1 => inferInstanceAs (DecidableEq (Fin a → Fin nA))
  | 2 => inferInstanceAs (DecidableEq (Fin (k + b) → Fin nB))
  | 3 => inferInstanceAs (DecidableEq (Fin b → Fin nB))
  | 4 => inferInstanceAs (DecidableEq (Fin (k + c) → Fin nC))
  | 5 => inferInstanceAs (DecidableEq (Fin c → Fin nC))

/-- The projected Kronecker--Young tensor `Π_iso(T^{⊗ k} ⊗ Id_A^{⊗ a} ⊗ Id_B^{⊗ b} ⊗ Id_C^{⊗ c})`. -/
def kyProjectedTensor {nA nB nC k a b c : ℕ}
    (α : Nat.Partition a) (β : Nat.Partition b) (γ : Nat.Partition c)
    (lam : Nat.Partition (k + a)) (mu : Nat.Partition (k + b)) (nu : Nat.Partition (k + c))
    (T : Tensor3 nA nB nC) (w : ∀ m : Fin 6, kyFactorIdx nA nB nC k a b c m) : ℂ :=
  ∑ gA : Fin k → Fin nA, ∑ gB : Fin k → Fin nB, ∑ gC : Fin k → Fin nC,
    (∏ t : Fin k, T (gA t) (gB t) (gC t)) *
      modeSlice nA k a α lam gA (w 0) (w 1) *
      modeSlice nB k b β mu gB (w 2) (w 3) *
      modeSlice nC k c γ nu gC (w 4) (w 5)

/-- Classical flattening `Φ_full(T)` induced by any bipartition `side : Fin 6 → Bool`
(`true` = codomain/rows, `false` = domain/columns). -/
def kyFlattening {nA nB nC k a b c : ℕ}
    (α : Nat.Partition a) (β : Nat.Partition b) (γ : Nat.Partition c)
    (lam : Nat.Partition (k + a)) (mu : Nat.Partition (k + b)) (nu : Nat.Partition (k + c))
    (side : Fin 6 → Bool) (T : Tensor3 nA nB nC) :
    Matrix (∀ m : {m : Fin 6 // side m = true}, kyFactorIdx nA nB nC k a b c m.1)
           (∀ m : {m : Fin 6 // side m = false}, kyFactorIdx nA nB nC k a b c m.1) ℂ :=
  fun r col => kyProjectedTensor α β γ lam mu nu T fun m =>
    if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩

/-- Reduced factor dimensions: `0`: `S_λ A ⊗ M_{λ/α}`, `1`: `S_α A^*`, `2`: `S_μ B ⊗ M_{μ/β}`,
`3`: `S_β B^*`, `4`: `S_ν C ⊗ M_{ν/γ}`, `5`: `S_γ C^*`. -/
def kyRedDim {nA nB nC k a b c : ℕ}
    (α : Nat.Partition a) (β : Nat.Partition b) (γ : Nat.Partition c)
    (lam : Nat.Partition (k + a)) (mu : Nat.Partition (k + b)) (nu : Nat.Partition (k + c)) : Fin 6 → ℕ
  | 0 => Module.finrank ℂ (SchurSpace nA (k + a) lam) * Module.finrank ℂ (SkewSpecht α lam)
  | 1 => Module.finrank ℂ (SchurSpace nA a α)
  | 2 => Module.finrank ℂ (SchurSpace nB (k + b) mu) * Module.finrank ℂ (SkewSpecht β mu)
  | 3 => Module.finrank ℂ (SchurSpace nB b β)
  | 4 => Module.finrank ℂ (SchurSpace nC (k + c) nu) * Module.finrank ℂ (SkewSpecht γ nu)
  | 5 => Module.finrank ℂ (SchurSpace nC c γ)

/-- Rank preservation under changing basis on each factor of a 6-tensor independently. -/
private lemma rank_factor_change {I : Fin 6 → Type} [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
    (side : Fin 6 → Bool) (U Uinv : ∀ m : Fin 6, Matrix (I m) (I m) ℂ)
    (hU2 : ∀ m, Uinv m * U m = 1)
    (F G : (∀ m, I m) → ℂ)
    (hFG : ∀ w, G w = ∑ w' : ∀ m, I m, (∏ m : Fin 6, U m (w m) (w' m)) * F w') :
    (Matrix.of fun (r : ∀ m : {m // side m = true}, I m.1) (c : ∀ m : {m // side m = false}, I m.1) =>
      F fun m => if h : side m = true then r ⟨m, h⟩ else c ⟨m, Bool.eq_false_iff.mpr h⟩).rank =
    (Matrix.of fun (r : ∀ m : {m // side m = true}, I m.1) (c : ∀ m : {m // side m = false}, I m.1) =>
      G fun m => if h : side m = true then r ⟨m, h⟩ else c ⟨m, Bool.eq_false_iff.mpr h⟩).rank := by
  classical
  let mkP (b : Bool) (M : ∀ m : Fin 6, Matrix (I m) (I m) ℂ) :
      Matrix (∀ m : {m // side m = b}, I m.1) (∀ m : {m // side m = b}, I m.1) ℂ :=
    fun r r' => ∏ m : {m // side m = b}, M m.1 (r m) (r' m)
  have hmkP_mul : ∀ b (M N : ∀ m, Matrix (I m) (I m) ℂ),
      mkP b M * mkP b N = mkP b (fun m => M m * N m) := by
    intro b M N; ext r r'
    simp only [mkP, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]
  have hmkP_one : ∀ b, mkP b (fun _ => 1) = 1 := by
    intro b; ext r r'; simp only [mkP, Matrix.one_apply]
    by_cases h : r = r'
    · subst h; simp
    · rw [if_neg h]; obtain ⟨m, hm⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (mem_univ m) (by simp [hm])
  let P := mkP true U
  let Pinv := mkP true Uinv
  let Q := (mkP false U)ᵀ
  let Qinv := (mkP false Uinv)ᵀ
  have hPinv : Pinv * P = 1 := by
    simp only [Pinv, P, hmkP_mul]
    exact (show (fun m => Uinv m * U m) = fun _ => 1 from funext hU2) ▸ hmkP_one true
  have hQinv : Q * Qinv = 1 := by
    simp only [Q, Qinv, ← Matrix.transpose_mul, hmkP_mul]
    rw [show (fun m => Uinv m * U m) = fun _ => 1 from funext hU2, hmkP_one false, Matrix.transpose_one]
  let MF : Matrix (∀ m : {m // side m = true}, I m.1) (∀ m : {m // side m = false}, I m.1) ℂ :=
    Matrix.of fun r c => F fun m => if h : side m = true then r ⟨m, h⟩ else c ⟨m, Bool.eq_false_iff.mpr h⟩
  let MG : Matrix (∀ m : {m // side m = true}, I m.1) (∀ m : {m // side m = false}, I m.1) ℂ :=
    Matrix.of fun r c => G fun m => if h : side m = true then r ⟨m, h⟩ else c ⟨m, Bool.eq_false_iff.mpr h⟩
  have hMG : MG = P * MF * Q := by
    ext r c
    let splitW (r' : ∀ m : {m // side m = true}, I m.1) (c' : ∀ m : {m // side m = false}, I m.1) :
        ∀ m, I m := fun m => if h : side m = true then r' ⟨m, h⟩ else c' ⟨m, Bool.eq_false_iff.mpr h⟩
    let eW : ((∀ m : {m // side m = true}, I m.1) × (∀ m : {m // side m = false}, I m.1)) ≃ (∀ m, I m) :=
      { toFun := fun p => splitW p.1 p.2
        invFun := fun w => (fun m => w m.1, fun m => w m.1)
        left_inv := fun ⟨r', c'⟩ => by ext ⟨m, hm⟩ <;> simp [splitW, hm]
        right_inv := fun w => by ext m; dsimp [splitW]; split_ifs <;> rfl }
    simp only [MG, MF, P, Q, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mkP, hFG, Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv eW _ _ fun ⟨r', c'⟩ => ?_).symm
    have hprod : (∏ m : Fin 6, U m (splitW r c m) (splitW r' c' m)) =
        (∏ m : {m // side m = true}, U m.1 (r m) (r' m)) *
        (∏ m : {m // side m = false}, U m.1 (c m) (c' m)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun m : Fin 6 => side m = true)]
      congr 1
      · refine Finset.prod_bij (fun m hm => ⟨m, (mem_filter.mp hm).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨m, hm⟩ _ => ⟨m, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩)
          (fun m hm => by simp [splitW, (mem_filter.mp hm).2])
      · refine Finset.prod_bij (fun m hm => ⟨m, Bool.eq_false_iff.mpr (mem_filter.mp hm).2⟩)
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨m, hm⟩ _ => ⟨m, mem_filter.mpr ⟨mem_univ _, by simp [hm]⟩, rfl⟩)
          (fun m hm => by simp [splitW, (mem_filter.mp hm).2])
    change (∏ m : {m // side m = true}, U m.1 (r m) (r' m)) * F (splitW r' c') *
        (∏ m : {m // side m = false}, U m.1 (c m) (c' m)) =
      (∏ m : Fin 6, U m (splitW r c m) (splitW r' c' m)) * F (splitW r' c')
    rw [hprod]; ring
  change MF.rank = MG.rank
  refine le_antisymm ?_ ?_
  · have hback : MF = Pinv * MG * Qinv := by
      rw [hMG]
      calc MF = (1 : Matrix _ _ ℂ) * MF * (1 : Matrix _ _ ℂ) := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Pinv * P) * MF * (Q * Qinv) := by rw [hPinv, hQinv]
        _ = Pinv * (P * MF * Q) * Qinv := by simp only [Matrix.mul_assoc]
    rw [hback]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hMG]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma rank_submatrix_equiv_s {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (M : Matrix α β ℂ) (e₁ : γ ≃ α) (e₂ : δ ≃ β) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  simp only [Matrix.rank]
  let f₁ : (α → ℂ) ≃ₗ[ℂ] (γ → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e₁
  let f₂ : (β → ℂ) ≃ₗ[ℂ] (δ → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e₂
  have hcomp : Matrix.mulVecLin (M.submatrix e₁ e₂) =
      (f₁.toLinearMap.comp (Matrix.mulVecLin M)).comp f₂.symm.toLinearMap := by
    ext w g
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, f₁, f₂, LinearEquiv.funCongrLeft_apply,
      LinearEquiv.funCongrLeft_symm]
    exact Fintype.sum_equiv e₂ _ _ fun d => by simp
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ f₂.symm.range, LinearMap.range_comp]
  exact f₁.finrank_map_eq _

private def pairIdx (sb s₀ s₁ : Bool) (f : ℕ) : Type :=
  match sb == s₀, sb == s₁ with
  | true, true => Fin f × Fin f
  | true, false => Fin f
  | false, true => Fin f
  | false, false => Unit

private instance (sb s₀ s₁ : Bool) (f : ℕ) : Fintype (pairIdx sb s₀ s₁ f) :=
  match sb, s₀, s₁ with
  | true, true, true => inferInstanceAs (Fintype (Fin f × Fin f))
  | true, true, false => inferInstanceAs (Fintype (Fin f))
  | true, false, true => inferInstanceAs (Fintype (Fin f))
  | true, false, false => inferInstanceAs (Fintype Unit)
  | false, true, true => inferInstanceAs (Fintype Unit)
  | false, true, false => inferInstanceAs (Fintype (Fin f))
  | false, false, true => inferInstanceAs (Fintype (Fin f))
  | false, false, false => inferInstanceAs (Fintype (Fin f × Fin f))

private instance (sb s₀ s₁ : Bool) (f : ℕ) : DecidableEq (pairIdx sb s₀ s₁ f) :=
  match sb, s₀, s₁ with
  | true, true, true => inferInstanceAs (DecidableEq (Fin f × Fin f))
  | true, true, false => inferInstanceAs (DecidableEq (Fin f))
  | true, false, true => inferInstanceAs (DecidableEq (Fin f))
  | true, false, false => inferInstanceAs (DecidableEq Unit)
  | false, true, true => inferInstanceAs (DecidableEq Unit)
  | false, true, false => inferInstanceAs (DecidableEq (Fin f))
  | false, false, true => inferInstanceAs (DecidableEq (Fin f))
  | false, false, false => inferInstanceAs (DecidableEq (Fin f × Fin f))

private def pairMat (s₀ s₁ : Bool) (f : ℕ) :
    Matrix (pairIdx true s₀ s₁ f) (pairIdx false s₀ s₁ f) ℂ :=
  match s₀, s₁ with
  | true, true => fun p _ => if p.1 = p.2 then 1 else 0
  | true, false => fun t0 t1 => if t0 = t1 then 1 else 0
  | false, true => fun t1 t0 => if t0 = t1 then 1 else 0
  | false, false => fun _ p => if p.1 = p.2 then 1 else 0

private lemma rank_pairMat (s₀ s₁ : Bool) {f : ℕ} (hf : 1 ≤ f) :
    (pairMat s₀ s₁ f).rank = if s₀ = s₁ then 1 else f := by
  cases s₀ <;> cases s₁
  · let he : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩
    have heq : (pairMat false false f : Matrix Unit (Fin f × Fin f) ℂ) =
        (vecIdRow f).submatrix he (Equiv.refl _) := by
      ext _ ⟨a, b⟩; simp [pairMat, vecIdRow, he]
    change (pairMat false false f : Matrix Unit (Fin f × Fin f) ℂ).rank = 1
    rw [heq]; exact (rank_submatrix_equiv_s (vecIdRow f) he (Equiv.refl _)).trans (rank_vecIdRow hf)
  · let M : Matrix (Fin f) (Fin f) ℂ := pairMat false true f
    have hM : M = (1 : Matrix (Fin f) (Fin f) ℂ) := by
      ext a b; simp [M, pairMat, Matrix.one_apply, eq_comm]
    change M.rank = f
    rw [hM, Matrix.rank_one, Fintype.card_fin]
  · let M : Matrix (Fin f) (Fin f) ℂ := pairMat true false f
    have hM : M = (1 : Matrix (Fin f) (Fin f) ℂ) := by
      ext a b; simp [M, pairMat, Matrix.one_apply]
    change M.rank = f
    rw [hM, Matrix.rank_one, Fintype.card_fin]
  · let he : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩
    have heq : (pairMat true true f : Matrix (Fin f × Fin f) Unit ℂ) =
        (vecIdCol f).submatrix (Equiv.refl _) he := by
      ext ⟨a, b⟩ _; simp [pairMat, vecIdCol, he]
    change (pairMat true true f : Matrix (Fin f × Fin f) Unit ℂ).rank = 1
    rw [heq]; exact (rank_submatrix_equiv_s (vecIdCol f) (Equiv.refl _) he).trans (rank_vecIdCol hf)

private def pickPair (sb s₀ s₁ : Bool) {f : ℕ}
    (v₀ : s₀ = sb → Fin f) (v₁ : s₁ = sb → Fin f) : pairIdx sb s₀ s₁ f :=
  match sb, s₀, s₁, v₀, v₁ with
  | true, true, true, v₀, v₁ => (v₀ rfl, v₁ rfl)
  | true, true, false, v₀, _ => v₀ rfl
  | true, false, true, _, v₁ => v₁ rfl
  | true, false, false, _, _ => ()
  | false, true, true, _, _ => ()
  | false, true, false, _, v₁ => v₁ rfl
  | false, false, true, v₀, _ => v₀ rfl
  | false, false, false, v₀, v₁ => (v₀ rfl, v₁ rfl)

private def getPair0 (sb s₀ s₁ : Bool) {f : ℕ} (p : pairIdx sb s₀ s₁ f) (h : s₀ = sb) : Fin f :=
  match sb, s₀, s₁, p, h with
  | true, true, true, p, _ => p.1
  | true, true, false, p, _ => p
  | false, false, true, p, _ => p
  | false, false, false, p, _ => p.1

private def getPair1 (sb s₀ s₁ : Bool) {f : ℕ} (p : pairIdx sb s₀ s₁ f) (h : s₁ = sb) : Fin f :=
  match sb, s₀, s₁, p, h with
  | true, true, true, p, _ => p.2
  | true, false, true, p, _ => p
  | false, true, false, p, _ => p
  | false, false, false, p, _ => p.2

private lemma getPair0_pick (sb s₀ s₁ : Bool) {f : ℕ}
    (v₀ : s₀ = sb → Fin f) (v₁ : s₁ = sb → Fin f) (h : s₀ = sb) :
    getPair0 sb s₀ s₁ (pickPair sb s₀ s₁ v₀ v₁) h = v₀ h := by
  subst h; cases s₀ <;> cases s₁ <;> rfl

private lemma getPair1_pick (sb s₀ s₁ : Bool) {f : ℕ}
    (v₀ : s₀ = sb → Fin f) (v₁ : s₁ = sb → Fin f) (h : s₁ = sb) :
    getPair1 sb s₀ s₁ (pickPair sb s₀ s₁ v₀ v₁) h = v₁ h := by
  subst h; cases s₀ <;> cases s₁ <;> rfl

private lemma pick_getPair (sb s₀ s₁ : Bool) {f : ℕ} (p : pairIdx sb s₀ s₁ f) :
    pickPair sb s₀ s₁ (getPair0 sb s₀ s₁ p) (getPair1 sb s₀ s₁ p) = p := by
  cases sb <;> cases s₀ <;> cases s₁ <;> rfl

private lemma pairMat_eq_get (s₀ s₁ : Bool) {f : ℕ}
    (pr : pairIdx true s₀ s₁ f) (pc : pairIdx false s₀ s₁ f) :
    (if (if h : s₀ = true then getPair0 true s₀ s₁ pr h else getPair0 false s₀ s₁ pc (Bool.eq_false_iff.mpr h)) =
        (if h : s₁ = true then getPair1 true s₀ s₁ pr h else getPair1 false s₀ s₁ pc (Bool.eq_false_iff.mpr h))
     then (1 : ℂ) else 0) = pairMat s₀ s₁ f pr pc := by
  cases s₀ <;> cases s₁ <;> simp only [↓reduceDIte, Bool.false_eq_true,
    getPair0, getPair1, pairMat]

private def sixModeDim (fA fB fC : ℕ) : Fin 6 → ℕ
  | 0 => fA | 1 => fA | 2 => fB | 3 => fB | 4 => fC | 5 => fC

private def sixSideEquiv (side : Fin 6 → Bool) (fA fB fC : ℕ) (sb : Bool) :
    (∀ m : {m : Fin 6 // side m = sb}, Fin (sixModeDim fA fB fC m.1)) ≃
    (pairIdx sb (side 0) (side 1) fA × pairIdx sb (side 2) (side 3) fB × pairIdx sb (side 4) (side 5) fC) where
  toFun v :=
    (pickPair sb (side 0) (side 1) (fun h => v ⟨0, h⟩) (fun h => v ⟨1, h⟩),
     pickPair sb (side 2) (side 3) (fun h => v ⟨2, h⟩) (fun h => v ⟨3, h⟩),
     pickPair sb (side 4) (side 5) (fun h => v ⟨4, h⟩) (fun h => v ⟨5, h⟩))
  invFun p := fun ⟨m, hm⟩ => match m, hm with
    | ⟨0, _⟩, hm => getPair0 sb (side 0) (side 1) p.1 hm
    | ⟨1, _⟩, hm => getPair1 sb (side 0) (side 1) p.1 hm
    | ⟨2, _⟩, hm => getPair0 sb (side 2) (side 3) p.2.1 hm
    | ⟨3, _⟩, hm => getPair1 sb (side 2) (side 3) p.2.1 hm
    | ⟨4, _⟩, hm => getPair0 sb (side 4) (side 5) p.2.2 hm
    | ⟨5, _⟩, hm => getPair1 sb (side 4) (side 5) p.2.2 hm
  left_inv v := by
    funext ⟨m, hm⟩
    match m, hm with
    | ⟨0, _⟩, hm => exact getPair0_pick _ _ _ _ _ hm
    | ⟨1, _⟩, hm => exact getPair1_pick _ _ _ _ _ hm
    | ⟨2, _⟩, hm => exact getPair0_pick _ _ _ _ _ hm
    | ⟨3, _⟩, hm => exact getPair1_pick _ _ _ _ _ hm
    | ⟨4, _⟩, hm => exact getPair0_pick _ _ _ _ _ hm
    | ⟨5, _⟩, hm => exact getPair1_pick _ _ _ _ _ hm
  right_inv := fun ⟨pA, pB, pC⟩ =>
    Prod.ext (pick_getPair _ _ _ pA) (Prod.ext (pick_getPair _ _ _ pB) (pick_getPair _ _ _ pC))

private def sumGetLeft {X Y : Type} : (z : X ⊕ Y) → z.isLeft = true → X
  | Sum.inl x, _ => x
  | Sum.inr _, h => Bool.noConfusion h

private lemma inl_sumGetLeft {X Y : Type} (z : X ⊕ Y) (hz : z.isLeft = true) :
    Sum.inl (sumGetLeft z hz) = z := by
  cases z with
  | inl _ => rfl
  | inr _ => exact Bool.noConfusion hz

private lemma sumGetLeft_eq {X Y : Type} {z : X ⊕ Y} {hz : z.isLeft = true} {x : X}
    (h : z = Sum.inl x) : sumGetLeft z hz = x := by
  subst h; rfl

private def evalActive6 {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ : Type}
    (f : A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → ℂ)
    (v₀ : A₀ ⊕ B₀) (v₁ : A₁ ⊕ B₁) (v₂ : A₂ ⊕ B₂)
    (v₃ : A₃ ⊕ B₃) (v₄ : A₄ ⊕ B₄) (v₅ : A₅ ⊕ B₅) : ℂ :=
  match v₀, v₁, v₂, v₃, v₄, v₅ with
  | Sum.inl a₀, Sum.inl a₁, Sum.inl a₂, Sum.inl a₃, Sum.inl a₄, Sum.inl a₅ => f a₀ a₁ a₂ a₃ a₄ a₅
  | _, _, _, _, _, _ => 0

private lemma evalActive6_eq_zero {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ : Type}
    (f : A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → ℂ)
    (v₀ : A₀ ⊕ B₀) (v₁ : A₁ ⊕ B₁) (v₂ : A₂ ⊕ B₂)
    (v₃ : A₃ ⊕ B₃) (v₄ : A₄ ⊕ B₄) (v₅ : A₅ ⊕ B₅)
    (h : ¬ v₀.isLeft ∨ ¬ v₁.isLeft ∨ ¬ v₂.isLeft ∨ ¬ v₃.isLeft ∨ ¬ v₄.isLeft ∨ ¬ v₅.isLeft) :
    evalActive6 f v₀ v₁ v₂ v₃ v₄ v₅ = 0 := by
  rcases v₀ with _ | _
  · rcases v₁ with _ | _
    · rcases v₂ with _ | _
      · rcases v₃ with _ | _
        · rcases v₄ with _ | _
          · rcases v₅ with _ | _
            · simp at h
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

private lemma evalActive6_fromBlocks {ιA ιB ιC : Type} [Fintype ιA] [Fintype ιB] [Fintype ιC]
    {d0 d1 d2 d3 d4 d5 fA fB fC : ℕ} {Z0 Z1 Z2 Z3 Z4 Z5 : Type}
    (c : ιA → ιB → ιC → ℂ)
    (MA : ιA → Matrix (Fin d0) (Fin d1) ℂ)
    (MB : ιB → Matrix (Fin d2) (Fin d3) ℂ)
    (MC : ιC → Matrix (Fin d4) (Fin d5) ℂ)
    (v0 : (Fin d0 × Fin fA) ⊕ Z0) (v1 : (Fin d1 × Fin fA) ⊕ Z1)
    (v2 : (Fin d2 × Fin fB) ⊕ Z2) (v3 : (Fin d3 × Fin fB) ⊕ Z3)
    (v4 : (Fin d4 × Fin fC) ⊕ Z4) (v5 : (Fin d5 × Fin fC) ⊕ Z5) :
    evalActive6 (fun p0 p1 p2 p3 p4 p5 =>
      (∑ gA, ∑ gB, ∑ gC, c gA gB gC * MA gA p0.1 p1.1 * MB gB p2.1 p3.1 * MC gC p4.1 p5.1) *
        (if p0.2 = p1.2 then 1 else 0) * (if p2.2 = p3.2 then 1 else 0) *
        (if p4.2 = p5.2 then 1 else 0)) v0 v1 v2 v3 v4 v5 =
    ∑ gA, ∑ gB, ∑ gC, c gA gB gC *
      Matrix.fromBlocks (MA gA ⊗ₖ (1 : Matrix (Fin fA) (Fin fA) ℂ)) (0 : Matrix _ Z1 ℂ) 0 0 v0 v1 *
      Matrix.fromBlocks (MB gB ⊗ₖ (1 : Matrix (Fin fB) (Fin fB) ℂ)) (0 : Matrix _ Z3 ℂ) 0 0 v2 v3 *
      Matrix.fromBlocks (MC gC ⊗ₖ (1 : Matrix (Fin fC) (Fin fC) ℂ)) (0 : Matrix _ Z5 ℂ) 0 0 v4 v5 := by
  have hz : ∀ {A B C D : Type} (M : Matrix A B ℂ) (x : A ⊕ C) (y : B ⊕ D),
      Matrix.fromBlocks M (0 : Matrix A D ℂ) 0 0 x y =
        match x, y with | Sum.inl a, Sum.inl b => M a b | _, _ => 0 := by
    intro A B C D M x y; cases x <;> cases y <;> rfl
  simp_rw [hz]
  rcases v0 with ⟨r0, t0⟩ | _
  · rcases v1 with ⟨r1, t1⟩ | _
    · rcases v2 with ⟨r2, t2⟩ | _
      · rcases v3 with ⟨r3, t3⟩ | _
        · rcases v4 with ⟨r4, t4⟩ | _
          · rcases v5 with ⟨r5, t5⟩ | _
            · simp only [evalActive6, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
            · simp [evalActive6]
          · simp [evalActive6]
        · simp [evalActive6]
      · simp [evalActive6]
    · simp [evalActive6]
  · simp [evalActive6]

set_option maxHeartbeats 600000 in
/-- **End-to-end Theorem 1.5** (zero external hypotheses): for all `k, a, b, c : ℕ`, partitions
`α ⊢ a, β ⊢ b, γ ⊢ c, λ ⊢ k+a, μ ⊢ k+b, ν ⊢ k+c`, and every bipartition `side : Fin 6 → Bool`
of the six isotypic factors, there exists a classical flattening `Φ_red(T)` acting on the
reduced six-factor space
`((S_λ A ⊗ M_{λ/α}) ⊗ S_α A^*) ⊗ ((S_μ B ⊗ M_{μ/β}) ⊗ S_β B^*) ⊗ ((S_ν C ⊗ M_{ν/γ}) ⊗ S_γ C^*)`
such that `rank Φ_full(T) = χ_A χ_B χ_C · rank Φ_red(T)` for every `T ∈ ℂ^{nA} ⊗ ℂ^{nB} ⊗ ℂ^{nC}`,
with `χ_A = f^α` if `side 0 ≠ side 1` and `1` if `side 0 = side 1` (and analogously for `B, C`). -/
theorem theorem15_end_to_end {nA nB nC k a b c : ℕ}
    (α : Nat.Partition a) (β : Nat.Partition b) (γ : Nat.Partition c)
    (lam : Nat.Partition (k + a)) (mu : Nat.Partition (k + b)) (nu : Nat.Partition (k + c))
    (side : Fin 6 → Bool) :
    let χA := if side 0 = side 1 then 1 else spechtDim α
    let χB := if side 2 = side 3 then 1 else spechtDim β
    let χC := if side 4 = side 5 then 1 else spechtDim γ
    ∃ Ψ_red : Tensor3 nA nB nC →
        (∀ m : Fin 6, Fin (kyRedDim (nA := nA) (nB := nB) (nC := nC) α β γ lam mu nu m)) → ℂ,
      let Φ_red : Tensor3 nA nB nC →
          Matrix (∀ m : {m // side m = true}, Fin (kyRedDim (nA := nA) (nB := nB) (nC := nC) α β γ lam mu nu m.1))
                 (∀ m : {m // side m = false}, Fin (kyRedDim (nA := nA) (nB := nB) (nC := nC) α β γ lam mu nu m.1)) ℂ :=
        fun T r col => Ψ_red T fun m => if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩
      (∀ T : Tensor3 nA nB nC,
        (kyFlattening α β γ lam mu nu side T).rank = χA * χB * χC * (Φ_red T).rank) ∧
      (∀ (S : Set (Tensor3 nA nB nC)) (T : Tensor3 nA nB nC),
        (∀ T' ∈ S, (kyFlattening α β γ lam mu nu side T').rank < (kyFlattening α β γ lam mu nu side T).rank) ↔
        (∀ T' ∈ S, (Φ_red T').rank < (Φ_red T).rank)) := by
  classical
  obtain ⟨Z0, Z1, _, _, _, _, e0, e1, U0, U0i, U1, U1i, ψA, _, hU0i, hU1i, _, hψA⟩ :=
    single_mode_isotypic_factor nA k a α lam
  obtain ⟨Z2, Z3, _, _, _, _, e2, e3, U2, U2i, U3, U3i, ψB, _, hU2i, hU3i, _, hψB⟩ :=
    single_mode_isotypic_factor nB k b β mu
  obtain ⟨Z4, Z5, _, _, _, _, e4, e5, U4, U4i, U5, U5i, ψC, _, hU4i, hU5i, _, hψC⟩ :=
    single_mode_isotypic_factor nC k c γ nu
  let dR := kyRedDim (nA := nA) (nB := nB) (nC := nC) α β γ lam mu nu
  let Ψ_red : Tensor3 nA nB nC → (∀ m : Fin 6, Fin (dR m)) → ℂ := fun T w =>
    ∑ gA : Fin k → Fin nA, ∑ gB : Fin k → Fin nB, ∑ gC : Fin k → Fin nC,
      (∏ t : Fin k, T (gA t) (gB t) (gC t)) *
        ψA gA (w 0) (w 1) * ψB gB (w 2) (w 3) * ψC gC (w 4) (w 5)
  let Φ_red : Tensor3 nA nB nC →
      Matrix (∀ m : {m // side m = true}, Fin (dR m.1))
             (∀ m : {m // side m = false}, Fin (dR m.1)) ℂ :=
    fun T r col => Ψ_red T fun m => if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩
  let χA := if side 0 = side 1 then 1 else spechtDim α
  let χB := if side 2 = side 3 then 1 else spechtDim β
  let χC := if side 4 = side 5 then 1 else spechtDim γ
  have hrk : ∀ T : Tensor3 nA nB nC,
      (kyFlattening α β γ lam mu nu side T).rank = χA * χB * χC * (Φ_red T).rank := by
    let U : ∀ m : Fin 6, Matrix (kyFactorIdx nA nB nC k a b c m) (kyFactorIdx nA nB nC k a b c m) ℂ
      | 0 => U0 | 1 => U1ᵀ | 2 => U2 | 3 => U3ᵀ | 4 => U4 | 5 => U5ᵀ
    let Uinv : ∀ m : Fin 6, Matrix (kyFactorIdx nA nB nC k a b c m) (kyFactorIdx nA nB nC k a b c m) ℂ
      | 0 => U0i | 1 => U1iᵀ | 2 => U2i | 3 => U3iᵀ | 4 => U4i | 5 => U5iᵀ
    have hUinv : ∀ m : Fin 6, Uinv m * U m = 1 := fun m => by
      fin_cases m
      · exact hU0i
      · dsimp [Uinv, U]; rw [← Matrix.transpose_mul, hU1i, Matrix.transpose_one]
      · exact hU2i
      · dsimp [Uinv, U]; rw [← Matrix.transpose_mul, hU3i, Matrix.transpose_one]
      · exact hU4i
      · dsimp [Uinv, U]; rw [← Matrix.transpose_mul, hU5i, Matrix.transpose_one]
    let fA := spechtDim α; let fB := spechtDim β; let fC := spechtDim γ
    let fM : Fin 6 → ℕ := sixModeDim fA fB fC
    let Z : Fin 6 → Type
      | 0 => Z0 | 1 => Z1 | 2 => Z2 | 3 => Z3 | 4 => Z4 | 5 => Z5
    let eM : ∀ m : Fin 6, kyFactorIdx nA nB nC k a b c m ≃ (Fin (dR m) × Fin (fM m)) ⊕ Z m
      | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 | 5 => e5
    let isActive (sb : Bool) (r : ∀ m : {m // side m = sb}, kyFactorIdx nA nB nC k a b c m.1) : Prop :=
      ∀ m : {m // side m = sb}, (eM m.1 (r m)).isLeft
    -- Compute rank directly on the active subblock via `Matrix.rank_fromBlocks` + `rank_kronecker_eq`!
    intro T
    let mkR (r0 : Fin (dR 0)) (r1 : Fin (dR 1)) (r2 : Fin (dR 2)) (r3 : Fin (dR 3))
        (r4 : Fin (dR 4)) (r5 : Fin (dR 5)) : ∀ m : Fin 6, Fin (dR m)
      | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | 5 => r5
    let G (w : ∀ m, kyFactorIdx nA nB nC k a b c m) : ℂ :=
      evalActive6 (fun p0 p1 p2 p3 p4 p5 =>
        Ψ_red T (mkR p0.1 p1.1 p2.1 p3.1 p4.1 p5.1) *
          (if p0.2 = p1.2 then 1 else 0) * (if p2.2 = p3.2 then 1 else 0) *
          (if p4.2 = p5.2 then 1 else 0))
        (e0 (w 0)) (e1 (w 1)) (e2 (w 2)) (e3 (w 3)) (e4 (w 4)) (e5 (w 5))
    have hFG : ∀ w, G w = ∑ w' : ∀ m, kyFactorIdx nA nB nC k a b c m,
        (∏ m : Fin 6, U m (w m) (w' m)) *
          kyProjectedTensor α β γ lam mu nu T w' := by
      intro w
      let e6 : (∀ m, kyFactorIdx nA nB nC k a b c m) ≃
          (kyFactorIdx nA nB nC k a b c 4 × kyFactorIdx nA nB nC k a b c 5) ×
          (kyFactorIdx nA nB nC k a b c 2 × kyFactorIdx nA nB nC k a b c 3) ×
          (kyFactorIdx nA nB nC k a b c 0 × kyFactorIdx nA nB nC k a b c 1) :=
        { toFun := fun f => ((f 4, f 5), (f 2, f 3), (f 0, f 1))
          invFun := fun p m => match m with
            | 0 => p.2.2.1 | 1 => p.2.2.2 | 2 => p.2.1.1 | 3 => p.2.1.2 | 4 => p.1.1 | 5 => p.1.2
          left_inv := fun f => by funext m; fin_cases m <;> rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      have hpair_mul : ∀ (n' k' a' : ℕ) (α' : Nat.Partition a') (lam' : Nat.Partition (k' + a'))
          (Ua : Matrix (Fin (k' + a') → Fin n') (Fin (k' + a') → Fin n') ℂ)
          (Ub : Matrix (Fin a' → Fin n') (Fin a' → Fin n') ℂ)
          (g : Fin k' → Fin n') x y,
          (Ua * modeSlice n' k' a' α' lam' g * Ub) x y =
            ∑ x', ∑ y', Ua x x' * Ubᵀ y y' * modeSlice n' k' a' α' lam' g x' y' := by
        intro _ _ _ _ _ Ua Ub g x y
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring
      have hR : (∑ w', (∏ m : Fin 6, U m (w m) (w' m)) *
          kyProjectedTensor α β γ lam mu nu T w') =
          ∑ gA, ∑ gB, ∑ gC, (∏ t : Fin k, T (gA t) (gB t) (gC t)) *
            (U0 * modeSlice nA k a α lam gA * U1) (w 0) (w 1) *
            (U2 * modeSlice nB k b β mu gB * U3) (w 2) (w 3) *
            (U4 * modeSlice nC k c γ nu gC * U5) (w 4) (w 5) := by
        simp only [kyProjectedTensor, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun gA _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun gB _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun gC _ => ?_
        rw [← e6.symm.sum_comp]
        simp only [e6, Equiv.coe_fn_symm_mk, Fin.prod_univ_six, U,
          hpair_mul, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
          Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ =>
          Finset.sum_congr rfl fun x4 _ => Finset.sum_congr rfl fun x5 _ => by ring
      rw [hR]
      simp_rw [hψA, hψB, hψC, Matrix.submatrix_apply]
      exact evalActive6_fromBlocks (fun gA gB gC => ∏ t : Fin k, T (gA t) (gB t) (gC t))
        ψA ψB ψC (e0 (w 0)) (e1 (w 1)) (e2 (w 2)) (e3 (w 3)) (e4 (w 4)) (e5 (w 5))
    change (Matrix.of fun (r : ∀ m : {m // side m = true}, kyFactorIdx nA nB nC k a b c m.1)
        (col : ∀ m : {m // side m = false}, kyFactorIdx nA nB nC k a b c m.1) =>
      kyProjectedTensor α β γ lam mu nu T fun m => if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩).rank = _
    rw [rank_factor_change side U Uinv hUinv _ G hFG]
    -- Restrict to the active `(Fin dR × Fin fM)` block, which is `Φ_red T ⊗ₖ idA ⊗ₖ idB ⊗ₖ idC`.
    let RAct := (∀ m : {m // side m = true}, Fin (dR m.1)) ×
      (pairIdx true (side 0) (side 1) fA × pairIdx true (side 2) (side 3) fB × pairIdx true (side 4) (side 5) fC)
    let CAct := (∀ m : {m // side m = false}, Fin (dR m.1)) ×
      (pairIdx false (side 0) (side 1) fA × pairIdx false (side 2) (side 3) fB × pairIdx false (side 4) (side 5) fC)
    let KMat : Matrix RAct CAct ℂ :=
      Φ_red T ⊗ₖ (pairMat (side 0) (side 1) fA ⊗ₖ (pairMat (side 2) (side 3) fB ⊗ₖ pairMat (side 4) (side 5) fC))
    let MG := Matrix.of fun (r : ∀ m : {m // side m = true}, kyFactorIdx nA nB nC k a b c m.1)
        (col : ∀ m : {m // side m = false}, kyFactorIdx nA nB nC k a b c m.1) =>
      G fun m => if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩
    have hK_rank : KMat.rank = χA * χB * χC * (Φ_red T).rank := by
      have hBC := rank_kronecker_eq (pairMat (side 2) (side 3) fB) (pairMat (side 4) (side 5) fC)
      have hABC := rank_kronecker_eq (pairMat (side 0) (side 1) fA)
        (pairMat (side 2) (side 3) fB ⊗ₖ pairMat (side 4) (side 5) fC)
      have hAll := rank_kronecker_eq (Φ_red T)
        (pairMat (side 0) (side 1) fA ⊗ₖ (pairMat (side 2) (side 3) fB ⊗ₖ pairMat (side 4) (side 5) fC))
      have hK : KMat.rank = (Φ_red T).rank * ((pairMat (side 0) (side 1) fA).rank *
          ((pairMat (side 2) (side 3) fB).rank * (pairMat (side 4) (side 5) fC).rank)) := by
        dsimp only [KMat]
        convert hAll.trans (by rw [hABC, hBC])
      rw [hK, rank_pairMat (side 0) (side 1) (spechtDim_pos α),
          rank_pairMat (side 2) (side 3) (spechtDim_pos β),
          rank_pairMat (side 4) (side 5) (spechtDim_pos γ)]
      dsimp only [χA, χB, χC, fA, fB, fC]; ring
    rw [← hK_rank]
    -- Show `MG` is `fromBlocks KMat 0 0 0` up to row/column equivalences.
    let eSide (sb : Bool) := sixSideEquiv side fA fB fC sb
    let eFull (sb : Bool) : (∀ m : {m // side m = sb}, kyFactorIdx nA nB nC k a b c m.1) ≃
        ((∀ m : {m // side m = sb}, Fin (dR m.1)) ×
          (pairIdx sb (side 0) (side 1) fA × pairIdx sb (side 2) (side 3) fB × pairIdx sb (side 4) (side 5) fC)) ⊕
        {r : ∀ m : {m // side m = sb}, kyFactorIdx nA nB nC k a b c m.1 // ¬ isActive sb r} :=
      { toFun := fun r =>
          if ha : isActive sb r then
            Sum.inl (fun m => (sumGetLeft (eM m.1 (r m)) (ha m)).1,
              eSide sb fun m => (sumGetLeft (eM m.1 (r m)) (ha m)).2)
          else Sum.inr ⟨r, ha⟩
        invFun := fun z => match z with
          | Sum.inl (d, tp) => fun m => (eM m.1).symm (Sum.inl (d m, (eSide sb).symm tp m))
          | Sum.inr r => r.1
        left_inv := fun r => by
          dsimp only; split_ifs with ha
          · funext m; dsimp only
            rw [Equiv.symm_apply_apply]
            exact (eM m.1).injective (by rw [Equiv.apply_symm_apply, Prod.mk.eta, inl_sumGetLeft])
          · rfl
        right_inv := fun z => by
          rcases z with ⟨d, tp⟩ | ⟨r, hr⟩
          · have ha : isActive sb (fun m => (eM m.1).symm (Sum.inl (d m, (eSide sb).symm tp m))) :=
              fun m => by simp
            dsimp only; rw [dif_pos ha]; congr 1
            refine Prod.ext (funext fun m => congrArg Prod.fst (sumGetLeft_eq ((eM m.1).apply_symm_apply _))) ?_
            have ht : (fun m : {m // side m = sb} =>
                (sumGetLeft (eM m.1 ((eM m.1).symm (Sum.inl (d m, (eSide sb).symm tp m)))) (ha m)).2) =
                (eSide sb).symm tp :=
              funext fun m => congrArg Prod.snd (sumGetLeft_eq ((eM m.1).apply_symm_apply _))
            rw [ht, Equiv.apply_symm_apply]
          · simp [hr] }
    have hG_zero : ∀ w : ∀ m, kyFactorIdx nA nB nC k a b c m,
        (∃ m : Fin 6, ¬ (eM m (w m)).isLeft) → G w = 0 := by
      rintro w ⟨m, hm⟩
      refine evalActive6_eq_zero _ _ _ _ _ _ _ ?_
      fin_cases m
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))
    have hMG_eq : MG = Matrix.submatrix (Matrix.fromBlocks KMat 0 0 0) (eFull true) (eFull false) := by
      ext r col
      dsimp only [Matrix.submatrix_apply, MG, Matrix.of_apply]
      have hact : ∀ (sb : Bool) (u : ∀ m : {m // side m = sb}, kyFactorIdx nA nB nC k a b c m.1)
          (d : ∀ m : {m // side m = sb}, Fin (dR m.1))
          (t : pairIdx sb (side 0) (side 1) fA × pairIdx sb (side 2) (side 3) fB × pairIdx sb (side 4) (side 5) fC)
          (h : eFull sb u = Sum.inl (d, t)) (m : Fin 6) (hm : side m = sb),
          eM m (u ⟨m, hm⟩) = Sum.inl (d ⟨m, hm⟩, (eSide sb).symm t ⟨m, hm⟩) := by
        intro sb u d t h m hm
        have := congrArg (fun z => (eFull sb).symm z ⟨m, hm⟩) h
        dsimp only at this
        rw [Equiv.symm_apply_apply] at this
        simp [this, eFull]
      by_cases hr : isActive true r
      · by_cases hc : isActive false col
        · obtain ⟨dr, tr, hre⟩ : ∃ dr tr, eFull true r = Sum.inl (dr, tr) := by
            simp only [eFull, Equiv.coe_fn_mk, hr, ↓reduceDIte]; exact ⟨_, _, rfl⟩
          obtain ⟨dc, tc, hce⟩ : ∃ dc tc, eFull false col = Sum.inl (dc, tc) := by
            simp only [eFull, Equiv.coe_fn_mk, hc, ↓reduceDIte]; exact ⟨_, _, rfl⟩
          rw [hre, hce, Matrix.fromBlocks_apply₁₁]
          let w := fun m => if h : side m = true then r ⟨m, h⟩ else col ⟨m, Bool.eq_false_iff.mpr h⟩
          have hew : ∀ m : Fin 6, eM m (w m) = Sum.inl
              (if h : side m = true then dr ⟨m, h⟩ else dc ⟨m, Bool.eq_false_iff.mpr h⟩,
               if h : side m = true then (eSide true).symm tr ⟨m, h⟩ else (eSide false).symm tc ⟨m, Bool.eq_false_iff.mpr h⟩) := by
            intro m; dsimp only [w]; split_ifs with hm
            · exact hact true r dr tr hre m hm
            · exact hact false col dc tc hce m (Bool.eq_false_iff.mpr hm)
          change G w = KMat (dr, tr) (dc, tc)
          dsimp only [G, evalActive6, KMat, Φ_red, Matrix.kroneckerMap_apply]
          rw [show e0 (w 0) = eM 0 (w 0) from rfl, hew 0,
              show e1 (w 1) = eM 1 (w 1) from rfl, hew 1,
              show e2 (w 2) = eM 2 (w 2) from rfl, hew 2,
              show e3 (w 3) = eM 3 (w 3) from rfl, hew 3,
              show e4 (w 4) = eM 4 (w 4) from rfl, hew 4,
              show e5 (w 5) = eM 5 (w 5) from rfl, hew 5]
          dsimp only
          have hvec : mkR
              (if h : side 0 = true then dr ⟨0, h⟩ else dc ⟨0, Bool.eq_false_iff.mpr h⟩)
              (if h : side 1 = true then dr ⟨1, h⟩ else dc ⟨1, Bool.eq_false_iff.mpr h⟩)
              (if h : side 2 = true then dr ⟨2, h⟩ else dc ⟨2, Bool.eq_false_iff.mpr h⟩)
              (if h : side 3 = true then dr ⟨3, h⟩ else dc ⟨3, Bool.eq_false_iff.mpr h⟩)
              (if h : side 4 = true then dr ⟨4, h⟩ else dc ⟨4, Bool.eq_false_iff.mpr h⟩)
              (if h : side 5 = true then dr ⟨5, h⟩ else dc ⟨5, Bool.eq_false_iff.mpr h⟩) =
              fun m => if h : side m = true then dr ⟨m, h⟩ else dc ⟨m, Bool.eq_false_iff.mpr h⟩ := by
            funext m; fin_cases m <;> rfl
          rw [hvec]
          dsimp only [eSide, sixSideEquiv, Equiv.coe_fn_symm_mk]
          rw [pairMat_eq_get (side 0) (side 1) tr.1 tc.1,
              pairMat_eq_get (side 2) (side 3) tr.2.1 tc.2.1,
              pairMat_eq_get (side 4) (side 5) tr.2.2 tc.2.2]
          ring
        · obtain ⟨⟨m, hm⟩, hnm⟩ : ∃ m : {m // side m = false}, ¬ (eM m.1 (col m)).isLeft := by
            simpa [isActive] using hc
          have hce : eFull false col = Sum.inr ⟨col, hc⟩ := by simp [eFull, hc]
          rw [hce]
          cases eFull true r <;>
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
            exact hG_zero (fun m' => if h : side m' = true then r ⟨m', h⟩ else col ⟨m', Bool.eq_false_iff.mpr h⟩) ⟨m, by simpa [hm] using hnm⟩
      · obtain ⟨⟨m, hm⟩, hnm⟩ : ∃ m : {m // side m = true}, ¬ (eM m.1 (r m)).isLeft := by
          simpa [isActive] using hr
        have hre : eFull true r = Sum.inr ⟨r, hr⟩ := by simp [eFull, hr]
        rw [hre]
        cases eFull false col <;>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
          exact hG_zero (fun m' => if h : side m' = true then r ⟨m', h⟩ else col ⟨m', Bool.eq_false_iff.mpr h⟩) ⟨m, by simpa [hm] using hnm⟩
    change MG.rank = KMat.rank
    rw [hMG_eq, rank_submatrix_equiv_s _ (eFull true) (eFull false), rank_fromBlocks_zero]
  refine ⟨Ψ_red, hrk, fun S T => ?_⟩
  have hpos : 0 < χA * χB * χC := by
    have ha : 0 < χA := by dsimp [χA]; split_ifs <;> [norm_num; exact spechtDim_pos α]
    have hb : 0 < χB := by dsimp [χB]; split_ifs <;> [norm_num; exact spechtDim_pos β]
    have hc : 0 < χC := by dsimp [χC]; split_ifs <;> [norm_num; exact spechtDim_pos γ]
    positivity
  constructor
  · intro h T' hT'
    have hlt := h T' hT'
    rw [hrk T', hrk T] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro h T' hT'
    rw [hrk T', hrk T]
    exact Nat.mul_lt_mul_of_pos_left (h T' hT') hpos

end

end FlatteningBarriers
