import FlatteningBarriers.BorderSubAndProp12
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Self-Contained Proofs of Lovitz (2026) Lemmas 3.1, 3.3, and Theorem 5.2

This file eliminates the three external Lovitz hypotheses (`hUq`, `hLovitz33`, `hSq`)
by formalizing complete, elementary proofs of:
1. **Lovitz Lemma 3.1 (`lovitz_lemma31`, `lovitz_lemma31_rank`):** invertibility of
   `𝒦_p(∑_{ℓ} z_ℓ ⊗ v_{p+1}(β_ℓ) ⊗ v_{p+1}(γ_ℓ))` in `ℂ^{2p+1} ⊗ ℂ^{p+1} ⊗ ℂ^{p+1}`
   whenever `β` and `γ` are injective.
2. **Lovitz Lemma 3.3 (`lovitz_lemma33`):** `∑_j dim ker M_f(t_j) ≤ e * C(2e-1, e-1) * (e^2 - 1)`
   for monic polynomials `f_ℓ ∈ ℂ[t]_{<e^2}` of distinct degrees and distinct nodes `t_j`.
3. **Lovitz Lemmas 5.3, 5.4, and Theorem 5.2 (`lovitz_theorem52`, `lovitz_theorem52_rank`):**
   invertibility of the Hermite--Vandermonde central Koszul flattening `𝒦_p(S_{2p+1})`.
-/

open scoped BigOperators Matrix Polynomial
open Finset

namespace FlatteningBarriers

noncomputable section

/-! ## Section 1: Koszul flattening action and Vandermonde helpers -/

private lemma card_subFin (n k : ℕ) : Fintype.card (SubFin n k) = Nat.choose n k := by
  have heq : SubFin n k ≃ Finset.powersetCard k (univ : Finset (Fin n)) :=
    { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma choose_central_eq (p : ℕ) :
    Nat.choose (2 * p + 1) (p + 1) = Nat.choose (2 * p + 1) p := by
  rw [← Nat.choose_symm (by omega : p ≤ 2 * p + 1)]
  congr 1; omega

private def koszulSign {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun x => x < a).card

private lemma koszulSign_erase {n : ℕ} (J : Finset (Fin n)) (a : Fin n) :
    koszulSign (J.erase a) a = koszulSign J a := by
  simp only [koszulSign]
  congr 2
  ext x
  simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

private lemma koszulFlat_mulVec_apply {nA nB nC p : ℕ} (T : Tensor3 nA nB nC)
    (w : SubFin nA p × Fin nB → ℂ) (J : SubFin nA (p + 1)) (c : Fin nC) :
    (koszulFlat p T).mulVec w (J, c) =
      ∑ a : {x : Fin nA // x ∈ J.1},
        koszulSign J.1 a.1 *
          ∑ b : Fin nB, T a.1 b c *
            w (⟨J.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, J.2]; omega⟩, b) := by
  classical
  simp only [Matrix.mulVec, dotProduct, koszulFlat]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext I
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have hzero : ∀ a : Fin nA, a ∉ J.1 →
      (∑ I : SubFin nA p, ∑ b : Fin nB,
        (if a ∉ I.1 ∧ insert a I.1 = J.1 then
          (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * T a b c else 0) * w (I, b)) = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬ (a ∉ I.1 ∧ insert a I.1 = J.1) := fun ⟨_, hins⟩ => ha (hins ▸ mem_insert_self a I.1)
    simp [hne]
  rw [← Finset.sum_subset (Finset.subset_univ J.1) (fun a _ ha => hzero a ha)]
  rw [← Finset.sum_coe_sort J.1 (fun a => ∑ I : SubFin nA p, ∑ b : Fin nB,
    (if a ∉ I.1 ∧ insert a I.1 = J.1 then
      (-1 : ℂ) ^ (I.1.filter fun x => x < a).card * T a b c else 0) * w (I, b))]
  refine Finset.sum_congr rfl fun ⟨a, ha⟩ _ => ?_
  let Ia : SubFin nA p := ⟨J.1.erase a, by rw [Finset.card_erase_of_mem ha, J.2]; omega⟩
  rw [Finset.sum_eq_single Ia]
  · have hcond : a ∉ Ia.1 ∧ insert a Ia.1 = J.1 :=
      ⟨notMem_erase a J.1, insert_erase ha⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos hcond]
    have hs : (-1 : ℂ) ^ (Ia.1.filter fun x => x < a).card = koszulSign J.1 a := koszulSign_erase J.1 a
    rw [hs]; ring
  · intro I _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    have hfail : ¬ (a ∉ I.1 ∧ insert a I.1 = J.1) := by
      rintro ⟨hnot, hins⟩
      apply hne
      apply Subtype.ext
      change I.1 = J.1.erase a
      rw [← hins, erase_insert hnot]
    simp [hfail]
  · intro h; exact absurd (mem_univ Ia) h

private lemma vandermonde_col_inj {m : ℕ} (xs : Fin m → ℂ) (hxs : Function.Injective xs)
    (u : Fin m → ℂ) (hu : ∀ k : Fin m, ∑ j : Fin m, xs j ^ k.1 * u j = 0) : u = 0 := by
  have hdet : (Matrix.vandermonde xs)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hxs
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  ext k
  simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hu k

private lemma rank_eq_card_of_mulVec_inj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β ℂ)
    (hinj : ∀ w : β → ℂ, A.mulVec w = 0 → w = 0) : A.rank = Fintype.card β := by
  have hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw; exact hinj w hw
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hrn
  exact hrn

private lemma det_ne_zero_of_mulVec_inj {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hinj : ∀ w : α → ℂ, A.mulVec w = 0 → w = 0) : A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  have hlin : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact hinj
  exact Matrix.mulVec_injective_iff_isUnit.mp hlin

private lemma koszulSign_orderEmb {n m : ℕ} (J : Finset (Fin n)) (hJ : J.card = m) (r : Fin m) :
    koszulSign J (J.orderEmbOfFin hJ r) = (-1 : ℂ) ^ r.1 := by
  simp only [koszulSign]
  congr 2
  have himg : J.filter (fun x => x < J.orderEmbOfFin hJ r) =
      (Finset.univ.filter fun s : Fin m => s < r).image (J.orderEmbOfFin hJ) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hxJ, hlt⟩
      have hmem : x ∈ Set.range (J.orderEmbOfFin hJ) := by
        rw [Finset.range_orderEmbOfFin]; exact hxJ
      obtain ⟨s, rfl⟩ := hmem
      exact ⟨s, (J.orderEmbOfFin hJ).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem J hJ s, (J.orderEmbOfFin hJ).lt_iff_lt.mpr hs⟩
  rw [himg, Finset.card_image_of_injective _ (J.orderEmbOfFin hJ).injective]
  have hfin : (Finset.univ.filter fun s : Fin m => s < r) = (Finset.range r.1).attach.image
      (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) r.2⟩) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
    constructor
    · intro hs; exact ⟨s.1, hs, Fin.ext rfl⟩
    · rintro ⟨t, ht, hst⟩; rw [← hst]; exact ht
  rw [hfin, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-! ## Section 2: Lovitz Lemma 3.1 (invertibility of `𝒦_p(U_{2p+1})`) -/

/-- Lovitz's Vandermonde-type base tensor `U_{2p+1}(β, γ) ∈ ℂ^{2p+1} ⊗ ℂ^{p+1} ⊗ ℂ^{p+1}`. -/
def lovitzU (p : ℕ) (β γ : Fin (2 * p + 1) → ℂ) : Tensor3 (2 * p + 1) (p + 1) (p + 1) :=
  fun ℓ u v => β ℓ ^ u.1 * γ ℓ ^ v.1

/-- Canonical base tensor `U_{2p+1}` with nodes `1, 2, ..., 2p + 1`. -/
def lovitzUq (p : ℕ) : Tensor3 (2 * p + 1) (p + 1) (p + 1) :=
  lovitzU p (fun ℓ => ((ℓ.1 + 1 : ℕ) : ℂ)) (fun ℓ => ((ℓ.1 + 1 : ℕ) : ℂ))

/-- Lovitz Lemma 3.1 (`arXiv:2610.08504v1`): `𝒦_p(U_{2p+1}(β, γ))` has trivial kernel
whenever `β` and `γ` are injective. -/
theorem lovitz_lemma31 (p : ℕ) {β γ : Fin (2 * p + 1) → ℂ}
    (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (w : SubFin (2 * p + 1) p × Fin (p + 1) → ℂ)
    (hw : (koszulFlat p (lovitzU p β γ)).mulVec w = 0) : w = 0 := by
  classical
  have hphi : ∀ (I : SubFin (2 * p + 1) p) (a : Fin (2 * p + 1)), a ∉ I.1 →
      ∑ u : Fin (p + 1), β a ^ u.1 * w (I, u) = 0 := by
    intro I a ha
    let J : SubFin (2 * p + 1) (p + 1) := ⟨insert a I.1, by rw [Finset.card_insert_of_notMem ha, I.2]⟩
    let emb : Fin (p + 1) ↪o Fin (2 * p + 1) := J.1.orderEmbOfFin J.2
    have hcoeff : ∀ r : Fin (p + 1),
        koszulSign J.1 (emb r) *
          ∑ u : Fin (p + 1), β (emb r) ^ u.1 *
            w (⟨J.1.erase (emb r), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega⟩, u) = 0 := by
      have hv := vandermonde_col_inj (fun r : Fin (p + 1) => γ (emb r)) (hγ.comp emb.injective)
        (fun r : Fin (p + 1) => koszulSign J.1 (emb r) *
          ∑ u : Fin (p + 1), β (emb r) ^ u.1 *
            w (⟨J.1.erase (emb r), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega⟩, u))
        (by
          intro v
          have hrow := congrFun hw (J, v)
          rw [Pi.zero_apply, koszulFlat_mulVec_apply] at hrow
          rw [← hrow]
          let eJ : Fin (p + 1) ≃ {x : Fin (2 * p + 1) // x ∈ J.1} :=
            Equiv.ofBijective (fun r => ⟨emb r, Finset.orderEmbOfFin_mem J.1 J.2 r⟩)
              ⟨fun r₁ r₂ h => emb.injective (congrArg Subtype.val h),
               fun ⟨x, hx⟩ => by
                 have hm : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
                 obtain ⟨r, rfl⟩ := hm; exact ⟨r, rfl⟩⟩
          refine Fintype.sum_equiv eJ _ _ fun r => ?_
          simp only [eJ, Equiv.ofBijective_apply, lovitzU, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring)
      exact congrFun hv
    have hamem : a ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact mem_insert_self a I.1
    obtain ⟨r₀, hr₀⟩ := hamem
    have hc0 := hcoeff r₀
    have hsign_ne : koszulSign J.1 (emb r₀) ≠ 0 := by simp [koszulSign]
    have hzero := (mul_eq_zero.mp hc0).resolve_left hsign_ne
    have hIeq : (⟨J.1.erase (emb r₀), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r₀), J.2]; omega⟩ :
        SubFin (2 * p + 1) p) = I := by
      apply Subtype.ext; change (insert a I.1).erase (emb r₀) = I.1
      rw [hr₀, Finset.erase_insert ha]
    rwa [hIeq, hr₀] at hzero
  funext ⟨I, u⟩
  have hc_card : I.1ᶜ.card = p + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, I.2]; omega
  let embC : Fin (p + 1) ↪o Fin (2 * p + 1) := I.1ᶜ.orderEmbOfFin hc_card
  have hdet : (Matrix.vandermonde (fun r : Fin (p + 1) => β (embC r))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hβ.comp embC.injective)
  have hmul : (Matrix.vandermonde (fun r : Fin (p + 1) => β (embC r))).mulVec (fun u' => w (I, u')) = 0 := by
    ext r
    have hmem : embC r ∈ I.1ᶜ := Finset.orderEmbOfFin_mem I.1ᶜ hc_card r
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using hphi I (embC r) (Finset.mem_compl.mp hmem)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) u

theorem lovitz_lemma31_rank (p : ℕ) {β γ : Fin (2 * p + 1) → ℂ}
    (hβ : Function.Injective β) (hγ : Function.Injective γ) :
    (p + 1) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p (lovitzU p β γ)).rank := by
  rw [rank_eq_card_of_mulVec_inj _ (lovitz_lemma31 p hβ hγ), Fintype.card_prod,
    card_subFin, Fintype.card_fin, mul_comm]

theorem lovitzUq_rank (p : ℕ) :
    (p + 1) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p (lovitzUq p)).rank :=
  lovitz_lemma31_rank p
    (fun a b h => Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h)))
    (fun a b h => Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h)))

/-! ## Section 3: Lovitz Lemma 3.3 (polynomial degree / kernel sum bound) -/

private lemma poly_matrix_det_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ[X]) (D : ℕ) (hD : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hunit : ((σ.sign : ℤ) : ℂ[X]).natDegree = 0 := Polynomial.natDegree_intCast _
  rw [hunit, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : ι, (M (σ i) i).natDegree ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => hD (σ i) i
    _ = Fintype.card ι * D := by simp

private lemma poly_matrix_X_sub_C_pow_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ[X]) (a : ℂ) :
    (Polynomial.X - Polynomial.C a) ^ (Fintype.card ι - (M.map (Polynomial.evalRingHom a)).rank) ∣ M.det := by
  classical
  set A : Matrix ι ι ℂ := M.map (Polynomial.evalRingHom a)
  set K : Submodule ℂ (ι → ℂ) := LinearMap.ker (Matrix.mulVecLin Aᵀ)
  have hrk : Module.finrank ℂ K = Fintype.card ι - A.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Aᵀ)
    rw [Module.finrank_pi] at hrn
    change Aᵀ.rank + Module.finrank ℂ K = Fintype.card ι at hrn
    rw [Matrix.rank_transpose] at hrn
    omega
  set r := Module.finrank ℂ K
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  have hrk' : r + Module.finrank ℂ K' = Fintype.card ι := by
    have := Submodule.finrank_add_eq_of_isCompl hKK'
    rwa [Module.finrank_pi] at this
  set r' := Module.finrank ℂ K'
  let bK : Module.Basis (Fin r) ℂ K := Module.finBasis ℂ K
  let bK' : Module.Basis (Fin r') ℂ K' := Module.finBasis ℂ K'
  let bSum : Module.Basis (Fin r ⊕ Fin r') ℂ (ι → ℂ) :=
    (bK.prod bK').map (Submodule.prodEquivOfIsCompl K K' hKK')
  have hcard_eq : Fintype.card ι = Fintype.card (Fin r ⊕ Fin r') := by
    simp [Fintype.card_sum, hrk']
  let eIdx : ι ≃ Fin r ⊕ Fin r' := Fintype.equivOfCardEq hcard_eq
  let P : Matrix ι ι ℂ := fun i j => bSum (eIdx i) j
  have hP_det : P.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    refine det_ne_zero_of_mulVec_inj Pᵀ fun v hv => ?_
    have hli := bSum.linearIndependent
    have hcomb : ∑ i : ι, v i • bSum (eIdx i) = 0 := by
      ext j
      have hj := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, P] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hcomb' : ∑ s : Fin r ⊕ Fin r', v (eIdx.symm s) • bSum s = 0 := by
      rw [← hcomb]
      exact Fintype.sum_equiv eIdx.symm _ _ fun s => by simp
    have hzero := Fintype.linearIndependent_iff.mp hli (fun s => v (eIdx.symm s)) hcomb'
    funext i
    simpa using hzero (eIdx i)
  let Q : Matrix ι ι ℂ[X] := P.map Polynomial.C * M
  let S : Finset ι := Finset.univ.filter fun i => (eIdx i).isLeft
  have hScard : S.card = r := by
    have himg : S = Finset.univ.image (fun t : Fin r => eIdx.symm (Sum.inl t)) := by
      ext i; simp only [S, mem_filter, mem_univ, true_and, mem_image]
      cases h : eIdx i with
      | inl t =>
        simp only [Sum.isLeft_inl, true_iff]
        exact ⟨t, by rw [← h, Equiv.symm_apply_apply]⟩
      | inr t =>
        simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff, not_exists]
        intro u hu
        have := congrArg eIdx hu
        rw [Equiv.apply_symm_apply, h] at this
        cases this
    rw [himg, Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (eIdx.symm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hdvd_row : ∀ i ∈ S, ∀ j : ι, (Polynomial.X - Polynomial.C a) ∣ Q i j := by
    intro i hi j
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have hQeval : Q.map (Polynomial.evalRingHom a) = P * A := by
      ext x y
      simp only [Q, A, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    change (Q.map (Polynomial.evalRingHom a)) i j = 0
    rw [hQeval, Matrix.mul_apply]
    simp only [S, mem_filter, mem_univ, true_and] at hi
    cases he : eIdx i with
    | inr t => simp [he] at hi
    | inl t =>
      have hmemK : (fun k => P i k) ∈ K := by
        have hEq : bSum (eIdx i) = (bK t : ι → ℂ) := by
          simp [he, bSum, Submodule.prodEquivOfIsCompl]
        change bSum (eIdx i) ∈ K
        rw [hEq]
        exact (bK t).2
      have hmv := congrFun (LinearMap.mem_ker.mp hmemK) j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hmv
      rw [← hmv]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdvd_Q : (Polynomial.X - Polynomial.C a) ^ r ∣ Q.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hprod_eq : (∏ i : ι, Q (σ i) i) = (∏ i ∈ S, Q i (σ⁻¹ i)) * (∏ i ∈ Sᶜ, Q i (σ⁻¹ i)) := by
      rw [Finset.prod_mul_prod_compl S (fun i => Q i (σ⁻¹ i))]
      exact Fintype.prod_equiv σ _ _ fun i => by simp
    rw [hprod_eq]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← hScard]
    simpa using Finset.prod_dvd_prod_of_dvd (s := S) (fun _ => Polynomial.X - Polynomial.C a)
      (fun i => Q i (σ⁻¹ i)) (fun i hi => hdvd_row i hi (σ⁻¹ i))
  have hQdet : Q.det = Polynomial.C P.det * M.det := by
    have hPc : (P.map Polynomial.C).det = Polynomial.C P.det := (RingHom.map_det Polynomial.C P).symm
    simp only [Q, Matrix.det_mul, hPc]
  rw [hQdet] at hdvd_Q
  rcases hdvd_Q with ⟨q, hq⟩
  refine ⟨Polynomial.C P.det⁻¹ * q, ?_⟩
  calc M.det = Polynomial.C P.det⁻¹ * (Polynomial.C P.det * M.det) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hP_det, map_one, one_mul]
    _ = Polynomial.C P.det⁻¹ * ((Polynomial.X - Polynomial.C a) ^ r * q) := by rw [hq]
    _ = (Polynomial.X - Polynomial.C a) ^ (Fintype.card ι - A.rank) * (Polynomial.C P.det⁻¹ * q) := by
          rw [hrk]; ring

private lemma rank_submatrix_equiv' {α β γ δ : Type*} [Fintype α] [Fintype β]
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

/-- Lovitz Lemma 3.3 (`arXiv:2610.08504v1`): total kernel dimension of `M_f(t)` over distinct
points `t_0, ..., t_{L-1} ∈ ℂ` is at most `e * C(2e - 1, e - 1) * (e^2 - 1)`. -/
theorem lovitz_lemma33 {e : ℕ} (he : 1 ≤ e)
    (f : Fin (2 * e - 1) → Fin (e ^ 2) → ℂ) (deg : Fin (2 * e - 1) ↪ Fin (e ^ 2))
    (hmonic : ∀ ℓ, f ℓ (deg ℓ) = 1) (hhi : ∀ ℓ α, deg ℓ < α → f ℓ α = 0)
    (L : ℕ) (pts : Fin L ↪ ℂ) :
    ∑ j : Fin L, (e * Nat.choose (2 * e - 1) (e - 1) - (lovitzMf e (2 * e - 1) f (pts j)).rank) ≤
      e * Nat.choose (2 * e - 1) (e - 1) * (e ^ 2 - 1) := by
  classical
  let p := e - 1
  have he_eq : e = p + 1 := by omega
  let s := 2 * e - 1
  have hs_eq : s = 2 * p + 1 := by omega
  let Row := SubFin s e × Fin e
  let Col := SubFin s p × Fin e
  have hcard_col : Fintype.card Col = e * Nat.choose s p := by
    simp only [Col, Fintype.card_prod, card_subFin, Fintype.card_fin, mul_comm]
  have hcard_row : Fintype.card Row = Fintype.card Col := by
    simp only [Row, Col, Fintype.card_prod, card_subFin, Fintype.card_fin]
    have hc : Nat.choose s e = Nat.choose s p := by
      rw [hs_eq, he_eq]; exact choose_central_eq p
    rw [hc]
  let eRow : Row ≃ Col := Fintype.equivOfCardEq hcard_row
  let Pf : Matrix Col Col ℂ[X] := fun i j =>
    let r' := eRow.symm i
    ∑ ℓ : Fin s, if ℓ ∉ j.1.1 ∧ insert ℓ j.1.1 = r'.1.1 then
      Polynomial.C ((-1 : ℂ) ^ (j.1.1.filter fun x => x < ℓ).card) *
        ∑ α : Fin (e ^ 2), Polynomial.C (f ℓ α * ((2 : ℂ) ^ (j.2.1 + r'.2.1)) ^ α.1) * Polynomial.X ^ α.1
    else 0
  have hPf_eval : ∀ t : ℂ, Pf.map (Polynomial.evalRingHom t) = (lovitzMf e s f t).submatrix eRow.symm id := by
    intro t; ext i j
    simp only [Pf, lovitzMf, he, ↓reduceDIte, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      koszulFlat, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs
    · simp only [map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, mul_pow, mul_assoc]
    · simp only [map_zero]
  have hrank_eq : ∀ t : ℂ, (lovitzMf e s f t).rank = (Pf.map (Polynomial.evalRingHom t)).rank := by
    intro t
    rw [hPf_eval t]
    exact (rank_submatrix_equiv' (lovitzMf e s f t) eRow.symm (Equiv.refl Col)).symm
  -- Degree bound `Pf.det.natDegree ≤ N * (e^2 - 1)`.
  have hdeg_Pf : Pf.det.natDegree ≤ Fintype.card Col * (e ^ 2 - 1) := by
    refine poly_matrix_det_natDegree_le Pf (e ^ 2 - 1) fun i j => ?_
    dsimp only [Pf]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ℓ _ => ?_⟩
    dsimp only [Function.comp_apply]
    split_ifs
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun α _ => ?_⟩
      dsimp only [Function.comp_apply]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      omega
    · simp
  -- Nonzeroness `Pf.det ≠ 0` by rescaling `t = s_⁻¹` and sending `s_ → 0`.
  have hg_ne : Pf.det ≠ 0 := by
    let R (z : ℂ) : Matrix Col Col ℂ := fun i j =>
      let r' := eRow.symm i
      ∑ ℓ : Fin s, if ℓ ∉ j.1.1 ∧ insert ℓ j.1.1 = r'.1.1 then
        (-1 : ℂ) ^ (j.1.1.filter fun x => x < ℓ).card *
          ∑ α : Fin (e ^ 2), if α ≤ deg ℓ then
            f ℓ α * ((2 : ℂ) ^ (j.2.1 + r'.2.1)) ^ α.1 * z ^ ((deg ℓ).1 - α.1)
          else 0
      else 0
    have hR0_det : (R 0).det ≠ 0 := by
      let γ : Fin (2 * p + 1) → ℂ := fun ℓ => (2 : ℂ) ^ (deg (Fin.cast hs_eq.symm ℓ)).1
      have hγ_inj : Function.Injective γ := by
        intro a b hab
        have hnorm : ∀ m : ℕ, ‖(2 : ℂ) ^ m‖ = (2 : ℝ) ^ m := fun m => by simp
        have := congrArg norm hab
        simp only [γ, hnorm] at this
        have hdeq : (deg (Fin.cast hs_eq.symm a)).1 = (deg (Fin.cast hs_eq.symm b)).1 := by
          exact_mod_cast (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective this
        have := deg.injective (Fin.ext hdeq)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      refine det_ne_zero_of_mulVec_inj (R 0) fun w hw => ?_
      let eSub (k : ℕ) : SubFin (2 * p + 1) k ≃ SubFin s k :=
        { toFun := fun S => ⟨S.1.map (Fin.castOrderIso hs_eq.symm).toEmbedding, by simp [S.2]⟩
          invFun := fun S => ⟨S.1.map (Fin.castOrderIso hs_eq).toEmbedding, by simp [S.2]⟩
          left_inv := fun S => by ext x; simp
          right_inv := fun S => by ext x; simp }
      let eColU : SubFin (2 * p + 1) p × Fin (p + 1) ≃ Col :=
        Equiv.prodCongr (eSub p) (finCongr he_eq.symm)
      let eRowU : SubFin (2 * p + 1) (p + 1) × Fin (p + 1) ≃ Row :=
        Equiv.prodCongr
          { toFun := fun S => ⟨S.1.map (Fin.castOrderIso hs_eq.symm).toEmbedding, by simp [S.2, he_eq]⟩
            invFun := fun S => ⟨S.1.map (Fin.castOrderIso hs_eq).toEmbedding, by simp [S.2, ← he_eq]⟩
            left_inv := fun S => by ext x; simp
            right_inv := fun S => by ext x; simp }
          (finCongr he_eq.symm)
      have hUeq : koszulFlat p (lovitzU p γ γ) = (R 0).submatrix (eRow ∘ eRowU) eColU := by
        ext ⟨J, v⟩ ⟨I, u⟩
        simp only [koszulFlat, Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, R]
        refine Fintype.sum_equiv (finCongr hs_eq.symm) _ _ fun ℓ => ?_
        have heCol1 : (eColU (I, u)).1.1 = I.1.map (Fin.castOrderIso hs_eq.symm).toEmbedding := rfl
        have heRow1 : (eRowU (J, v)).1.1 = J.1.map (Fin.castOrderIso hs_eq.symm).toEmbedding := rfl
        have heCol2 : (eColU (I, u)).2 = Fin.cast he_eq.symm u := rfl
        have heRow2 : (eRowU (J, v)).2 = Fin.cast he_eq.symm v := rfl
        have hcastEmb : ∀ x : Fin (2 * p + 1),
            (Fin.castOrderIso hs_eq.symm).toEmbedding x = Fin.cast hs_eq.symm x := fun _ => rfl
        have hmem_iff : ℓ ∉ I.1 ↔ finCongr hs_eq.symm ℓ ∉ (eColU (I, u)).1.1 := by
          rw [heCol1, finCongr_apply]
          simp only [Finset.mem_map, hcastEmb, Fin.cast_inj, exists_eq_right]
        have hins_iff : insert ℓ I.1 = J.1 ↔ insert (finCongr hs_eq.symm ℓ) (eColU (I, u)).1.1 = (eRowU (J, v)).1.1 := by
          rw [heCol1, heRow1, finCongr_apply]
          constructor
          · intro h; ext x
            simp only [Finset.mem_insert, Finset.mem_map, hcastEmb]
            constructor
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact ⟨ℓ, h ▸ mem_insert_self ℓ I.1, rfl⟩
              · exact ⟨y, h ▸ mem_insert_of_mem hy, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              rw [← h, Finset.mem_insert] at hy
              rcases hy with rfl | hy
              · exact Or.inl rfl
              · exact Or.inr ⟨y, hy, rfl⟩
          · intro h; ext y
            have hx := Finset.ext_iff.mp h (Fin.cast hs_eq.symm y)
            simp only [Finset.mem_insert, Finset.mem_map, hcastEmb, Fin.cast_inj, exists_eq_right] at hx
            simpa only [Finset.mem_insert] using hx
        have hfilt : (I.1.filter fun x => x < ℓ).card =
            ((eColU (I, u)).1.1.filter fun x => x < finCongr hs_eq.symm ℓ).card := by
          rw [heCol1, Finset.filter_map, Finset.card_map]
          rfl
        simp only [hmem_iff, hins_iff]
        split_ifs with hc
        · rw [← hfilt]
          congr 1
          rw [Finset.sum_eq_single (deg (finCongr hs_eq.symm ℓ))]
          · rw [heCol2, heRow2]
            simp only [le_refl, ↓reduceIte, hmonic, one_mul, Nat.sub_self, pow_zero, mul_one,
              lovitzU, γ, finCongr_apply, Fin.val_cast]
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
          · intro α _ hne
            split_ifs with hle
            · have hpos : (deg (finCongr hs_eq.symm ℓ)).1 - α.1 ≠ 0 := by
                have : α.1 < (deg (finCongr hs_eq.symm ℓ)).1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
                omega
              rw [zero_pow hpos, mul_zero]
            · rfl
          · intro h; exact absurd (mem_univ _) h
        · rfl
      have hU_zero : (koszulFlat p (lovitzU p γ γ)).mulVec (w ∘ eColU) = 0 := by
        ext r
        have hr : (R 0 *ᵥ w) (eRow (eRowU r)) = 0 := congrFun hw (eRow (eRowU r))
        calc (koszulFlat p (lovitzU p γ γ)).mulVec (w ∘ eColU) r
            = (R 0 *ᵥ w) (eRow (eRowU r)) := by
              rw [hUeq, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
              exact Fintype.sum_equiv eColU _ _ fun c => by simp
          _ = 0 := hr
      have hw0 := lovitz_lemma31 p hγ_inj hγ_inj (w ∘ eColU) hU_zero
      funext i
      simpa using congrFun hw0 (eColU.symm i)
    intro hg0
    let DR : Row → ℕ := fun r' => ∑ ℓ ∈ r'.1.1, (deg ℓ).1
    let DC : Col → ℕ := fun c' => ∑ ℓ ∈ c'.1.1, (deg ℓ).1
    have hRz : ∀ z : ℂ, z ≠ 0 → (R z).det = 0 := by
      intro z hz
      have hfact : R z = Matrix.diagonal (fun i => z ^ DR (eRow.symm i)) *
          (Pf.map (Polynomial.evalRingHom z⁻¹)) * Matrix.diagonal (fun j => (z⁻¹) ^ DC j) := by
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [R, Pf, Matrix.map_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        split_ifs with hc
        · simp only [map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            Polynomial.eval_X, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hDR : DR (eRow.symm i) = (deg ℓ).1 + DC j := by
            simp only [DR, DC, ← hc.2, Finset.sum_insert hc.1]
          by_cases hle : α ≤ deg ℓ
          · rw [if_pos hle, hDR]
            have hpow : z ^ (deg ℓ).1 * (z ^ α.1)⁻¹ = z ^ ((deg ℓ).1 - α.1) := by
              rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz), ← pow_add, Nat.sub_add_cancel hle]
            have hcancel : z ^ DC j * (z ^ DC j)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
            calc (-1 : ℂ) ^ (j.1.1.filter fun x => x < ℓ).card *
                    (f ℓ α * ((2 : ℂ) ^ (j.2.1 + (eRow.symm i).2.1)) ^ α.1 * z ^ ((deg ℓ).1 - α.1))
                = (-1 : ℂ) ^ (j.1.1.filter fun x => x < ℓ).card *
                    (f ℓ α * ((2 : ℂ) ^ (j.2.1 + (eRow.symm i).2.1)) ^ α.1 * (z ^ (deg ℓ).1 * (z ^ α.1)⁻¹)) *
                    (z ^ DC j * (z ^ DC j)⁻¹) := by rw [hpow, hcancel, mul_one]
              _ = z ^ ((deg ℓ).1 + DC j) *
                    ((-1 : ℂ) ^ (j.1.1.filter fun x => x < ℓ).card *
                      (f ℓ α * ((2 : ℂ) ^ (j.2.1 + (eRow.symm i).2.1)) ^ α.1 * (z⁻¹) ^ α.1)) *
                    (z⁻¹) ^ DC j := by rw [pow_add z]; simp only [inv_pow]; ring
          · rw [if_neg hle, hhi ℓ α (lt_of_not_ge hle)]; ring
        · simp
      have hdet_map : (Pf.map (Polynomial.evalRingHom z⁻¹)).det = (Polynomial.evalRingHom z⁻¹) Pf.det :=
        (RingHom.map_det (Polynomial.evalRingHom z⁻¹) Pf).symm
      rw [hfact, Matrix.det_mul, Matrix.det_mul, hdet_map, hg0, map_zero, mul_zero, zero_mul]
    have hcont : Continuous (fun z : ℂ => (R z).det) := by
      have hentry : ∀ i j, Continuous (fun z : ℂ => R z i j) := fun i j => by
        refine continuous_finset_sum _ fun ℓ _ => ?_
        split_ifs
        · exact continuous_const.mul (continuous_finset_sum _ fun α _ => by
            split_ifs
            · exact continuous_const.mul (continuous_id.pow _)
            · exact continuous_const)
        · exact continuous_const
      simp_rw [Matrix.det_apply]
      refine continuous_finset_sum _ fun σ _ => Continuous.const_smul ?_ _
      exact continuous_finset_prod _ fun i _ => hentry (σ i) i
    have htend : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ) : ℂ)⁻¹) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Function.comp_def, Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hlim1 : Filter.Tendsto (fun m : ℕ => (R ((m + 1 : ℝ) : ℂ)⁻¹).det) Filter.atTop (nhds (R 0).det) :=
      (hcont.tendsto 0).comp htend
    have hlim2 : Filter.Tendsto (fun m : ℕ => (R ((m + 1 : ℝ) : ℂ)⁻¹).det) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr fun m => (hRz _ ?_).symm
      exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
    exact hR0_det (tendsto_nhds_unique hlim1 hlim2)
  -- Product divisibility across distinct `pts`.
  let mult (j : Fin L) : ℕ := Fintype.card Col - (Pf.map (Polynomial.evalRingHom (pts j))).rank
  have hprod_dvd : (∏ j : Fin L, (Polynomial.X - Polynomial.C (pts j)) ^ mult j) ∣ Pf.det := by
    refine Finset.prod_dvd_of_coprime ?_ (fun j _ => poly_matrix_X_sub_C_pow_dvd_det Pf (pts j))
    intro j₁ _ j₂ _ hne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr (pts.injective.ne hne)))).pow
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hg_ne
  have hdeg_prod : (∏ j : Fin L, (Polynomial.X - Polynomial.C (pts j)) ^ mult j).natDegree = ∑ j : Fin L, mult j := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
    simp
  rw [hdeg_prod] at hdeg_le
  have hsum_eq : ∑ j : Fin L, (e * Nat.choose s p - (lovitzMf e s f (pts j)).rank) = ∑ j : Fin L, mult j := by
    refine Finset.sum_congr rfl fun j _ => by simp only [mult, hcard_col, hrank_eq]
  change ∑ j : Fin L, (e * Nat.choose s p - (lovitzMf e s f (pts j)).rank) ≤ e * Nat.choose s p * (e ^ 2 - 1)
  rw [hsum_eq, ← hcard_col]
  exact hdeg_le.trans hdeg_Pf

/-! ## Section 4: Lovitz Lemmas 5.3, 5.4, and Theorem 5.2 (invertibility of `𝒦_p(S_{2p+1})`) -/

private def vandDelta (S : Finset ℕ) : ℂ :=
  ∏ i ∈ S, ∏ j ∈ S.filter (fun j => i < j), ((j : ℂ) - (i : ℂ))

private lemma vandDelta_ne_zero (S : Finset ℕ) : vandDelta S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hlt : i < j := (mem_filter.mp hj).2
  exact sub_ne_zero.mpr (by exact_mod_cast hlt.ne')

private lemma vandDelta_sq_eq {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) :
    vandDelta S ^ 2 = vandDelta (S.erase k) ^ 2 * ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)) ^ 2 := by
  have hsplit : vandDelta S = vandDelta (S.erase k) *
      (∏ i ∈ S.filter (fun i => i < k), ((k : ℂ) - (i : ℂ))) *
      (∏ j ∈ S.filter (fun j => k < j), ((j : ℂ) - (k : ℂ))) := by
    simp only [vandDelta]
    rw [← Finset.mul_prod_erase S _ hk]
    have hinner : ∀ i ∈ S.erase k,
        (∏ j ∈ S.filter (fun j => i < j), ((j : ℂ) - (i : ℂ))) =
          (∏ j ∈ (S.erase k).filter (fun j => i < j), ((j : ℂ) - (i : ℂ))) *
            (if i < k then (k : ℂ) - (i : ℂ) else 1) := by
      intro i _
      split_ifs with hik
      · have hmk : k ∈ S.filter (fun j => i < j) := mem_filter.mpr ⟨hk, hik⟩
        rw [← Finset.mul_prod_erase _ _ hmk, mul_comm]
        congr 2; ext j; simp [and_assoc]
      · rw [mul_one]; congr 1; ext j
        simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hj, hlt⟩ => ⟨⟨fun hjk => hik (hjk ▸ hlt), hj⟩, hlt⟩, fun ⟨⟨_, hj⟩, hlt⟩ => ⟨hj, hlt⟩⟩
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
    have hif : (∏ i ∈ S.erase k, if i < k then (k : ℂ) - (i : ℂ) else 1) =
        ∏ i ∈ S.filter (fun i => i < k), ((k : ℂ) - (i : ℂ)) := by
      rw [← Finset.prod_filter]
      congr 1; ext i
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hi⟩, hlt⟩ => ⟨hi, hlt⟩, fun ⟨hi, hlt⟩ => ⟨⟨hlt.ne, hi⟩, hlt⟩⟩
    rw [hif]; ring
  rw [hsplit, mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, mul_assoc]
  congr 1
  have hdisj : Disjoint (S.filter fun i => i < k) (S.filter fun j => k < j) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hunion : S.filter (fun i => i < k) ∪ S.filter (fun j => k < j) = S.erase k := by
    ext x; simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩) <;> exact ⟨by omega, hx⟩
    · rintro ⟨hne, hx⟩; rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hsq : (∏ j ∈ S.filter (fun j => k < j), ((j : ℂ) - (k : ℂ)) ^ 2) =
      ∏ j ∈ S.filter (fun j => k < j), ((k : ℂ) - (j : ℂ)) ^ 2 :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hsq, ← Finset.prod_union hdisj, hunion]

private lemma vandDelta_eq_det_vandermonde {m : ℕ} (emb : Fin m ↪o ℕ) :
    vandDelta (Finset.univ.image emb) = (Matrix.vandermonde (fun r : Fin m => (emb r : ℂ))).det := by
  rw [Matrix.det_vandermonde, vandDelta, Finset.prod_image (fun a _ b _ h => emb.injective h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hf : (Finset.univ.image emb).filter (fun j => emb i < j) =
      (Finset.Ioi i).image emb := by
    ext x; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Ioi]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, emb.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hlt, rfl⟩; exact ⟨⟨j, rfl⟩, emb.lt_iff_lt.mpr hlt⟩
  rw [hf, Finset.prod_image (fun a _ b _ h => emb.injective h)]

/-- Lovitz Lemma 5.3: if `f ∈ ℂ[X]` has `deg f ≤ 2p` and vanishes on a `(p+1)`-set `S ⊆ ℕ`,
then `∑_{i ∈ S} Δ_{S \ {i}}^2 * f'(i) = 0`. -/
lemma lovitz_lemma53 (p : ℕ) (f : ℂ[X]) (hf_deg : f.natDegree ≤ 2 * p)
    (S : Finset ℕ) (hS : S.card = p + 1) (hf : ∀ i ∈ S, f.eval (i : ℂ) = 0) :
    ∑ i ∈ S, vandDelta (S.erase i) ^ 2 * (Polynomial.derivative f).eval (i : ℂ) = 0 := by
  let P (i : ℕ) : ℂ[X] := ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (j : ℂ)) ^ 2
  let h (i : ℕ) : ℂ[X] := (Polynomial.X - Polynomial.C (i : ℂ)) * P i
  let q : ℂ[X] := Polynomial.C (vandDelta S ^ 2) * f -
    ∑ i ∈ S, Polynomial.C (vandDelta (S.erase i) ^ 2 * (Polynomial.derivative f).eval (i : ℂ)) * h i
  have hP_deg : ∀ i ∈ S, (P i).Monic ∧ (P i).natDegree = 2 * p := by
    intro i hi
    have hmon : (P i).Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow 2
    have hdeg : (P i).natDegree = 2 * p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow 2)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, sum_const,
        smul_eq_mul, Finset.card_erase_of_mem hi, hS]
      omega
    exact ⟨hmon, hdeg⟩
  have hh_deg : ∀ i ∈ S, (h i).Monic ∧ (h i).natDegree = 2 * p + 1 := by
    intro i hi
    obtain ⟨hm, hd⟩ := hP_deg i hi
    refine ⟨(Polynomial.monic_X_sub_C _).mul hm, ?_⟩
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm.ne_zero,
      Polynomial.natDegree_X_sub_C, hd]
    omega
  have hq_deg : q.natDegree ≤ 2 * p + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]; omega
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi => Polynomial.natDegree_mul_le.trans ?_⟩
      rw [Polynomial.natDegree_C, zero_add, (hh_deg i hi).2]
  have hdvd_k : ∀ k ∈ S, (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2 ∣ q := by
    intro k hk
    have hh_eval : ∀ i ∈ S, (h i).eval (k : ℂ) = 0 := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp [h]
      · simp only [h, P, Polynomial.eval_mul, Polynomial.eval_prod]
        have hmk : k ∈ S.erase i := mem_erase.mpr ⟨Ne.symm hik, hk⟩
        rw [Finset.prod_eq_zero hmk (by simp), mul_zero]
    have hh_deriv : ∀ i ∈ S, (Polynomial.derivative (h i)).eval (k : ℂ) =
        if i = k then (P k).eval (k : ℂ) else 0 := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp [h, Polynomial.derivative_mul]
      · rw [if_neg hik]
        have hmk : k ∈ S.erase i := mem_erase.mpr ⟨Ne.symm hik, hk⟩
        have hfac : (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2 ∣ h i := by
          refine dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmk) _
        rcases hfac with ⟨r, hr⟩
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
        simp
    have hq0 : q.eval (k : ℂ) = 0 := by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hf k hk, mul_zero,
        Polynomial.eval_finset_sum]
      rw [Finset.sum_eq_zero (fun i hi => by rw [hh_eval i hi, mul_zero]), sub_zero]
    have hq0' : (Polynomial.derivative q).eval (k : ℂ) = 0 := by
      simp only [q, Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_sum,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum]
      rw [Finset.sum_congr rfl fun i hi => by rw [hh_deriv i hi]]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hk, ↓reduceIte]
      have hPk : (P k).eval (k : ℂ) = ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)) ^ 2 := by
        simp [P, Polynomial.eval_prod]
      rw [hPk, mul_right_comm (vandDelta (S.erase k) ^ 2), ← vandDelta_sq_eq hk, sub_self]
    rcases Polynomial.dvd_iff_isRoot.mpr hq0 with ⟨q₁, hq₁⟩
    have hq₁0 : q₁.eval (k : ℂ) = 0 := by
      have := congrArg (fun u => (Polynomial.derivative u).eval (k : ℂ)) hq₁
      simp only [hq0', Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
      exact this.symm
    rcases Polynomial.dvd_iff_isRoot.mpr hq₁0 with ⟨q₂, hq₂⟩
    exact ⟨q₂, by rw [hq₁, hq₂]; ring⟩
  have hprod_dvd : (∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2) ∣ q := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_k
    intro a _ b _ hne
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (Ne.isUnit (sub_ne_zero.mpr (by exact_mod_cast hne)))).pow
  have hq_eq0 : q = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
    have hdp : (∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2).natDegree = 2 * p + 2 := by
      rw [Polynomial.natDegree_prod _ _ (fun k _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, sum_const,
        smul_eq_mul, hS]
      omega
    omega
  have hc := congrArg (fun u => u.coeff (2 * p + 1)) hq_eq0
  simp only [q, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.finset_sum_coeff] at hc
  have hf0 : f.coeff (2 * p + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hhc : ∀ i ∈ S, (h i).coeff (2 * p + 1) = 1 := fun i hi => by
    obtain ⟨hm, hd⟩ := hh_deg i hi; rw [← hd]; exact hm.leadingCoeff
  rw [hf0, mul_zero, zero_sub, neg_eq_zero, Finset.sum_congr rfl (fun i hi => by rw [hhc i hi, mul_one])] at hc
  exact hc

/-- Lovitz Lemma 5.4: vanishing of `(p+1)`-subset sums over all `p`-subsets forces `c = 0`. -/
lemma lovitz_lemma54 (p : ℕ) (c : Finset (Fin (2 * p + 1)) → ℂ)
    (hc : ∀ I : Finset (Fin (2 * p + 1)), I.card = p → ∑ i ∈ Iᶜ, c (insert i I) = 0) :
    ∀ K : Finset (Fin (2 * p + 1)), K.card = p + 1 → c K = 0 := by
  have hS : ∀ S : Finset (Fin (2 * p + 1)), S.card ≤ p →
      ∑ J ∈ univ.filter (fun J => J.card = p + 1 ∧ S ⊆ J), c J = 0 := by
    intro S hSc
    have h0 : (∑ I ∈ univ.filter (fun I => I.card = p ∧ S ⊆ I), ∑ i ∈ Iᶜ, c (insert i I)) = 0 :=
      Finset.sum_eq_zero fun I hI => hc I (mem_filter.mp hI).2.1
    have hdouble : (∑ I ∈ univ.filter (fun I => I.card = p ∧ S ⊆ I), ∑ i ∈ Iᶜ, c (insert i I)) =
        ((p + 1 - S.card : ℕ) : ℂ) * ∑ J ∈ univ.filter (fun J => J.card = p + 1 ∧ S ⊆ J), c J := by
      rw [Finset.mul_sum]
      trans ∑ x ∈ (univ.filter fun I : Finset (Fin (2 * p + 1)) => I.card = p ∧ S ⊆ I).sigma fun I => Iᶜ,
          c (insert x.2 x.1)
      · rw [Finset.sum_sigma']
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (univ.filter fun I : Finset (Fin (2 * p + 1)) => I.card = p ∧ S ⊆ I).sigma fun I => Iᶜ)
        (t := univ.filter fun J : Finset (Fin (2 * p + 1)) => J.card = p + 1 ∧ S ⊆ J)
        (g := fun x => insert x.2 x.1)
        (f := fun x => c (insert x.2 x.1))
        (by
          rintro ⟨I, i⟩ hx
          simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_compl] at hx ⊢
          exact ⟨by rw [Finset.card_insert_of_notMem hx.2, hx.1.1], hx.1.2.trans (subset_insert i I)⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      simp only [mem_filter, mem_univ, true_and] at hJ
      rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_fib : (((univ.filter fun I => I.card = p ∧ S ⊆ I).sigma fun I => Iᶜ).filter
          fun x => insert x.2 x.1 = J).card = p + 1 - S.card := by
        have himg : ((univ.filter fun I => I.card = p ∧ S ⊆ I).sigma fun I => Iᶜ).filter
            (fun x => insert x.2 x.1 = J) = (J \ S).image (fun i => ⟨J.erase i, i⟩) := by
          ext ⟨I, i⟩
          simp only [mem_filter, mem_sigma, mem_univ, true_and, mem_compl, mem_image, mem_sdiff]
          constructor
          · rintro ⟨⟨⟨hIc, hSI⟩, hiI⟩, hins⟩
            have hiJ : i ∈ J := hins ▸ mem_insert_self i I
            have hiS : i ∉ S := fun h => hiI (hSI h)
            refine ⟨i, ⟨hiJ, hiS⟩, ?_⟩
            apply Sigma.ext
            · change J.erase i = I; rw [← hins, Finset.erase_insert hiI]
            · exact HEq.rfl
          · rintro ⟨j, ⟨hjJ, hjS⟩, heq⟩
            cases heq
            exact ⟨⟨⟨by rw [Finset.card_erase_of_mem hjJ, hJ.1]; omega,
              Finset.subset_erase.mpr ⟨hJ.2, hjS⟩⟩, notMem_erase i J⟩, insert_erase hjJ⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Sigma.snd h),
          Finset.card_sdiff_of_subset hJ.2, hJ.1]
      exact_mod_cast hcard_fib
    rw [hdouble] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (show p + 1 - S.card ≠ 0 by omega))
  intro K hKc
  have hKc_compl : Kᶜ.card = p := by rw [Finset.card_compl, Fintype.card_fin, hKc]; omega
  have hsum0 : (∑ S ∈ Kᶜ.powerset, (-1 : ℂ) ^ S.card *
      ∑ J ∈ univ.filter (fun J => J.card = p + 1 ∧ S ⊆ J), c J) = 0 := by
    refine Finset.sum_eq_zero fun S hSp => ?_
    have hle : S.card ≤ p := (Finset.card_le_card (mem_powerset.mp hSp)).trans hKc_compl.le
    rw [hS S hle, mul_zero]
  have hswap : (∑ S ∈ Kᶜ.powerset, (-1 : ℂ) ^ S.card *
      ∑ J ∈ univ.filter (fun J => J.card = p + 1 ∧ S ⊆ J), c J) = c K := by
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext S; rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single K]
    · have h1 : (∑ S ∈ Kᶜ.powerset, if K.card = p + 1 ∧ S ⊆ K then (-1 : ℂ) ^ S.card * c K else 0) =
          (-1 : ℂ) ^ (∅ : Finset (Fin (2 * p + 1))).card * c K := by
        rw [Finset.sum_eq_single ∅]
        · simp [hKc]
        · intro S hSp hne
          rw [if_neg]; rintro ⟨_, hSK⟩
          have hsub : S ⊆ Kᶜ := mem_powerset.mp hSp
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          exact (Finset.mem_compl.mp (hsub hx)) (hSK hx)
        · intro h; exact absurd (Finset.empty_mem_powerset _) h
      simpa using h1
    · intro J _ hJK
      by_cases hJc : J.card = p + 1
      · have hne : (J ∩ Kᶜ).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : J ⊆ K := by
            intro x hx
            by_contra hxK
            have : x ∈ J ∩ Kᶜ := mem_inter.mpr ⟨hx, mem_compl.mpr hxK⟩
            simp [hemp] at this
          exact hJK (Finset.eq_of_subset_of_card_le hsub (by omega))
        simp only [hJc, true_and]
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hf : Kᶜ.powerset.filter (fun S => S ⊆ J) = (J ∩ Kᶜ).powerset := by
          ext S; simp [mem_powerset, subset_inter_iff, and_comm]
        rw [hf]
        have haltC : (∑ S ∈ (J ∩ Kᶜ).powerset, (-1 : ℂ) ^ S.card) = 0 := by
          obtain ⟨x, hx⟩ := hne
          rw [← Finset.insert_erase hx, Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image]
            · rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun U hU => ?_
              have hnx : x ∉ U := fun h => notMem_erase x (J ∩ Kᶜ) (mem_powerset.mp hU h)
              rw [Finset.card_insert_of_notMem hnx, pow_succ]; ring
            · intro U₁ hU₁ U₂ hU₂ heq
              have h1 : x ∉ U₁ := fun h => notMem_erase x (J ∩ Kᶜ) (mem_powerset.mp hU₁ h)
              have h2 : x ∉ U₂ := fun h => notMem_erase x (J ∩ Kᶜ) (mem_powerset.mp hU₂ h)
              rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
          · rw [Finset.disjoint_left]
            rintro U hU1 hU2
            obtain ⟨V, _, rfl⟩ := mem_image.mp hU2
            exact notMem_erase x (J ∩ Kᶜ) (mem_powerset.mp hU1 (mem_insert_self x V))
        rw [haltC, zero_mul]
      · simp [hJc]
    · intro h; exact absurd (mem_univ K) h
  rw [← hswap, hsum0]

/-- Lovitz's Hermite--Vandermonde base tensor `S_{2p+1} ∈ ℂ^{2p+1} ⊗ ℂ^{2p+1} ⊗ ℂ^{2p+1}`
(Definition 5.1 of `arXiv:2610.08504v1`, with nodes `0, 1, ..., 2p`). -/
def lovitzS (p : ℕ) : Tensor3 (2 * p + 1) (2 * p + 1) (2 * p + 1) :=
  fun i m c =>
    let x : ℂ := (i.1 : ℂ)
    if c.1 < p + 1 then x ^ m.1 * x ^ c.1
    else (m.1 : ℂ) * (if m.1 = 0 then 0 else x ^ (m.1 - 1)) * x ^ (c.1 - (p + 1))

private lemma poly_zero_of_double_roots (d : ℕ) (g : ℂ[X]) (hg : g.natDegree ≤ 2 * d)
    (T : Finset ℕ) (hT : T.card = d + 1)
    (h0 : ∀ k ∈ T, g.eval (k : ℂ) = 0)
    (h1 : ∀ k ∈ T, (Polynomial.derivative g).eval (k : ℂ) = 0) : g = 0 := by
  have hdvd : (∏ k ∈ T, (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2) ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ fun k hk => ?_
    · intro a _ b _ hne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr (by exact_mod_cast hne)))).pow
    · rcases Polynomial.dvd_iff_isRoot.mpr (h0 k hk) with ⟨g₁, hg₁⟩
      have hg₁0 : g₁.eval (k : ℂ) = 0 := by
        have := congrArg (fun u => (Polynomial.derivative u).eval (k : ℂ)) hg₁
        simp only [h1 k hk, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
        exact this.symm
      rcases Polynomial.dvd_iff_isRoot.mpr hg₁0 with ⟨g₂, hg₂⟩
      exact ⟨g₂, by rw [hg₁, hg₂]; ring⟩
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hdp : (∏ k ∈ T, (Polynomial.X - Polynomial.C (k : ℂ)) ^ 2).natDegree = 2 * d + 2 := by
    rw [Polynomial.natDegree_prod _ _ (fun k _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, sum_const,
      smul_eq_mul, hT]
    omega
  omega

private lemma vandermonde_laplace_zero (p : ℕ) (emb : Fin (p + 1) ↪o ℕ) (k : ℕ) (hk : k < p) :
    ∑ r : Fin (p + 1), (-1 : ℂ) ^ r.1 * (emb r : ℂ) ^ k *
      vandDelta ((Finset.univ.image emb).erase (emb r)) = 0 := by
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
    Fin.cons (fun r => (emb r : ℂ) ^ k) (fun s r => (emb r : ℂ) ^ s.1)
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero ⟨k, hk⟩).symm (by ext r; simp only [M, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub : (M.submatrix Fin.succ r.succAbove).det =
      vandDelta ((Finset.univ.image emb).erase (emb r)) := by
    let embR : Fin p ↪o ℕ := (Fin.succAboveOrderEmb r).trans emb
    have hembR : ∀ s : Fin p, embR s = emb (r.succAbove s) := fun _ => rfl
    have himg : Finset.univ.image embR = (Finset.univ.image emb).erase (emb r) := by
      ext x; simp only [mem_image, mem_univ, true_and, mem_erase, hembR]
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨emb.injective.ne (Fin.succAbove_ne r s), r.succAbove s, rfl⟩
      · rintro ⟨hne, t, rfl⟩
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (show t ≠ r from fun h => hne (by rw [h]))
        exact ⟨s, rfl⟩
    rw [← himg, vandDelta_eq_det_vandermonde embR, ← Matrix.det_transpose]
    congr 1
  simp only [M, Fin.cons_zero, hsub]

/-- Lovitz Theorem 5.2 (`arXiv:2610.08504v1`): `𝒦_p(S_{2p+1})` has trivial kernel. -/
theorem lovitz_theorem52 (p : ℕ) (w : SubFin (2 * p + 1) p × Fin (2 * p + 1) → ℂ)
    (hw : (koszulFlat p (lovitzS p)).mulVec w = 0) : w = 0 := by
  classical
  let fP (I : SubFin (2 * p + 1) p) : ℂ[X] :=
    ∑ m : Fin (2 * p + 1), Polynomial.C (w (I, m)) * Polynomial.X ^ m.1
  have hfP_deg : ∀ I, (fP I).natDegree ≤ 2 * p := fun I => by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun m _ => Polynomial.natDegree_mul_le.trans ?_⟩
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega
  have hfP_eval : ∀ I (i : Fin (2 * p + 1)),
      (fP I).eval (i.1 : ℂ) = ∑ m : Fin (2 * p + 1), (i.1 : ℂ) ^ m.1 * w (I, m) := fun I i => by
    simp only [fP, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hfP_deriv : ∀ I (i : Fin (2 * p + 1)),
      (Polynomial.derivative (fP I)).eval (i.1 : ℂ) =
        ∑ m : Fin (2 * p + 1), (m.1 : ℂ) * (if m.1 = 0 then 0 else (i.1 : ℂ) ^ (m.1 - 1)) * w (I, m) := fun I i => by
    simp only [fP, Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun m _ => by
      cases hm : m.1 with
      | zero => simp
      | succ k => simp; ring
  have hrow_eq : ∀ (J : SubFin (2 * p + 1) (p + 1)) (c : Fin (2 * p + 1)),
      let emb := J.1.orderEmbOfFin J.2
      ∑ r : Fin (p + 1), (-1 : ℂ) ^ r.1 *
        (let Jr : SubFin (2 * p + 1) p :=
          ⟨J.1.erase (emb r), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega⟩
         if c.1 < p + 1 then ((emb r).1 : ℂ) ^ c.1 * (fP Jr).eval ((emb r).1 : ℂ)
         else ((emb r).1 : ℂ) ^ (c.1 - (p + 1)) * (Polynomial.derivative (fP Jr)).eval ((emb r).1 : ℂ)) = 0 := by
    intro J c
    have hr := congrFun hw (J, c)
    rw [Pi.zero_apply, koszulFlat_mulVec_apply] at hr
    rw [← hr]
    let emb := J.1.orderEmbOfFin J.2
    let eJ : Fin (p + 1) ≃ {x : Fin (2 * p + 1) // x ∈ J.1} :=
      Equiv.ofBijective (fun r => ⟨emb r, Finset.orderEmbOfFin_mem J.1 J.2 r⟩)
        ⟨fun r₁ r₂ h => emb.injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           have hm : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
           obtain ⟨r, rfl⟩ := hm; exact ⟨r, rfl⟩⟩
    refine Fintype.sum_equiv eJ _ _ fun r => ?_
    simp only [eJ, Equiv.ofBijective_apply]
    dsimp only [emb]
    rw [koszulSign_orderEmb J.1 J.2 r]
    congr 1
    simp only [lovitzS]
    split_ifs with hc
    · rw [hfP_eval, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    · rw [hfP_deriv, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  -- Step 1: `f_I(i) = 0` for all `i ∉ I`.
  have hf_vanish : ∀ (I : SubFin (2 * p + 1) p) (i : Fin (2 * p + 1)), i ∉ I.1 →
      (fP I).eval (i.1 : ℂ) = 0 := by
    intro I i hi
    let J : SubFin (2 * p + 1) (p + 1) := ⟨insert i I.1, by rw [Finset.card_insert_of_notMem hi, I.2]⟩
    let emb := J.1.orderEmbOfFin J.2
    have hv := vandermonde_col_inj (fun r : Fin (p + 1) => ((emb r).1 : ℂ))
      (fun a b h => emb.injective (Fin.ext (Nat.cast_injective (R := ℂ) h)))
      (fun r => (-1 : ℂ) ^ r.1 * (fP ⟨J.1.erase (emb r), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega⟩).eval ((emb r).1 : ℂ))
      (fun k => by
        have h := hrow_eq J ⟨k.1, by omega⟩
        simp only [k.2, ↓reduceIte] at h
        rw [← h]; refine Finset.sum_congr rfl fun r _ => by ring)
    have him : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact mem_insert_self i I.1
    obtain ⟨r₀, hr₀⟩ := him
    have h0 := (mul_eq_zero.mp (congrFun hv r₀)).resolve_left (by simp)
    have hIeq : (⟨J.1.erase (emb r₀), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r₀), J.2]; omega⟩ :
        SubFin (2 * p + 1) p) = I := Subtype.ext (by change (insert i I.1).erase (emb r₀) = I.1; rw [hr₀, erase_insert hi])
    rwa [hIeq, hr₀] at h0
  -- Step 2: for every `(p+1)`-set `J`, there is `α_J` with `f'_{J \ {i}}(i) = α_J * Δ_{J \ {i}}`.
  have hex_alpha : ∀ (J : SubFin (2 * p + 1) (p + 1)), ∃ α : ℂ, ∀ (i : Fin (2 * p + 1)) (hi : i ∈ J.1),
      (Polynomial.derivative (fP ⟨J.1.erase i, by rw [Finset.card_erase_of_mem hi, J.2]; omega⟩)).eval (i.1 : ℂ) =
        α * vandDelta ((J.1.erase i).image Fin.val) := by
    intro J
    let emb := J.1.orderEmbOfFin J.2
    let embNat : Fin (p + 1) ↪o ℕ := emb.trans ⟨Fin.valEmbedding, fun {a b} => Iff.rfl⟩
    have hembNat : ∀ r : Fin (p + 1), embNat r = (emb r).1 := fun _ => rfl
    have himgJ : Finset.univ.image embNat = J.1.image Fin.val := by
      ext x; simp only [mem_image, mem_univ, true_and, hembNat]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨emb r, Finset.orderEmbOfFin_mem J.1 J.2 r, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hm : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨r, rfl⟩ := hm; exact ⟨r, rfl⟩
    let i₀ := emb 0
    have hi₀ : i₀ ∈ J.1 := Finset.orderEmbOfFin_mem J.1 J.2 0
    let α : ℂ :=
      (Polynomial.derivative (fP ⟨J.1.erase i₀, by rw [Finset.card_erase_of_mem hi₀, J.2]; omega⟩)).eval (i₀.1 : ℂ) /
        vandDelta ((J.1.erase i₀).image Fin.val)
    refine ⟨α, ?_⟩
    have hdiff_zero : ∀ r : Fin (p + 1),
        (Polynomial.derivative (fP ⟨J.1.erase (emb r), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 r), J.2]; omega⟩)).eval ((emb r).1 : ℂ) -
          α * vandDelta ((J.1.erase (emb r)).image Fin.val) = 0 := by
      intro r
      cases r using Fin.cases with
      | zero =>
        simp only [α, i₀]
        rw [div_mul_cancel₀ _ (vandDelta_ne_zero _), sub_self]
      | succ s =>
        have hv := vandermonde_col_inj (fun t : Fin p => ((emb t.succ).1 : ℂ))
          (fun a b h => Fin.succ_injective _ (emb.injective (Fin.ext (Nat.cast_injective (R := ℂ) h))))
          (fun t : Fin p => (-1 : ℂ) ^ t.succ.1 *
            ((Polynomial.derivative (fP ⟨J.1.erase (emb t.succ), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 t.succ), J.2]; omega⟩)).eval ((emb t.succ).1 : ℂ) -
              α * vandDelta ((J.1.erase (emb t.succ)).image Fin.val)))
          (fun k => by
            have h1 := hrow_eq J ⟨p + 1 + k.1, by omega⟩
            have hnot : ¬ p + 1 + k.1 < p + 1 := by omega
            have hsub : p + 1 + k.1 - (p + 1) = k.1 := by omega
            simp only [hnot, ↓reduceIte, hsub] at h1
            have hlap := vandermonde_laplace_zero p embNat k.1 k.2
            have hcomb : ∑ u : Fin (p + 1), ((emb u).1 : ℂ) ^ k.1 * ((-1 : ℂ) ^ u.1 *
                ((Polynomial.derivative (fP ⟨J.1.erase (emb u), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 u), J.2]; omega⟩)).eval ((emb u).1 : ℂ) -
                  α * vandDelta ((J.1.erase (emb u)).image Fin.val))) = 0 := by
              calc _ = (∑ u : Fin (p + 1), (-1 : ℂ) ^ u.1 * (((emb u).1 : ℂ) ^ k.1 *
                      (Polynomial.derivative (fP ⟨J.1.erase (emb u), by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J.1 J.2 u), J.2]; omega⟩)).eval ((emb u).1 : ℂ))) -
                    α * ∑ u : Fin (p + 1), (-1 : ℂ) ^ u.1 * (embNat u : ℂ) ^ k.1 *
                      vandDelta ((Finset.univ.image embNat).erase (embNat u)) := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    have her : (Finset.univ.image embNat).erase (embNat u) = (J.1.erase (emb u)).image Fin.val := by
                      rw [himgJ, Finset.image_erase Fin.val_injective]; rfl
                    rw [her, hembNat]; ring
                _ = 0 := by rw [h1, hlap, mul_zero, sub_zero]
            rw [Fin.sum_univ_succ] at hcomb
            have h0term : (Polynomial.derivative (fP ⟨J.1.erase i₀, by rw [Finset.card_erase_of_mem hi₀, J.2]; omega⟩)).eval (i₀.1 : ℂ) -
                α * vandDelta ((J.1.erase i₀).image Fin.val) = 0 := by
              simp only [α]; rw [div_mul_cancel₀ _ (vandDelta_ne_zero _), sub_self]
            simpa [i₀, h0term] using hcomb)
        exact (mul_eq_zero.mp (congrFun hv s)).resolve_left (by simp)
    intro i hi
    have hm : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨r, rfl⟩ := hm
    exact sub_eq_zero.mp (hdiff_zero r)
  choose alpha halpha using hex_alpha
  -- Step 3: apply Lemma 5.3 + Lemma 5.4 to conclude `alpha J = 0` for every `(p+1)`-set `J`.
  let cFunc (J : Finset (Fin (2 * p + 1))) : ℂ :=
    if hJ : J.card = p + 1 then alpha ⟨J, hJ⟩ * vandDelta (Jᶜ.image Fin.val) ^ 2 else 0
  have hc_zero := lovitz_lemma54 p cFunc (by
    intro I hI
    have hIc_card : (Iᶜ.image Fin.val).card = p + 1 := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_compl, Fintype.card_fin, hI]; omega
    have h53 := lovitz_lemma53 p (fP ⟨I, hI⟩) (hfP_deg _) (Iᶜ.image Fin.val) hIc_card (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hf_vanish ⟨I, hI⟩ i (mem_compl.mp hi))
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)] at h53
    have hfac : ∑ i ∈ Iᶜ, vandDelta ((Iᶜ.image Fin.val).erase i.1) ^ 2 *
          (Polynomial.derivative (fP ⟨I, hI⟩)).eval (i.1 : ℂ) =
        vandDelta (I.image Fin.val) * ∑ i ∈ Iᶜ, cFunc (insert i I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ I := mem_compl.mp hi
      have hins_c : (insert i I).card = p + 1 := by rw [Finset.card_insert_of_notMem hni, hI]
      have ha := halpha ⟨insert i I, hins_c⟩ i (mem_insert_self i I)
      have her1 : (insert i I).erase i = I := Finset.erase_insert hni
      have her2 : (Iᶜ.image Fin.val).erase i.1 = (insert i I)ᶜ.image Fin.val := by
        rw [← Finset.image_erase Fin.val_injective]
        congr 1; ext x; simp
      have hsub : (⟨(insert i I).erase i, by rw [Finset.card_erase_of_mem (mem_insert_self i I), hins_c]; omega⟩ :
          SubFin (2 * p + 1) p) = ⟨I, hI⟩ := Subtype.ext her1
      rw [hsub, her1] at ha
      rw [her2, ha]; simp only [cFunc, hins_c, ↓reduceDIte]; ring
    rw [hfac] at h53
    exact (mul_eq_zero.mp h53).resolve_left (vandDelta_ne_zero _))
  -- Step 4: every `f_I` vanishes to order 2 on `Iᶜ`, hence `f_I = 0`.
  funext ⟨I, m⟩
  have hfI0 : fP I = 0 := by
    have hIc_card : (I.1ᶜ.image Fin.val).card = p + 1 := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_compl, Fintype.card_fin, I.2]; omega
    refine poly_zero_of_double_roots p (fP I) (hfP_deg I) (I.1ᶜ.image Fin.val) hIc_card ?_ ?_
    · intro x hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hf_vanish I i (mem_compl.mp hi)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hni : i ∉ I.1 := mem_compl.mp hi
      have hins_c : (insert i I.1).card = p + 1 := by rw [Finset.card_insert_of_notMem hni, I.2]
      have hc0 := hc_zero (insert i I.1) hins_c
      simp only [cFunc, hins_c, ↓reduceDIte] at hc0
      have hal0 : alpha ⟨insert i I.1, hins_c⟩ = 0 :=
        (mul_eq_zero.mp hc0).resolve_right (pow_ne_zero 2 (vandDelta_ne_zero _))
      have ha := halpha ⟨insert i I.1, hins_c⟩ i (mem_insert_self i I.1)
      have hsub : (⟨(insert i I.1).erase i, by rw [Finset.card_erase_of_mem (mem_insert_self i I.1), hins_c]; omega⟩ :
          SubFin (2 * p + 1) p) = I := Subtype.ext (Finset.erase_insert hni)
      rw [hsub, hal0, zero_mul] at ha
      exact ha
  have hcm := congrArg (fun u => u.coeff m.1) hfI0
  simp only [fP, Polynomial.coeff_zero, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcm
  rw [Finset.sum_eq_single m] at hcm
  · simpa using hcm
  · intro m' _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
  · intro h; exact absurd (mem_univ m) h

theorem lovitz_theorem52_rank (p : ℕ) :
    (2 * p + 1) * Nat.choose (2 * p + 1) p ≤ (koszulFlat p (lovitzS p)).rank := by
  rw [rank_eq_card_of_mulVec_inj _ (lovitz_theorem52 p), Fintype.card_prod,
    card_subFin, Fintype.card_fin, mul_comm]

end

end FlatteningBarriers
